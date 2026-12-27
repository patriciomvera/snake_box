import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s24599 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1071934785297694734) (lf 1204363) (lf 1204363)) (node (lf 65424633258023) (lf 2550431766) (lf 65424633258023) (lf 65424633258023)) (lf 67626072694859) (lf 3375433)) (node (node (lf 96766755192972) (lf 882782497342275596) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228341807) (lf 891797393312612378) (lf 4228341807) (lf 4228341807)) (lf 1117024664621449416) (lf 783715955561054232)) (node (node (lf 103914386137229) (lf 1125977980355772430) (lf 103914386137229) (lf 103914386137229)) (node (lf 128106595147973) (lf 1044942872669356068) (lf 128106595147973) (lf 128106595147973)) (lf 139104664330421) (lf 819749701120606252)) (node (node (lf 4228243495) (lf 81367216193556) (lf 4228243495) (lf 4228243495)) (node (lf 7583965201) (lf 1108019656671526950) (lf 7583965201) (lf 7583965201)) (lf 16980541628) (lf 954875282128011340))) (node (node (node (lf 13490266265) (lf 2550431777) (lf 13490266265) (lf 13490266265)) (node (lf 3825639449) (lf 127550328455190) (lf 3825639449) (lf 3825639449)) (lf 1126020317460381850) (lf 3440993)) (node (node (lf 99516339658901) (lf 8781596011980690964492) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226783) (lf 1107970178647638042) (lf 12819226783) (lf 12819226783)) (lf 1957999) (lf 756694358065217564)) (node (node (lf 270365) (lf 1071934784022134798) (lf 270365) (lf 270365)) (node (lf 8634004080183119200394) (lf 1071972167417741348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136905775538391) (lf 927848737299611694)) (node (node (lf 3288719377) (lf 1071938082556919828) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369429) (lf 1071967769371164722) (lf 48933972369429) (lf 48933972369429)) (lf 1056895) (lf 1144030864524427348))) (node (node (node (lf 41784394776589) (lf 5460875833932270125068) (lf 41784394776589) (lf 41784394776589)) (node (lf 4228341811) (lf 945863679390810134) (lf 4228341811) (lf 4228341811)) (lf 2089175) (lf 3375485)) (node (node (lf 10330428900450345598996) (lf 78067875889166) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630403) (lf 8560181047596826542106) (lf 1630403) (lf 1630403)) (lf 1144046262788145326) (lf 878296495940796446)) (node (node (lf 57727112241189) (lf 9076689875064563744782) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713499443340) (lf 135247849472038) (lf 112713499443340) (lf 112713499443340)) (lf 136905775554745) (lf 1080962877555081268)) (node (node (lf 16174686353) (lf 9224254823753788719124) (lf 16174686353) (lf 16174686353)) (node (lf 134154714497172) (lf 9224281871739832057924) (lf 134154714497172) (lf 134154714497172)) (lf 3424537) (lf 7896026202248525037592))) (node (node (node (lf 96217938927759) (lf 1107962482066112524) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074925) (lf 1126010965704917014) (lf 4094074925) (lf 4094074925)) (lf 1990819) (lf 774708755769425936)) (node (node (lf 120409073885339) (lf 7453178238191565750286) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026937276696404162) (lf 127550328455204) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2007157) (lf 774711505823563816)) (node (node (lf 401453) (lf 81367216078868) (lf 401453) (lf 401453)) (node (lf 16040714443) (lf 1126008766681628710) (lf 16040714443) (lf 16040714443)) (lf 140204713140411) (lf 900822190994817082)) (node (node (lf 64324987297813) (lf 9003056024455457079316) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650899) (lf 9076897073632771997770) (lf 16577650899) (lf 16577650899)) (lf 3522863) (lf 9371765739143089799212)))) (node (node (node (node (lf 1597587) (lf 909808497246945300) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 111055640756246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 12765696388745191374922) (lf 3359055)) (node (node (lf 115459056894099) (lf 1044912086343532556) (lf 115459056894099) (lf 115459056894099)) (node (lf 4228309023) (lf 1071941381091786778) (lf 4228309023) (lf 4228309023)) (lf 16846282987) (lf 837759151089598488)) (node (node (lf 103364630315148) (lf 909805195020779534) (lf 103364630315148) (lf 103364630315148)) (node (lf 127556839325892) (lf 1044943972181000228) (lf 127556839325892) (lf 127556839325892)) (lf 9150688575524852891828) (lf 954857689941966892)) (node (node (lf 7449468943) (lf 945837291111481364) (lf 7449468943) (lf 7449468943)) (node (lf 5772050515) (lf 909834881834975282) (lf 5772050515) (lf 5772050515)) (lf 14093889002893577470014) (lf 1135019267223158860))) (node (node (node (lf 13423149208) (lf 107756703219745) (lf 13423149208) (lf 13423149208)) (node (lf 12416639157) (lf 137447141064726) (lf 12416639157) (lf 12416639157)) (lf 6241869853) (lf 3539297)) (node (node (lf 810733705035423890) (lf 666610812726706190) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1056831) (lf 909811792090644506) (lf 1056831) (lf 1056831)) (lf 69826438094895) (lf 819744752848519196)) (node (node (lf 28590255439909) (lf 7305793436785970806798) (lf 28590255439909) (lf 28590255439909)) (node (lf 44535388921925) (lf 1071984262045827108) (lf 44535388921925) (lf 44535388921925)) (lf 1144050661371822294) (lf 1080959579020197934)) (node (node (lf 3288670225) (lf 882786895388885012) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 1044950569250865202) (lf 64327135158293) (lf 64327135158293)) (lf 3416479) (lf 1117010366271782998))) (node (node (node (lf 112711552868493) (lf 639588116256112652) (lf 112711552868493) (lf 112711552868493)) (node (lf 67623924949019) (lf 1126007667169984534) (lf 67623924949019) (lf 67623924949019)) (lf 2089119) (lf 3506557)) (node (node (lf 12416393365) (lf 909805195020648462) (lf 12416393365) (lf 12416393365)) (node (lf 46734412161093) (lf 9224263834251578359834) (lf 46734412161093) (lf 46734412161093)) (lf 7584211025) (lf 837759151492251678)) (node (node (lf 10920940896786848227366) (lf 9224281842053018107918) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 44535523139655) (lf 945863679390810150) (lf 44535523139655) (lf 44535523139655)) (lf 1121531563521933496) (lf 900819991971561526)) (node (node (lf 3892740147) (lf 8781541973183208931348) (lf 3892740147) (lf 3892740147)) (node (lf 65426915254355) (lf 7748542346939895201862) (lf 65426915254355) (lf 65426915254355)) (lf 3391773) (lf 8043555121041219354652))) (node (node (node (lf 927828394321764490) (lf 7231817308207136849932) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107741) (lf 1108000964973576214) (lf 8389107741) (lf 8389107741)) (lf 16443547845) (lf 900809545336029200)) (node (node (lf 8043492070650799079562) (lf 9002704740385986658318) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5302198343) (lf 137447141064740) (lf 5302198343) (lf 5302198343)) (lf 68727329169461) (lf 837761900606865448)) (node (node (lf 368653) (lf 945837291111366676) (lf 368653) (lf 368653)) (node (lf 13893165199) (lf 1107996566926999590) (lf 13893165199) (lf 13893165199)) (lf 9372081034555501134010) (lf 963872585778118714)) (node (node (lf 103366442524820) (lf 84664811470870) (lf 103366442524820) (lf 103366442524820)) (node (lf 5973401685) (lf 9224480056511715786868) (lf 5973401685) (lf 5973401685)) (lf 3359031) (lf 8043618184630142189620)))) (node (node (node (node (lf 581647) (lf 107756703195158) (lf 581647) (lf 581647)) (node (lf 16510288055) (lf 134148203511830) (lf 16510288055) (lf 16510288055)) (lf 14698569883) (lf 3391829)) (node (node (lf 46732801155093) (lf 1125976880844161036) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341855) (lf 84665751093274) (lf 8523341855) (lf 8523341855)) (lf 8389533773) (lf 927831143637172248)) (node (node (lf 10551816850933027127318) (lf 1098956382188912654) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 5235114059) (lf 1126008766681628708) (lf 5235114059) (lf 5235114059)) (lf 69827109511255) (lf 1135001675037114412)) (node (node (lf 131404458745999) (lf 1107966880112738324) (lf 131404458745999) (lf 131404458745999)) (node (lf 120410953375891) (lf 945864778902454322) (lf 120410953375891) (lf 120410953375891)) (lf 17114816759) (lf 981897979403911246))) (node (node (node (lf 10403045515) (lf 107756703236129) (lf 10403045515) (lf 10403045515)) (node (lf 12416622761) (lf 115454224252950) (lf 12416622761) (lf 12416622761)) (lf 8389369933) (lf 3457393)) (node (node (lf 30238650343447) (lf 7748299121773691174926) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564861) (lf 1107970178647736346) (lf 1564861) (lf 1564861)) (lf 140203907735759) (lf 927831143905607708)) (node (node (lf 30239724216359) (lf 8781532962685419290638) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 1126035154961088548) (lf 42336231399437) (lf 42336231399437)) (lf 2039929) (lf 819754099167117364)) (node (node (lf 11879702697) (lf 1044916484390141972) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 1071984262045827122) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3547567) (lf 1144034163059310682))) (node (node (node (lf 918828891648401546) (lf 666609713215078412) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 137451705696443) (lf 1071965570347876374) (lf 137451705696443) (lf 137451705696443)) (lf 1925349) (lf 3408255)) (node (node (lf 50029859676187) (lf 1098956382188781582) (lf 50029859676187) (lf 50029859676187)) (node (lf 5637767237) (lf 9076707896060143026202) (lf 5637767237) (lf 5637767237)) (lf 132507124957360) (lf 954852741804097566)) (node (node (lf 127555698294953) (lf 9224317870850037137422) (lf 127555698294953) (lf 127555698294953)) (node (lf 43435743043599) (lf 1107993268392067110) (lf 43435743043599) (lf 43435743043599)) (lf 2056315) (lf 954863187500105782)) (node (node (lf 33538661834789) (lf 7748542319452104507412) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 9076743949046417866822) (lf 47834326425623) (lf 47834326425623)) (lf 3408159) (lf 8043555122140730982430))) (node (node (node (lf 10035244966473436872716) (lf 882782497342259212) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16980091067) (lf 1099009158747635734) (lf 16980091067) (lf 16980091067)) (lf 62129453998121) (lf 963859940119330832)) (node (node (lf 15944730714125) (lf 78068681310222) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583378350274) (lf 115454224252964) (lf 963883583378350274) (lf 963883583378350274)) (lf 68177573347380) (lf 954855490918711336)) (node (node (lf 12617908397) (lf 1107966880112623636) (lf 12617908397) (lf 12617908397)) (node (lf 5436465229) (lf 1098993765584617510) (lf 5436465229) (lf 5436465229)) (lf 9372076526007534436538) (lf 1135009371618508858)) (node (node (lf 1499191) (lf 891797393312530454) (lf 1499191) (lf 1499191)) (lf 5973385289) (lf 3522875) (lf 666610812391161870)))) (node (node (node (node (lf 1179981587828359182) (lf 135247849332758) (lf 1179981587828359182) (lf 1179981587828359182)) (node (lf 3825655849) (lf 107756703236118) (lf 3825655849) (lf 3825655849)) (lf 138003407855819) (lf 3359067)) (node (node (lf 86321931657363) (lf 1107962482066341900) (lf 86321931657363) (lf 86321931657363)) (node (lf 17114325179) (lf 945840589646381082) (lf 17114325179) (lf 17114325179)) (lf 8322416716) (lf 1116982327987077144)) (node (node (lf 10671579279) (lf 891790796242960398) (lf 10671579279) (lf 10671579279)) (node (lf 129207314784459) (lf 1098989367538040868) (lf 129207314784459) (lf 129207314784459)) (lf 69277286588502) (lf 837765199141748782)) (node (node (lf 130854635823246) (lf 891794094777745428) (lf 130854635823246) (lf 130854635823246)) (node (lf 8929206032956583854226) (lf 1107994367903711282) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 17114783983) (lf 1144027565989544014))) (node (node (node (lf 24740957921293) (lf 135247849373729) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622825) (lf 135247849472022) (lf 16711622825) (lf 16711622825)) (lf 1794255) (lf 3424633)) (node (node (lf 3691241495) (lf 9076464695083194810382) (lf 3691241495) (lf 3691241495)) (node (lf 1548465) (lf 8781532969282489057306) (lf 1548465) (lf 1548465)) (lf 140203773255855) (lf 1134996726765027356)) (node (node (lf 29689901285415) (lf 7748524301755060109326) (lf 29689901285415) (lf 29689901285415)) (node (lf 44535388872717) (lf 115454224252966) (lf 44535388872717) (lf 44535388872717)) (lf 113643749955258445950812216) (lf 927840490224205876)) (node (node (lf 11879686289) (lf 8560172037099036901396) (lf 11879686289) (lf 11879686289)) (node (lf 134704470319253) (lf 1126035154961088562) (lf 134704470319253) (lf 134704470319253)) (lf 3457297) (lf 1144050655733727352))) (node (node (node (lf 43432789811215) (lf 76969169567756) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124085) (lf 945866977925742614) (lf 4094124085) (lf 4094124085)) (lf 1990891) (lf 3539327)) (node (node (lf 87421711769747) (lf 693632410490978318) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377247941) (lf 107756703236132) (lf 125908377247941) (lf 125908377247941)) (lf 16443662547) (lf 1080953531370700830)) (node (node (lf 475180) (lf 9224443971639603740686) (lf 475180) (lf 475180)) (node (lf 12322920481182758518798) (lf 1044943972181000230) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 69827243499579) (lf 1080963977066709046)) (node (node (lf 64324987412517) (lf 9224281845351552991252) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617969311018801217558) (lf 8560235117180634153034) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3522847) (lf 7822230229749414133804))) (node (node (node (lf 9731956877) (lf 1044912086343516172) (lf 9731956877) (lf 9731956877)) (node (lf 16980091053) (lf 1126034055449444374) (lf 16980091053) (lf 16980091053)) (lf 136905372803301) (lf 734173610880778264)) (node (node (lf 85837127663781805736230924) (lf 945833992576598030) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1646665) (lf 135247849472036) (lf 1646665) (lf 1646665)) (lf 139104933028053) (lf 1134999476013858856)) (node (node (lf 1433647) (lf 693635709831168020) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1099005860212703270) (lf 5436448841) (lf 5436448841)) (lf 114852675792889672658288700) (lf 963880282359513160)) (node (node (lf 65424767508519) (lf 1071941381091704854) (lf 65424767508519) (lf 65424767508519)) (lf 8120901657) (lf 3473729) (lf 78073982926862))))) (node (node (node (node (node (lf 1335435) (lf 81366276644884) (lf 1335435) (lf 1335435)) (node (lf 65424633258007) (lf 3355738134) (lf 65424633258007) (lf 65424633258007)) (lf 50033349713947) (lf 3424585)) (node (node (lf 10403094675) (lf 891789696731234316) (lf 10403094675) (lf 10403094675)) (node (lf 4228341791) (lf 909811792090529818) (lf 4228341791) (lf 4228341791)) (lf 1117024664621449384) (lf 878297595049787416)) (node (node (lf 86321998758028) (lf 78068681326606) (lf 86321998758028) (lf 86321998758028)) (node (lf 13490512069) (lf 1126007667169984548) (lf 13490512069) (lf 13490512069)) (lf 9298276040563618513108) (lf 837764099630121004)) (node (node (lf 3154436111) (lf 882786895388770324) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 1126034055449444390) (lf 1728595) (lf 1728595)) (lf 2089087) (lf 963882481382768716))) (node (node (node (lf 11275534480) (lf 8657354788) (lf 11275534480) (lf 11275534480)) (node (lf 8120639541) (lf 130849265991702) (lf 8120639541) (lf 8120639541)) (lf 6241869909) (lf 3473761)) (node (node (lf 117108525703317) (lf 666610811652964366) (lf 117108525703317) (lf 117108525703317)) (node (lf 17114325167) (lf 1125984577425555482) (lf 17114325167) (lf 17114325167)) (lf 69826572574799) (lf 774708756574732316)) (node (node (lf 270361) (lf 1098956382189010958) (lf 270361) (lf 270361)) (node (lf 8634058123378647646346) (lf 1098993765584617508) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140204444672215) (lf 954858789453594670)) (node (node (lf 7583703087) (lf 1098959680723795988) (lf 7583703087) (lf 7583703087)) (node (lf 51132995625029) (lf 1098989367538040882) (lf 51132995625029) (lf 51132995625029)) (lf 1056893) (lf 981902377450422358))) (node (node (node (lf 41784394874893) (lf 639588114377064460) (lf 41784394874893) (lf 41784394874893)) (node (lf 4228341787) (lf 1044942872669356054) (lf 4228341787) (lf 4228341787)) (lf 1761439) (lf 3391869)) (node (node (lf 84628054252200188107210772) (lf 78068681195534) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1663171) (lf 8781541976481743814682) (lf 1663171) (lf 1663171)) (lf 1144045712696787118) (lf 783715955963707422)) (node (node (lf 57727649128485) (lf 7748542316153569624078) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758972044) (lf 137447141163046) (lf 13758972044) (lf 13758972044)) (lf 136905775456441) (lf 1135006073083625524)) (node (node (lf 32439284441139) (lf 7453376399873705295892) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154714382484) (lf 8560235113882099269700) (lf 134154714382484) (lf 134154714382484)) (lf 3490073) (lf 6346391615862070296604))) (node (node (node (lf 113811198713999) (lf 693631310845132812) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094074909) (lf 1044950569250865174) (lf 4094074909) (lf 4094074909)) (lf 1089999767986520226) (lf 783715955024183312)) (node (node (lf 120407194820755) (lf 7748326143371455447054) (lf 120407194820755) (lf 120407194820755)) (node (lf 1026937276964839618) (lf 130849265991716) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 68727597867093) (lf 783718705078321192)) (node (node (lf 3020201997) (lf 882786895388655636) (lf 3020201997) (lf 3020201997)) (node (lf 13893197967) (lf 945866977925742630) (lf 13893197967) (lf 13893197967)) (lf 139105067032763) (lf 918836589504331834)) (node (node (lf 93089501971846011145191444) (lf 9003083046053221351444) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 9224471026222716846154) (lf 135804116164807) (lf 135804116164807)) (lf 3391797) (lf 8043618180232095678508)))) (node (node (node (node (lf 106663500726410) (lf 1107966880851607572) (lf 106663500726410) (lf 106663500726410)) (node (lf 93696104730989123407757334) (lf 115454224138262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12765696388745191309338) (lf 3408207)) (node (node (lf 1220629) (lf 1071933684510408716) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 1098962979258662938) (lf 8523341879) (lf 8523341879)) (lf 16040943819) (lf 878304192119652376)) (node (node (lf 1302559) (lf 945833992576614414) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 1071965570347876388) (lf 1663051) (lf 1663051)) (lf 9298262528114529304756) (lf 963864889196724268)) (node (node (lf 61026049777679) (lf 1044916484390027284) (lf 61026049777679) (lf 61026049777679)) (node (lf 6040485971) (lf 945863679390810162) (lf 6040485971) (lf 6040485971)) (lf 14093889002893577404478) (lf 1144026466477916236))) (node (node (node (lf 9597722763) (lf 107760797122596) (lf 9597722763) (lf 9597722763)) (node (lf 12416639145) (lf 107756703334422) (lf 12416639145) (lf 12416639145)) (lf 6241820749) (lf 3375473)) (node (node (lf 954848893111279762) (lf 666610813532012558) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 499769) (lf 945840589646479386) (lf 499769) (lf 499769)) (lf 69276749652046) (lf 837759151358033948)) (node (node (lf 2953117733) (lf 7453367389375915655182) (lf 2953117733) (lf 2953117733)) (node (lf 5436448843) (lf 1099009158747635748) (lf 5436448843) (lf 5436448843)) (lf 1144050661371822262) (lf 1116988376039227438)) (node (node (lf 7583703081) (lf 891794094777843732) (lf 7583703081) (lf 7583703081)) (node (lf 64327403610133) (lf 1071972167417741362) (lf 64327403610133) (lf 64327403610133)) (lf 3449251) (lf 1135024764781297750))) (node (node (node (lf 112711552966797) (lf 7748272099076415275020) (lf 112711552966797) (lf 112711552966797)) (node (lf 8254873627) (lf 909835981346619414) (lf 8254873627) (lf 8254873627)) (lf 1144034166482518174) (lf 3539325)) (node (node (lf 12349284500) (lf 945833992576483342) (lf 12349284500) (lf 12349284500)) (node (lf 46184589230149) (lf 7748542322750639390746) (lf 46184589230149) (lf 46184589230149)) (lf 111225898279995991730552880) (lf 878304192522305566)) (node (node (lf 10920940896786848227364) (lf 8781596013080202592270) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 61028331806795) (lf 1044942872669356070) (lf 61028331806795) (lf 61028331806795)) (lf 136905708437688) (lf 918834390481076278)) (node (node (lf 3892756531) (lf 9002902902068126203924) (lf 3892756531) (lf 3892756531)) (node (lf 65426915254343) (lf 9076707920249398837318) (lf 65426915254343) (lf 65426915254343)) (lf 3440925) (lf 6862999529118679597084))) (node (node (node (lf 927837190414786698) (lf 7305604284502109274124) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107381) (lf 1126015363751493654) (lf 12685107381) (lf 12685107381)) (lf 134155989721284) (lf 918823943845543952)) (node (node (lf 8043618171440365453450) (lf 9076491716680959082510) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5839069255) (lf 107756703334436) (lf 5839069255) (lf 5839069255)) (lf 68177774944340) (lf 918826693899681832)) (node (node (lf 4094009381) (lf 1044916484389912596) (lf 4094009381) (lf 4094009381)) (node (lf 131405532684431) (lf 1126010965704917030) (lf 131405532684431) (lf 131405532684431)) (lf 9372081034555501002938) (lf 981886984287633466)) (node (node (lf 134153036562613) (lf 84664945688598) (lf 134153036562613) (lf 134153036562613)) (lf 5973401673) (lf 3424567) (lf 9150666042126304673878)))) (node (node (node (node (lf 319511) (lf 107760797122582) (lf 319511) (lf 319511)) (node (lf 16510337207) (lf 135247849357334) (lf 16510337207) (lf 16510337207)) (lf 16846119115) (lf 3359063)) (node (node (lf 46732801187861) (lf 882782497342373900) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325111) (lf 882790193923670042) (lf 12819325111) (lf 12819325111)) (lf 8389533741) (lf 954852741401444376)) (node (node (lf 10551816850933027127310) (lf 1107963581577871374) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 6040420427) (lf 945866977925742628) (lf 6040420427) (lf 6040420427)) (lf 69827109511223) (lf 1144008874291871788)) (node (node (lf 104465417232526) (lf 1125981278890655764) (lf 104465417232526) (lf 104465417232526)) (node (lf 133605092909203) (lf 1044943972181000242) (lf 133605092909203) (lf 133605092909203)) (lf 140204578889919) (lf 1080977171206242382))) (node (node (node (lf 13624270987) (lf 108860308766758) (lf 13624270987) (lf 13624270987)) (node (lf 12416622745) (lf 127550328553494) (lf 12416622745) (lf 12416622745)) (lf 6241755165) (lf 3482023)) (node (node (lf 47830836387863) (lf 8559955861018387841038) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564857) (lf 1125984577425653786) (lf 1564857) (lf 1564857)) (lf 140203907735727) (lf 954852741669879836)) (node (node (lf 3154452519) (lf 9002893891570336563214) (lf 3154452519) (lf 3154452519)) (node (lf 6241755211) (lf 107756703334438) (lf 6241755211) (lf 6241755211)) (lf 66528440393833) (lf 837768497676632116)) (node (node (lf 11879702673) (lf 1071938082557018132) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400518164) (lf 1099009158747635762) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3358983) (lf 1135039058432458864))) (node (node (node (lf 918828892453707914) (lf 693631310174011404) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 137451571470490) (lf 1098987168514752534) (lf 137451571470490) (lf 137451571470490)) (lf 1990885) (lf 3441023)) (node (node (lf 50031738724379) (lf 1107963581577740302) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747322053) (lf 9224281848650087874586) (lf 117111747322053) (lf 117111747322053)) (lf 16175136944) (lf 954870333990141982)) (node (node (lf 3959808045) (lf 8781695092272004923406) (lf 3959808045) (lf 3959808045)) (node (lf 61028197556239) (lf 1126007667169984550) (lf 61028197556239) (lf 61028197556239)) (lf 69827377979483) (lf 963870386754863158)) (node (node (lf 33538661834773) (lf 8560199058696801173524) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426781003799) (lf 9224317901636362715206) (lf 65426781003799) (lf 65426781003799)) (lf 3440927) (lf 6862999530218191224862))) (node (node (node (lf 82209907429036952849072140) (lf 891789696731217932) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 1108016358136594454) (lf 12685058205) (lf 12685058205)) (lf 65978214719560) (lf 981874338628845584)) (node (node (lf 33537051025421) (lf 882783596853886990) (lf 33537051025421) (lf 33537051025421)) (node (lf 113263121064130) (lf 127550328553508) (lf 113263121064130) (lf 113263121064130)) (lf 139104933028083) (lf 963862690173468712)) (node (node (lf 11812577420) (lf 1125981278890541076) (lf 11812577420) (lf 11812577420)) (node (lf 5436465225) (lf 1108000964973576230) (lf 5436465225) (lf 5436465225)) (lf 2072701) (lf 1144016570873266234)) (node (node (lf 31339772796967) (lf 909811792090447894) (lf 31339772796967) (lf 31339772796967)) (lf 8120901717) (lf 3375425) (lf 666610818833612814)))) (node (node (node (node (lf 11342651537) (lf 84664811528218) (lf 11342651537) (lf 11342651537)) (node (lf 3825655833) (lf 108856349081622) (lf 3825655833) (lf 3825655833)) (lf 120410684874907) (lf 3391835)) (node (node (lf 117108257235091) (lf 8560172032700990390284) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292335) (lf 1044919782924927002) (lf 12819292335) (lf 12819292335)) (lf 8322416684) (lf 1134996726496591896)) (node (node (lf 12819095707) (lf 909805195020877838) (lf 12819095707) (lf 12819095707)) (node (lf 129207314800843) (lf 1107996566926999588) (lf 129207314800843) (lf 129207314800843)) (lf 69277286588470) (lf 900815593925050414)) (node (node (lf 1450033) (lf 909808493555662868) (lf 1450033) (lf 1450033)) (node (lf 8929206034056095482002) (lf 1126008766681628722) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 140204310388927) (lf 963886879429279828))) (node (node (node (lf 42333143965709) (lf 108856349179937) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622809) (lf 137447141163030) (lf 16711622809) (lf 16711622809)) (lf 2089179) (lf 3449251)) (node (node (lf 5838725143) (lf 9224038647673139658766) (lf 5838725143) (lf 5838725143)) (node (lf 1515697) (lf 9224254827052323602458) (lf 1515697) (lf 1515697)) (lf 1144046262788374734) (lf 1144003926019784732)) (node (node (lf 1384489) (lf 8560181040999756775438) (lf 1384489) (lf 1384489)) (node (lf 5167947789) (lf 127550328553510) (lf 5167947789) (lf 5167947789)) (lf 113643749955258445145505848) (lf 954862087988478004)) (node (node (lf 16174686381) (lf 8781532965983954173972) (lf 16174686381) (lf 16174686381)) (node (lf 134704470204565) (lf 7748524331441874059332) (lf 134704470204565) (lf 134704470204565)) (lf 3490065) (lf 1144052854756982908))) (node (node (node (lf 43433863553039) (lf 891789696731103244) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124077) (lf 1071967769371164694) (lf 4094124077) (lf 4094124077)) (lf 1925315) (lf 734172510832263184)) (node (node (lf 102815008792731) (lf 693632411296284686) (lf 102815008792731) (lf 102815008792731)) (node (lf 8412670172896167502018) (lf 108856349081636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16846348531) (lf 1116982328389730334)) (node (node (lf 475182) (lf 693635708220522516) (lf 475182) (lf 475182)) (node (lf 13893198023) (lf 1071965570347876390) (lf 13893198023) (lf 13893198023)) (lf 68177976049722) (lf 1116992774085738550)) (node (node (lf 64324987412501) (lf 8781596016378737475604) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419557713788950) (lf 8781596046065551425610) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3424553) (lf 6863008545114027376684))) (node (node (node (lf 97316511015053) (lf 1071933684510392332) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091037) (lf 1126035154961088534) (lf 16980091037) (lf 16980091037)) (lf 136905372803273) (lf 756694357796782104)) (node (node (lf 86322065875085) (lf 1044913185855143950) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259987013) (lf 137447141163044) (lf 57729259987013) (lf 57729259987013)) (lf 139104933028021) (lf 1144006675268616232)) (node (node (lf 3288719399) (lf 7453178241490100633620) (lf 3288719399) (lf 3288719399)) (node (lf 7583965261) (lf 1099009158747635750) (lf 7583965261) (lf 7583965261)) (lf 16980590836) (lf 1135017068199903304)) (node (node (lf 65424767508503) (lf 1098962979258581014) (lf 65424767508503) (lf 65424767508503)) (lf 1794139) (lf 3506497) (lf 78068681285646))))) (node (node (node (node (node (lf 1597579) (lf 81372517810196) (lf 1597579) (lf 1597579)) (node (lf 65425170161703) (lf 107756703219734) (lf 65425170161703) (lf 65425170161703)) (lf 67626072694811) (lf 3457353)) (node (node (lf 14161191059) (lf 909804095509151756) (lf 14161191059) (lf 14161191059)) (node (lf 8523341883) (lf 945840589646364698) (lf 8523341883) (lf 8523341883)) (lf 1080992018976014504) (lf 810737553325326360)) (node (node (lf 103364630364308) (lf 882783596853903374) (lf 103364630364308) (lf 103364630364308)) (node (lf 15638012103) (lf 909835981346619428) (lf 15638012103) (lf 15638012103)) (lf 9298276040563618513076) (lf 918828892922937388)) (node (node (lf 7449468967) (lf 891794094777729044) (lf 7449468967) (lf 7449468967)) (node (lf 50033618231379) (lf 1126035154961088550) (lf 50033618231379) (lf 50033618231379)) (lf 69827243729007) (lf 981896879892283468))) (node (node (node (lf 13423018128) (lf 3355738145) (lf 13423018128) (lf 13423018128)) (node (lf 3825541145) (lf 134148203528214) (lf 3825541145) (lf 3825541145)) (lf 6241869901) (lf 3490145)) (node (node (lf 117110136316053) (lf 5682263785514463297550) (lf 117110136316053) (lf 117110136316053)) (node (lf 9371806279240076607646) (lf 882790193923768346) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 69826572574767) (lf 783715955829489692)) (node (node (lf 270353) (lf 1107963581577969678) (lf 270353) (lf 270353)) (node (lf 8634058124478159274122) (lf 1108000964973576228) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140204444672183) (lf 963865988708352046)) (node (node (lf 3288703017) (lf 1107966880112754708) (lf 3288703017) (lf 3288703017)) (node (lf 64327135158341) (lf 1107996566926999602) (lf 64327135158341) (lf 64327135158341)) (lf 1056889) (lf 981902379597906006))) (node (node (node (lf 95118293082253) (lf 639588115316588556) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959840795) (lf 1098986069003108374) (lf 3959840795) (lf 3959840795)) (lf 2089167) (lf 3416479)) (node (node (lf 10330573028833030774806) (lf 882783596853772302) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1728707) (lf 9002902905366661087258) (lf 1728707) (lf 1728707)) (lf 1974385) (lf 810737553727979550)) (node (node (lf 57728185999397) (lf 8781559984283183562766) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758922892) (lf 891820483057057830) (lf 13758922892) (lf 13758922892)) (lf 136905641238713) (lf 1144013272338382900)) (node (node (lf 31889461510195) (lf 7748524305053594992660) (lf 31889461510195) (lf 31889461510195)) (node (lf 1761367) (lf 9224317900536851087428) (lf 1761367) (lf 1761367)) (lf 3522841) (lf 6641539521041959993372))) (node (node (node (lf 113811198828687) (lf 693631310979350540) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107765) (lf 1071972167417741334) (lf 8389107765) (lf 8389107765)) (lf 16443580645) (lf 819744752043212816)) (node (node (lf 120409073901723) (lf 8559982882616152113166) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630279) (lf 134148203528228) (lf 1630279) (lf 1630279)) (lf 68727597867061) (lf 810740302842593320)) (node (node (lf 368677) (lf 891794094777614356) (lf 368677) (lf 368677)) (node (lf 131405532717199) (lf 1071967769371164710) (lf 131405532717199) (lf 131405532717199)) (lf 140204578660539) (lf 927843788759089210)) (node (node (lf 93091568025198314593337364) (lf 9076897043945958047764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650887) (lf 8781695129655400267858) (lf 16577650887) (lf 16577650887)) (lf 3424565) (lf 8855401020266358947884)))) (node (node (node (node (lf 188431) (lf 2550407190) (lf 188431) (lf 188431)) (node (lf 12752191671) (lf 127550328438806) (lf 12752191671) (lf 12752191671)) (lf 14698569931) (lf 3457359)) (node (node (lf 29139004497941) (lf 1098955282677284876) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243487) (lf 1107970178647621658) (lf 4228243487) (lf 4228243487)) (lf 16846250187) (lf 900809545872900120)) (node (node (lf 17044242358287) (lf 1044913185855160334) (lf 17044242358287) (lf 17044242358287)) (node (lf 50033081294923) (lf 1098987168514752548) (lf 50033081294923) (lf 50033081294923)) (lf 9298276040562678857908) (lf 981879287706239020)) (node (node (lf 91277957943850287122137102) (lf 1071938082556903444) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6040502355) (lf 1071964470836232242) (lf 6040502355) (lf 6040502355)) (lf 14093889002893308969022) (lf 954876381639639118))) (node (node (node (lf 10403029131) (lf 127550328438817) (lf 10403029131) (lf 10403029131)) (node (lf 12416639129) (lf 108856349179926) (lf 12416639129) (lf 12416639129)) (lf 8389369941) (lf 3408241)) (node (node (lf 954862087250813074) (lf 7231790287708884205582) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 466993) (lf 1044919782925025306) (lf 466993) (lf 466993)) (lf 69276749652014) (lf 900809546141335580)) (node (node (lf 3489988645) (lf 7748515294555805351950) (lf 3489988645) (lf 3489988645)) (node (lf 51132458688581) (lf 1108016358136594468) (lf 51132458688581) (lf 51132458688581)) (lf 1117028513516011702) (lf 1135002774548742190)) (node (node (lf 7583703057) (lf 909808493555761172) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045589) (lf 1108000964973576242) (lf 64327672045589) (lf 64327672045589)) (lf 3482023) (lf 1144031964036055126))) (node (node (node (lf 774704907479523466) (lf 8781289767206029213708) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 94905178124558541550665754) (lf 945864778902454294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1056861) (lf 3359103)) (node (node (lf 1269787) (lf 1044913185855029262) (lf 1269787) (lf 1269787)) (node (lf 5100863557) (lf 8560199061995336056858) (lf 5100863557) (lf 5100863557)) (lf 16175186152) (lf 918823944785068062)) (node (node (lf 15637815465) (lf 9002956941965119864846) (lf 15637815465) (lf 15637815465)) (node (lf 61028331806735) (lf 1071964470836232230) (lf 61028331806735) (lf 61028331806735)) (lf 136905708339384) (lf 927841589735833654)) (node (node (lf 1482805) (lf 9076689878363098628116) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 9224281872839343685702) (lf 65426915254295) (lf 65426915254295)) (lf 3490077) (lf 8043591149838238384156))) (node (node (node (lf 927837191354310794) (lf 7748326142271943819276) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107373) (lf 1099005860212703254) (lf 12685107373) (lf 12685107373)) (lf 1908841) (lf 927831143100301328)) (node (node (lf 8043618172539877081226) (lf 9224065669270903930894) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5839118407) (lf 108856349179940) (lf 5839118407) (lf 5839118407)) (lf 68177774944308) (lf 927833893154439208)) (node (node (lf 3020201997) (lf 1071938082556788756) (lf 3020201997) (lf 3020201997)) (node (lf 16040714383) (lf 1044950569250865190) (lf 16040714383) (lf 16040714383)) (lf 9372081034554964132026) (lf 1080966176089964602)) (node (node (lf 134152768102548) (lf 84665750994966) (lf 134152768102548) (lf 134152768102548)) (lf 8120901719) (lf 3359035) (lf 76974471168012)))) (node (node (node (node (lf 581655) (lf 134148203487254) (lf 581655) (lf 581655)) (node (lf 1515577) (lf 137447141048342) (lf 1515577) (lf 1515577)) (lf 14698504347) (lf 3424599)) (node (node (lf 46182978224149) (lf 891789696731332620) (lf 46182978224149) (lf 46182978224149)) (node (lf 12819325103) (lf 891797393312628762) (lf 12819325103) (lf 12819325103)) (lf 7583932461) (lf 963859940656201752)) (node (node (lf 10551816850933027094542) (lf 1125977980355788814) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 6040436811) (lf 1044946171204288548) (lf 6040436811) (lf 6040436811)) (lf 66528440148023) (lf 810743601377476654)) (node (node (lf 130854635831471) (lf 81367216209940) (lf 130854635831471) (lf 130854635831471)) (node (lf 8929206034056162730178) (lf 1071965570347876402) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 17114816751) (lf 1117005968225271886))) (node (node (node (lf 13624369291) (lf 115454224154657) (lf 13624369291) (lf 13624369291)) (node (lf 16711622837) (lf 130849266090006) (lf 16711622837) (lf 16711622837)) (lf 8389369885) (lf 3506545)) (node (node (lf 3691192343) (lf 8781316789903305113614) (lf 3691192343) (lf 3691192343)) (node (lf 1564849) (lf 7453367395972985421850) (lf 1564849) (lf 1564849)) (lf 132507191861423) (lf 963859940924637212)) (node (node (lf 3691323431) (lf 9224254820455253835790) (lf 3691323431) (lf 3691323431)) (node (lf 5167996941) (lf 108856349179942) (lf 5167996941) (lf 5167996941)) (lf 66528440295513) (lf 900818892459933748)) (node (node (lf 16174686383) (lf 1098959680723894292) (lf 16174686383) (lf 16174686383)) (node (lf 134704470319301) (lf 1108016358136594482) (lf 134704470319301) (lf 134704470319301)) (lf 3375377) (lf 1144046257687216240))) (node (node (node (lf 1171471) (lf 76968230043660) (lf 1171471) (lf 1171471)) (node (lf 137451705688218) (lf 1107994367903711254) (lf 137451705688218) (lf 137451705688218)) (lf 1876163) (lf 3473791)) (node (node (lf 50031738740763) (lf 1125977980355657742) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 9224480007033692536858) (lf 125907840344261) (lf 125907840344261)) (lf 16577896691) (lf 963859941058854942)) (node (node (lf 3892690988) (lf 9003083042754686468110) (lf 3892690988) (lf 3892690988)) (node (lf 61028197523471) (lf 909835981346619430) (lf 61028197523471) (lf 61028197523471)) (lf 69827377979451) (lf 963877534855512118)) (node (node (lf 64325524299827) (lf 9002920916466635718676) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426780905495) (lf 9003083073541012045894) (lf 65426780905495) (lf 65426780905495)) (lf 3473695) (lf 8043591150937750011934))) (node (node (node (lf 10035389090458612408334) (lf 909804095509135372) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16980091061) (lf 1126030756914511894) (lf 16980091061) (lf 16980091061)) (lf 65978214719528) (lf 1144003925214478352)) (node (node (lf 85837127663781805736280084) (lf 891790796242845710) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117661167575234) (lf 130849266090020) (lf 117661167575234) (lf 117661167575234)) (lf 139104664576213) (lf 981877088682983464)) (node (node (lf 103365905588364) (lf 693635708891643924) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965263) (lf 1126015363751493670) (lf 7583965263) (lf 7583965263)) (lf 8389615733) (lf 927851485340483656)) (node (node (lf 31339772796951) (lf 945840589646282774) (lf 31339772796951) (lf 31339772796951)) (lf 5973385241) (lf 3408193) (lf 78067741761550)))) (node (node (node (node (lf 13490135185) (lf 891797393312587802) (lf 13490135185) (lf 13490135185)) (node (lf 8120639543) (lf 111055640772630) (lf 8120639543) (lf 8120639543)) (lf 138003407855771) (lf 3375457)) (node (node (lf 99516339626131) (lf 8781532961585907662860) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819292319) (lf 1071941381091803162) (lf 12819292319) (lf 12819292319)) (lf 7516815404) (lf 1144003925751349272)) (node (node (lf 104464276209806) (lf 945833992576712718) (lf 104464276209806) (lf 104464276209806)) (node (lf 8634058124478226456770) (lf 1126010965704917028) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 65978684325942) (lf 918829992434565166)) (node (node (lf 3288719405) (lf 945837291111497748) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 945866977925742642) (lf 1744981) (lf 1744981)) (lf 17114783935) (lf 981901277938794580))) (node (node (node (lf 42334217707533) (lf 108860308766770) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 891820483057057814) (lf 1531963) (lf 1531963)) (lf 1794207) (lf 3473785)) (node (node (lf 47832447049751) (lf 693632409685639182) (lf 47832447049751) (lf 47832447049751)) (node (lf 104466222612656) (lf 7453376403172240179226) (lf 104466222612656) (lf 104466222612656)) (lf 1144046262788374702) (lf 756694358199435294)) (node (node (lf 26940786663461) (lf 8781541969884674048014) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 130849266090022) (lf 112713566560397) (lf 112713566560397)) (lf 113643749955257345633878072) (lf 963869287243235380)) (node (node (lf 11879653521) (lf 9002893894868871446548) (lf 11879653521) (lf 11879653521)) (node (lf 134154714497220) (lf 8781541999571487998020) (lf 134154714497220) (lf 134154714497220)) (lf 3375385) (lf 6641602569237720039448))) (node (node (node (lf 5301985295) (lf 909804095509020684) (lf 5301985295) (lf 5301985295)) (node (lf 4094124061) (lf 1098989367538040854) (lf 4094124061) (lf 4094124061)) (lf 1925283) (lf 734173610343907344)) (node (node (lf 120407194837147) (lf 7231817309306648477710) (lf 120407194837147) (lf 120407194837147)) (node (lf 954875284611965122) (lf 111055640772644) (lf 954875284611965122) (lf 954875284611965122)) (lf 16577880275) (lf 1134996726899245086)) (node (node (lf 1417261) (lf 81366276554772) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 1098987168514752550) (lf 131405532717255) (lf 131405532717255)) (lf 69277487677498) (lf 1135007172595253302)) (node (node (lf 31339638464533) (lf 9002956945263654748180) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713690646) (lf 9076743951245441122378) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3522857) (lf 8043600165833586163756))) (node (node (node (lf 11879456911) (lf 1125976880844144652) (lf 11879456911) (lf 11879456911)) (node (lf 1564735) (lf 84664945770522) (lf 1564735) (lf 1564735)) (lf 136905372803241) (lf 774708756306296856)) (node (node (lf 103914386186389) (lf 1071934784022020110) (lf 103914386186389) (lf 103914386186389)) (node (lf 12101460473106039095364) (lf 891820483057057828) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 136905641074869) (lf 783720904101576748)) (node (node (lf 3288719375) (lf 8781343814799604269076) (lf 3288719375) (lf 3288719375)) (node (lf 7583965257) (lf 1108016358136594470) (lf 7583965257) (lf 7583965257)) (lf 139105000128700) (lf 1144024267454660680)) (node (node (lf 34638307680279) (lf 1107970178647539734) (lf 34638307680279) (lf 34638307680279)) (lf 51133398278219) (lf 3522881) (lf 78073983025166))))) (node (node (node (node (node (lf 1335443) (lf 909808493555621908) (lf 1335443) (lf 1335443)) (node (lf 65424633159703) (lf 108856349065238) (lf 65424633159703) (lf 65424633159703)) (lf 67626072629275) (lf 3539273)) (node (node (lf 14161240211) (lf 945832893064986636) (lf 14161240211) (lf 14161240211)) (node (lf 4228309039) (lf 1044919782924910618) (lf 4228309039) (lf 4228309039)) (lf 1117020815994978472) (lf 819744752580083736)) (node (node (lf 103364630364300) (lf 891790796242862094) (lf 103364630364300) (lf 103364630364300)) (node (lf 15638012101) (lf 945864778902454308) (lf 15638012101) (lf 15638012101)) (lf 9298276040563618382004) (lf 927836092177694764)) (node (node (lf 7449600047) (lf 909808493555646484) (lf 7449600047) (lf 7449600047)) (node (lf 49483795300435) (lf 891820483057057842) (lf 49483795300435) (lf 49483795300435)) (lf 69826975227967) (lf 1080976071694614604))) (node (node (node (lf 13423149200) (lf 8657453092) (lf 13423149200) (lf 13423149200)) (node (lf 8120639513) (lf 135247849373718) (lf 8120639513) (lf 8120639513)) (lf 8389369947) (lf 3514795)) (node (node (lf 117110136348821) (lf 666610812592488462) (lf 117110136348821) (lf 117110136348821)) (node (lf 516145) (lf 891797393312727066) (lf 516145) (lf 516145)) (lf 62129856700463) (lf 810737553593761820)) (node (node (lf 29140078370853) (lf 1125977980355887118) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 1126015363751493668) (lf 1679437) (lf 1679437)) (lf 136905775308983) (lf 981880387217866798)) (node (node (lf 7583703085) (lf 1125981278890672148) (lf 7583703085) (lf 7583703085)) (node (lf 46734814781461) (lf 1126010965704917042) (lf 46734814781461) (lf 46734814781461)) (lf 1056881) (lf 1080981569252753494))) (node (node (node (lf 112710479126669) (lf 639588115450806284) (lf 112710479126669) (lf 112710479126669)) (node (lf 8254873651) (lf 1107993268392067094) (lf 8254873651) (lf 8254873651)) (lf 1695903) (lf 3441021)) (node (node (lf 10330573028833030774804) (lf 891790796242731022) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1613893) (lf 9076689881661633511450) (lf 1613893) (lf 1613893)) (lf 7584211049) (lf 819744752982736926)) (node (node (lf 10920724719606218145828) (lf 9002920913168100835342) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695823) (lf 909834881834975270) (lf 1695823) (lf 1695823)) (lf 136905708437736) (lf 837769597188259894)) (node (node (lf 3624304691) (lf 8560181044298291658772) (lf 3624304691) (lf 3624304691)) (node (lf 48934106587207) (lf 8781695121958818873412) (lf 48934106587207) (lf 48934106587207)) (lf 3375389) (lf 6862963500321660567580))) (node (node (node (lf 783713206245908618) (lf 693631311784656908) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094009373) (lf 1098993765584617494) (lf 4094009373) (lf 4094009373)) (lf 15638241477) (lf 837759150552727568)) (node (node (lf 6862900449933387776138) (lf 8781343811501069385742) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 47834058006599) (lf 135247849373732) (lf 47834058006599) (lf 47834058006599)) (lf 66528305913909) (lf 819747502097350696)) (node (node (lf 499757) (lf 909808493555531796) (lf 499757) (lf 499757)) (node (lf 16040714439) (lf 1098989367538040870) (lf 16040714439) (lf 16040714439)) (lf 9372081034555501134042) (lf 954865386523361338)) (node (node (lf 93091568025198314593222676) (lf 9224470996535902896148) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135254360342726) (lf 9003083092232709718120) (lf 135254360342726) (lf 135254360342726)) (lf 3506485) (lf 9150404814656219037748)))) (node (node (node (node (lf 319503) (lf 8657354774) (lf 319503) (lf 319503)) (node (lf 135252682408119) (lf 130849265975318) (lf 135252682408119) (lf 135252682408119)) (lf 16846119123) (lf 3375445)) (node (node (lf 46731190542357) (lf 1107962482066243596) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 1125984577425539098) (lf 8523341871) (lf 8523341871)) (lf 137454927306954) (lf 918823944382414872)) (node (node (lf 10551681742394114621454) (lf 1071934784022036494) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 49483258363979) (lf 1107994367903711268) (lf 49483258363979) (lf 49483258363979)) (lf 2023543) (lf 1080958479508570156)) (node (node (lf 131403519221903) (lf 1098959680723779604) (lf 131403519221903) (lf 131403519221903)) (node (lf 118211795902611) (lf 909835981346619442) (lf 118211795902611) (lf 118211795902611)) (lf 140204578889967) (lf 963883580894396494))) (node (node (node (lf 13624254603) (lf 3355754529) (lf 13624254603) (lf 13624254603)) (node (lf 16711622839) (lf 111055640870934) (lf 16711622839) (lf 16711622839)) (lf 6241820701) (lf 3441009)) (node (node (lf 954862087519248530) (lf 7305577264003856629774) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 96718788214909369626001440) (lf 1098962979258777626) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 61580100878382) (lf 918823944650850332)) (node (node (lf 3490021413) (lf 8560172033800502018062) (lf 3490021413) (lf 3490021413)) (node (lf 5167996997) (lf 1126030756914511908) (lf 5167996997) (lf 5167996997)) (lf 1144050111280234678) (lf 1144009973803499566)) (node (node (lf 11879702701) (lf 945837291111596052) (lf 11879702701) (lf 11879702701)) (node (lf 64327135043605) (lf 1126015363751493682) (lf 64327135043605) (lf 64327135043605)) (lf 3514795) (lf 1135026963804553306))) (node (node (node (lf 918820095555379338) (lf 666609712141336588) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 104466222637210) (lf 1044943972181000214) (lf 104466222637210) (lf 104466222637210)) (lf 12987084339227268874272) (lf 3383707)) (node (node (lf 32437673631771) (lf 1071934784021905422) (lf 32437673631771) (lf 32437673631771)) (node (lf 5637734469) (lf 9002920919765170602010) (lf 5637734469) (lf 5637734469)) (lf 16175186096) (lf 927831144039825438)) (node (node (lf 15637881001) (lf 9076743918260092289038) (lf 15637881001) (lf 15637881001)) (node (lf 61028197556295) (lf 1098986069003108390) (lf 61028197556295) (lf 61028197556295)) (lf 136905574121656) (lf 927848737836482614)) (node (node (lf 31339638579237) (lf 9224263830953043476500) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 8560235114981610897478) (lf 65426781003847) (lf 65426781003847)) (lf 3359007) (lf 6862963501421172195358))) (node (node (node (lf 1187857) (lf 76968364376076) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 1108013059601661974) (lf 12685107357) (lf 12685107357)) (lf 66528037642281) (lf 927848735286345744)) (node (node (lf 1286173) (lf 78067876003854) (lf 1286173) (lf 1286173)) (node (lf 47284235075655) (lf 111055640870948) (lf 47284235075655) (lf 47284235075655)) (lf 65978550091828) (lf 927848736896958504)) (node (node (lf 103365905588364) (lf 1098959680723664916) (lf 103365905588364) (lf 103365905588364)) (node (lf 1071970524325265550) (lf 1071972167417741350) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9298289549712696230074) (lf 1116994973108994106)) (node (node (lf 134153036538004) (lf 882790193923571734) (lf 134153036538004) (lf 134153036538004)) (lf 5973401625) (lf 3391803) (lf 76968230133772)))) (node (node (node (node (lf 581671) (lf 134149076582422) (lf 581671) (lf 581671)) (node (lf 3825655861) (lf 3355754518) (lf 3825655861) (lf 3825655861)) (lf 16846119067) (lf 3490135)) (node (node (lf 46182978256917) (lf 945832893065084940) (lf 46182978256917) (lf 46182978256917)) (node (lf 12819325087) (lf 909811792090546202) (lf 12819325087) (lf 12819325087)) (lf 8389238829) (lf 981874339165716504)) (node (node (lf 105014032031887) (lf 882783596854001678) (lf 105014032031887) (lf 105014032031887)) (node (lf 120410416455883) (lf 1071967769371164708) (lf 120410416455883) (lf 120410416455883)) (lf 69826975031351) (lf 819750800632234030)) (node (node (lf 130853696299150) (lf 882786895388786708) (lf 130853696299150) (lf 130853696299150)) (node (lf 8929188018558074372242) (lf 1098987168514752562) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114816703) (lf 1135020366734786638))) (node (node (node (lf 1155085) (lf 130849265991713) (lf 1155085) (lf 1155085)) (node (lf 12416524441) (lf 134148203626518) (lf 12416524441) (lf 12416524441)) (lf 1794263) (lf 3539313)) (node (node (lf 47832447000599) (lf 9002677718788222386190) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548473) (lf 7748515301152875118618) (lf 1548473) (lf 1548473)) (lf 140203773485263) (lf 981874339434151964)) (node (node (lf 3691372583) (lf 7453376396575170412558) (lf 3691372583) (lf 3691372583)) (node (lf 5436448837) (lf 111055640870950) (lf 5436448837) (lf 5436448837)) (lf 66528440295481) (lf 918833290969448500)) (node (node (lf 11879686313) (lf 1125981278890770452) (lf 11879686313) (lf 11879686313)) (node (lf 117112149942421) (lf 1108019656671526962) (lf 117112149942421) (lf 117112149942421)) (lf 3440913) (lf 1135043456478969976))) (node (node (node (lf 25840603766799) (lf 76968364261388) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548349) (lf 1126008766681628694) (lf 1548349) (lf 1548349)) (lf 1876131) (lf 3506559)) (node (node (lf 49481915809819) (lf 693632410356760590) (lf 49481915809819) (lf 49481915809819)) (node (lf 125908377215173) (lf 3355754532) (lf 125908377215173) (lf 125908377215173)) (lf 16846332147) (lf 981874339568369694)) (node (node (lf 376876) (lf 9076870019049658892302) (lf 376876) (lf 376876)) (node (lf 12322920481182758551566) (lf 945864778902454310) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 68727731871803) (lf 981884785264377910)) (node (node (lf 29140480991253) (lf 9076707892761608142868) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788998) (lf 9076870049835984470086) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3490079) (lf 6862999537914772619308))) (node (node (node (lf 10035389090458612408332) (lf 945832893064970252) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12684992669) (lf 1108019656671526934) (lf 12684992669) (lf 12684992669)) (lf 61579698176040) (lf 734172511369134104)) (node (node (lf 85837127663781805736280076) (lf 909805195020763150) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117661570228418) (lf 134148203626532) (lf 117661570228418) (lf 117661570228418)) (lf 139104933028069) (lf 1080956280485314600)) (node (node (lf 12617883788) (lf 693635709025861652) (lf 12617883788) (lf 12617883788)) (node (lf 5436465169) (lf 1071984262045827110) (lf 5436465169) (lf 5436465169)) (lf 8389615677) (lf 954873083104755784)) (node (node (lf 65424767508531) (lf 1044919782924828694) (lf 65424767508531) (lf 65424767508531)) (lf 5973286937) (lf 3440961) (lf 78073982910478)))) (node (node (node (node (lf 13490266257) (lf 891797397272313882) (lf 13490266257) (lf 13490266257)) (node (lf 3825639465) (lf 115454224154646) (lf 3825639465) (lf 3825639465)) (lf 138003407790235) (lf 3408225)) (node (node (lf 117110136283283) (lf 9076707888363561631756) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325175) (lf 1098962979258679322) (lf 17114325175) (lf 17114325175)) (lf 8322121772) (lf 734173611149213724)) (node (node (lf 270367) (lf 1044913185855258638) (lf 270367) (lf 270367)) (node (lf 8043708269824413548682) (lf 1044950569250865188) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69277219209270) (lf 927837191689322542)) (node (node (lf 3288719401) (lf 1044916484390043668) (lf 3288719401) (lf 3288719401)) (node (lf 48933972369477) (lf 1044946171204288562) (lf 48933972369477) (lf 48933972369477)) (lf 1148555360443678910) (lf 1135023665269669972))) (node (node (node (lf 42334217805837) (lf 135247849472033) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124083) (lf 909834881834975254) (lf 4094124083) (lf 4094124083)) (lf 1761487) (lf 3506553)) (node (node (lf 5838921751) (lf 78067741671438) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 7748524308352129875994) (lf 1614019) (lf 1614019)) (lf 1080995317913600174) (lf 774708756708950046)) (node (node (lf 31338833174565) (lf 9002902898769591320590) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758972100) (lf 134148203626534) (lf 13758972100) (lf 13758972100)) (lf 136905775554793) (lf 981883685752750132)) (node (node (lf 16174686377) (lf 9076680871163843870740) (lf 16174686377) (lf 16174686377)) (node (lf 117112082825364) (lf 7748542345840383574084) (lf 117112082825364) (lf 117112082825364)) (lf 3408153) (lf 8855211858086892765208))) (node (node (node (lf 43433863667727) (lf 945832893064855564) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107771) (lf 1107996566926999574) (lf 8389107771) (lf 8389107771)) (lf 1990851) (lf 756694357259911184)) (node (node (lf 120407060603027) (lf 7305604285601620901902) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026932878649893058) (lf 115454224154660) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16846315731) (lf 1144003926154002462)) (node (node (lf 3288703013) (lf 81366410772500) (lf 3288703013) (lf 3288703013)) (node (lf 113813078204559) (lf 1107994367903711270) (lf 113813078204559) (lf 113813078204559)) (lf 140204713140443) (lf 1144014371850010678)) (node (node (lf 64325524299813) (lf 9224317874148572020756) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430134471) (lf 9076870052035007725642) (lf 14430134471) (lf 14430134471)) (lf 3359023) (lf 8855256905078282829868))) (node (node (node (lf 11879456909) (lf 76969169698828) (lf 11879456909) (lf 11879456909)) (node (lf 4228341815) (lf 84665751076890) (lf 4228341815) (lf 4228341815)) (lf 136904835670185) (lf 878296495538143256)) (node (node (lf 103914386186381) (lf 1098956382188896270) (lf 103914386186381) (lf 103914386186381)) (node (lf 12101532535098593321030) (lf 945863679390810148) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 139104664461525) (lf 810742501865848876)) (node (node (lf 7449485359) (lf 81366410887188) (lf 7449485359) (lf 7449485359)) (node (lf 5436416017) (lf 1126030756914511910) (lf 5436416017) (lf 5436416017)) (lf 16980590780) (lf 927853684363739212)) (node (node (lf 30239992635415) (lf 1125984577425457174) (lf 30239992635415) (lf 30239992635415)) (lf 51133398212635) (lf 3547567) (lf 1071934784021995534))))))
set_option maxRecDepth 524288 in
private def p24599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x209e15f8c68904b05242fbc2af0bee176e31d85da8c9b15cc2b7405d8396071c0ec81d700ba071c0e681cb047a2dec26b864d0712147c28e838d073a160c29883fb0a1211442b8464d87a6288a02ec23d02f2059402e863987f6165466a4609898a0d1c25f45fd855e113c31c85fc80bb0c5402e8cc88c032b8456f8ad715c61224300815b047a06041c683fb0c12147c28e85830a6615c426b8ae48c032b8c300860984062802300c179039608f40a985ed03030f4c5004133826606045cf8cc715dd06061008601192e080458b8b13162a301411e8017001e004c30488f703020e32300c64d030605e41008b17162623dc602823d02a606042f6c51f071a160c1fd8cd483030f141e782f7160904ce09981811752331c5784181830217b42f9c16502ad17b65798af5104a209c0ab815b02c2059c300820503f20abc2f985fd0c9e17fc2f68629049a100c1c6838b06260f24215832b089d18060ad823d02ae005c00780130c1218020c0c64d03012bde098812a8c9b05946654181830606040bd8af315ea23c4668838d0c9a081c501464d95ea122441388250a3e147429b85330c9a135c57b464d8b060fec2b8858b047a19340ac864f02ce336e2f982ae99a30f141e782f715d9325e09c8157024e071a640c2af0bfe17f23fac141180a054c0954133999e33440998013141504ce1008ccf180a08f40998017001e004c3008a0f0c130fec2448c810a3e14742c185330ae2135c508460182d205741c6838b06260c541e4832706560ccc197849506b2183430486330c9e188c30082fd08e6325c3f787f519b300ac03c80508267301411e8201199e04cc66bc013141d04ce0ab818302f2122409983fb19aa160c28f83cf07a6320266ac4890ada15cc24d84c5097932061e28385190223d416082f505f20c0c16788f29903281c17bc2c105ed04ce0c1838d06260c541e783c906e20cbc1a383590c12193c300817902660bf423b8b09898a12fa47dc0170272003c584813b11f601e464042f786d60bda668cccf19a1334e03c806899a3004c5064ccf82ca33360ab8ccb826604aa664c313071a0c546648371079e0d642d4860e99930c4c1c6838b06660cbc1e483b2998f05040b2812a994b072c652838c998b01e40334cc388020c52315c185121906662638b58832f065c15a81988bbf18ac32785de998309240e54cbf87f60c52094c1d9025132f6299851c997715d42754cb982ca056265bc1d7025d32d61fd838c996715d42ad4cb18b0a1572657c405071932b60b1815899571014654c3d10719329e0ff81ca994b145c2ae40d9809e03640334ca38496056a3f1c0d10fc5328617d82cc89ff101c18944f589ea13fc2314c9f8372020264ec27b0afd132e2d384ca82eb06e40ba4c6988ce31a264dc22d0195326623d847d004d16e608f837100be113c2dc8114956703542ab81c31565325e2d283f3089d32561f882c905f9324e1f780b3018532460ec81e11355323e26c82c5010a0ee41cc45c9811e10bc2e44c8d8c6a16ee31385ba991711942314c8989261c4a643c2c106060b7a642c6490b9b189c2e64c83860600a22ecc2c108c516c62d885d899030c0c0134631824218c407a45c98246172263fc2af018a17dc2e0c63b0b8131f6041800a98f717dc1574c7988ce120262bcc57055d31de09180c700ee30e62e0863b0b6d17a632785e881ef30e407b4c758c7e170e31385c298e700cc0054c5d81063172638c085072d16e62e7861c8b5b16b42dc45cf8c9e173a2e4c0c70b9203e2637c3c5071117962f281e498db10041c64c6b814e140a634c30705bd30b60908c2c8c63031c2e4c5c90c8a16fa302c5ad0c61143631986048a0f143422985068bbb16c42ee4c6788d20b8a632c02f0015191e01a800a8c87191432145e58bca18ec32345c58b621712631c25101d93186198831298bf021c62ec0310015316e0f0812e98b30abc29d8c578b5617da62ac2c105ed314e23382e28c4b113c31283b2813b09cc04e80df020931461378c4f85260af2626c29b0419312e15d82b30325312626b8462988f00b40054c45810602a22fac5f5055d310e26384ae85c30afc1704c35986a0aba620c2c10015078e10b81e2987f07fc4d24c3d805a013261dc4db0a5118e62d886288b5716ac31c4c39889e1724322861e8c4b187c308c6450c2116be2d78625089d30de58783d1164930d62f98c338c9e193258ecb2708062c722f1c6450bc530c60f382af0bc619142fa4c2f88ce0b820f1c26303c530b607c81e70b9630ae31d85e4889b136c23141e3838609fc22681e2985309145994c278c9e17b2612c48908c50bc616082f08b1b16842c64c238c8a17222fcc5a709960abc31886330bf130862d185a70935184e3278612983f18ac2d4c64f0c1111362f185e50b5216ac2fa85cb055e113407c4c1d868e0c5260dc351062930660ec812e982f0b0c19e82e2982b05c40294c13874a0e2a04fc09f001530461e2838c88eb04ec23a4c0f89d20e2a606c2451809302e0c2815698130e9416840f1866a0c4a04bc0f1012d301e042800a980b08040e54c0383b20722600c1db03912ffe015806a97fb0c9c1894bfb869e0c525fcc32f06252fde12281ca97eb00ac03c806a97e70d3c2574bf188ba116c5f7c02b00152fb60c2815a97d70df40d584710995) (q (ReplayFast.packedGroup 6 0x12b624c84ad0ae615ae2c185378ada11642b544c9830a055c24a8d35095d0bc61e2818502ae05840b481670b720f2417885a7098e132424a8879105a0c4c47d83fd1a790bc61e284af068e0c0c178413385fa04cc00b8b0a82670e0c29a813285fb0e0c29b82fd060e34445f5453782ca14dc0ab81851a3514de1c182fd0a6b119c18082f3068e177c18842fd82ca055c0c28133861604ca0ccc18902ad060616d819918a60b6c0cc818105ca0b1c17e862d15c10bf616d8ae31046208426385870a6a14dc286816102ce0c44189834b07fa0bf229ac53508e60fc41c4450d898e14dc2c3816102ce0ccc2864587830e161c2564537898e05640ab849b093a0a040bf843104be143619582fd8bfa187c29b850d05fa11ca06cc907152a220c018807901b231a22efc327190d0666697816519f605640ab8281033211b423385df1a760c9c41783888bbf2d6c1c6864f0622127400883490346132c2ef818c8c9f193c18682f905dd06660b2815700ba34ec02e83830a1e0c9c1c4839d05c60b7423482f91a8213341f3854716b206645ae85330fd535061a782ee99f734bc67d862d88ce0c0417983470c5933ee0b2815700ba33ec69dc311094e127267dc32707120e7467d4d1d82ca3472697c3d3079e34b450d42db9a5e0b6c6a080131a76003c6a18d451a970c141794d49905620a466d4d478bae0aba6a2c34706d6339c4794d419a5e0b6c0098d411a76350e00b8a069a830c042dc8d3f887e0bca69ec20503f217f269dc16502b2055c11e8d3b02f230b42c18af795ee147a69dc3c5079e0f4c64a8d37147a34e618282f49a6f12240b2860919bb0c9c41345ef8c1a187a2dcc30105e90b6e69785b90bde0b6c629cadb1613005450042db8912059416d8d37070f339c66e42db98a6059424484670c5a0d1c5848327061a0e1c16d4c5382ca122417c830718a634de1a38b091a6b0c341c64c5385de339c5a2482f873a0b8a2f7c5b91a5e17bc41782f3068e339c56c882f05e60d1c233862c905f0be4180814315b117be0b2863b02b2055c610823d02f230b42c1851f0a3208741408551025e04ac12c81c3033e093441785ee8c5b0c441938d1105b517be2f785f48c532ea42bc86430c5916e669783cf07920f4c69a8adb192a2d140b2815906162cd42dc862918a534d61e282f518aa0c04699c3471a66059418a8311192a05640ab8c21025e04ac1fe832b10620964140819f043e17f2629ccf11332020c0e381cd03b22d741dd8c53015e03ec1a14d3399ce2b62698ca17048a27aa697c4a100ba12841858383026715440994d2d878a34ae18182f49a53005c5604d2782d20cd468ecd1d1a4b0fec1894d23839a34860b2812e9a3f01e40134387873a0e1a68ec159093e08f43264d1b879e0f4c5284d19865e345e188834705e60be40a14d1586060bca689c53309dd30261978c089a230e741c44d0f865e343620183129a17076c0e34d09839a1422683c3fb17f134161e783d3140d340e63882f29a0306fc2694cff865e0e9c1684c95865e32541684cfd8c760c541e28c96983b100c60e82f299f70c0c16e4cf985e633de17c82cc99eb0dac179460982ae0c4424e81790c1133ce13c858099e3075c0e34cef87520e22584c157093a05e45844ced864e0e7416e4ceb874e0e22674c1d9038d339e197831099cb0afc0054833874a0e222dcca951066100c1228313062a035c0ad8333051a16e2671cb3519c3005450b4cdf85f20bca319c23d0c6533765a28015143133462b984c50931332e1018cbc999314642398583098a12ea64bc34718a932561c2831299270cbc168460182d20cd424f405d80ba0e0c3004c7d98aa31c61a3831098cf0bbc18882f90c9f0c9c16f45f1805a020c07d80ea8bdb00344864143865e0b3202ec05d0aa205942f6815702b2308414385f10c762cec417812f050e085c12c824d184e336c0a1812a8be30f3c1e483d314360f142f845ed82ca01740ab815902f208f432785ed167930b62448cd509860fec60e464f879e0f4c50d83c9078a05940ab8159050230842f8c12f0aa209644178c55068e0c54188840307fa0cac12685f1089d19160e6812e8c77100c1c646338a3e0e342c183fb0ae1017602e816502b218a60e1812e80bb059402e81568c4f0eec633462384c630b20f1c12103c517261fa85c88c430de464a45ff8246324a2c5c02d18f914f62d2853c8a77169429d40f5824203d207cc12101f116262d08588824b16842c54071824a01c229cc5a50a7101de092807680e7049403940c78246031a061c1230185030609180c0818b048c06245798b4615e22f8c5ff0be117862ff85e08c2f189c30b45d78c4e175a306c6330c19185631d86148c0718ec30145eb8c7617aa30dc6450c3517be32285ee8033193c00c46198c9e1862227c629089d187e311844e8c3b188422745fb8c3e113a2d9c61d089d0abe2fd82ae803316cc00c4c69857e2fba087c11f021d044608f81108227047c0894075824a01d208ac11f0229319e15f8c6698a70afc6294c2f858a31c25f5c2bf185d0b7e15f82de86430b0c19042dd857e0b72171c2bf05c50e5e1628396872b0b141ca4ba98b4e2faa16dc2bf05b50bd616082f485e70b041794399858a0e621cdc2c507350c76161831c864b0b0c192431f85860c7a191c2c30645) (ReplayFast.packedGroup 6 0x14f61cc8537873a324a29aca0709eb2a041408aec8427137c10944eb8ae2159c1388580898b325c18a44b1845e152a09fc13f009d050e17d8142895b0c9c68143fd86060bcc1a38311064e0b72109c40f0731084610982b3042101ee1fe801700f512664f48c0d140511de1fd8bfc827f09dc0b8407b87fa04fc03d862c889f091460043fd827e01ec62943c986260fec1cc839d05a10bbe0438a7d14022b5c140c20317ed063617c82ef062a0f14140413f9a32063403d813e8657103c1ef8386827f335c09f82d78026281209fc303027d0a061fd82d6831b01ec571818d1a322b620c6c05d15be0634570828106560c441a383df18a90cae1938495027e0be4239853315ca0c062348476850305640ab823d02f2165461641f98a6633220c6c301027f0d9c179407b8aa2059403d832f0626127c24e82cd05a204bc095842304ca13a4314407b80ba0f2403d83fd0a1e0634195813f002e2ef209fc16502b2055c140817b027e060c0bc823d089e07e41fd841d062a0d1c2f041f9891205e41628cd50b0614f41c38007010a07e41e1444f82ca055c0bc8159047a103c26f8cd50b0612b2195c16502b208f426f8467104e0c9c189849f093a0fec2b984c50a6e13d416983b5047f121424082390a95063602e83c900f60ff426f846d02ca06345a68831091205640ab8d1d047a05e4140832b089e12641c38cd50ade0f142c185730a32147c24d821d034617e411f8b32893305940ac841d0961113e04384b0831b137c0b28467031a14d40ac84eb07320fec1d0c313064e0b8a0c6c4df02ca05640ab823d02f20e842ca818c87fb0ff45a4801717750ff60b2815902ae0a040bc8d3716de060c0bd894b027e228466e8c7117e901ee1e4816500f60ff40ac8157050205ec2278499027e103c2fe460982e21afa09fc165066a010c020860102560c4424e812104d20ddc0a0813f0bf117f60b281570306056411e84df0bfa114430f8327093e15cc29b860909e9187e1718609876e0ed400b89c918b62f522fec16502ae05e40ac823d09be34742b8856f064e111427a83b50b0209ec13c844108920e1c000806d00a6213227ac4410729113e0b28157030605e40ac823d09be1224693844f09ea0fec18a8347198e24bc5fa889a8bc317845fa8869048a224a2f0c8dd048a245a0c6c489031a15a227ac16502ae05e40ac823d19aa160c26f84ad091215bc162853d070e001c23184f508d512b61ca83c50a3e081c1008a2a889f103c0bc8cd50b06122426f856f095a113c29ec3c5026e147a227c4df070e0e5404283b5089d0ff603d84df079205940ac815702f20ff45ad849909d614d41cc83fb06260c5460d8335068e243c5fa888a8a6b0edc1da861e89d7021c54e8245167912b626f857108820b5a227c58105720adc0a880cb00510ff6244816502b2055c0bc823d0a7a0e860bc83470c720c5216bc4df058a0e1c1ca800705ae118a03dc3c900ba01ec5e18cc7169101ee02e83a100f6331c5e7801514c501ee03d8b56831b15cc26084c5093501ee0b2815902ae0a0411e8c2109121824193833506660cac443807b0a1a0b7c16e845308d20e745b884eb0ae616542b4407b906a05e417c807b05de0f2c0c685e1089d01ee1a38351097e242c269807b17fd0636008812b033e06321e4c3c907fa01742fe84ad0a6a333c5a644ad87be12b2258cc29152512b60b2815902ae08f40bc8c2d0b061464298830505e60dac2588c7909591fae5a4864f88ce0c0416f45fd879217f41ef83a08c3f2dec62d89a08bfb0f2421f848902ca055c0bc853d8b2a130a286cb6d0a662dc4264c46905bd0f2617a830507910ff61e28d3907f912b65a48183125912665a68cc7178d11de1da82e287fb0f141e4cc5505ea05940ab836706062e345a687f5178d0e8602e8b6f198e2f921c3c4df07350bf622380ec85e301ec02642db8406072a126c48903f108161a7831083f7131c23b41f989ae322a0c0c30717d504ce201838a80bb07ec099805d0302154416d8cd7030a0bc431d83130622055c0ad83fb02c205a40b3823d095a169c251851f040208140fc824d184e352466d8ceb10361fbc2f8880285e30f1463e864e83f7017416d81330302335c264832f105220ac1e283cf07922bf42868d391601060602e816502ae056411e81810626127c1fd85730a6e160c57b805d03020c440b2834702ae061409982db078a0f3c64a8c55177906060b2805d02b208f40ab8185030605e409982db064e0cd4197889d126200ac03c806b00a2013c1a38277062a05c41fd8403057606dc55c80230be2032a02ec13305b6154402e8ae31042208c56c832f19ce0d2c1898a0107fa0f4c1c4839f074a18742d785ab0c92060426384a30a3e14640fd853c8303127424c81670af1017609982db02ca01740ab8d3b065e06040eecb45069e0e1a0c0c16502ae0cbc418833511020cac1998159047a05fc0c38c21030218ec54981dd132e32d42f841dd871204bc1d081dd04b217f20c0c3c5079234cc62a405d82ca017441b8b4d08da0cbc65c8157050204bc09582cd093a096410f819f06fa17e2099c2db03020bf409982f10c3e1324327c311069e18b60098a068c3f0bc4682458786060b82178c2f1030a056c11e84c906220c4c1a383fb095a131c251851f040e28342b6c30105e5))) (q (ReplayFast.packedGroup 6 0x36e61ae8c549b6f10ec25d4db59b6a114401782d1064e0c841ae8d809b6b11440178d7d120d36ce04288a29b6302146178daf886e0e626d6c45708aa002a434cc6f10d136ae64989469b5323bc6d3c013117d36964888da3802623426d0cc931b3921a643482ce9b3f004c4ff4d9d9212004c4644d9b85a213c424b812e9a4b0cbc1ce83af114e021469283989b33005c4884bf988022fe26cbc1ff19d136561238cb89b27091c6014d9189de0f140f88d8f8a6214b26c6cc071151362e0178d729b1307646904d87802e361600a88c09b0709240e44d818026231a6bfc013119535f61ae8d7b98aa35e621b83249aef10642754d75836a064a6b9c4511ad935c600a88be85df0bbc1924d6f874a0e9c45b4d6d87160b441fd8d6b864e0c8a6a0c1231a81355e1fa8d5698ff048c63f4c598246316207bc43301ed082e10c820a9ab3068c6ac4d6989121132616c221185914ee1fc853a82ef10d40bb4d6788d20eec1704ceb87f233aa61ac48d1869359611d854e9ac708ec0654d61846e032a6afc2b5057608326aec1af032517d609182210be9356e0d184ca9ab3129c26545e98536064a147c2bb057207a2105c28f07de02dc28b8131018a082c2f485bc8a77089c29d4d57811e031c1d986110b7d31fe1fc822718fd355626f84628f9b033c3e64d5384021d1a6a8c02f0645353e26e83e3073535362c2851e9a93091c0ac448188ca14fc240448388ca14fc2414d4788020c4a62cc22707f2316227dc4fb0b0135162e080c69a87187430a83da9a8302c410d8d47022934f66378c54895f06242574d3782e61c12275c48d09d534d61d3838a9a670f8c62a4d3189160c92697c4390645349e0eb81c89a3b03d408885cf0b8d31ee2e08c7a9a370a44089417784d215e20b9c173057205da681c1ad0702132a61cc22707f2031461c807499fb0ca4196861c99f70afc161833e99d7089c29c4cdf880a0e2a66bc03306be0c825d0c3d107112e5666b8b9506a60d545c74b9597420d445ca4cdd89ca28da66bc92112320d3c48d4cd58976130c664c1b509a5331e21b8c54992f0cc41664c9588020e2a645c439087e0e6a63cc2fb059d17de20c8386828f17dc0a34c7186a60c52633c4470892130a62fc1b704da0af262dc4b5036a134261ac4190645149e015807919b2013c13b81048963149c2584c2d811a0fbc0614c2984f215fa080c1010151309e244857e92f3115c2414255854612ea129c247049625e20f7c253056209520f6c1ef056e07b2094c1650251055624984a502a93086193849e9837091c0e44c1187f630425ffc3a907151f4614881248f9f30cc09247c38f861f4406987ce97fb01e40124bf382da04ba31ec22707f214ec26586050c790c3e1878347182231525f8c1ff038d0b5616a833e82d705ac6404beb99be0b3a5f2c02d01f6014a5eac47102552f3e07d8083015d2f1e1e9838c978706240ad4bbd805e0cf41904bbb879e0e225acc2030a392c0605081e881ef0484133803f01ed14662c2851895ef091c0ad4ab9864e0b324e4c6f70df61294371492f8e5e128c39448fb873a0b3a28dc5330a3522760b1812a9137091c0e54893836a133a444c4c7093921e6116820e90d30be417a483584be15e432185f490630f4c1c4482f82a607221fec35303120ff40ab482d82d20562415ca351053004c59e441d883a021c1c3481b840e230a401c24f0ae11fd60068a188fdf0b1462f47eb8402071a31cc3a518dd18ae10081388c5305a40ab456b874a268a29ec335065e220229ac01316ad14360098a3c89eb30d409244ad880633f224cc3c518a911d625f81c100d50cae54a808313310bbe1fd838a831b268c0418a9e81b30ebc649407b87120be41e282f480bb063402e80d900f60bbc23a815709320c44189834f07f62bf419584df0a791266197849517e62bf223ac2ef00f6063402e84df01b211d41888313069e0fec57e8c93073a0cac1cc447580f6061417780d9065e2b621fec311092a12ba195c0870a690bbe03d818d00ba0364177815702b605a411e832b06220c4c1a7835307f623d44398adb07fa021c27a849887fb31a422e850c865705741938495095e0d3c1a988f519b221ca177c07b031a017406c818503122b6c47782ef069e0c4418a833507f621bc1c38c69078a115c633418d80ba03640c6832b010e004c24c432b865601720c6c05d01b20bbc195405d81b201740c68b0703bb0054505418d81b2017456f80d900ba063468c8afe831b036402e807b030a055c0b48877001e23e4015815d060601e4256805081b301ec06c818d02ca055c69d832f030a07720c6c16502ae34ec1978335031206140bc890511020da45fa40d988ea01ec0b281571a760cd41938189030a05e40ac83fd031a001c0438d31002a03641228b348a1b137c1c3849b888215c20c6c16502ae056411e81651a760c9c41384df02ca34ec19a8327031206140bc818d098e126c2b9850d069e0c5425583fb0ad51436483888317ea2fc41a38cbf0add06365ac88890c560d3c6348bf108ae063416f43fd88ea0cac18183fd071e0bd223ac07b02ca055c69d832f00ba06145a4807b02ca055c0c2805d0c3e01ec0b281571a760cbc19a83270312061402e890b0fd6221c5b684c7060601e42868475004d187e5ab85fd802a287a2f0c32f0791) (q (ReplayFast.packedGroup 6 0x298e531808713ed36f66e080150fa6256e4ad80851b792b2e17482cc92f725ec0428083159525ee4e8808712f525ae4b5808313ed370618b80151b81372e201831505da18ea6e0c0e31b9623346e04dcb82861f4c6e4c967010627ca6e0cdc901061f4c6e04dc992d611944b74dbb92ba0214505498b9316020c543495b92b603340438dbc9aff0e940994b1f802a28720a2c1450a712c564c380851625274e58c846516290b665678465159907764ea846513a5038e16c885503ba038c042808705b2005447fcda112ba113c4f441dd83ba0b6442ac015140507760718085010e0b6447f801510aa25744f4824503ba35fc50641dd88ca300450840e385b2038c0ee48599646119458f42d9802a36d46c4801511fe0b6442c8a3708ca11a45198d7f14550b6600a82d91b76021c0428dc31b8a371e1228d269b770b6400a80e31b7d0b6600a80e31b8e058c6dd8085025e075c4b7846505b136ee6bf8dba9b8f005447f8dc7010e1f4c4294dc791fe038c00a885e9b8b258c234896e9b8727ec23489ee9b8327ec23289f69b7f299c2348a409b7b25a404189f49b77299c2328a6281c700540718db5802e285a6d0ca051b3311a450847d982822272235c3a705d70b3c175838885b30cec6cc40e381c636843ec801505b2020c4f4824510590b6600a8db512ba07b45028467002a23fc000817308d6114450881db075205a416c8bfe9b6b11a450240e39b421f6400a8d7f141a11940718db386760b426d8c465131536863ec88ff002a215260cc1bd0101213e202824919651f6600a884f0106306423284670fa61f6260cc0151b4205943e98c1913f5368647f84690fa6214c4fb8d7f13dd213e00a884f002e058c09781d712bd17162e2864a909f005447f8317109d36360b68c1897532ea40a485dd0c6d35fe19d8ca08fb327bc46689fa85b31f641fd82d9064530861918573184135de00a8a249adb0ebc6e04d51883e0c925eac1d7025927861fd8c0e937b08f4326c3fb0c9a13c24dcc9b9137a119c4f049b988ca11a44dc4bbd80f2008a49fc0011ad924ee03c804c9267005c51248ff85ca004447f4929848a056247fc0df000211441b18da1064923361d288fe85df0e9417748ad836e05c2071c3a51421037e45688f501be038c0b2846512760c9c2348929115f2f5416648ad81be11a46bb80df01c60c9c65084651199149e0eb8d82862f059465b40df8002114418b80df000211446de431788a2370c071833d1b61038e000845101bf36d4190409d80021144293809d00f2037c6df8001062e038c03440df8002354406f804e813b149c0438451115a24fc45789391b1a027419e8928915b149c0438451177a36cc04e89331afe22b2293c4510a4e36ec6e1c09d177a24a2293c00108a2149c6decdbd1b7f0d8c1924dbd862e36826ddc4511b622ef65de833d1b6b10e46a84db38a3e24b26d8c09d1aed36ae1d382ce85ab149c16a80791b5536b60b88d229b572ff46b08026812b07841d780949b4b032c0114da180023682690c1e11a41368603c843d00d12f565ea849c9b3705e45fa4d99994225aa6cbc3a71b150bbe000845105dd36366a883fb17fd362e0008d729b0f361c6dd4d7f918a0f4467741b9837205c26bbc0151189348e082804c8a3f147c6918da8926f03ec05548cb8376070402848bb83d609cc05547e984d607aa04ec51f0fd222ec04e839d1196361c49b84531a0e0e62465c8bb005e36b245dc08503d91fa604e87e911960e946cc409d9b62147c0178dad117600bc0e68451025e0b440ae83271aa202740294d71848a02fc0e54d4d860a30723f4c93f074a24e23eac91d074a248a3e9c24519711f360708d4c8f970cfc02947c58f961f343e280d30fa91f3606a87cc8f971f2c3f480d10fa5353613781049a4b080c0e34cbf848a300a466c015119908161978204980f0cbc27f4bf1887e0c924a6c0b70129237e47088e7069e237a4a3c8c3048a22f248dc3c3072d23fe0ec8d9a91ef0e241e28d389197005446548bb9ae223d228fcda11236147c45d88f71b4a251c47f83af073a114c1ef8d96928f23fc1d7839d08a636d247fc3af073a3714229890f121222a44838085069e32fc1cc48f79176147c22988ff1a4a23da45dc51f073a22ec488894d128e35bc5e788e9080618ec18a8017078a0d1c62a893e91770e946bf890a8a3f362c6c68dab1b66301c28f8bf1116d147e1ce8453075e22d46cb83c507c622e445182070a3e35342c18d771175301e017845708aa301a6d9cdc51b192fc649188d103ae2fc26cbcc2f072e36cc6cb88aa9b57370c6c6c02f08ae115448883a5075e36344854d8b805e115c22a88ff074a0ebc47c8c07114d246e6c58da9123636aa6d8cdc51b7d246e6498d9b03b2246a6d1cdb1121d362e6c5845105a20c9c2068d509b17368c6c58dbd10d2371600b8dba9b63005c49e4d8b9b62362c4654dc183c2366a6d8c0131b4736fc6c5890a9b43361c6d08dc11b4636842298d871b8236c46e1839d075e004c6d983df072d370e6d18d7f874a35fa6d8c39d08a624fc1d283af127236c44574dc1873a114c4888907074a0ebc4858db591520f7c6174da19b6a36826dfcc93121136f664989429b7736044834db59b0e11440178db51afa00bc22b8455127e0e941d78939180e22ba6dacd871b69) (ReplayFast.packedGroup 6 0x2cda3fec243001a21043fe42439082090a452c2b70195227640282ae90d7004c59c48418fa62102434c3e506d23152420c013108221a454f846511662a6a434c0df010e2dc423288b316d921060718841010e2a5454b88599026003446c484181be038c5b18b571026003448548258106021c4e888131161207e53e808312fd205e15a817085df107c19140df81be33fc177447385ea11cc62a481388a20b2e000885481e70e241c583c507f60bd419182f9064e0b2a06fc0df01e60bbc19789810106343453f40f381e622cc17741fd83fa2a9a404c01315ad201e00688f085df0bbc06f88b701be00343fec0130ff71144000885512051fce0098a908fe30034481451f801a2482177c0df0487038c0efc0131669077620988d681e7037c079832f03ba020c6868c09102d077607980df18122162079c0df10d2077404180df03be22dc06f8451028a090c3f882ef06be00343fd87fd0a3e23c407989208fe31144000800d10aa248a121caaf05de0d7c00688da83bf11440008465173e003442a891e83bb037c43488e910d6207c69e87f1102607744c3880710120594095812f02b2055c009819f043e077c12188248fe311440a2835f114a003442088b5114e1fc43f980f382ca0cec3148043113a03cc0978013030e05fc10f8824914b0034452481f81be21a4474845100020e9440f89d490d70334409885910d60bba474c451000213840ee881f801a215440f486981c611444348b97074a24fc5c748b780262cda28fc51f1091210628f884090d70d7c00688aa90d3038c2328b9283fb020c4d540df81be33fc06f832f10d622dc43481fd01060582434c0df10d222ce19788ae90d721a406f832f1a1e038c457881090d3037c604801301be21a447488b3065e21aa474c0df1812004c06f88690106267c459c465116521a606f832f1a1a21a406f80e315821194472cc09158921a606f80e30106302443448b788060c3a459cd4d031921ae6868a9a90d3272c23289c6903f22dc23288b2902326140418a8081bf114400080df074a207c16883271a6a0fec19180e300f6204460082471799207e40f80df074a21a407189c3010621ac55e48d786b60c92435cd710711208629983d316b1207e06f83a51b15207600688ee8c7f020c47444af801a244206fc0e301be365c257807b160912be18b80de80f70e9c03d8daa83fb004c53e4161802625fa06fc0df02c207d63e98245194e2b720b3c01315b9058606f84510fa612bc0a2863f048a24a40e581c917da05840b381fd03ea20844118c308c7f2b8c1228ca6895f038c1228ca715b50e8e0098ada85b3011401141fb867605b444440df85b2037c0fd43379506020c4c341fb83f6020c0098a9683f7004c4cd40df81c6114c00080df066e2a040fd8a89098e0e8c1fd838d078a0f4c17a8c55151a11ce17c834708e612ac29885830a510e8e2638451064a0d1c1af84af11ad0cde07184510002020c4c28d7d131a10542638451064a0d1c1af84af114d037e2298bff01be0cdc263801311ca0fec1c683c507a60bd462a82f9068e11cc25585310b0614a4550433783f61144457832719ae00344e941fb88a205160008d7c81bf038c000881d103e23941fd80df1586131c6b9839f07460e341e988af066e0b242d781fb08e618fc0a240df81c6114400088af064e0cec190886b06ca003406f4bff882a2396228800106460c9c457c165115d0b66071845100020b64472846517fe2b14006885511d12ffe23280e308a2000404189cb1ae6003442a8d6e91cb038c228800117fe2b04006885511c92ffe07184510002020c4e3800d116621561af8d7a86672e7404289ac81c7038c199885491ff07040df802681c723fc00a80e308d20ccc4d88d21146d038e47f8469002a038c1998bff1b9628ba5ffc333146e2ffc690896097ff020c4f649bd845e153a47fc333002a28ac4de88ff17fe35fc19980d913612ffe1998c0917b328c404389ec937b23fc1978333146e11946508a32936328c4042896091ff0ccc0718a2e90b326c423289b4902f2abc2328aac90272aa404189ac8667204c1998859002a36ec0458db1019a23fa40ac44f1b41204e19980e3002a204c6e58a089027005419980e314120ccc42c8da113d2020c4ae8bff1022100450a481183b60ea4229845117fe26f4600463b810e29021e3ca41010a258a199cd8906650d264af808313d50cce18b801510b2038c6df881108d229746de8403062a0c4c1c58349066618ec1e383b30c22205440b85fa9023216400a8dbf17b2038c51f89ef08060c54189838b06920ccc31d83c70766184440988110bf536fe6e280851b7d36f66e18bd9810637124e9c8b50106239a4c5c91108d224124bbc977010a020c54c4977933a021c4bb485990b200546de80e30286282242cc98b048a216460080151b7a28342328a1090b336f400a898b10b2038c5048d7f1b7521664c58dbd01c6274c6878858931700546de80e313162f641d78c9314112f664c580151b7a2f6417d8dab1b6327a40438a0a97b3262c00a8dbd01c6274c6d8808719fe282a4c5c0151b7a038c4ad8dc90286262a566cbd9010e2b326d8cdcd150d263e58980871505216642c80851b62263a4c5cc091b82020c4c58dcd88ca2a2a6e0c98b08ca263a16cc2d9010607726dec3171b79)))) (q (q (ReplayFast.packedGroup 6 0x302c5a1890306be12646574145866e343c1878a17145e025c18788cd028a207a466c48b103f28d43eac16518150cce68c83328c7f035c3ea84d7124d15de1258cb081af10141258caf0176035a19bc30f15860cda187cacf061e025c3e989768a0f0d7c62a439f801e2352187ca8b061e004c04b830f1a3237240b28c0b13a90c3e4d3809700020c3c68c8a87119a18fc49f430f812e059400380950012269c231830f0002135c1a4820307a6071c0e68d1912f620c45ac8577073a14c41c6850707f63082187ca8b061d0c6e0068912861f2b041cf8d19061e207c0008855001a0c6a579c915001a28a2568c00d14490e7e04b87d3012e001c04a800908c6135426d8d19073e24fc00380950012118c26a8001074a18fe42a863f001a228a1cfc5771b260e7a560cac1159f025c3e98ac2959b27fc041897295873464561809702ca302c00989d49587004c6e44ac1934e2a2e3e980969513111429449a7812e3464543848d1b2a2a8c04189a6950f266c0418a968c7f0e9431f8d6e94b714fc240848711d706fc26748b9802629ca40fc9fd010625c218dc8b9010623aa079c5311a11025e0798ad71402207c122809705b62b9a04bc0f3103e025404b831b0012001c4c78ae9195e0f1450ac35b18a9207e079809700f6207a4ecc48d06490cde4ca808315210c6e4ec831b1a320cda48cc4d51231276604b8d0f01e62b724ebc47f0a9927560008473109d274e2c681150b6316c432c49d195720c7a4e3c00f1169263e246844c923314fc284484f92da020c4fc4617801e23822f3c00f119115de569808313b10e7e567808313a90c3e568808313ad03ce18d8013114e0c6c0098a03012e0c3c17280f3142a1014427824919be360c6608caf194a156c1cf82170aee079c1ee86170bcd03ce04a8009000e0004246846309ae28441d280f2861f0c6c04b8013061e2822247c53f0a510c3e197830f0806229a18dc07b012d05860078942812f058404b8a0a82c323ec04bc0971b76025c043808512ea058404b80070012025447480851302264c4e3897e82c3346458a8097810e025404b816107262a2404a816106360e4e004800706ba122c1c98c548637058404b8af50636001c004809511d22cb45978249180a2b8a0b0c087091e29fc24781611b6122c644d89fe82c3025c2478161131e24640438009000e22c41018d0b1516093444d8a8e931f021c544416182c2123c0438a86923305841f18d39013a2b321c9c39308c512de1238aa2812f12dc0b0809715e6201c1af8d4a900f201c5014097800e002404a84b711d20c6c04b44b7891e021c53f848f131e0cbc04380951b6212dc45882031a16071c54581cd19260b3426c839d05f2246428482f5151e14c41e28518896f0f8c25b49c783fe33024e2c29f0419123e68c848f0ff62b720b3c86b136105860b0816711f636ea404c96d002626820b0c08502ce05846dd41679012059c47d8db09387004c5ec41dd891a07724d5ca0b11f7004c56f48c380262962404c1670a3f033404580888957004c5be4473891635f20b3c16708e612ac28f848b15e9147e04a8009000e118c1c98c5506ba0d7c28f8a348957123c0b3c1670636001c004809509550c6e0038009012a13741f1846305ea315417c831b11f60e520b3c1671a32263a25bccf705e912261f1809c82cf059c2448d1914111226140880882cf11cc04a8009000e13741f1846318aa230c0b38a5b091212dc530852f03e233020b3c16711870cbc461492393fa07fc550491f8ae6247a404c01315cd11ce23984c79012280a247cd1915dd11ce2638473012a0024003848f095723a404bc4ab124636c404b897b8406226a491c24505b6301450048e9891a3552255c8b10ff62b9a247c4c708e6001c04a80090956118c25088e91232123a48fc1cd0a15246602e898f05022822474cd19163512ae26f839309b20bd462a82f9068e0b3416784ab065e0ebc5f0858517c511ce26e83e308e5230e04580cd18fa0f8c04448b1964a021c5464097951e021c593409581c6025c04a88b112ca28b4041882513e122ce526808512c922c645880e3012a025c18b8a2c9163038c04a8097140d22be4f88087149921060ed8b0c904b1f4c5034097812e025468c8a2f1026230c0078a16812f22c404a88251082025c4b584651b12228e4fd808312dd025e4588095104a21042288001115e0c9c1978dc91026051419083471166020c451809712d922ce45e809713f122c604a88251082229e4ae808313d122562d28c7e90830c5c03d8825012a36c2412c7fb0fa6025450047fb848a072c09b815a85ab1f4c5044243801e233a0c5c00f117d037e0c58c42812b004c04a409d9082315204ac09501c62b6c68c800d012a038c4778adb10262b7204bc189188502560098243012e036406f8085012a265204bc00d012e02543fd8b36812f090c04a80e301be02144d583af1922209406684e1001a246404b8895013a0b52420c34719cd037e00980df012a2ce2412c01301be025459c8087152102560098243012a021c65f800d1082209468c8a96904b204c46c4095848632fc1218841012a346406f831712f50256121800d1082037c185881311c633a441280b5012921060098cbf01c62a5406f80e3010e020c18b89c48ffb0cc468b42438026090c68c87fd1082) (q (ReplayFast.packedGroup 6 0x31ee11e81c8936b25bc4d181ff136901d60d6807498e702141db8bd2989f11042614c4981d209bc1284c3184f60412610c4390735304e26c83b517a52ffe182802697c71d343a7800a97c312340994bd39b5e0e5a5e6c43918a92f2e26f839497930f8c6954bc587f631825e0c55509e12efe0b1892897770eec1714ba183061bf25cfc1810a9d2e4e0b2849e96db119c2434b6b9212243c1a789068183047c058821b18f60302592c24b048e29fa58ec2b3056207a255fc2330142032a264c3bf09920f0255ec0a30195207e55f8abd103e2f2255fcb1d17a6101c55f4b1d8806100456446478586191a58dc61b08150bfe17382fe8da70b9c1ac468b8a1e0842341c1b3098119fe13b867f001619f40a986808cff19fc0a9868284ef1a24345800a82eb09dc02281748d971b4c368800a8d831afc360800a8d931b24365800a962b06cc0c94b1384de093a587c045193d2b3e0238106959b011c1a14ac7824e2a12562c28d02252b0e1148c4e95770ee44ea84d9086e0e5a4a1c0a50195238e4718943080e254255acab51576100c2028bc095772f142038bbe956b2aec55b840115692a165618a8f150a10045414ac3963a101c2028b1295832dfc54e840716c9059e0b38b751532101c5b1416782ce10142008a9682cf059c5514a8b941e2cb41ea8b0a8ad715ac5a48b4f0752265a2b5ca8b0ad62672545c3af074e2dc2543c067088e01aa52dc2591467087c66d49d589b20e624e8c29b139f06d415e49cd89b20ed41cb49a78ed20bb43b2498f8a0609d40f444938f1234dc2498786929b0a74107493f888a0c92499c1ef04a20a5c0744927800e000c48fc0fb01d108fe22b823e9203039c21e80ea91d3060c0c48b6e916f1ca437e84930e59077e1af81de90d70a246a042fb88ca0bea42ac02f11ad213e2178d5690570b0c474463b8c7627ba412c465116d20761ba8d5883fb00d40fe41df806a077a408c18311f918fe07d80e68c6710541924507802a07d2235c2c117dd113603c802b05ee0dac221806885b700bc23941f585b6343c0fa431f84da093a16dc2db00260c7a1c8c00308c50c7e3e9828115cd0b6e3e9831f00260b6c228813310390b6e009831f0fa60b0c16d898f089a00341c88914889b141c1e28caf15d10c7e3e983a285df1014124886b19bd0b6e22e800305b618fc00988ef08e604340cb82ef15c50bee1828a5a85df062436142db8006215216ac43f0a5d08161618c72828b2ba40078900826700cc42a40d785b604cc0a282ef01ae0e9c67f8bbb14bd035e04a8009000e035c6b4813305aa0514177846b1b92081442742ef812e0b540998927028a33fc5254145828a0b6e16a8133069204cc16a8097002e249a16ac2db012e04cc16a8a2c85b70b540998db485ab04cc16d80d705de12346e582d485df0b6c17d87d30266035c04a8009000e0bbc6248a1085f71f4c09980d7012a0024003844d14250bbe1e7883285b7025c4128133802a04ca0fec48d05dd077e2468d508267025c09981df05b62e3c67f81fc85b70b6c0ef82fb012e33fc58242fb85f60b6e04b813300260caa0efc1df0266025c0fe814581ae12340a241df81ae12340a280d7091a04cc04b8095127e0e9441584d703be247c1e982030c660b6a099c01501ae04cc24680970026343c5aa4133802a0c7c06b8097012a00240038133074a31245cb4133800e002404a80d7089a20c404b8133127e2f2a18fc7d3012e0c7c1408b0e863f035c04a81df8012001c22640d781ae077c18f8acd012e11ac52b431f83be0c7c04b801517350c7e00a81df012e2c4404b81df01ae2b2404189cf05f70e9c0eb8389129a071a0efc09703be24cc5168811074e02540008cff145e051422c848b07120e2c1e283cf07f60b441678a39064e0be417d831f14662a2452d8531197628da499c93308d62042499c1df012e365450341df926620441d38ba1012e077a499c811074e24cc1c448119022035c4d38017069126c6432808310a1269e00a8811812e035c40880d7012e36540fe4933817e226a493c9f10106259248fcac701062732415cac50106272a06bc82b012e035c52b801501ae025c0098b609057005406b882a919b004c52b40d781ae23346558db4919b035c4668015124e09242028095194a247c51348cd880a304c4664927802e035a466c0d7002a24ca06bc097119a035c516491f89aa21ac1c548cd812e1fec1c88a1a916f135429f85029157004c516486b873a156e0e4891f0ab520ae00b8a28903f10145e647f3802e29523f8c22b041d1f560148025037a054231fc4431429147e123840119490e4e2ed8148872335c465742cb848e349a0b3c40316d505161d3893e812f0b2c0b38097012a00240038391028a23a41c9882b0a3e05940ac801304962d0a28fc7d5142d0e461658d19066f22dc517414582ce147c0a2416782ce021c16583830fe62f620b3c167059621ac5ec43338406248a187c1ff04062dca165c097062e05120b3c07b028b0c3c0a280850002059c1c189b1001a22ac1af82f318aa0be41c889d082cf0c3c0a28383066505161878167103e23341658007012a0024231830f066e05143f8893f001e18fa3f8c2cb0fe123360a283371a1e0c3c45b481f828a0cdc687830f012e000445b8473103d12661af8498903f20a4006848d02ca) (ReplayFast.packedGroup 6 0x8c15b82bb07220dec3478491092e134c0b887be87231e0c15b82bb0922125c26981710fc90dee0918215056e0aec05b83ef028e03142e0837b086210d437586af0262042438e807918950dee2d1861d09a60dec3bf83750f0d0dee1b8837b0f2507d63a5875d0922125c26981710fbd078e23080070006117415b82b30872111c222856706460944076810507ea07d434387170e961aa43ae87530eae1b1c2188269011a0a3405981e283eb001c00180ed03ea0e421fac06318950e4634086a50e5a1c9439386c304d210d404680b70512078e0688d1c8183008c00382b705760acc66f8c8303c60efc04580a901de0fd437187170d021cb42d182650b863154223836901021b0c1c88289034a03022e1c00308ba10fc2218441098601b42688b0f116d0fd60778cdf08c2001c001845d0b9210fc21b84430882159c192806d04a2020458780ed0b86178c09883f48bc7059c38681530ed517260778cdf08c2117462a8439088e11141b4808106b6159c587804717ca09440fa85c38dce105c563875683eb1174230856703ea0fd637c86f50d7a2acc37441f58262059c3d8869704161e8a0cec0290046085439886850dca1d0c0ce830903c61c5409881e718aa1cf4222820b0e89079e38a874308c2117421f84370882130c39c85670e7e1d14254855316fd078e22e82bb0566312c0ca806305ee110466a419d8b461a14091873105a60c0c1da873707ce10c439e80b707de03142e081470c3a04c41b8837b0e2a1ce462d8740828f286c51383cf143d031e11d8239004615042a284e108c2001c22b8235045e085415b82bb0566142c67380ad0c460b8c0f180791896051c0ce80c703ce1cc438a86e50d4e04c40228b33105e1bfa0f3c02303ea1a1c0f386e683eb07d41438091137e08044d442878cf604c434041f595b2265c0eb8b32833b000c0778c14818f008c270845d018e1cc438a86850dca1a9c0988045020a1bfc0a9873304a2036c2b086c509a612f43a280b10e82129451140c7804607d4373867b0dc61a8409183f501220a1c02280c70dc216fc2e18261033a178c15781e5100a080440541f583ce1a1c33b86810262011433e812712fe0e9c56f41e782460fd404880c70b7e170c2f181e704c20e4420b8131132a07444bf41e783ce049c1c8819f03ea105e38080450d510e4637e80450d4907d609882871139051e01b8007015a008c3a8873b0de21a4c3c087230246067c098828703ea1acc0228709024e0984411814683eb098c046843301f2201461185f483c7151411d82390052008c22b822f046a150431182e306120b9400380ad19ce118428584e108ba085415b82bb056602040b7810919ae0da41c88c55082e018421b8441049e15c40f1863103ea1cec38486f10b921e72318c6a30d4e1a8435b85c9824e2c920fac42f04ce07d434287c507ea023c31841f584ce00a417c80070006024c3c285c903ea325c38086c10cfa02c44b34785885e19ec37486bd0dea0fd406a863083eb024c093895d131226040fa897483c7115c1718c49156a1d5c386873f0f0a1dac3ce86b7034a049c01f809303c5188e00380ad0052008c67384e1042a0adc15d8623010205bc08487d7058e0c0c62483e7109e1e6c3a8873b0e121a4c35980b7011a049c4ae484f90aa213c35486a30d4e1ad40938093016e257242ac6850cfa1a540498127132234144c447d788ba0c2409983408c4700a401184e1042a00dc024804700f2312c67b88548b9310bc13385c90c45099e12e826704c61f5a67bc007015a339c01482c7060631241f38cf70e461d4439d86930f361acc098808d1a4133de67b86a50d521a9c35a86770262024c690c0b712bd33de217884f0c471a1433e8093024e188a624c6f10cf6213c3504521856e16021c8c2c118aa110c290839100d9148627985210a8d09061208245048e16c608885b10b112f5e27382230a712ed600b8bb5087e004c3ec82f514a92ed600987d905e633dc52a4ad5800e000c0f78295189125062308007000611746908437088611044a08197097606d42f48193052a15c40768ad514f6329c4fe4ad588c211742b88007000603b456a8bb9194e2ac256ac46108ba15c40ff87570ebe1d1c5fb855915a925066908441002e11742618bb5128224944ab82f3030a34d25dac45d1a421104261801703061c7c1a98bd7176a0bcc69ac7d90422349e0ff87169a43005c62a800f1281345e2d8858c851f0a3c58e81949a1b06c40c947d9944e1f643f94cf7802e289a673c461000e2f4a66fc461000e331e1ef8a6f984231523ecca271426000c00788d306d20c1462a8a6f088601a403c87d910c1024e04980910ced263e230845703da08cc4c74cc1800e000c3b580d10d912156184833f08ba0d6c6638854882f001c001811901d201b40738417052a09c41284cbb8ee612a438c4b25800e000c542893301d52a3e5928afb048a2a3a642cc8501e9245e0078916996305b419a8d36994f101c652c24b0ed532860db89e784da05ba0ddc279037605c24dbc9b703b2279a0dcc00304da05cc0dc804e9267001c001893286af0dc4186835690fb06bc0ca4875800e000c13589328c430b9c310487182ca21c419788748ec71d8c3c5855502d221f264fc00f022931fe1578c7d8b9a03d243ec16510f900ee01c803b0e09))) (q (q (ReplayFast.packedGroup 6 0xaec2a4473785221622384c439087a01b237fc3b513a91be629684410a551bc607d80a88dd70f7c1cd46e5982e0cf4017845106411b8620882348da734fc69542f180560bc235bc4df058a3092358c1af02e11ab61f18a6e8d1f086c05b80c28d07034407a4613852a317a0eec02f03b916ce1358ac287b316cc30983d88cff34e421f8d4a8cf7076c3f5463785620ae40c946358c2a194a318c8bb01591896229841b0c4a0e6a317ca5f07c6292a312c451083600d45f8461d88a629ba2eec44518a9176e26c83b9072d17362d182831069169e1b986d287ef017c25489d286b30dd4253881d183e0d620a5c5450296257a1bfc37f07ee08840468c7680eb340c646807487e313641dc8c2e85930fc416486248ad711ec2a6454784f62b3a2a1c1c10d05148e27c854e88f311e426944338506044a20bc5110b110ffe27c854a87eb05940b48862818b086c06243f387e62f5a1e1c23b0a950b5628b8588850f148c2a5427f8b4e0a14251855509e901d61c08074847f05940b48872846b13741f0839a841723a448541e784d60a5415e40c783b21cf2060c0c1045e031c2228461087e14bc2a3800708720e6c11d844705aa117411c8235004600a418383f508f60ef425e81e70d0e1d5c3af87530e2e1d643a8837b094a0e1453241e788c214bc1058131050e1c54397872506f61a3a0a5c203187d031e0a580c705aa030411c8235045e08ec15d854709a60adc15d82b3033a08fc0ca81e70d0a1ce43a08715094e04c451180b1016e1b14221873c83cf06740ca827f0786079c09881891206076448843c387862b5c47781c317850f0e230800700061174098861d0e52128c3978591088210ec2248251064a1c9c1cd80ed150909fe1338ae315ea07fc507426784c605045f381d91761098e1318b7a8297031c0608235045e0aec15987310e9a052c2a381490eb206740ca8717094e2dec571826383b22cf20a5c23b045e1a1c3a68235018e0b540608239042a0adc15d82b30046151c0a48759033a065438b814b028208fc2538810847f0aec159819d032a118400183ff00da1124297419d88ba166425d41498576134a063c2390476031c082c47b0051031e0a4823b045e1ab42a182d5018208e411a823f08da1184003800308ba085415b82bb05660c1c13184a1097e12ec6258441087611242ca805500f20e6c192857d04a205bc1de834101da02b40828631033a031c133837b0b460c1413f87310eae1d2c358830d0e990c160d581a50e1d09fe13f886b0db1098e0ca82870c3a052c098858102e222da0f3c1710b85052e39887590e2e06ac40e86350c6e17342ee814b024e1c040b78049006e105c3a58263011a10cc07c414988da0b5411c822f0476085415d82b303ce1d34014847b0eb206ac1ba81490bb618bc265881d0942065438b41e78d5a150c16a80c108c2000c22e8239046a08bc11d82b705760acc0148307060a11ec33d856b088210dc1ff83e709760c94625808119ce0f0c493824f0ae216040f3867f15821adc365c71f0f2612943cc46b7972a070c65d467f88ba000c19287910bea2e522b5c67b08c2001c001845d0cfe065425d843b0b2a0c941cd8251077a03b405681670ad61e7233fc67b08c2001c001845d00da12fc04086b70876082c207840d1236094405480450cfe0dec4608a2307fa287233fc007000619fa105c00704151ade001806d08c2001c22e832507360ef4056856b0f1a1c8c36586b380be2daa33dc461000e11742218449087a12ec1cd819504170ef4056856b0d261e84391820b0f3518763a681310e3d0a1e14386868bf30f9462a427f8246169c003800310d61b3c364837504fe17e22dec25904ca1dc22a0c6570bae346a290c4b303290ffe001845d05760acc22084430976065403642d584720b5437685210182151c11d867b024608d4372822f0dce000c22e8215005211ec37b85a706ea1acc379854107de19dc06285170b7a170437d85cf0c3a10ec22483250dea1af435883ff05120442359c6f70dda19ec373845d0882110c37d84bb0d7a128c0588a351446080433b42d5846a08e437280c1045e08ec16a4521846a08e4372823b018208bc16a823504721b9411786e70182001c00182b7056614842c8843b089215f412886f50d7a1be437480ed1565148611d823900521bb42a182350dca19ec11786e701821184003800308ba1bec29783e5088610dc18486bd064a1bd405886b1061a1bac29082d30df2159c05686f10aa602444b946b194ba28240ec8a2e8d5b08e411d80228d4b0804350ca2d079e28c234dc20114450b56230844505aa19ec3738445088e10fc37d837b0de61a3e28b86779472284c0ec8a768c471c143b187888beb1d5c39f81c30ed5178e22085668b93033c4f645c38dc6049c37e454583fe08044b845418dce02dc379437b86f61d4c05886d486f702cc05b86c683eb1ab435a82e70d61078e048808d0d65067600380030d0e1a1434786930d2a19e413b86770856024c14480bd04ba033c68e40c78eba1d0c34d87af0dba1dc435c8429051202c412e80cf011a3472060c5410a8a08e411a822f0476085415b82bb004600a406384f9033a030418482d3076a0eec1f381e303ea0dec3d5869b0df202dc1f78147018a04c42de872d0b9e312c03080550dba0e46144811486f7) (ReplayFast.packedGroup 6 0x4f607c80c3055e03162a882110ea602ec0624121839e074427a40c584221d7c39b86570bae0a4451385b1022a033402a8183018a1c5a07cc0c3055e0a2407c87ad017a289c0f98121027a0334113871302ca284a113ca27000609b418f82b5052a05bc3978183198a234a09ec23d0f5a27f408885d10ba6190c2d5813d09c209d427c82270f7109d6230845d0aa2159c3dd80e102ee1aea09ec677039104862308007000611742b4877303860914090874481f3154409e80f8844f0fb429c413d873a02c405e81ff0d2a2b9c2f8873d03ae07640a58b8107720e2418740f98e6e195c2eb8289193e289a062c2950c6e093a061c2af0aa21b5436f82110d8e0a2c16a86530b82030c33c837b07de0312061c2af0dbe030c368827506e61b542a882110d8e0a2c16a86590a2e1684230845d0be21b1410b813d03fe03e4573883916be07445e68c810ace066c0af82710c1104f610886c7042e20645138a1303a232040bd815f027a1b0c35f86bd046e184a07cc6d504221b1c28b81ff07a22b9c11381d703b2052c1dc80f886e71b5410886c70a2e0a1219cc40f070d0a165da8b4084eb1b542a886df055e0844363828b05aa196428b80c30da216842308007000611742b486c904ea0dec33c85f10d8a096410b81c3107e2d0457c8c8102be04f435f86bd0376006c36c81ad0cb909d600380030d9208443638a3903860914362812193fa14040f680a701cd030e36f86d5055e1184003839d072e048406186d7070a0844113c6d50d8e145c5d68b7303fe29a2090c6df0daa0abc230845d0aa215a436e812101822154363828b0a2e0b5432886530c86170411384e109d21fa4362422790aa1b1c36e83e9073a118422b80f90a1609ac0bb81e90d3e022c050868f0cf1048636e839d0daa118422b85030db6138c28880f9976e2e041088a7703fe1b1a061c00708c20e741cb86d507d21b7c2d082af000615442b186c9050a0dcc36d8511082e19443298657184618442d585c107e61b1407c867904220dec675822714d20ea406140f984ea0e744c78233011602840f5869f09c2048412e842f0b5e03e41d9803706720b1c1a286cc86e71b7c36a82af06e6145c10886c686e713ec36280070006158c3648461073a0e5c36a82af05fe1b1c0e18a39175a0dec1e8867917320d6669c873e85ff0844157c2af18761174230852f0182083414984390ae10abe61d80c108c214bc22e82af113a15c2157cc3b116e13ec230852f0a1e001c001845d0aa2158c497827d05620ad414d84c300da0abc36486df0d9e1b1436185890952195430282ff0d7a067c3a087ff030620da17fc0c102a211b423e881d0db10abe22e84c301820abc0a8846d08fe11f425383590e6e194c32a86570c0618142eb82ff0e3e1dd43c9837d1ab50bfe21987250e360fac1b982fe8867250c40e876c86b31eb43cc872f0efa1ed402f8358855f047c22e84c309f61bb43d687730f321d1437d872f04b2087c0cf805f0fee296c64082af0b9e181c2dd8433022a033406780b30d761a746188107014600dc3d080710cea00742a3877d0c421e2a3fbc7f70ff220040938c0a8ddb047c2d087370cae30cc2eb86ed1236017c254894311fa243c49087330dd2074409e81cf19b5246e38a86e3123606ac0d2872903761bf24a1c05f095210cc12289208ddb1d9439c86ed0e3e067c52d492f98760304230820d0a5d246e38c8a5b0dc522ee1ee86150ba522de61d80c108c214bc22e8569113b0a4c10647b381c22c4a2d8c2910b611b2e24a84970f65129e365892f0952129c3da40d39982034c06786d690d7000c22e8d2f06dd218e67383e686b30b9c1ac48558526083a085c10b078a0dec05e8686909f0f4c1038752908b236448188c10a0e241241ac8c9119e2fec463482f9b6a28b229ac3d50a6920965b9894117b9208e52a8a5f06a2234a1edc51707b61522408c9ff0b1e27e229dc53b07f231d4061480b904a334424046eb88221baa402c16910891fae01984728fcb062457b45f18466250a175c2c5143e0afc50c82c114360bac1628a1f057e28641618a1d0be2343c4f545f1857e28641608a1b058628742f887df90ae1f5e1988acb062117c61628a1f057e28641d3895f073a0b0c50e8bcf039a285c50081c9025e08f40ae85f108ee2f92238c47117511d8e24587628f9f00ac3e2c079150d1efe07d8c3c8f1b000460947899646076c578478192ca1e044b843af875e25bc52283a714cd0ebe3c28969075e29023c3ca111406076c4ae478587520e944b145498a2e15223c0c3cf12d11dfe1a88cc28eef13e41de414982920b0415f83091a02134c0e0802689f709d427d476386c23352164c5a1023e0b22266c71507ef0a341fb414982921d8c060854d0b3213323b1c14908c21d8c3bb852f1abe134a3bbc43f0855023e046808f0e7506fe0df81508ec703042a645458a8a258239ac2110efa1ddc39a87490d1a1de404880b70a2e25c2215c45d19aa1332164c37908560b2227ac5a109e91cfe11d854c89ef08e40a844f3802a2d1223cc013168d052623c82b90b0213cc0a484f71ad2133223cc4f3029211e46b484d08c6b26244ee81d9135d1526145858c87b718d41ed44f389a60ae42bf41498e7e05242a484f308c6134c26682b9184d1d062d082850f9e296a39fc4f708f2)) (q (ReplayFast.packedGroup 6 0x31e3b486d5000e000c3d180ed01aa2ac44f682071521031605d85610f560314068812106f61a5407c80c10466031a07cc0c5017615843d580d102420dec34a84e10fd21cf427287a90b220f0a068c0c50daa02ec14c85650f4603442b087ab084e15440aa87a9018208343a9837b05121a540be873d04ca085c07c417d800e000c1358b0102f703a41274155818a1b5405d82990aca1e8c06885610f56109c2a881550ea60dec144821d0d2a05ec07c825704ca09a439e8b010d6903e62d1811f0af2190432585cf1902044c0cd805502fa03e20bdc5a3023e08cc11b873d0de609942bc86410c96173c6408113033e069402a87251aba1c2a0aac5610f56168c14c811f0422357c106822b0a1e163c2d98195042a08b4379873d0e4a1a54132828d033e315c675413d957e028c28541218422357c29285b3018f1ea4272873c818b1b5405d82990aca1e8c06885610f56031c090875309c2031409e40d1819a0344127826f0d6904f614484270aa204442e885d30c86186c2f5857908160aac02e8208824302ec36a80c70ea603142b087ab0aca0a640038003146e048439e87e904d607b4060824f0f5203a427180a70f35048651b8a170ac21eac11e84e50f5203042a5858f17da28d2063c5650f4615843d584270532047c23084570aa208446af820d0a4a163c2d98195042a1ea439e85050e4a1394132828d02aa2892062c28903e215943d185610f56109c003846107360a6408f8551018a031c0f98121027a1cf433b82650b1e05540ec84e90712282a0aac5a30af229c4325818519021c940cd8194827b11843f481ed018208cc118808b0a5a1ea434a86f31426050429d41218f56109c11e81c909c21eac2d1811f08c2115c0e682650a0a15e406086410c96173c6408115033605ec02a80f9857a18dc39240c7800e11842b2839b0ac208f422b8a27143e14b406080c703920734688850a818f280451287e9018d0316144823d040228040628c03144903162b287a30ac21eac213823d0aa213840e482650af219042ee85cf027a286a05dc46108ba0abc06280f901761eb410887530a261ea4090873d09f631ec2b4412184221d4c101820114021184003845d03861da40eb81d9029628942ed8a1f024232d42b341219402000c22e85730ac601740b28a1d1ad6127a061c7730a221dba05dc0f9018a030c157821106e60bfc05d81210a2e07141be84e102aa158c27c87570ea20fa41c28423069a183c1d8808b0122358c343434d8aa2186402e840882ab08441b982ff0242145c0e281cd06fa138414880c108c2115c22e85510ace142c3ae8bcd02aa0d3406587cd02161a1c35481770b8a30b21a6c4e1000e176c1a64155847a17442eb86430cae05dc09286a902aa12843d98759056a133a1a6c39d07f6145c14882110aa20ecc321838b069a0f341e58a4c876708440bb86a90146042c64f8146869b022c28b82910b42047c2a886510b7e04941a685fb086a1aa40518687044217fa1a6c4390e9a14d41a68114838b145c11e81c4824308441b982ff01821184003845d0ebe080410181210e8a1fa427d84fd0ace0e5c5e68146824328040608461000e11740e681d703b2052c51285db028e15341ac8bcd0b7202b43bb856681770314157821106e60bfc07c846108ba15a427d80bb0ebe1dcc0e1874481770314157821106e60bfc22e84610ae22f342b484fb018203e4061811f000e15442d082910a2e1d1c398824502420df427c83970a9a0ecc05d81250942065c1ee8055033606c408986e70b9e296a05dc6570bae02ec08843dd8006065c1ee801d087201a21eec457000610e42678069003612121d9c2110ea21cc4003810b0d0e02b4048878086fb03042a541218422117438b81530e0206ec25e8759034612940908a8a84eb09d40eb81d9139509d6420898481f3031407c837d04e90e1e00b8b3886fb0f546da427581f2031406182af042209d462a837305fe0d641ad810b00ba28ba1b9c5110a2a1d7a17fc7b90a2e1d6a13ac211000e28b413a83d302161d7c5c885110eb60f0c55d8d6281f3031415780f90f5a08443a9851304ea1ea40608d390a9909d651682071669089e04584e109f213f405187ab0e7a1ad410b82650bca05da087c81b120503e600b8ce0818b03141578284818b030c15780f9018a030c15780b903a103e607c80c3055e154408782271246090451382450ed21dcc3b383e90e6e194c30a801707b9090605e82450ed1089e157800701f2030c087800301ce089c3b480bd03a1089e0e181d1016202f434a873d0142358c4c741d18fb2289c17a87f2821f089c15781d116d203e422e84610ae209041fd80c317ee043a0e8c2af01f211742308571044e09041fd80c303a209d4087c38d0716004c007801707d222ec0874275855e001c230845d03a215a42b9800315ce2a840738601111e03ec67889a48483001c230839717ba001c230839716e60fec00b84c517a1089e22e84610ae2107c15781d104472a8400989fc83a309140e7c2110e8d04f6008811481f3030c157846108ba154407c813d0ad20bfc3af87530e6e194c32b8659186616ac2eb87470482042c2f8873104b20a442d0811f048a346c02a81cf042a08dc6258c8102fa246a0e7c5f10e62001c00180cb07fe028c3ad80e707da088c54681d90a71) (ReplayFast.packedGroup 6 0x5cc01b865f0d621bdc1c081ad071a1af42a886e300ae01cc2da8c330b9e0fcc2b0855f0dd21bd406a8ac487e727243e886fa84cf25e421f826687db0134230845d086e178a1f4c97d137626cc283896c87bb086c367866d00ae1c7a1eac955126220cc4a5433983121c7a133c7390672099c59441e38382133a01dc173109a00ec5d0888a811f078c04786a687970a840ca438d8886013213ac275172e3244576437f8e9a1c5c254875e86fb0314104825b90c207fc44c4259892e1e0a113c1ff044d063e3a3871702a61c0205dc00308ba063c23a408f83c6023c34240938a12024a026c37d01761184003845700061174223843d08920e3462a83250736159c14b8271049e036c15e81190336083429783cb05b2152c27d84f906e602bc6b181e3079a15ac0e081bb05c21cd4026833f03ea096c12c803906fd0f3622e84bb032e129c4e389a0879711741e584bb032e129c1d943cb800607040dd804d07960d0c01c43cb911e250444f43b396fa25045ef43b193c62ecc0eb8b2a81271184296809307621a6434286930d0e139c0f189b487630ec43ad87310ea2139c04889e4876302dc51385450cee023c35340938f521d4c3cd873d09ce024c4da438d88c2117421e84490ae1078e04981e30d250df61be80c101761184224852904210df606082b705760acc05d846108ba14b4223843d089215c416c824f0232064c63384cf094e22e45be43738e7a1cc410480c484b30964348434d8562205a01dc16510f500e601c803b0e090ce63ca846f0f250c3e00b823e85ff0a7443c42d985b20bfc3d442d986e61eb42898752855f0a743f842ab88de18f212cc6950d1a096433e403b807200ec3514039855e00e415542af8cb600f435742ab807619aa147c30d0e1900ee01d803f0cc109960b982650f2d0a0e249825d8d9609720d0c077035a068439441f58d4607d411f42658f561c4412c877a84bb1c3c248871084b719c4330866d0cd20966173823e848309140ad423186ae10942f7422797320f445d6417782ee10d4642421d8e2e02f436141cd839a230210dc21b0d86016c32e421b80be016433141d1943a0d4446041bf818211f40df417d828223f20a3c6e7017a1af2090ca270306234a062c14704362d7c1e88b72817705f417a8007018a02ec230800308ba11142c8843b0b2e16541cd893f038a01b4090814703a2086e1e983d516ad074610d8824824302ec2c88bb5000e118405d843b073611140be82f50242031410486c703a21d32104c201040e1a820e8c003017611142cb8595038a01b422e843b127e001c230839b02fa0bd409080c5172a08043a4871703a20b9c02f884f127105f609080c50176000c22e817d0bba11142c8843b0b2e165449f81c500da0824363874d0e2e017c5b581d1176a213c1ea89388413082405e86cf172a07fc101830f04370f445af4209828e1a943ec41d1888a1d3436380030b2e16540e2871700da017c0e6c185119d07160018195032e06cc034417d800e0ce2085c10b06f619e2090c0bb0b22084207cc6c301661a02068c0f901a2240a07cc18303122cf2063c0550312065c39240c58daa02ec07c80c70b2608343a980b9018903460c28920818b02ec06385930b1e03145018a17146a0614392887d02ca1c2a062c0c50ed20914062876908c2031c07c80bb0b260834296875303861cf427d87ab04be168c22e856f0b1e1b54141811f000e000c2a880d103e6048407386b5102210d40c28725032a0a3c0cd808b18fd048608f827303d207ac15e80a709c2066c3cd842d0b9903461fd89eb083a0e3450f40c781f203143b486d5023e02ec00380030aa208443a980d10f52031c2af87ab024205f40e1873d048a05540738273160207a40f5869501f6029c270821b0f360744216817304021734385815f140105f62a880c501a21ea405d80c70abe04845e6882e82431da43d5825f04221d4c36a846108ae02c434a83c31ac613840458121044e1e6c285842d157e15e435a8649019e31f2090c6d504221d4c05886950ed2001c00181ff0406070c1208aa10e7a2afc07340c784221d4c3b486d5000e000c3d180ed018e07140be40d184221d4c07c80c50ed21b5405d800700060484068855f0f4603b406381c581aa0cca068c53104221d4c3b4846108ae1eac0e2873d0a0a070c27280d0838b1eac36a82110ea602c434a85310ed211840038457000617c40d2879b0a06039c35a84e3019e0ccc55741218a6203e406287690daa02ec003800302fa157c0e28121034a039c2e486b482431eac298846108ae048439e41c584221d4c3b486d5000e000c0e1873d034a039c35a80cf02a90696230845704e607a463581ea82fb08443a987690daa001c00187a301da031c06a815593d608044fe40f98daa03143b4828301760acc15d82b701821ea407c869502aa1cf4114823106f61bcc0be889504ba096c35a870b05b205ba0bec19f03561c9429087a682ab03e434a80c10f52169415d82b30daa03143b48283017609640aa82110456143c2c786f3032a1c940cf8c5908da11bc26887a682ab073407c869501821ea406287690176118422b875306f614b40e180c70abe1eac090c50519b903e606087a9018a1da405d846108ae08b411987530a5a1cf40e180c70abe1eac28284e5146e034659f8207176d))))) (q (q (q (ReplayFast.packedGroup 6 0xf141a38311064e0b741ce838f07122672094c07308d20c5c4d181d908ce267c071899913420c0c17983471886062465f8bf3025222a44d8813b1a3d01ce0398417001e01cc20b80950fe901ce03981f1012a2b62039c40903e202540718b4508522a4c0418a19063e075c0e3886900e507c604a838d051207c404a831706e10a260f88095078e0a240098da08513025414481ff1a16072c18f8245083d0a2631d8245051107c60f8809501c614320f8c425095a07c416a8141061a0254216c01313dd0c36041831f17aa102216ac2d5085a10bc1868433063d0c3604a8083061a27ba219c3a911ed10be16a8465012a0c34522442d895a1092186c30d081110a63e9840883e310a4009809508a628ac4f78da101060c7c3c28d0b03b619ec1c481f109de291c1e28d8e8853109404a80e3002612b451e4425812a10944098479147d109604a80e3147a004c5a2441f8106021455b44178812025447980950fa60c5c46e8083063d102e0b28198881302541f6c38d16650f1e04a838d802628aa1b8c013078d0c7e04a831f132d0d5e0a08128863f004c4b1407383fe01ca186c095061a07fc56c830d03fe0c7c16a4333801a241218fc465012a36245a7430d861a025418f808319e233a44dc431f812a2fdc0098a92861b0254182c01315b10b5604a8a4300262d2a147c00d12590a265158c01078d09fe22880011af509e61978c93059a0e7417c880a84d310ec0db41b3835e06cc6914267823e173212fc25f04fd01d61b7807482ab0ccc0aa417784d205da063c4a1018d08c618186d2841f10a434141e3852204520e0c0830de106de26a848e835b0a2c16a41a188ca24620a7c0870c4904fe0b981b7027d02ee240853f11d62db2039c20316a1013e221852e809b075c47e4049801a285a00fc01f081601cc02a838d009a1174107817b029e078a00fc40b00e60154027801f00920e34026800308ba154421b844107da10b45f881970dc61bf4361871f0e520f74253872f060a0dd43e886550c0a132c24a846d08de1c743958acd0182148c27d81a080e7013421f804f00920e340268003017601cc220820f035a01b414a81c4835b065c37e84a702ca23f2039c0bb009e01241c6804d0006110410784091126133c37e86c300da1c7c39782b503360704148824f0cc603341bb81130baa16b4039803700ed02ee1c6804d0006117405d81ad086e11041078289029e2fc414a8acd036a0fcc0c941ad809a117421640bb809a11742168003071a06b40368191017612840268551096610dc1078409049e0af406680c1046106b6026845d041e10b40a7817b852a35d203bc1651009013e026845d02f2053c001838d02f2102c03680770092013422e804f086e11041f68bf104ce05ec253894502ca1c1c147870482f706b4204804908ae000c26782b5119605ec01d8bbb0211099e2b98003071a05e403683271726013a03bc179009a117403b814f887e313a03bc18900aa0124026800308ba060c21f843717e22d9413c83e500ba0eca00fc049071a0134001845d029e01dc0bc843f086e1104107806d17e208f447584a704ce0f7400f82f304f3069c0c18b6516b605941a8870684cf32e402741a78312099a01dc179009e00ec13c816d0e0a0cd419d892a80772514658803a80ef0134001845d00ee104c5f84077871a0c3436180490dfa053c0268551087e110438f872f052223ac39484a7034e0dd409286550b5a1814265846d063e10241a1803700ee198c0de804702a20acc0bd430d829e06c40ca8295041d053e026843f082e117426181b1041e102414a82bd029e3352154c2951a190a26026845d087e102420f817a846308c4366878b0a821f42118c2890462044c2ea85d70c1a195c092879906ae1ec2144c6cf0dae10941ab830d1636182a118c11f05520a4414487990f721ec43af8371046208b41fc869c885b10fc22084ba88471c04093873082f70e340268007000610dc0bd441f852a130a204c3ed04e2083a1f4c73909521c520bdc17b041d0e061f489da869b1b14398873b0d0a02c41d7431f892a1c7213cc189030a211a133c18315c5086e47788f1009e349c45f404f809e23f20f1c1e307b906b60d6820f809a118422e8437093506ee170833e83731c5439c805f0d89068600380af019606820d6c1ad04e20fb20d6c58107d90686047880882fb08041018a2280971b1c3a6805f0e2d01260b9804b00920114026846108ba10dc22081b90ae101d65ca80d10e3d012e1f681bb04f2012c358845d097e111425e404f830a23ba025c04d087e012c23683ed04f206ec1c6800300d2065c1ee8417094e243c490834d02e233cc15d81b70906083c4ab82010cca01d43ac404b87da09e4456834d07da09e40b9838d009a1184003800308ba105c027804b086e03a4401404f881221f41f681bb035a102c0b9838d004e008c20b84a70006019c01b804d078a118422b845d009e0c8421b8571063e033407d8c9b02fa17e41ef83030e7e0efc55f850904ce086c1ea417d870206842da85cf02fa1c7c3678057158905f6001806704362dac0be89528703000c0338663083e19b20d0c1a106ee0e043c9441f8cca04c410d8b6a882f1104026440b887e0132204c3ed03760e34026800308ba0d341f98d5d087e12fa1f9c36d00d106b61f682790376) (q (ReplayFast.packedGroup 6 0xc46b418d8186000c22e831f003e07bc142822f026611cc0c642858186081c18f801f03de0ca46528405070d08be0618207063e007c0f78aa7063a2e44202876a840f1184003800308ba2fc41cd418d888203440cb872f0e4e156438c40c3818610e40c68207063e007c0f78461000e10fc1cd84810ed60c741b4836701a2065c393418d840e2e3c66f818c840f030c23080071916007c210818d002e1092061c01f018610840c68425002e081a0c6c01f084207bc5548285031a1daa103c31f003e07bc21284810ed60c7462a83c507ca2ed41088757040e31b451840c381860c7c00f81ef045e0d3c1ab83d70ed6101c66f8aa6884b0c7c00f81ef194e2a421ebc00708c20e641ce801f17d60c721abc01f03de001c59b8b8f050a353c5178211174a081c3a3434f845e0c7c00f81ef0652329c00b8b368653005c5484285863e092c554422f8706030c18f801f03de0fec21d843d086e337c673839d045e2aa45c7824b0eca0d3c3b4422f873a030c18f801f03de08bc3d68769063a155463c87ab06ae0ca40db84f9050a084416c4357863e092c556422f863e0e740618479003e07bc2308007000608bc287852901820d5c2918309065a124c2d184250d921d8408f82e707d60f5c30a8cfd0625124e00f81ef0ee21dec173831c86af0c7c061801f03de06dc194832d09260d5c3b84493803e07bc18f832d01860d3c2ba8b96884b007c1abc34f06390cb63b287990aaa1e5a194c01f0af508be1ce831f003e07bc14283290eca1e642aa85170a221e5c3a68795045e0ffa194c0c3069e20ec59a883d06260b3c0098329065a0d5a1a7c2e7059d030e23c831f003e07bc230845d084a2a945c48b330eca329c210843b086e337c3b48b87069e0b9c5c6876109760c2423d80c30a522ed2247c0c504222ed410487568907007c54744818802101c555447988f21204241831f003e07bc6538a91002e34545534483863e007c0f78461000e2aa4125876b031a31cc37f89ad03da123c5d1448188f2007c2308007084210ec21b8c7317a6337c4e6839d0902120a247c1e10e65120e0f6801f03de0c7413a873289030c7c0f6801f03de269c1258253155e07845e0874488f3007c0f78a8f08f21d94210843719be1da41768aec88f30c7c00f81ef14fe329c5774475804a008c183815088df11742618074863f007c18f8b4288ab14a44de852e88a706240c28908841712841054451888e019a105c185041510ce00f86b6881f23a44a5435d881e2f2a18ec31d048a092c5cd431d954e091c56442db876a13641ca40df81be08f2027c449009d0a3e18e828f05b60d743f584331b720f1468a845113de003446e4451995e24d40068a48886700d4239431d851e0d742198db90916304418e443386ba10ca217c00d10bd0a3e147842f08e600bc1ae803505e60be416684510676225c19d8165125221b2228c33b10ed10ce1938cf8885f0d7424582f305f2103455c831c851f10bc1ae828f1a2a2902147c28f085f0f7c6dc44258496091c552428f8fd636e4147842508821d8a214c7c3019e1f8a209c1e10f110b6e1ae82db0916104c18e42db86ba0b6c1798303068910961ae856c834319140d0441f94522fe450e441787820b821fcc3f91a8910265a9840116910f662038cb2878f01cc30e43a3803e35a21c5c45708aa31721abc2e707d60f62144c03100d909fe016863e847b0b0c632412984622bfa071c449087603b206fc073067a321a04ac62d15b501ce039846702520d5c50683570252280c071812906ae36c404a80de81c7037c0458357025201cc234878701be04a407183570252366403940e3839208f41d48d13078e13c414485751661025604a881481bf0d5c09480e3000236ec4538a0701be283c23984ad1411037e1ab8073025236ec0718a07114e119c50684ad14022824409827f068e037c45f435786ae0e2c09480e315d90e2e071812907160e8a1e3c45303b60ea46858d9119dd0e3e1818cf487170e2c1e3838f06b609fa1e3c12900e611a40098ae514fa020c043897f15be076c60083a9192a08f41448ae8871f04a4039846915ba2c6454181ff0106342c4c3438b80e6119c0948469001a004c5728ae111de204c6958add078a0e2c66583e315cd0e2e09484ad11f504a61ab812901c62cd41ab812901c622aa1b8c1bd150d0d5e1188072863f004c51d40498092240a186c0130bcd0b76568891083e3110c2238c54831b06345d78407173906362018405174d04a6094818d06ae07c2094c31f061a04a4041808b0692216416e431f997e0632186c129010606340718cbf15290b7603981290106022c4bb830305e60d1c54b8d2b078a01cc16ac38919da0c420f8c07308ce07c40c68129010632fc54d41f1831a32fc0c6807308ce038c0098a4f12d607c4531418d80e611a4233818d16f2004c536418d80e611a407182d502522d740458085031a2dc416e8b670606307216ec07308d20b5451280e316ba204c25742d582820b545ea807308d2004c45142d580e60b54009830d06060b72186c07308d2038c52942dd80e611a417a82dd181a29da16ec3e314cd0b56009807308d2038c0008a53095a2974239881304fe29c4468834701bd0a2622984510c9a0e2a0f8cd2d19dd04a618b812900e6038c4cc800108e6266c1818d2b05e6) (ReplayFast.packedGroup 6 0x2a8a02fc00700061c2c38080bd0d81016600f81ef0eca0164001845d064a023c38c843718aa0fec003840d087610f42618cbb0d92017c0c6408f88ba000c02c8325087610dc00f81ef0ed2001c001845d00b20c9421e86c9023e18dc3588703032e128406184610ee606d42d082910e8e14bc05e85170a92289c509865902be07cc0b54059803e07bc3b28461000e000c08e86c900b210dc5e6843b0ed21dcc04781b50e8e14bc05e85171045023e02c801f087610dc5e68007000607bc08e86c90eca117438c84c31976017c6d1405983a2110402c801f03de1dac0038003023a1b242308773011e0a440cb8637189606d42508747024a1944611810d01960e640458c8f014a028c2be87330d5616f41074125803e07bc3b580c308c2001c092858d0aa6143c10085130ee2059c3b783ff07310746003811d08c20e6c086411d803e07bc3b280c308c20bb40a481f1088604743b4829d0e8e013c0ff8209104506d622e81970c6e312c4e884ba811f007c0f7876508ba1c642618cbb00be239c4a28ca712b10166047801f03de001c001845d04d20e0c176805904ee1d9436481b50ed610dc66f843b0ed21dcc05983ef03a21c64261805f106907460cb832909420f6c3a341b5803e07bc3b2800700060bb436481b50e32017c23083fb0736095418687470162074465388c8861b007c0f78765000e000c17686c90e32017c230839b08ba08442208d4f098632ec46f8ca7128909563b2871900be007c22e8915030a313c4ac41b587f6001c001801f03de0bb436483290e8e02c40e881b5073e28a20e8c0c3000e27cc0aa88bd06a2353c4f841b5803e07bc653830d14390166134808f00b2064c0da83290186007c122824715a623b455181ff0e9a0d4466f831c836b064c1fd82ed0186007c0038245048e2b4c4768aa303fe060c025871f0422353c1a8831c8327030c12280c3003e091c4ff405984d20bb418f894703a210dc3c886d700b219cc0c9805f0e4d064e22e81970326095458a4193989618dc061801f03de06d44e881930bea2c7464781ea83a3251c1348383011e030c00f8461000e11741cd8c55063a10ec19c81970c6e312c25084bb13a20d3c00781d0869f001c001878f17c61e6434883ef07b50ce622e84c3065a0d5419c432d803e091c53a431f84d2007c18f8cdf086e0cb418e40f981f21c92196c26905da023c061801f048a091c56988ed1546060c1a882070e3e0ca66af85e8863f09a4176808f01861184003845d07361e4434b86d701621d5c1088d5f0882353c2f484c30e4e017c12288de85db1184003843d08860e6a134c08f08ba04342218449023a0a7415084c3037a052400f81ef000e000c13b87690e8e1c6405b8183039904360a4801f084207bc0038003037a1dac3648269021a101c20288c2821b0bb42018951021a29aa176c949021a2982134c01f03de10843b581491b3e09a4142c01313e909a6200822f802627ca0dec1490186007c12282471b3d052600f8421018607bc0b3876b015b091425b408f8186007c0f784610006117419281491af210ec62a808f0a5e02b406287690ea609140aa40ad811e02b4001845d029235e4192843d0186081c0de408f815a000c22e81491af2001c192843d18aa10ec1fd832108c208446af85290bd203041ab84c3041a129c158818d07ba2b3c040833d061209a404741bd800611746bc8c55064a10ec1fd80c308c206f40bc81970c6e312c25d81b513a20d5c29782d9048227f20dec01f03de117426181bd030a1c7c38c831d06aa251a0dec0c3003e07bc0c68a75048e060c38c40ad800611740a48d79064a10f462a843b07f60c840618461005200940de8081067a011c11784bb032e129c0c68253015a14bc0258207040229ca056c007042208ac3ea820d04d20ac4047c3bd03d602b4047838084a7007c5bf8a9d16b62dbc6558a22845f000c22e8321004a0c940a48029037a020419e8d79087a315421d80c308c210ac23e852904220b641178b5116e6289c2838aa0845f084406187f3040f0dec0ff810b0f81063649e894b1952233a0a4c45d0006103419240c388ba0634061817902920344194843b098505260618179031a033e001870881231d9c04887328187063421b818d0872007c0f780c30ed21d94176818d179a0c7c6518aa681870c7c2308207045e0ca41a780c30a52084416c828481870c7c00f80c3036a0d5c06781490af6327429f8252819f315400f81ef019e0cb21abc47b09a5033e00f831d019e155424987aa819f1eb4173877c8187063400180c308ba0c8421e840d18aa0c7c23084bb032e071403482b105362b3c358852f04a6033c2aa8c890f69033e3d5875d0d721b740628209019e2ac2129c0c1063e001c27d83ff015e358c0478252869f007c117832918aa0c7438f82ed0e490ca621c818c850b092c558422f886e0632103c43b031b007c0f7818d0ed6120c061845d00060c7c0b2870d18521ebc2aa893f0f61063600f81ef063e030c22e8003064a0ca40c68179088a1dcc2a9877118521c0c651816514fd063619480c3040e11740018325063e007c0f78719031a101459c818503062eac1b2891c831b0ca400f81ef031a1da40618207050a08bc55583d113d90ca6061845d00060c7c24185590aae059449f801f0f7630a4389428588ba))) (q (q (ReplayFast.packedGroup 6 0xb640df854b1ace0d0403241158186018c21f844702d6007c21c8ad5000600fc00380e908c214bc012802905ea117460c804710d612f40df810d85b2034e5da8a26819f0184061c03f000e000c21c82fc811f007c032cc9d0505018e44e8061803e0acc15b825080b30fa43a2403f807e064c009803f018609140af403f807e01642cc806080b3023c03084610a5e110c00f81ef0ee6019438c808f08c2018429787470516143c01f84a100b2015406180070006117436483f300c616341f086571af2175c0a481ff0721023e030850f007e128402c80c3003e07bc0038003019e0a9c156808f0ede034c220877300ca1c642c681910ca616ac106822d045209dc39983f903b633aa047c061003e07bc292808f0ee5034e03084610a6214a42228061007e118429885290b36033c02c801f03de000c0f9820d00da08ac25986e903561db2067c01f03de033c3b98449003e07bc03080cf0ee600fc2cd820d000e000c00f81ef0d92018406787730a4a1dbc2d284410ed2143c01f84a100b201540618215045a08a4115827702c21ccc37480d3051a1c6425c84b30eca1db41ba82aa81a7047c08a85d30b9e170466d81d30bfd033e030850f007e128402c80c3003e07bc23080070006160c2d080650e320644047876f0a52110c364811f052216343298c330b56083410a822d0452336c13b873303aa33aa047c03f00b2007c0f780650e3206440f840658b0600fc02c845d02f20db42614061807e11740478c67011e00fc02c80c3003e07bc230800700c208443a38443087a07fc3b482f707360312030c01f03de023c02c80650eca0184333837700aa001c00180cf05fe2534157827701821ba43b781a91871033e00f81ef0e8e007c0f7808f08921dcc01f805908c2001c221843d0ed20bdc1cd851701732ed4062408f8186007c0f78461000e023c3b98441087617743b4821107361d1c06282011769023e00f81ef0172073c0038003003e07bc3648291007e128402c80550186080c28b851303c61da43b785d70182195c04783f300c610dc69881248173001c001801f03de1b24148803f0942016402a858d0cae175c0f1821101721d1a01fc1b7019e00fc00f81ef01a61da402c80c308c2001c086874703a21dcc28b81eb087a0e6c3b5815514f6101453441eb803e07bc0698769019e04343a38059036e07443b985170eca00fc00380030d920fdc0ad41d1803e000c224859f054601b20dbc0cf01a601642308003021a14bc224859d038a01b2086c05903e60742067c0d308c2033c086819f888a14ba086c01f03de033c3a380d30ed2016422287730a2e0d8c0528bb50291041e57381851659033e06981f301a61184067821103e22a22067c01f03de034c00380030d9200fc02c805504fa0ac415982b5053e0a6c08a87190b9e175c32b82110ee6168408f801f08c2143c544858d094a1db426881bf036e1ba40f5857d033e1ccc2de8a32807f007c0f780d30ed201640618461000e000c08681ff0e8e357c06781f302c20744116834708723084106876b05620a6c1b4871900ce207c0c2807907a205bc08388a117b61c0c355803f062107ce108846108920a7429481f1818208320e8c00303e201b2067c01f03de030c08681ff0e8e0164001845d03a20c9421e80cf03e30a6c0e241d186c60162086c01f03de034c3b48059021a1174099846100060d8c192840d087a10ec06780c5038a0a6c297410d803e07bc069876900b211840038003029230841cd843d019e1b240e280bd05361d1a069c01f03de11043b98443087e034c38c81c5056a1d9408684a3099e1db2086c01f03de034c38c843f0886071414d8747056611043b9800700061b2414884370ed611745f8805900aa030c0928ac10cae07fc2eb81e281a705e402c8443011f000c21f806c80b3016421f810d011e01642238361032e07440c980d301f1074602c810d06c2065c1ad80a5088e023c00f81ef02c21c640e681890306094a0deca19001e2312069c0c3003e09140694161800e000c0b0827682d70dec0858694821b016421f816b0292007c02c810d088a023c06181ef08c2111c19482070a5e064c6a98bb4821b05ac086814882d7029402c410d80b210fc00f81ef00b2023c086816b08c2001c61081bc82d7001c0018277087e111c0b0c76901661b22086c0590872007c0f781930e321dac0c188c9117a101c46a40d382c2057a047c0d3011e01641b0819681a7023c0698059021a05ac007815e82d7007c0f78719030606241b08a9c821b034c02c80c3003e07bc47688d9048e1c640c2836111cd023e0698059003e07bc21c808f0ed6043447088ed08020294471410d821a007c0f7808f0e3201640c180a50291023e00f80d3011d0586123818311d904360698059003e065c0868367063a005c0afc0c3003e12da086c19700b212d400f863703de1db4086805901a60d1c05281490622185a086c01f092215fc3b840d38186091402c801f03de000c22e843f0872111c05287690ed6034c355810d06c20c8c0cb8719023a0e143b380a3077e0cf4081411d8416103a086c01f03de030c122805908721dac0528149021a329c2028160821b01640528149003e07bc061824508721dac00789490806238a052c461000e322a02cc0c300b2091402c801f011f030c12388ed001e) (ReplayFast.packedGroup 6 0x168c342809308c202c421b843b0a5d02c628780390e72030401f801f000e000c05b8443050e03b4362874515aa02c426640b780721ce422e8003064a143c09184610e7a14bc05b8d430b3229641a58a6481a31cc43ae84e90ea1033e0608007019e0f0411a854a8123138404581ed0126030401c803f08c2001c001845d0962018c108820d18aa1494158829d0536039c076806d098604240678091072e041c23780d10dca03e41d78722820f00e422e84c309c2022c0f681db0d8a1cf402c868501660cb2067c03f08220f02049c0cf012608442308443089214a2049c0cf087a024a06ec73d09ca00f2049c0cf012600fc230811b08921be402b811e8127033c06e80a508c2001c22b85050892110c37c839b05b2047c1e08092819f03740528039007e007c230800708ae000c22e80cf01d203b456a806104de01b40d282510a0a0a64149852b098603dc01c845d0986000c036810701a2013408782010372069c0c48262821b091c59f409181221a2206ec03f0262043406e80cf886e10ec067410d821a00fc003800301da1124003803f021a000c07684610292110c2944149821a047e1088007007e000c076844305b2047c069410d807e04c407d80fd0072007c230800308ba036c070825115aa0ad414c829300da130c0b7852b01020f7410d810d021e249448981ff11a504c601f801f188a049402b88750532046c21b80ce824b00fc00380031201047616c8bb50239047e2308007087a0e6c009811d8072315400f80c516822e141238768822b29545af81ff1731043e083810f04060732086c03906fe1c040b1884c819f11842948211019d042e01f8007000610ec14c80ec809b00e4001806d0e620dfc025804c820f1cbc39585130e2d03de05e8039076601645da8b4115ce075c4d240cf88c21be40b5810c814b007c052857e818700e40dc80c303ae170c0c189a08187007c58b8b0b165e1dfc590404d809a22d205ec039007e000c22e8632815700e401f8003023201a2052c03f000e000c13d82711201019e149825080cb0ad415c825080af007c1358250807b007c5db824717d100e608a843f08c2067c02b803d007210fc00f800308ba111416c8439088e029406180c10ad62b5425e806507a6042c10e801d00ce0472032c039088a117421f805705b203042b580c3088e007c21c8ad5097a153405280cf007a01943ac875f0e2e12945328d39079e2942032c0c3088e007c21c8ad5014a145c39787b1026203145148a1f14460d6c1b4840108a5015e067803d007210fc00f845d00ae03042b580a50872111c22280c315aa12f4032801f000600fc00380e904de094415a8ad5021608746b18abf06b2041c493811113ce108a02bc43f088e03dc061801f0006111c01f8007087203a41378251056a018456a8057007a118422b80cb157e249c051850913ce02ac10e86770e2902ae067803d087e019409880bd00be2b9c09386c480af00f401c803f003e001c0018439088e029406181250eae03a456a86c700c20074077871700ce199408f8057070a253a049c03f003e1184003845701ca036c43a80ab0125049621f844701ef05ac03240cf807210fc07b86e7019e111416c8065088e00840b540f7888e03da088c227018903de01e8039087e111407b806505b2145c06786fa81ef05ac010814680cb1f6401c403d887e00f422287ac807b00e421f8753003e118422e85830a5e10e401e86f300ca0b64060856b088e030c3d38ad50e4a12f409884a51446080c59e4065807210fc01e86f3087211842c1852f0ea6007c00180f700ca030c2238ad50daa0074392867100ce04c402b891281ef1e8c01f801f000e000c075887512661cf413682710e161eac0938553166100f621c8461007210fc2c1852f007a033c16c802100c9033e06089d680cb1e8c23085830a5e1d4c00f80650ed215645dc8b8503fe29ea032c4610b0614bc3a9828b007e033400f80db02d62b5436a8a2702221c940c28d16807b00fc0038003088e03a201cc457087e019422280cf022a030c0928ca102be0b7c01c870b0872006c3388783007a000c22e816080733284230852f00360bd400380390ebe1e2c3be86750e260de41f5803d01ee0e6c1be40f7807e033407280e10dbe1aec05e87ed01ed00e665084610a5e006c17a803f0326145c0a480e10072096c447414988c2001c1cd81488327168422b82df007e0334001845d0e9219943a5870107d60de401e80f70d5203840b0c32310e1057e067812500ca08dc01f800708ae000c0658439088e03a405182e1068905260628517044e1fca092c065019e08dc01f80cb0872111c493411f8ea22af435440cf819e045603180c2819f047c08a80ce823f019400f8abf087221d40614115888a118421f852f00ca0bd401f800708ae000c6b1873f0786009c045848509c20fc46b388ff0872111c061892701d202044f380a306c60d0408a811f018a08243a4875f0ea21d2c16486c6823f1de43d6879b0daa0b243c1411581a6017c5da888f02c62b9a067c457090e019401f801f08c2001c00180270872111c06180e900c209bc0658251014603ec15a82e10a1202044f3857d06c60db41a084d10505019622280c300c600a4067843f007e007c2308007000614bc21c844701d205ac137811517fa0d8c650810901a6)) (q (ReplayFast.packedGroup 6 0x1a400d84871991011e01c803f003e112421d8ad5051100a60328061007200fc00f80b7023206fc144829515aa071425981e704a2038412b826d00c6128401f80250822046405e803918aa015405280cd08c2001c6b1852f011602bc2a58d1f077613841a2826503ea10d407a85c70b9616a461580470052034c05c825900bd00a601c8c5506e6085c01481e4808f00e43a687490b4e1d4a014c20304020342012c093012200a40df80b701260304014809100ca054423f80250072352c0df8059007e001c001845d055212fc029843701020c94221844100ea03a449384a704de011c62881e9104e01340be83b3016214fc26483b100cd014e014809301820244032815108fe014c01c8c55012600a40df80910526029a029c09100ca024c0608029004a020401c8c55037e117415484bf02a200fc00f8461000e115c001825100ae317c137810100a601f40728325073601d40dd80cf0a7e112415784a701ee05f41e683730d0e0234354407d8072117425f803f000e000c0748063087605ac25382431445019600f8064805301f401440b7807200fc00f800308ba04640758068814f024401c845d05320a5c14a84c3094e02dc225407d812602f404880c1014a00e401f801f08c2001c001845d0046029c2a6854f0bf202c4059830900fa03e415882b505320a4c14a808108de130c29784d1086e129c074892702ea07a4061821b1b2a256207cc01f08c2115c001825100ae0ae4137826d0a160204169805280fb024c06080a70a9a02cc0488039007e007c22e828900fa0a5456a819508763352053c093012200e401f801f08ba352c23d8307014e0464075c28900fa0a5456a8db70329029e049847b017a024402c80c1007200fc00f845d014e094415a8299052e0a4c14a80810976129c03a80b7124e07a4026817d076614fc05880cf07620d3205bc0bd00ea00e401f846107f610dc208818d0a5e05ac025869b0765029e00182b904de09b43e580808123024c06080a5007200fc003800308ba024419280ed0236046422484430166083462a854d016e00a423d80a6816f024c04880c1000e00fc00180ed0166153408c811b01d611fc0a68025057a03fc04040a78072117425d819708de129c1d9817d0e9a1a1c3ae875f0e8e1b9c3ac8717024608940d1825e812310f40498437018200e4230845d0122083405b843b0a5e12ec0df80a6816f00e40018091038a01b40498437007e0304106816b000e039c62a80a508c2115c05e843b082214bc2a5854d01a602dc285827303d224dc0c0803908de029400f834102e6188c0c782010a7a287205bc03f0126030410684610a5e00e40e28c55000601b4237816b000e039c02c80a5003e13f41b980b704fe03f41dd8341057a05cc0cd862301a20804343875d0ebe1b1c3a382210862155413340d1803e287c20f8a18816f0134100814b03ae2802048c03f012610dc001800701ce00e4060846105620ad40488069051206440ba829b054614bc05e84110a96153406880b7077601e408440b7814a00fc00f8007077e09fc05b40d1817a024c06080a5007e007c230800708ae142c0f48937030202de1a08623099e0972048c43b086e00e462a845d01220a6c0cb84bb012606fc06084610a5e029e2b5802881230ad41588003000e00fc07380590126030401c845d09860a9404883dd161e020407d804703d20c840dc846f099e129c1d884110422030c29f84f6812300e401f8091082a11ba048c2a50072117426182b504fa00fc066801f000e000c0488959048e1b243b981130bae195c345858c812300e422e84c30126129c0df810509a1016604980c1007200fc23080070006138404880cf0a9602c41de80a7038202cc02c80ed086e10ec2978d5f041a0a6c036808108e90166270801f00b2024c06080910a9602cc067803f014e311407e8039073a0384128829918de112a02cc09301820244270854b0166033c01f80a7188a03f40e080b1007217e405e801f000e000c02c80d101da2b54128806d056a0a6405b40d18126024427080c10a9602c406780a700b202cc01f81c1007217e405e8461000610dc21d852f1abe083414d806d016f11bc04081d907ba23e2059c03f08c202ca053c0a70fd20492058c03f000e1b8202cc09301221384060854b007e033c62280fd00b2118405880b38236013e106804e81631ccc34280a50e8600fc00f8007000603b4362843708761cf43a280b30aaa29aa02cc039007e007c003800308ba036c070825115aa08d414c806d0372130c02c894a8123024427080930182029400f80070c62339c0f680b10e8602dc2ba89de80cf07b401f801f01b609bc033834c816f13840f680a50e861cec1d285750182007c5cf89c08163024c67380c109c2001c3188091014a00e400f84570c6a02c405b898313260b842a5854f0bf202f423d8275130e06742008bfb131902de270801f19ce18d422b81d9136e26a41718327017a351c4d640b189c2007c31a8039000611741d2879f016207644db82d1064e0c8405b89ad08021e7205bc3fb09c2303c31a40b193c2007c4c9803900061174192879d0802261a048c4e10126029400f808b03da033c048879f0e76076c0f0857515f5024604984e10116033c67380a503da024406883ad07520eac209809319ce03042a580a50e86) (ReplayFast.packedGroup 6 0xf7c69c40818062020207ac013141103b600980ed01ea035c6678231140903d600b8ccf140d03b66678017160e025c09440eb810a002a074c141180a33340a9862a81cf026c5fe40e5895a00f2071c0170199038601880ae81bf004c52040dd85ee18bc52c401d89ae007206dc0171155034e18380ba81a3004c51740cf838e04d409640cd8026292a065c3b70425031e00988428187333c060c0170c59001e26f8419091a000461a8325000e10fc1ca40bd81ae281205cc033001502de041808080eb005c0368ccf091a04cc316406d999e004c0c54065801e2122003c4df08320194000800680cb106437f85f7088213aa02cc00f1b01015e4fe89f7197a27ea025c09709b2178201ec02500ae012c5518059007a29f41188a951a8e330c1a3835111b20cd42f98d9b10c900f602b89eb00c6015c01e805917922a6202cc02500ae016402fcd191525012e02b804b04620162025c05700962a4c0128065007f00fc549404b80ae2a6c01e8a7d004a012c54982bf08ce0e8c54e816500e9012e012805f009609e4012405f89b62a64036805e80eb17cc69d83270c9e0162031c0151529015e031805700ea0094059cd2b06060f14179834705a901d60318285007a015c03a80b180520f8c26e8c55088a115203ac67f00c5011e009800f008d018604b801e80af10b40128057007e34a40a1806080af00f403a8025007e09e402b40038006037a057c00319c902ae0018c5c814f000c62340a58006191a051c00308d502860018204813f000c415409380062fba048c0030499023e00187ee811b000c04f408b8006162a040c003188101f60018c688017000c00540778006118a036c16500d901d61428063004a00f4244842c80db14dc0d0402987be00a2029c00300a5011e00188bd17de214a01ec047007a29f45518d95152100f6667803c80cf0cc41e4406582862a52031c01700c3004c4f8405f953e35b44bb85e080b32a5400a89ea80af005c472405391b62fbc433404d82a604e2025cc09153d011e111805d004900fe68c8024807b004c4f4403b812e178201cc30307ca0bd200ec003003900a65e682da804b08bc54b40218a6615d40ec84ec803f1374356401d88ca176200dc0030479001e26f834506860ed4246893f09d5000e0128003000e1124452803a800f001c00e8461004200940018d630a5a006c01c845d09860b64065823301ed001e01280030036312c06540038036009401c845d0192000c0cb8637000e112415089cf0975001e00d80030c6e065c0128021003a029401c803f08c2115c22e803b0a5e112c25d841102f6049405080a30a160f0c08e4003817a008401c801d18aa006c01f8461000e000c22e8029003e03a421d84110a5e130c01e80c50f1e1c9435986d4807b0084230801d000600a401f8007003e03a421d852f007211742618411017a315400d846f07f6049403284cf094e0ecc0c682010095007e0128029024a02f4064808b004200e400e8c55003600fc066801f08c2001c22e80e5089202cc633839b126611bc12b803d0786138402380c500a6013402b8553084e05dc2bc86a90c8230cc0d640578072007462a800708c20e6c247404d8042006c052875d009a1cb2029c02100361d7c397804d840207fc0904047803a029401f80cd0f561ad43d687a30aa605da01ec0bd004200e400e8c5500360b641d980d306fe2ed408880c7122500a601280c9014a00fc2308457014203f4051850b0052036c22480b3087a0f0c08f4029805200ee01f801f000e000c085843b18c500a622b80a508c2142c00e8007072e00840128039007e14bc22583c301c20472010c01d003600940528039007e11840038457000611741168029036a130c1088063041a357c294829d1ac6039c13f80a1014602f4040850b07ba11540c08020805300f4012402180360d040b9807700761bf200ec01d08ae011c1708021000e00fc0128443000610dc076806101d2019462880bd08c2009c0a880290df2358464c892713ce0d040474047804a10dc2218007007e000c07680e900c22af2014c039003a0bcc4314021804a006c21b8443000e00fc00180ed00c201940408927019500760238025000e00fc2218003086e03b4032802100c203a41378b0100721174220801f15aa130c1e2801b014a118422b8abd003a0e6428583dd07ce161c5ff84d10051011e003803f004a110c001843701da0184074826f160200e422e8441003e2b54261806518a20f1400d80a508c2115c1f086f9157a007428583dd1aca0c1c23d8029894e0f5200dc039007e007c00380030036110c21b828915aa03b200dc02500360074055401b804a029401f8461000e115c001802900360304092811901da10ec02383c3027a358a023c039007e0a242308c4d0a5d006e0128461003614b4294803d845a271200dc029007a084416c801a807b00fc003800301c5006e052804700520094230845700361da43d4804d0be2140c3cd84e3007901363d4846108ae141406e401b807e00a401c8c55004a001c0018125023202ac0698175157e03b400d8411028e04442118c36808f00e462a87970f561dec3ae80530f6d00a60268029008d014e17385150229013601c803f00060464036404780ca00e414a83cb038900a601f8119007211740148047098612ec01284570006)))) (q (q (ReplayFast.packedGroup 6 0x23d2045c04715da2b6c0c280ed01c20904540407b808e007c03a8ada803f007c030c0470032025200fc04700c20c2c00f898516222c1c2008c95073a0e9c1d48afd161a11a41d0406792fe0e9c56c406180c2201c0a282470fca2fb44774061808e029c04e80610116131c03d8097048e26ac02a80ad105a019a03dcb27160601ec4c940ad80f62572030c04715da2c440308ada814f011c1188094813b00fc582408b860a2812033c2c3002623bc049886e80cb05a40cc405f82d2352202ec4d918e5015e043841b0dfd014e233830701a6105a025c46900ed011e00b8b0880770c2c01d403f8052007c0688029166e007e118803f0052007c023838d01ae270a023c03f0052007c160800b008e012c05380310ffa0192025c2c1007e00a400f800f0ffa014a023c2c100162a940188916807f08c401f8029008e012606b8b32808f0b0400f803d014e00a459987fd10fd00fe014801900ae2e2a014c231007600fc07a8028807f333c014c01f007600941608b4715ba025c053888502c600fc014812e807f0b04055803e808705dc021403b846200ec3fe803b0092003c02382c1012e002c01880a7018d011e160803b012e007c0238048807700ec024c04b00ce017c02e87fd0582025c05380490116224420080fe81170b041d182c119260e9c3fe888b10a20ff4055884680bb012402e82c1012e029c3fe888f0a3e224202ec2c1012e029c3fe805d111d012600c82c1012e029c024405f803e017a033c04b003e2a4c033808b132e0c5c56c408b858202ac482809d0582022c4408019081203c204ec3a307fa2d32042c1630331019e5a88019169201742048bc71431015e00f803d0ffa00641608097014e015c4258019085d015e04b80808097007c039804b01463464549888115b20e2c0b68cb7132d012e68c810080931ff4443403f8196242200fc231007e007c19b403f8ff6012401f8507003e2872024c01f168d00fe00f801916c60064461401f846212b468c801901be2d2200cc01f00320da4699403b999e0b5a014c09d15b9008610181c701e62d6200cc0f7003e0064147803b004228bc51c805d011e28ec1478a2f13da015c6038a2a804300ec00c80210026007c17b83c519ea0be41b58b41167600a459f81f908b2041a014c28f166e00a468c8b3280430064147803b0042015c0098b3315222cdc6038b428077006400f836b007600fc0248067009600c40428a7b048e056c0bc828900d611242a184d309810216100801f05ee0f1467a851d06060be444d81c7149229e427382ce8097007c17b83c5051e0e0c172804b01ba29ec4fe8a7704920f62033c0130091015e1c7801e8093007c047803b007e006414780ad009227ac50e8a2507b228a2024c01f02220124573403f89b2041c00c803b051e00fc014801f07060b94009805701ba291c53d8c0713f9015e1008c0d116100fe26c8029003e041c147803f1432346450e403f851e04445508b51170a2da42038c61007d012e1008c05048a015a024caa1177e00fe226888e8077008400cc231003e006401f8a171456023c51a89ed17da092c51d84df023600ec517403f803220a4009803f00322d045998b3b022a2cfc29980491686161428c80bf0a3500fe0098019003e2a445a08b33167600fc59f853300922d0c082851909322cda024c11b166e012406c89948093046c59b84df003e0214051806710fd00fe00c8b3301f2012c59b4019803e00fc00c8a2314e6023c60689f88033007c047803f003227f43fd8a268033006460689f701d227a200cc01f00aa0b944f5880d101e09140ad81cb1252061c0bf81f70392098400c8cda807f00fc07e8049095605f40098b7b16ee14cc44d8b7f083a0f145ac40fd822a0126255817d00262fdc54e403f822600fc07e80130232007c5c08aa10092113c4d28085014103f6009811d09be2e04550844f01fa269208ec0130406046c26f801f0706047414081c7153e009454d81db199625dc1e280a307362f14432411d85022a4a08dc01f00660d7c20c89d8807f045401f811901f2004c024cb8515422da41248af7080e012418a411980260446101828111362a8a01fc03f002604445a8403f802603e4140803e822b021c26c8cc68227023c00f411189be025c66340fd810a331a00fc01f01f30f7c50a40cb801a2872058cda9001e03f204ec1d71335007e00f8d9d001a28246678a1c80c3091c5f6401f803e333c6d3800f003d0126254855c804310cc1ef83c6803f044c01080490162007c04b8904809300841f1809d00c1008668c8049120a00a40108d1900922414089890d12262444299890311de24440ec891304222304065820303da04b43f3813b1ac6320a024c02100ba0034513402180420f8c02480f91a56241207cc04900420f8c030c00d1a562862024c061004303e40248a01142e28a45138d19143200a40108a248093046418d8111022a138426c83f107720f14024820316b200340e385311316342208cc31b022204546838c8e822b0124101800d038e23bc0eb88a882230124101800d022223ba089c46d01f10446674891081df03bc214410f83620dc2085c2b9036504260d58470817b02f46d840cb810a032a083c0870dd50416203857682030ccc50c40ff8a7a0c4a07ec00d140103ee1238cac81f303dc2f68a2081ef) (q (ReplayFast.packedGroup 6 0x17406b8097016a371c459407580ae01d404b80d880eb016c02b805500e300fc51e405b816e016a02bc047002e015a02ec0b9142d016e02b8a0080ab0154500805500af285c3e983170691015605b805700aa27bc04189631456286450281d700ea306c524405780aa01cc02b805b010e027c4ff405b81ae29ac03a805a80af015402b80bc80b727ac0438a1e80af035c4ad82cb17b1015602a805b01ae015c001809700ea22cc05a852714ad016e02a80731456286451e8075003228145248a410492300c52281bd026611641774057946200645164055802e285c3e98a00809f1f4c599404b96a6364c17d80268093006456d404580922ce2020c3470082055c037805b02f202140174023803203aa00fc01901a6338a003c301064e007c0038c13010e00f427f80230032038a00fc301000e012c245805d00ae02b4081804500320c641f08441088608442a881ef003e05cc02780db02e601c4187805480e305cc1fa81550fba1f6c2ac87e0809f15440f7816500aa2a44550897b13d5011623483b505b60b8c02783b508d2136416d83fb000e2734043807101ba009402280d080e30ed423482e308ee0b6a01dc051025d001e01d800700d3006404440078076001c079801901e1001e1da835d0f1a001c221843f19a5015607787c30f8e03543e440519332075c59a403b817e005c00c8ccf00ea2c1401d8aec809f0c640254007982611a41da800701bd0116124855a806f02e459a402d810600b40054027804e2dec6bb8b5d051e037401b8d19169d00de6bb8b5d004e2dec1818cf505b9009e6bb8b5d00a200dc5b88ae501ae013c06e801b111a058c013804f01ba00dc022404f806e2dc406b8d7716ba013c2018c71005e3184051888c809f013c5128015006a2d7400c800516e2035c028c231169d013e5128a9f009e0034017801516ba077c01f404f911a2e0c5728163021a0562022c0c716e100e65f08034806f00646bb8b5c804f0664017402388d22c7c5aa80190072161c5b18b69073a20c450e4005800a024a005c00b000b001408280f4800b04140178023004e2fd40c8800500f201a401b845f01fe013a01bc105058a0b0417583e7042203143aa8015166a080c5af4027804604141b680f680470b04161802706de008c15f80e8804f041401182c10586009c022802e804f001403c8bf500d20a8407e819480470414162845f0582001422d82c3004603240288079020e009c1a380690542065410682b9035e1efc2248443049e10f42b8852f02ce01fa013c10505d60b04161802701f20262013c10500460144083807900aa0324002803700d219bc1508195041a066c0d880270e9e01c4377846d04320e4c2db40f988720b0c1608105058a0bac223810b007a03e418a410b8012001448f40f9880602a600a8b5680a30b04161802f06de01160cb80450e4200440c48b5a808b01145aa835316b501161aa835116c9008e161802300f202c400482bf008a0cfc028404582ba011432280a880a3008c03c810517ca0b1416082bf01f1008e011800519f60142083c0050f8901fe06287a4804f0afc160807f0612009a07fc45f020e03fc37c4107847208ec5de4105999e011c160862c81ff08b41158bbc81ef00bc07ac2c101e100d60068013005f03dc482802f12120cbc18882cd068e0be417482f3120d00be07a803511b200bc42381691252240a07ac0f5120a03de6c28231120d03d616180f51216035c00540f5803203fa079c0191b0d02fe00c80be81d7005459a40e7802a03ca06ec03f01e9026600a8b54811303b45b04085806201aa01dc03b003b333c3164003943600745008089143a0a3c511800310ae03ec0428a2917c22302044c30b0111007650d8a01007e3654514828f1446006450f8a1901ae032c07b801d1a7218e45124089807e286a030c061007e032c044800303ba025c4828b4d0fca2d4a030c0dd01320414075805300c21f3a04cc0dd020e03fc03e809903020c1c07341078022102c5ad410581e20c5c45440dd81ba040607880ff9b0a241a07cc61f108a03c600880f080a304fc02840dd81120372074c079005603a407e80f881bb1f3c07c81af01b903e60ca82b102e2037619f8cd8811303e405080eb011203741b18bf481bb03e403c802b01fa065408b80dc80c303f40ca82b302a2018207ec2bb0362018207cc7cf014200ac03c80f9032a0a8406ec36300d102663e780f9032a0ac4159817102a2026406e40f9805606bc08782f1013302645de40eb80f200ac04780eb0f9e042c0ca82b11b5903de42b81fb144103ae16280ea81eb2c7c5aa40f3920e03c60068a1a81db005451440b9999e030c00c8af101620b0405b8aeb01ae02e401f80c281d311445fa40df86860b8a06ec02b1275036606b88ae81a7006406d409d813a00fa065c01b007d0076246801c818f035c05040c1802e016205bcccf016d02fe00b88cc816f08c4060404b858a136402540b59416006450340ad88d20ed460b40a782da0cec020409d806a02da04ac28f007d022e1a281fc80f702d43de4067847e056200fc047003d018603c8da4803f2c2c030807b007e007c03a808b15b22b7c0338097003636cc437408b846201ee023807b011626145838cff15f9022e4c28b0715fa0e9c06b8b05003636cc439407b808e01ec582808b07fa) (ReplayFast.packedGroup 5 0x4e00980dd006e2b6c00d8883007e0092009c059002600e406e401380720332007c00116ae03740168d0f1529003601c80b08003000400f4007802200ba001c021001d000600c8003000e2b6c00380030002004c006802f0032220c00b8025977e2a5200bc16300320b14055803a8027000400c80050055001e009800080070054000c0190002000c5258383002e1364003814f016a1f4c4f84007800e0064000800314a2292c24582c500ed005e00080030032294c5258383002e053c05a8cbf13e1005e0038019000629441c1843314ae364c05a4007800200640018a4b0072006c463806510b5000e0288005000200e4047885d004a09140ac8163008d000600082c700a6000a000c0170032280450c8007004e32fc007800113d5005e00b80038706000c66780b480a7006400a8017001e00143ef8a1880a30064007c00f1b0d012e002806c8093265c016888080030004070403f8002029201cc001014100160008004801301a4000800916ea012406e803916c2004401780e11b962a8a01ccaf3009200e45ba400996a6002401f80490fae037201fc049007e2d82004c009112101260768b6100020a3c5bf800911220284032802e801300d40044045800202ba01cc0dd001612b4551401b8002006a01ac001019500ae06080e6801f003c07840238ff602e2010c00100f9002e000808080132d840088009005600ba004c00b0003002401180d70002015c01c8b5100aa21a401a400180ae0004022802300aa2084013820301ae00e444d802109ae2d4a000c0570002008c06b8b4b007308c4004402180aa008c1e9804500e60e241ce80208013015c02d804515b61f4c18b832a8003015400a803903020e7418380490cfe015c022802307060154039800900022b6c025802703b220c45af83a300c2014c0b2817319d2023404d807a8097012401c867f00ae011402a8009012202ec6b38b5f00a23492024c67f00ae012402d8ada809319fc02b804500b636545b0403980aa005402b802301ae00e45a28049008a01745a8804b15b1017602b802301ae00e45a9804512f6015201cc0570046035c5a280550072015c01180d7007e2d12024c02300ae035c02a809509e5011605c8049008a2cea024c0550cfe005401b40458046012402280d715d5012602d805704622cd2022c05700b62cd4011838300ae0114039804901ba0a3c0b28b3d0bbe2222024c023070602cc022402380aa004c02e805500460054024402380ba018c011805480c70174043801900aa1f4c031405d80ae017404b82311691017602b80a900a9016e00a805480af004c02ac05700b60154038807500ae))) (q (q (ReplayFast.packedGroup 3 0x34ec2f9400f82ca0664017803306be18a40bc806b00de029a003c04f15250016002801701b900160018005000217f2002c003000e004400a802f000a215a003c003000e058c18583350fa60c44020803c800f1f5c59980451b962a4401880068007000c00c801d15b6058c0078b45003e004c1988b35048a0c440208a94803f000c033400f803a2b6c00780090006006407d8036801f00740078027003a2b6c00180191b1a00da007c551003a2b6c001801902c6138400789990c4e0c9c59a87d300862e4a007c037003a0c5c56d400380960004009830b16ae000c5a28cff001e266200cc883199e21ca00bc0390201) (ReplayFast.packedGroup 2 0x16011803c8007000c0078007000a0fb418b8997009200b402f8009011600a2001c0110462000a008c2e50009003e007800500220c5c009803510a1004e009809d0009004e00887d3001e219400d803c80230014007803510fd003e0b4800f067604bc166849d0256087c084400f867605a4002800f01ba)) (q (ReplayFast.packedGroup 1 0x40018005019e04dc0e1815a800f000c6668000800b02e4001c0030003000406180b10072000400580048003000400680dd15be02c4629800b01c9) (ReplayFast.packedGroup 0 0x1000a000c00380cf0012049c02681ca8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24599 : (runProg 6 (evenMask 217) (s24599,get4 s24599 0) p24599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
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
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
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
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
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
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h82 h83 h85 h89 h110 h111 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s24599 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z6155,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1375,(R (R (R Z7307 u75 75) u82 82) u83 83),Z1375,Z1375⟩,Z2312,Z3652⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z6961 u83 83),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1574 32),(R Z7402 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2675 u115 115),Z4066⟩,⟨⟨Z714,(R Z7094 u82 82),Z714,Z714⟩,⟨Z1847,(R Z7525 u82 82),Z1847,Z1847⟩,Z2991,Z4322⟩,⟨⟨(R u21 Z1159 21),(R (R Z7204 u82 82) u89 89),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2050 48),(R Z7630 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z3210 u110 110) u118 118) u128 128),Z4594⟩⟩,⟨⟨⟨(R u68 Z187 68),(R (R Z6349 u82 82) u83 83),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1425 32),(R (R Z7326 u75 75) u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R Z2346 u110 110),Z3760⟩,⟨⟨Z497,Z7018,Z497,Z497⟩,⟨(R u96 Z1606 96),(R Z7421 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2787,Z4126⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7124 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1920,(R Z7548 u82 82),Z1920,Z1920⟩,Z3028,Z4392⟩,⟨⟨(R u32 Z1209 32),(R Z7223 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2140,(R Z7708 u89 89),Z2140,Z2140⟩,(R u48 (R u32 Z3274 32) 48),Z4670⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z6884,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u21 Z1477 21),(R Z7355 u75 75),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u112 (R u111 Z2433 111) 112),Z3873⟩,⟨⟨(R Z586 u4 4),(R (R Z7055 u75 75) u83 83),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7455,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2838 u115 115),Z4196⟩,⟨⟨Z993,Z7143,Z993,Z993⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z7586 u83 83) u89 89),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3082,Z4454⟩,⟨⟨(R u96 Z1247 96),Z7256,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2185 u108 108) u110 110),Z7747,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3434,Z4996⟩⟩,⟨⟨⟨Z334,(R Z6930 u75 75),Z334,Z334⟩,⟨(R u32 Z1530 32),(R Z7376 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2519 113),Z3990⟩,⟨⟨Z654,Z7074,Z654,Z654⟩,⟨(R Z1762 u66 66),(R (R Z7495 u82 82) u83 83),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2946,Z4254⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),(R (R Z7177 u75 75) u89 89),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u111 Z2017 111),(R Z7604 u83 83),(R u111 Z2017 111),(R u111 Z2017 111)⟩,Z3135,Z4514⟩,⟨⟨Z1327,Z7280,Z1327,Z1327⟩,⟨(R u111 Z2227 111),Z7815,(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3543,Z5453⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1383,(R (R Z7312 u75 75) u82 82),Z1383,Z1383⟩,(R Z2316 u47 47),Z3680⟩,⟨⟨(R (R Z455 u75 75) u89 89),(R Z6965 u83 83),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1578 32),(R Z7407 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2718 113),Z4078⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z7099 u83 83),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7533 u82 82),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2996,Z4342⟩,⟨⟨(R u21 Z1164 21),(R Z7208 u82 82),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7689 u89 89),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3234 u47 47),Z4614⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R Z6361 u82 82),(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1440 96),(R (R Z7331 u75 75) u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2352 48),Z3764⟩,⟨⟨(R Z506 u66 66),(R Z7040 u83 83),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1631 32),(R Z7436 u89 89),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2807,Z4142⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z7128,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1925,(R Z7553 u82 82),Z1925,Z1925⟩,(R Z3046 u115 115),Z4406⟩,⟨⟨(R u32 Z1218 32),(R Z7238 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2146,(R Z7712 u89 89),Z2146,Z2146⟩,Z3331,Z4682⟩⟩,⟨⟨⟨Z289,(R Z6890 u89 89),Z289,Z289⟩,⟨Z1485,(R Z7361 u75 75),Z1485,Z1485⟩,(R u112 (R u111 Z2437 111) 112),Z3878⟩,⟨⟨(R u68 Z605 68),(R Z7060 u75 75),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1723,Z7460,Z1723,Z1723⟩,(R u54 Z2843 54),Z4210⟩,⟨⟨(R Z1014 u4 4),Z7151,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1978,(R Z7590 u83 83),Z1978,Z1978⟩,(R Z3100 u128 128),Z4474⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z7261,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2192,Z7769,Z2192,Z2192⟩,Z3452,Z5097⟩⟩,⟨⟨⟨(R Z348 u67 67),Z6936,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1535 32),(R Z7381 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2556 113),Z4010⟩,⟨⟨Z666,Z7079,Z666,Z666⟩,⟨(R u3 Z1772 3),(R (R Z7500 u82 82) u83 83),(R u3 Z1772 3),(R u3 Z1772 3)⟩,Z2965,Z4270⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),(R Z7181 u75 75),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u111 Z2021 111),(R Z7610 u83 83),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3153,Z4530⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R (R Z7293 u75 75) u82 82),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2243 48),Z7852,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3572,Z5603⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z6253 u75 75),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R Z7317 u75 75) u82 82),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,(R u111 Z2334 111),Z3708⟩,⟨⟨Z475,(R Z6970 u83 83),Z475,Z475⟩,⟨(R u32 Z1582 32),(R (R Z7412 u83 83) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u54 Z2748 54),Z4090⟩,⟨⟨(R Z747 u47 47),(R Z7104 u83 83),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7538 u82 82),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z3005,Z4362⟩,⟨⟨Z1194,(R Z7213 u82 82),Z1194,Z1194⟩,⟨Z2122,(R Z7698 u89 89),Z2122,Z2122⟩,(R u111 Z3249 111),Z4630⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6409 u83 83),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1450 96),(R (R Z7346 u75 75) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2362 48),Z3829⟩,⟨⟨Z518,Z7046,Z518,Z518⟩,⟨(R u96 Z1643 96),(R Z7442 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2821,Z4158⟩,⟨⟨Z941,Z7133,Z941,Z941⟩,⟨Z1931,(R Z7566 u82 82),Z1931,Z1931⟩,Z3052,Z4422⟩,⟨⟨(R u96 Z1232 96),(R Z7242 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2159,(R Z7719 u89 89),Z2159,Z2159⟩,Z3339,Z4706⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6904 u83 83),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7366 u75 75),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u113 Z2507 113),Z3882⟩,⟨⟨Z622,(R Z7065 u75 75),Z622,Z622⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7466,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R (R Z2891 u104 104) u128 128),Z4226⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z7157,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1990,(R Z7595 u83 83),Z1990,Z1990⟩,Z3105,Z4486⟩,⟨⟨Z1312,Z7265,Z1312,Z1312⟩,⟨Z2204,Z7780,Z2204,Z2204⟩,Z3462,Z5217⟩⟩,⟨⟨⟨(R Z374 u4 4),(R Z6949 u82 82),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1549 96),(R Z7392 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2647,Z4026⟩,⟨⟨Z676,(R (R Z7084 u82 82) u89 89),Z676,Z676⟩,⟨(R Z1812 u115 115),(R (R Z7515 u82 82) u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z4286⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z7186 u75 75),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2032 48),(R Z7615 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3157,Z4546⟩,⟨⟨Z1360,(R Z7298 u75 75),Z1360,Z1360⟩,(R u48 Z2253 48),Z3596,Z6101⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u4 4),(R Z6285 u75 75),(R (R u3 Z113 3) u4 4),(R (R u3 Z113 3) u4 4)⟩,⟨(R u32 Z1418 32),(R (R Z7322 u75 75) u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2338,Z3733⟩,⟨⟨Z486,(R Z6990 u89 89),Z486,Z486⟩,⟨(R u96 Z1602 96),(R Z7416 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z4110⟩,⟨⟨(R u111 Z765 111),(R Z7119 u89 89),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1905,(R Z7543 u82 82),Z1905,Z1905⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z4378⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z7218 u83 83),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2134,(R Z7703 u89 89),Z2134,Z2134⟩,(R u111 Z3254 111),Z4646⟩⟩,⟨⟨⟨Z261,(R Z6441 u83 83),Z261,Z261⟩,⟨(R u96 Z1457 96),(R (R Z7351 u75 75) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 (R u111 Z2429 111) 112),Z3860⟩,⟨⟨(R u3 Z529 3),Z7051,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1649 96),Z7449,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2833,Z4182⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z7138,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1937,(R (R Z7581 u83 83) u89 89),Z1937,Z1937⟩,Z3075,Z4438⟩,⟨⟨(R u96 Z1241 96),Z7251,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2172,(R Z7732 u89 89),Z2172,Z2172⟩,Z3395,Z4726⟩⟩,⟨⟨⟨Z309,(R (R Z6921 u75 75) u89 89),Z309,Z309⟩,⟨(R u32 Z1520 32),(R Z7370 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2515 113),Z3886⟩,⟨⟨Z645,(R Z7069 u83 83),Z645,Z645⟩,⟨Z1755,(R (R Z7491 u82 82) u83 83),Z1755,Z1755⟩,(R u113 Z2927 113),Z4238⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z7169,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z2002 u47 47),(R Z7599 u83 83),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3121,Z4498⟩,⟨⟨Z1316,Z7271,Z1316,Z1316⟩,⟨(R Z2211 u47 47),Z7797,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3467,Z5436⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z6953 u82 82),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1560 96),(R Z7396 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2665,Z4054⟩,⟨⟨Z697,(R Z7088 u82 82),Z697,Z697⟩,⟨Z1818,(R (R Z7520 u82 82) u89 89),Z1818,Z1818⟩,Z2984,Z4306⟩,⟨⟨Z1148,(R Z7191 u89 89),Z1148,Z1148⟩,⟨(R u48 Z2041 48),(R Z7620 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3181,Z4566⟩,⟨⟨Z1369,(R Z7303 u75 75),Z1369,Z1369⟩,(R u48 Z2261 48),Z3617,(R Z6119 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z6177 u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1376,(R (R (R Z7309 u75 75) u82 82) u89 89),Z1376,Z1376⟩,Z2313,Z3654⟩,⟨⟨(R u65 Z437 65),(R Z6962 u83 83),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1575 32),(R Z7403 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2676 u115 115),Z4068⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z7096 u83 83) u89 89),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u68 Z1848 68),(R Z7530 u82 82),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2993,Z4326⟩,⟨⟨(R u21 Z1160 21),(R Z7205 u82 82),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2083,(R Z7631 u83 83),Z2083,Z2083⟩,Z3211,Z4598⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R (R Z6351 u82 82) u83 83),(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1426 32),(R (R Z7328 u75 75) u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2349 48),Z3761⟩,⟨⟨Z498,(R Z7037 u75 75),Z498,Z498⟩,⟨(R u96 Z1607 96),(R Z7422 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2795,Z4130⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7125 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1922,(R Z7549 u82 82),Z1922,Z1922⟩,Z3031,Z4394⟩,⟨⟨(R u32 Z1210 32),(R Z7224 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2141,(R Z7709 u89 89),Z2141,Z2141⟩,(R u48 (R u32 Z3280 32) 48),Z4674⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R Z6885 u75 75),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u21 Z1480 21),(R Z7356 u75 75),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 (R u111 Z2434 111) 112),Z3874⟩,⟨⟨Z588,(R (R Z7057 u75 75) u89 89),Z588,Z588⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7457,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2839 u115 115),Z4198⟩,⟨⟨Z1002,Z7145,Z1002,Z1002⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z7587 u83 83) u89 89),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3087,Z4462⟩,⟨⟨Z1255,Z7257,Z1255,Z1255⟩,⟨(R (R Z2188 u108 108) u110 110),Z7748,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3437,Z5058⟩⟩,⟨⟨⟨Z336,(R Z6932 u82 82),Z336,Z336⟩,⟨(R u32 Z1531 32),(R Z7377 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R u113 Z2521 113) u115 115),Z3994⟩,⟨⟨Z657,Z7075,Z657,Z657⟩,⟨(R Z1763 u66 66),(R (R Z7497 u82 82) u83 83),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2958,Z4258⟩,⟨⟨(R u21 Z1101 21),(R Z7178 u75 75),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u111 Z2018 111),(R Z7605 u83 83),(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3141,Z4518⟩,⟨⟨Z1328,Z7287,Z1328,Z1328⟩,⟨Z2229,Z7816,Z2229,Z2229⟩,Z3564,Z5459⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6227,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1385,(R (R Z7313 u75 75) u82 82),Z1385,Z1385⟩,(R Z2319 u47 47),Z3682⟩,⟨⟨Z459,(R Z6967 u83 83),Z459,Z459⟩,⟨(R u32 Z1579 32),(R Z7408 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2719 113),Z4080⟩,⟨⟨Z724,(R Z7100 u83 83),Z724,Z724⟩,⟨Z1871,(R Z7535 u82 82),Z1871,Z1871⟩,Z2997,Z4346⟩,⟨⟨Z1167,(R Z7209 u82 82),Z1167,Z1167⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7690 u89 89),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3235 u47 47),Z4618⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6363 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1444 96),(R (R Z7343 u75 75) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2359 48),Z3826⟩,⟨⟨(R Z507 u66 66),(R Z7042 u89 89),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1632 32),(R Z7437 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z4146⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z7129,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u54 Z1927 54),(R Z7561 u82 82),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R Z3047 u115 115),Z4410⟩,⟨⟨(R u32 Z1219 32),(R Z7239 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2152,(R Z7714 u89 89),Z2152,Z2152⟩,Z3333,Z4686⟩⟩,⟨⟨⟨Z293,Z6894,Z293,Z293⟩,⟨(R u21 Z1486 21),(R Z7362 u75 75),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u111 Z2453 111),Z3879⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R Z7061 u75 75),(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z7461,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,Z2865,Z4212⟩,⟨⟨(R Z1015 u4 4),Z7154,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1980,(R Z7591 u83 83),Z1980,Z1980⟩,(R (R Z3101 u108 108) u128 128),Z4478⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z7262,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2197,Z7774,Z2197,Z2197⟩,Z3454,Z5116⟩⟩,⟨⟨⟨(R Z349 u67 67),Z6937,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1546 96),(R Z7382 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2574 u82 82) u118 118),Z4014⟩,⟨⟨Z669,Z7080,Z669,Z669⟩,⟨(R u3 Z1774 3),(R (R Z7512 u82 82) u89 89),(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z4278⟩,⟨⟨(R u54 Z1113 54),(R Z7182 u75 75),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2022,(R Z7611 u83 83),Z2022,Z2022⟩,Z3154,Z4534⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z7294 u75 75) u83 83),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2247 48),Z3575,Z5857⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z6255 u75 75),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R Z7318 u75 75) u82 82),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,(R u111 Z2335 111),Z3716⟩,⟨⟨Z478,(R Z6982 u89 89),Z478,Z478⟩,⟨(R u96 Z1599 96),(R Z7413 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u54 Z2749 54),Z4094⟩,⟨⟨(R Z748 u47 47),(R Z7105 u83 83),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7539 u82 82),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z3006,Z4366⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7214 u82 82),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2125,(R Z7699 u89 89),Z2125,Z2125⟩,Z3250,Z4634⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6415 u83 83),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1451 96),(R (R Z7347 u75 75) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2363 48),Z3830⟩,⟨⟨Z519,Z7047,Z519,Z519⟩,⟨(R u96 Z1644 96),(R Z7443 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2822,Z4162⟩,⟨⟨(R u3 Z942 3),Z7134,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u54 Z1932 54),(R (R Z7578 u83 83) u89 89),(R u54 Z1932 54),(R u54 Z1932 54)⟩,Z3054,Z4426⟩,⟨⟨(R u96 Z1235 96),(R Z7244 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2162,(R Z7727 u89 89),Z2162,Z2162⟩,Z3340,Z4714⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6917 u75 75),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7367 u75 75),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u113 Z2508 113),Z3883⟩,⟨⟨Z628,(R Z7066 u75 75),Z628,Z628⟩,⟨Z1749,Z7467,Z1749,Z1749⟩,(R (R (R Z2892 u104 104) u118 118) u128 128),Z4228⟩,⟨⟨(R u21 Z1044 21),Z7159,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1993,(R Z7596 u83 83),Z1993,Z1993⟩,Z3108,Z4490⟩,⟨⟨Z1313,Z7266,Z1313,Z1313⟩,⟨Z2205,Z7781,Z2205,Z2205⟩,Z3463,Z5236⟩⟩,⟨⟨⟨Z377,(R Z6950 u82 82),Z377,Z377⟩,⟨(R u96 Z1557 96),(R Z7393 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4030⟩,⟨⟨Z679,(R Z7085 u82 82),Z679,Z679⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7516 u82 82) u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2973,Z4290⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z7187 u75 75),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2035 48),(R Z7616 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3158,Z4550⟩,⟨⟨Z1362,(R Z7299 u75 75),Z1362,Z1362⟩,(R u48 Z2254 48),Z3614,Z6103⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),(R Z6293 u82 82),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1419 32),(R (R Z7323 u75 75) u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2339,Z3735⟩,⟨⟨Z489,Z6995,Z489,Z489⟩,⟨(R u96 Z1603 96),(R Z7417 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z4114⟩,⟨⟨(R u111 Z766 111),(R Z7120 u89 89),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1911,(R Z7544 u82 82),Z1911,Z1911⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z4382⟩,⟨⟨Z1201,(R Z7219 u83 83),Z1201,Z1201⟩,⟨Z2135,(R Z7704 u89 89),Z2135,Z2135⟩,Z3255,Z4650⟩⟩,⟨⟨⟨Z262,(R Z6497 u89 89),Z262,Z262⟩,⟨(R u96 Z1458 96),(R (R Z7352 u75 75) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 (R u111 Z2430 111) 112),Z3861⟩,⟨⟨(R u3 Z530 3),Z7052,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1652 96),Z7452,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2834 u115 115),Z4186⟩,⟨⟨Z989,Z7139,Z989,Z989⟩,⟨(R u54 Z1943 54),(R (R Z7582 u83 83) u89 89),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3077,Z4442⟩,⟨⟨(R u96 Z1242 96),Z7253,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2182,Z7734,Z2182,Z2182⟩,Z3397,Z4730⟩⟩,⟨⟨⟨Z310,(R Z6923 u75 75),Z310,Z310⟩,⟨(R u32 Z1521 32),(R Z7373 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2516 113),Z3978⟩,⟨⟨Z647,(R Z7071 u89 89),Z647,Z647⟩,⟨Z1759,(R (R Z7492 u82 82) u83 83),Z1759,Z1759⟩,(R u113 Z2930 113),Z4242⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z7173 u75 75),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u111 Z2014 111),(R Z7601 u83 83),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z4502⟩,⟨⟨Z1317,Z7274,Z1317,Z1317⟩,⟨(R Z2212 u47 47),Z7799,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3510,Z5443⟩⟩,⟨⟨⟨Z382,(R Z6955 u82 82),Z382,Z382⟩,⟨(R u96 Z1561 96),(R Z7397 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2671,Z4058⟩,⟨⟨Z702,(R Z7089 u82 82),Z702,Z702⟩,⟨Z1821,(R (R Z7521 u82 82) u89 89),Z1821,Z1821⟩,Z2985,Z4310⟩,⟨⟨(R u21 Z1149 21),Z7194,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2044 48),(R Z7627 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R (R Z3205 u110 110) u118 118) u128 128),Z4582⟩,⟨⟨Z1370,(R Z7304 u75 75),Z1370,Z1370⟩,Z2295,Z3618,(R Z6125 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z6183 u83 83),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1378,(R (R Z7310 u75 75) u82 82),Z1378,Z1378⟩,Z2314,Z3656⟩,⟨⟨(R u65 Z441 65),(R Z6963 u83 83),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1576 32),(R Z7404 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2677 u115 115),Z4070⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z7097 u83 83),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u68 Z1854 68),(R Z7531 u82 82),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2994,Z4334⟩,⟨⟨(R u21 Z1161 21),(R Z7206 u82 82),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2084,(R Z7632 u83 83),Z2084,Z2084⟩,Z3222,Z4602⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),(R (R Z6357 u82 82) u89 89),(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u32 Z1430 32),(R (R Z7329 u75 75) u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2350 48),Z3762⟩,⟨⟨Z501,Z7038,Z501,Z501⟩,⟨Z1624,(R Z7434 u89 89),Z1624,Z1624⟩,Z2796,Z4134⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7126 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1923,(R Z7550 u82 82),Z1923,Z1923⟩,Z3032,Z4398⟩,⟨⟨(R u32 Z1212 32),(R Z7225 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2144,(R Z7710 u89 89),Z2144,Z2144⟩,(R u48 (R u32 Z3283 32) 48),Z4676⟩⟩,⟨⟨⟨Z287,(R Z6887 u82 82),Z287,Z287⟩,⟨(R u21 Z1483 21),(R Z7359 u75 75),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 (R u111 Z2435 111) 112),Z3875⟩,⟨⟨(R Z590 u4 4),(R Z7058 u75 75),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7458,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2840,Z4202⟩,⟨⟨Z1004,Z7148,Z1004,Z1004⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z7588 u83 83),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3093,Z4466⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z7258,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2189,Z7753,Z2189,Z2189⟩,Z3439,Z5060⟩⟩,⟨⟨⟨Z346,(R Z6933 u83 83),Z346,Z346⟩,⟨(R u32 Z1532 32),(R Z7379 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2550 113),Z4002⟩,⟨⟨Z660,Z7076,Z660,Z660⟩,⟨Z1765,(R (R Z7498 u82 82) u83 83),Z1765,Z1765⟩,Z2959,Z4262⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),(R Z7179 u75 75),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z2019,(R Z7608 u83 83),Z2019,Z2019⟩,Z3147,Z4522⟩,⟨⟨Z1330,Z7290,Z1330,Z1330⟩,⟨(R u111 Z2232 111),Z7819,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3566,Z5495⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R Z6241 u75 75) u83 83),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R Z7314 u75 75) u82 82),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R u111 Z2332 111),Z3684⟩,⟨⟨Z471,(R Z6968 u83 83),Z471,Z471⟩,⟨(R u32 Z1580 32),(R Z7409 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2724 113),Z4082⟩,⟨⟨Z735,(R Z7101 u83 83),Z735,Z735⟩,⟨Z1873,(R Z7536 u82 82),Z1873,Z1873⟩,Z2998,Z4350⟩,⟨⟨Z1173,(R Z7211 u82 82),Z1173,Z1173⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7693 u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3236 u47 47),Z4622⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6377 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1445 96),(R (R Z7344 u75 75) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2360 48),Z3827⟩,⟨⟨(R Z509 u66 66),Z7043,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1636 32),(R Z7438 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z4150⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z7130,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1929,(R Z7562 u82 82),Z1929,Z1929⟩,(R Z3049 u115 115),Z4414⟩,⟨⟨(R u32 Z1221 32),(R Z7240 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2155,(R Z7716 u89 89),Z2155,Z2155⟩,Z3335,Z4690⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6897,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1489,(R Z7363 u75 75),Z1489,Z1489⟩,(R u48 Z2463 48),Z3880⟩,⟨⟨Z618,(R Z7062 u75 75),Z618,Z618⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z7462,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R (R (R Z2887 u104 104) u118 118) u128 128),Z4218⟩,⟨⟨(R u68 Z1034 68),Z7155,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1987,(R Z7593 u83 83),Z1987,Z1987⟩,(R (R Z3103 u108 108) u128 128),Z4482⟩,⟨⟨Z1307,Z7263,Z1307,Z1307⟩,⟨Z2199,Z7775,Z2199,Z2199⟩,Z3456,Z5122⟩⟩,⟨⟨⟨(R Z352 u67 67),Z6939,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1547 96),(R Z7385 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2628,Z4018⟩,⟨⟨Z670,Z7081,Z670,Z670⟩,⟨(R u3 Z1783 3),(R (R Z7513 u82 82) u89 89),(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z4282⟩,⟨⟨(R u54 Z1114 54),(R Z7184 u75 75),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u111 Z2023 111),(R Z7612 u83 83),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3155,Z4538⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R (R Z7296 u75 75) u89 89),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u48 Z2248 48),Z3589,(R Z6039 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z6281 u75 75),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1413,(R (R Z7319 u75 75) u82 82),Z1413,Z1413⟩,(R u111 Z2336 111),Z3719⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z6983 u89 89),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1600 96),(R Z7414 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u54 Z2750 54),Z4098⟩,⟨⟨(R Z749 u47 47),(R Z7106 u83 83),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7540 u82 82),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z3009,Z4370⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z7216 u83 83) u89 89),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2130,(R Z7701 u89 89),Z2130,Z2130⟩,(R u111 Z3251 111),Z4638⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6421 u83 83),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1452 96),(R (R Z7349 u75 75) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2364 48),Z3831⟩,⟨⟨(R u3 Z520 3),Z7049,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1645 96),Z7445,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2823,Z4166⟩,⟨⟨(R u3 Z944 3),Z7136,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u54 Z1934 54),(R (R Z7579 u83 83) u89 89),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3060,Z4430⟩,⟨⟨(R u96 Z1236 96),(R Z7245 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2170,(R Z7728 u89 89),Z2170,Z2170⟩,Z3392,Z4718⟩⟩,⟨⟨⟨Z300,(R (R Z6918 u75 75) u82 82),Z300,Z300⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7368 u75 75),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u113 Z2509 113),Z3884⟩,⟨⟨Z634,(R Z7067 u75 75),Z634,Z634⟩,⟨Z1750,Z7488,Z1750,Z1750⟩,(R u113 Z2921 113),Z4230⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z7167,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1996,(R Z7597 u83 83),Z1996,Z1996⟩,Z3109,Z4492⟩,⟨⟨Z1314,Z7269,Z1314,Z1314⟩,⟨Z2209,Z7791,Z2209,Z2209⟩,Z3464,Z5242⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z6951 u82 82),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1558 96),(R Z7394 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4046⟩,⟨⟨Z694,(R Z7086 u82 82),Z694,Z694⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7518 u82 82) u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2978,Z4294⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7188 u82 82),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2038 48),(R Z7617 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u54 Z3163 54),Z4558⟩,⟨⟨Z1363,(R Z7300 u75 75),Z1363,Z1363⟩,(R u48 Z2255 48),Z3615,(R Z6113 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z6313,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1420 32),(R (R Z7324 u75 75) u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2340,Z3758⟩,⟨⟨Z491,Z6997,Z491,Z491⟩,⟨(R u96 Z1604 96),(R Z7419 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z4118⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R Z7121 u89 89),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨Z1918,(R Z7545 u82 82),Z1918,Z1918⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z4386⟩,⟨⟨(R u32 Z1203 32),(R Z7220 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2136,(R Z7705 u89 89),Z2136,Z2136⟩,(R u111 Z3256 111),Z4654⟩⟩,⟨⟨⟨Z263,(R Z6499 u89 89),Z263,Z263⟩,⟨Z1466,(R Z7353 u75 75),Z1466,Z1466⟩,(R u112 (R u111 Z2431 111) 112),Z3862⟩,⟨⟨Z531,(R Z7053 u75 75),Z531,Z531⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7453,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R Z2835 u115 115),Z4190⟩,⟨⟨Z990,Z7141,Z990,Z990⟩,⟨Z1957,(R (R Z7584 u83 83) u89 89),Z1957,Z1957⟩,Z3078,Z4446⟩,⟨⟨(R u96 Z1244 96),Z7254,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7737,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3432,Z4953⟩⟩,⟨⟨⟨(R u3 Z319 3),(R Z6924 u75 75),(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u32 Z1522 32),(R Z7374 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2517 113),Z3982⟩,⟨⟨Z648,Z7072,Z648,Z648⟩,⟨(R Z1760 u66 66),(R (R Z7493 u82 82) u83 83),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u113 Z2933 113),Z4246⟩,⟨⟨Z1095,(R (R Z7174 u75 75) u82 82),Z1095,Z1095⟩,⟨Z2015,(R Z7602 u83 83),Z2015,Z2015⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z4506⟩,⟨⟨Z1321,Z7275,Z1321,Z1321⟩,⟨(R Z2214 u47 47),Z7801,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3515,Z5449⟩⟩,⟨⟨⟨(R u68 Z385 68),(R Z6958 u82 82),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1572,(R (R Z7398 u82 82) u83 83),Z1572,Z1572⟩,Z2672,Z4062⟩,⟨⟨Z703,(R Z7091 u82 82),Z703,Z703⟩,⟨(R Z1840 u4 4),(R Z7522 u82 82),(R Z1840 u4 4),(R Z1840 u4 4)⟩,Z2988,Z4314⟩,⟨⟨(R u21 Z1151 21),Z7198,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2047 48),(R Z7628 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3206 u118 118) u128 128),Z4586⟩,⟨⟨Z1372,(R Z7305 u75 75),Z1372,Z1372⟩,Z2300,Z3619,(R Z6127 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z6201,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1380,(R (R Z7311 u75 75) u82 82),Z1380,Z1380⟩,Z2315,Z3660⟩,⟨⟨(R u65 Z450 65),(R Z6964 u83 83),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1577 32),(R Z7405 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2678 u115 115),Z4074⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z7098 u83 83),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u68 Z1860 68),(R Z7532 u82 82),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2995,Z4338⟩,⟨⟨(R u21 Z1163 21),(R Z7207 u82 82),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7688 u89 89),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3229,Z4606⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),(R (R Z6359 u82 82) u89 89),(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1432 32),(R (R Z7330 u75 75) u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2351 48),Z3763⟩,⟨⟨Z504,(R Z7039 u82 82),Z504,Z504⟩,⟨(R u32 Z1629 32),(R Z7435 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2797,Z4138⟩,⟨⟨Z894,(R Z7127 u89 89),Z894,Z894⟩,⟨Z1924,(R Z7551 u82 82),Z1924,Z1924⟩,Z3035,Z4402⟩,⟨⟨(R u32 Z1216 32),(R Z7226 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2145,(R Z7711 u89 89),Z2145,Z2145⟩,(R u48 (R u32 Z3284 32) 48),Z4678⟩⟩,⟨⟨⟨Z288,(R Z6888 u83 83),Z288,Z288⟩,⟨(R u21 Z1484 21),(R Z7360 u75 75),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 (R u111 Z2436 111) 112),Z3876⟩,⟨⟨(R Z591 u4 4),(R Z7059 u75 75),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1712,Z7459,Z1712,Z1712⟩,(R u54 Z2841 54),Z4206⟩,⟨⟨(R Z1010 u4 4),Z7149,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1977,(R Z7589 u83 83),Z1977,Z1977⟩,(R (R Z3099 u108 108) u128 128),Z4470⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z7259,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2191,Z7755,Z2191,Z2191⟩,Z3451,Z5091⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6935 u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1533 32),(R Z7380 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2551 113),Z4006⟩,⟨⟨Z665,Z7078,Z665,Z665⟩,⟨Z1770,(R (R Z7499 u82 82) u83 83),Z1770,Z1770⟩,Z2962,Z4266⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),(R Z7180 u75 75),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u111 Z2020 111),(R Z7609 u83 83),(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3152,Z4526⟩,⟨⟨Z1333,Z7291,Z1333,Z1333⟩,⟨(R (R Z2239 u75 75) u108 108),Z7837,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3569,Z5595⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R Z6243 u75 75) u83 83),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z7316 u75 75) u82 82),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u111 Z2333 111),Z3707⟩,⟨⟨Z472,(R Z6969 u83 83),Z472,Z472⟩,⟨(R u32 Z1581 32),(R Z7410 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2731 u85 85) u118 118),Z4086⟩,⟨⟨(R Z746 u47 47),(R Z7103 u83 83),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7537 u82 82),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z2999,Z4354⟩,⟨⟨Z1184,(R Z7212 u82 82),Z1184,Z1184⟩,⟨Z2113,(R Z7697 u89 89),Z2113,Z2113⟩,Z3248,Z4626⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6405 u83 83) u89 89),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1446 96),(R (R Z7345 u75 75) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2361 48),Z3828⟩,⟨⟨(R Z510 u66 66),Z7044,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1642 32),(R Z7441 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z4154⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z7131,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u54 Z1930 54),(R Z7563 u82 82),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R Z3051 u115 115),Z4418⟩,⟨⟨(R u96 Z1229 96),(R Z7241 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2156,(R Z7717 u89 89),Z2156,Z2156⟩,Z3337,Z4702⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6901 u75 75),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7364 u75 75),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 (R Z2471 u47 47) 48),Z3881⟩,⟨⟨Z621,(R Z7064 u75 75),Z621,Z621⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7465,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4222⟩,⟨⟨(R u68 Z1035 68),Z7156,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1989,(R Z7594 u83 83),Z1989,Z1989⟩,(R (R Z3104 u108 108) u128 128),Z4484⟩,⟨⟨Z1309,Z7264,Z1309,Z1309⟩,⟨Z2203,Z7776,Z2203,Z2203⟩,Z3460,Z5211⟩⟩,⟨⟨⟨Z353,(R (R Z6946 u82 82) u83 83),Z353,Z353⟩,⟨(R u96 Z1548 96),(R Z7386 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2646,Z4020⟩,⟨⟨Z671,(R (R Z7082 u82 82) u83 83),Z671,Z671⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z7514 u82 82) u89 89),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z4284⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7185 u75 75),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2026 u104 104),(R Z7614 u83 83),(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z3156,Z4542⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R Z7297 u75 75),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u48 Z2249 48),Z3591,(R Z6045 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z6283 u75 75),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1414 32),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u111 Z2337 111),Z3722⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z6985 u89 89),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1601 96),(R Z7415 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u54 Z2754 54),Z4102⟩,⟨⟨Z764,(R Z7118 u89 89),Z764,Z764⟩,⟨Z1899,(R Z7542 u82 82),Z1899,Z1899⟩,Z3018,Z4374⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7217 u83 83),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2133,(R Z7702 u89 89),Z2133,Z2133⟩,(R u111 Z3253 111),Z4642⟩⟩,⟨⟨⟨Z247,(R Z6433 u83 83),Z247,Z247⟩,⟨(R u96 Z1456 96),(R (R Z7350 u75 75) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 (R u111 Z2428 111) 112),Z3832⟩,⟨⟨Z522,Z7050,Z522,Z522⟩,⟨(R u96 Z1648 96),Z7446,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2827,Z4170⟩,⟨⟨(R u3 Z953 3),Z7137,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u54 Z1936 54),(R (R Z7580 u83 83) u89 89),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3061,Z4434⟩,⟨⟨(R u96 Z1238 96),(R Z7247 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2171,(R Z7730 u89 89),Z2171,Z2171⟩,Z3394,Z4722⟩⟩,⟨⟨⟨Z308,(R (R Z6919 u75 75) u83 83),Z308,Z308⟩,⟨Z1519,(R Z7369 u75 75),Z1519,Z1519⟩,(R u113 Z2510 113),Z3885⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z7068 u82 82),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1752,(R (R (R Z7490 u82 82) u83 83) u89 89),Z1752,Z1752⟩,(R u113 Z2924 113),Z4234⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z7168,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z2001 u47 47),(R Z7598 u83 83),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3115,Z4494⟩,⟨⟨Z1315,Z7270,Z1315,Z1315⟩,⟨(R Z2210 u47 47),Z7792,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3465,Z5432⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z6952 u82 82),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1559 96),(R Z7395 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4050⟩,⟨⟨Z695,(R Z7087 u82 82),Z695,Z695⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7519 u82 82) u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2983,Z4298⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z7189 u83 83),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2039 48),(R Z7619 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u54 Z3167 54),Z4562⟩,⟨⟨Z1364,(R Z7301 u75 75),Z1364,Z1364⟩,(R u48 Z2260 48),Z3616,(R Z6115 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z6315,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1424 32),(R (R Z7325 u75 75) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2341,Z3759⟩,⟨⟨Z495,Z7014,Z495,Z495⟩,⟨(R u96 Z1605 96),(R Z7420 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z4122⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7122 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1919,(R Z7546 u82 82),Z1919,Z1919⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z4390⟩,⟨⟨(R u32 Z1206 32),(R Z7221 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2138,(R Z7706 u89 89),Z2138,Z2138⟩,(R Z3259 u128 128),Z4666⟩⟩,⟨⟨⟨Z267,(R Z6525 u89 89),Z267,Z267⟩,⟨(R u21 Z1471 21),(R Z7354 u75 75),(R u21 Z1471 21),(R u21 Z1471 21)⟩,(R u112 (R u111 Z2432 111) 112),Z3863⟩,⟨⟨(R u3 Z532 3),(R (R Z7054 u75 75) u82 82),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7454,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2836 u115 115),Z4194⟩,⟨⟨Z991,Z7142,Z991,Z991⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z7585 u83 83) u89 89),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3080,Z4450⟩,⟨⟨(R u96 Z1245 96),Z7255,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2184 u108 108) u110 110),Z7741,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,Z3433,Z4962⟩⟩,⟨⟨⟨Z320,(R Z6925 u75 75),Z320,Z320⟩,⟨(R u32 Z1523 32),(R Z7375 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2518 113),Z3986⟩,⟨⟨Z651,Z7073,Z651,Z651⟩,⟨(R Z1761 u66 66),(R (R Z7494 u82 82) u83 83),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u113 Z2936 113),Z4250⟩,⟨⟨(R u21 Z1096 21),(R (R Z7175 u75 75) u83 83),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2016,(R Z7603 u83 83),Z2016,Z2016⟩,Z3134,Z4510⟩,⟨⟨Z1325,Z7277,Z1325,Z1325⟩,⟨(R u111 Z2226 111),Z7813,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3536,Z5450⟩⟩,⟨⟨⟨(R u68 Z391 68),(R (R Z6960 u83 83) u89 89),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1573 32),(R (R Z7400 u82 82) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2674,Z4064⟩,⟨⟨Z705,(R Z7092 u82 82),Z705,Z705⟩,⟨(R Z1843 u4 4),(R Z7524 u82 82),(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z2989,Z4318⟩,⟨⟨(R u21 Z1152 21),(R (R Z7202 u82 82) u83 83),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2048 48),(R Z7629 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128),Z4590⟩,⟨⟨Z1374,(R Z7306 u75 75),Z1374,Z1374⟩,Z2304,Z3620,Z6153⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24599 ok24599)
