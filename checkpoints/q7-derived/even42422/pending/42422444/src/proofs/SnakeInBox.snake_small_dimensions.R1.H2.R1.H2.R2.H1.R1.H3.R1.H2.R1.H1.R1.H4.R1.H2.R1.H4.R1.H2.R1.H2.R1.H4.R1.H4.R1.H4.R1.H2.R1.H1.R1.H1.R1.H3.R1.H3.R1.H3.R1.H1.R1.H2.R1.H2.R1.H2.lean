import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s23312 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 7379472334386467536924) (lf 1138821) (lf 1138821)) (node (lf 1396180759832100919) (lf 134151224066056) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 134704738771141) (lf 1044913185855258638) (lf 134704738771141) (lf 134704738771141)) (lf 69827377979483)) (node (node (lf 927837191354310794) (lf 9372026945722454507560) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8523341855) (lf 141303619682354) (lf 8523341855) (lf 8523341855)) (node (lf 16846151899) (lf 8560235087493820203028) (lf 16846151899) (lf 16846151899)) (lf 3522833)) (node (node (lf 10537312397) (lf 9297978767246163886132) (lf 10537312397) (lf 10537312397)) (node (lf 57729796874311) (lf 882783596853706760) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105553) (lf 1107996566926999602) (lf 2105553) (lf 2105553)) (lf 3383707)) (node (node (lf 103915460010125) (lf 9150512912042392404040) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 1126030756914511880) (lf 131405666967751) (lf 131405666967751)) (lf 16443662547) (lf 9372026932528314974224))) (node (node (node (lf 2751668233) (lf 9372080982320913285148) (lf 2751668233) (lf 2751668233)) (node (lf 8120639513) (lf 738668406630522894) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 9002902898769591320590) (lf 119311441748167) (lf 119311441748167)) (lf 1135045111048782010)) (node (node (lf 46732801155093) (lf 7379535393577343860780) (lf 46732801155093) (lf 46732801155093)) (node (lf 466977) (lf 1157536168196784198) (lf 466977) (lf 466977)) (node (lf 14832853205) (lf 7453367401470543560740) (lf 14832853205) (lf 14832853205)) (lf 3424565)) (node (node (lf 12819095695) (lf 9371873829932193398836) (lf 12819095695) (lf 12819095695)) (node (lf 1044953874296258756) (lf 1107966880112607240) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803241) (lf 9076689904751377694788) (lf 136905372803241) (lf 136905372803241)) (lf 927848737299611694)) (node (node (lf 1071961176731410574) (lf 9298239990318203011150) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465229) (lf 909804095509250060) (lf 5436465229) (lf 5436465229)) (lf 139104664576181) (lf 7600842268271616311320))) (node (node (node (lf 42334217805837) (lf 7527055300772736909352) (lf 42334217805837) (lf 42334217805837)) (node (lf 16845873339) (lf 738678859507204116) (lf 16845873339) (lf 16845873339)) (node (lf 5973401673) (lf 738671706104954900) (lf 5973401673) (lf 5973401673)) (lf 2089087)) (node (node (lf 954862087519248516) (lf 9371900847131911159852) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2105505) (lf 1107996566926999585) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 9002920925262728740900) (lf 6376054815) (lf 6376054815)) (lf 3473749)) (node (node (lf 95119098552453) (lf 7896044233139708969014) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921925) (lf 127550328553480) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554572898476) (lf 8560235114981610897478) (lf 138554572898476) (lf 138554572898476)) (lf 7822122127965194256400)) (node (node (lf 16174686377) (lf 9150666044325327929434) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 8781559983183671934988) (lf 14027399313) (lf 14027399313)) (lf 69277219209270) (lf 7822239225953552613400))) (node (node (node (lf 7527046286980976582794) (lf 8043681228427855724584) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12685107357) (lf 945846087204503585) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 1125981278890770452) (lf 16711885001) (lf 16711885001)) (lf 1056895)) (node (node (lf 10671595659) (lf 9150512897748741242926) (lf 10671595659) (lf 10671595659)) (node (lf 954875284611965122) (lf 1157560360539963508) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 761889) (lf 1044942872669356082) (lf 761889) (lf 761889)) (lf 3457393)) (node (node (lf 12416524453) (lf 9372062982216054931510) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 1071965570347876360) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436039342) (lf 9224416987425234813010) (lf 131957436039342) (lf 131957436039342)) (lf 7822230214356251344912)) (node (node (lf 93091568025198314593337364) (lf 141297176444936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 9002677718788222386190) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950943288) (lf 9371873814539030609944)))) (node (node (node (node (lf 10000375941) (lf 9371720694350722990108) (lf 10000375941) (lf 10000375941)) (node (lf 16577454263) (lf 141304022384648) (lf 16577454263) (lf 16577454263)) (node (lf 121510330671253) (lf 7305793436785970806798) (lf 121510330671253) (lf 121510330671253)) (lf 68177976049722)) (node (node (lf 26939175854089) (lf 7379508371979579588652) (lf 26939175854089) (lf 26939175854089)) (node (lf 17114325179) (lf 1157533969039278148) (lf 17114325179) (lf 17114325179)) (node (lf 16846119115) (lf 9003056024455457079316) (lf 16846119115) (lf 16846119115)) (lf 3473689)) (node (node (lf 14832345229) (lf 9297996781644673400884) (lf 14832345229) (lf 14832345229)) (node (lf 57729259970569) (lf 1044913185854963720) (lf 57729259970569) (lf 57729259970569)) (node (lf 1982658) (lf 1098993765584617522) (lf 1982658) (lf 1982658)) (lf 3539327)) (node (node (lf 846773498580074636) (lf 9298113886230101524552) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113813078204559) (lf 7453124193896525578252) (lf 113813078204559) (lf 113813078204559)) (lf 1126035163149394130) (lf 9297861658262689251352))) (node (node (node (lf 40134926016521) (lf 8855220868584682405918) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622839) (lf 1157532865903755278) (lf 16711622839) (lf 16711622839)) (node (lf 14564384967) (lf 8560199055398266290190) (lf 14564384967) (lf 14564384967)) (lf 114852675792889672658288700)) (node (node (lf 99516339658901) (lf 7822320301741961707564) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564849) (lf 1157552660871446598) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 9002893903664964468772) (lf 14832804045) (lf 14832804045)) (lf 3408193)) (node (node (lf 270361) (lf 9371900851529957670964) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 891802890870751240) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549880488) (lf 9002920942854914785348) (lf 136355549880488) (lf 136355549880488)) (lf 1144024269602144328)) (node (node (lf 3288702993) (lf 8043744303011894837332) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 1098955282677383180) (lf 5436448841) (lf 5436448841)) (lf 1135043461982863572) (lf 6715425574329711493144))) (node (node (node (lf 112710479093899) (lf 7527082322370501181480) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094124085) (lf 891801246838079508) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 7748371182666264117268) (lf 8120901717) (lf 8120901717)) (lf 140204578889967)) (node (node (lf 14429905055) (lf 9298140892434703007788) (lf 14429905055) (lf 14429905055)) (node (lf 1663171) (lf 1071972170840522834) (lf 1663171) (lf 1663171)) (node (lf 14967070935) (lf 8781596025174830497828) (lf 14967070935) (lf 14967070935)) (lf 3359067)) (node (node (lf 94569275629700) (lf 7896107283534492270646) (lf 94569275629700) (lf 94569275629700)) (node (lf 114912724082885) (lf 137447141163016) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 8781695123058330501190) (lf 69826572574767) (lf 69826572574767)) (lf 8855148803294062952464)) (node (node (lf 31889461510195) (lf 9372063014101892137072) (lf 31889461510195) (lf 31889461510195)) (node (lf 5772050515) (lf 9002956940865608237068) (lf 5772050515) (lf 5772050515)) (lf 140204444672183) (lf 9371765728147973521432))) (node (node (node (lf 25840603766799) (lf 7896125290236420390952) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 1157559255659610148) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278219) (lf 9224254823753788719124) (lf 51133398278219) (lf 51133398278219)) (lf 2105599)) (node (node (lf 14698373277) (lf 8043735274921919152174) (lf 14698373277) (lf 14698373277)) (node (lf 1630279) (lf 738667307118723080) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 1126007667169984562) (lf 1827037) (lf 1827037)) (lf 3408249)) (node (node (lf 128105521160357) (lf 7896125300132025040954) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 945866977925742600) (lf 1695823) (lf 1695823)) (lf 13577380161132323209296) (lf 7600959357463881646096)) (node (node (lf 103915996881045) (lf 107762944606216) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 7231862345302922264590) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905775554793) (lf 9371900836136794882072)))) (node (node (node (node (lf 13221666949) (lf 7822338307344378200092) (lf 13221666949) (lf 13221666949)) (node (lf 3825655861) (lf 88520081686540) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406036) (lf 8781532962685419290638) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139105067229403)) (node (node (lf 97316511015053) (lf 8043591158634331406380) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819226783) (lf 1044942876494856260) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 882795691481907236) (lf 6241869901) (lf 6241869901)) (lf 3440925)) (node (node (lf 1288081174635479071) (lf 8043681235024925491252) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 128106595147973) (lf 1125977980355592200) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 1108013059601662002) (lf 62129453998121) (lf 62129453998121)) (lf 900827138327379996)) (node (node (lf 7449468943) (lf 9372026963314640552008) (lf 7449468943) (lf 7449468943)) (node (lf 122609439662223) (lf 666609714020384780) (lf 122609439662223) (lf 122609439662223)) (lf 66528305913909) (lf 6715371531134182948888))) (node (node (node (lf 13624254603) (lf 9150485867354883948574) (lf 13624254603) (lf 13624254603)) (node (lf 12416524441) (lf 1157536164438687758) (lf 12416524441) (lf 12416524441)) (node (lf 14430134471) (lf 9002956941965119864846) (lf 14430134471) (lf 14430134471)) (lf 139105067245789)) (node (node (lf 117110136316053) (lf 7822338316140471222316) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548465) (lf 1157560357452955718) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 7748524313849688014884) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 1319065) (lf 9298140896832749518900) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 1071946878649925640) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621220008) (lf 9002956971651933814852) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 1144050657881211000)) (node (node (lf 11879702701) (lf 9371927890719907987540) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 9224254819355742208012) (lf 14027448525) (lf 14027448525)) (lf 1135043461982617780) (lf 7822230218754297856024))) (node (node (node (lf 112711552868493) (lf 7379517376979811090472) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094074925) (lf 1157540562887917588) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 882786895388885012) (lf 8120901657) (lf 8120901657)) (lf 140204578824383)) (node (node (lf 117659959279768) (lf 7896017207143898185774) (lf 117659959279768) (lf 117659959279768)) (node (lf 46184589230149) (lf 1157555961688080488) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967038159) (lf 8781695104366632828964) (lf 14967038159) (lf 14967038159)) (lf 3440993)) (node (node (lf 12215238824) (lf 9371864823832450269238) (lf 12215238824) (lf 12215238824)) (node (lf 13758980293) (lf 1044942872669356040) (lf 13758980293) (lf 13758980293)) (node (lf 61580100878382) (lf 9224471024023693590598) (lf 61580100878382) (lf 61580100878382)) (lf 9371702673355143708688)) (node (node (lf 1482805) (lf 141302814277665) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 9224443970540092112908) (lf 133605361377491) (lf 133605361377491)) (lf 1144050661371822262) (lf 9371783742546483036184))) (node (node (node (lf 96217938927759) (lf 9150512894450206359592) (lf 96217938927759) (lf 96217938927759)) (node (lf 9298010295745849426076) (lf 108862456250418) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12765696389844770185290) (lf 8781541973183208931348) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3416479)) (node (node (lf 102265185861770) (lf 9150566940944269787182) (lf 102265185861770) (lf 102265185861770)) (node (lf 118211393167559) (lf 945832893064773640) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 1071965570347876402) (lf 1826977) (lf 1826977)) (lf 3506553)) (node (node (lf 475180) (lf 9298113878533520130106) (lf 475180) (lf 475180)) (node (lf 43435743043599) (lf 1126010965704917000) (lf 43435743043599) (lf 43435743043599)) (lf 16175194345) (lf 9150512881256066826256)) (node (node (lf 846777897163456660) (lf 111061479538696) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307530437) (lf 8560027918612425900046) (lf 119311307530437) (lf 119311307530437)) (lf 136905641238713) (lf 9298140881439586730008)))) (node (node (node (node (lf 581641) (lf 9371900838335818137628) (lf 581641) (lf 581641)) (node (lf 3825639449) (lf 1098966829160628236) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 7453376396575170412558) (lf 1761367) (lf 1761367)) (lf 138005018534075)) (node (node (lf 936845490254913676) (lf 7527091331768779194412) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 516153) (lf 1098986072023400516) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 1071946878650040356) (lf 8389369941) (lf 8389369941)) (lf 3359007)) (node (node (lf 1826975) (lf 9371864822732938641460) (lf 1826975) (lf 1826975)) (node (lf 128107668906181) (lf 891794094777597960) (lf 128107668906181) (lf 128107668906181)) (node (lf 61579698176040) (lf 7748524331441874059332) (lf 61579698176040) (lf 61579698176040)) (lf 1135014318951071772)) (node (node (lf 131403519221903) (lf 9372081008709192351820) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 7305649320498383061004) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 65978550091828) (lf 6715389545532692463640))) (node (node (node (lf 1155085) (lf 9372080983420424912926) (lf 1155085) (lf 1155085)) (node (lf 4094124083) (lf 1157555955648282638) (lf 4094124083) (lf 4094124083)) (node (lf 16577650887) (lf 9003056021156922195982) (lf 16577650887) (lf 16577650887)) (lf 16980549853)) (node (node (lf 117110136283269) (lf 9371873825534146887724) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515681) (lf 1157552661139882058) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 9224263839749136498724) (lf 8523604059) (lf 8523604059)) (lf 3359055)) (node (node (lf 2953117733) (lf 9372080995515052818484) (lf 2953117733) (lf 2953117733)) (node (lf 927853687049044106) (lf 107756703334408) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980222125) (lf 8781560015069509140550) (lf 16980222125) (lf 16980222125)) (lf 6420151563962208682000)) (node (node (lf 11879686313) (lf 9298140915524447191126) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 9002902897670079692812) (lf 14027432137) (lf 14027432137)) (lf 69826975031351) (lf 9371756720948718764056))) (node (node (node (lf 112711552966797) (lf 9371783751342576058408) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107757) (lf 1157559254585868308) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 1044916484390141972) (lf 14564384921) (lf 14564384921)) (lf 9445881521099733975230)) (node (node (lf 84628054252200188107194376) (lf 8855337970971087274030) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117111747322053) (lf 1157559260625666158) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 9224443983734231646244) (lf 14966972575) (lf 14966972575)) (lf 3539297)) (node (node (lf 1384489) (lf 9371909859828724056118) (lf 1384489) (lf 1384489)) (node (lf 13758980237) (lf 1126007667169984520) (lf 13758980237) (lf 13758980237)) (node (lf 132507191861423) (lf 9224317903835385970762) (lf 132507191861423) (lf 132507191861423)) (lf 8855220860888101011472)) (node (node (lf 64324987412517) (lf 78067540279304) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954113218) (lf 7305577264003856629774) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2039929) (lf 9298059816646293913624))) (node (node (node (lf 783713206245908618) (lf 9371900844932887904296) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228309023) (lf 127554154201138) (lf 4228309023) (lf 4228309023)) (node (lf 16846135515) (lf 8781559987581718446100) (lf 16846135515) (lf 16846135515)) (lf 3547567)) (node (node (lf 119859250970762) (lf 9372080992216517935150) (lf 119859250970762) (lf 119859250970762)) (node (lf 1646665) (lf 1125976880843948040) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 945866977925742642) (lf 1810593) (lf 1810593)) (lf 3441021)) (node (node (lf 3020201997) (lf 9371927876426256826426) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929465414) (lf 1126015363751493640) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16175145137) (lf 9298113855443775946768)) (node (node (lf 1098981675319459988) (lf 115457378631688) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 121510330785941) (lf 882783596854001678) (lf 121510330785941) (lf 121510330785941)) (lf 9445854497302812229816) (lf 9372080980121890029592))))) (node (node (node (node (node (lf 1597573) (lf 7527046286976412385308) (lf 1597573) (lf 1597573)) (node (lf 1515703) (lf 141303619682312) (lf 1515703) (lf 1515703)) (node (lf 119311307415701) (lf 1098956382189010958) (lf 119311307415701) (lf 119311307415701)) (lf 69827377979451)) (node (node (lf 9346855575561) (lf 9372062974519473537064) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325111) (lf 135247849472033) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 8781596016378737475604) (lf 138003407855819) (lf 138003407855819)) (lf 3375385)) (node (node (lf 12684861589) (lf 9371765743541136310324) (lf 12684861589) (lf 12684861589)) (node (lf 57729259986953) (lf 891790796242665480) (lf 57729259986953) (lf 57729259986953)) (node (lf 1712289) (lf 1126010965704917042) (lf 1712289) (lf 1712289)) (lf 3441023)) (node (node (lf 12684992677) (lf 9371873840927309676616) (lf 12684992677) (lf 12684992677)) (node (lf 114912858267791) (lf 1108019656671526920) (lf 114912858267791) (lf 114912858267791)) (lf 16846348531) (lf 9372062961325334003728))) (node (node (node (lf 4899282953) (lf 7379481342685233922078) (lf 4899282953) (lf 4899282953)) (node (lf 12416639157) (lf 738668412871671822) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 9076689875064563744782) (lf 135804250415315) (lf 135804250415315)) (lf 1144052310303523002)) (node (node (lf 46732801187861) (lf 7527109346167288709164) (lf 46732801187861) (lf 46732801187861)) (node (lf 96718788214909369626001440) (lf 945864778902454305) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 7748515306650433257508) (lf 14832853197) (lf 14832853197)) (lf 3522871)) (node (node (lf 14966841503) (lf 7896161325630509187124) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874766045382) (lf 1125981278890524680) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 132506789159081) (lf 9224263857341322543172) (lf 132506789159081) (lf 132506789159081)) (lf 1144021519950659638)) (node (node (lf 3288719405) (lf 9372026966613175435342) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 945832893065084940) (lf 5436465225) (lf 5436465225)) (lf 134706483601589) (lf 7895990173451506008088))) (node (node (node (lf 41784394874893) (lf 8855220874082240544808) (lf 41784394874893) (lf 41784394874893)) (node (lf 16845889723) (lf 88520618557460) (lf 16845889723) (lf 16845889723)) (node (lf 8120901719) (lf 7231862348601457147924) (lf 8120901719) (lf 8120901719)) (lf 69827243729007)) (node (node (lf 12282224793) (lf 8043744281021662281772) (lf 12282224793) (lf 12282224793)) (node (lf 9445588753034933305504) (lf 1107996567665557578) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 9076707901557701165092) (lf 8523604047) (lf 8523604047)) (lf 3490133)) (node (node (lf 99517145063557) (lf 8043618185729653817398) (lf 99517145063557) (lf 99517145063557)) (node (lf 42336231399437) (lf 130849266089992) (lf 42336231399437) (lf 42336231399437)) (node (lf 16913105068) (lf 9002956972751445442630) (lf 16913105068) (lf 16913105068)) (lf 9371648630159615164432)) (node (node (lf 16174686353) (lf 9298239996915272777818) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 9002920912068589207564) (lf 16174948497) (lf 16174948497)) (lf 136905775538391) (lf 7896026202248525037592))) (node (node (node (lf 7527046286980775231620) (lf 9371846801737359360040) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16980091067) (lf 1157552658589745188) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 7305793440084505690132) (lf 14564270233) (lf 14564270233)) (lf 1056893)) (node (node (lf 12550660253) (lf 9298086850338686091310) (lf 12550660253) (lf 12550660253)) (node (lf 918844288368394372) (lf 1157562559563251828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 729169) (lf 1071964470836232242) (lf 729169) (lf 729169)) (lf 3482023)) (node (node (lf 15637749925) (lf 9372080996614564446262) (lf 15637749925) (lf 15637749925)) (node (lf 13758931085) (lf 1098987168514752520) (lf 13758931085) (lf 13758931085)) (node (lf 1144046262788145326) (lf 9003083080138081812562) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 8043591143241168617488)) (node (node (lf 93091568025198314593222676) (lf 90162369667080) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 9076464695083194810382) (lf 46734814781461) (lf 46734814781461)) (lf 113643749955258445950812216) (lf 7896161310237346398232)))) (node (node (node (node (lf 11074117765) (lf 9297969746852769595420) (lf 11074117765) (lf 11074117765)) (node (lf 16577454263) (lf 1157506477490077708) (lf 16577454263) (lf 16577454263)) (node (lf 134704470204565) (lf 7453367389375915655182) (lf 134704470204565) (lf 134704470204565)) (lf 69277487677498)) (node (node (lf 44531361898505) (lf 7527082324569524437036) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292335) (lf 1157536168062566468) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675210) (lf 9224416953340374351892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490073)) (node (node (lf 14832607389) (lf 9371783757939645825076) (lf 14832607389) (lf 14832607389)) (node (lf 99135754527527676485861384) (lf 1071934784021839880) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 1108000964973576242) (lf 1908841) (lf 1908841)) (lf 963877532305375248)) (node (node (lf 1433647) (lf 9371900862525073948744) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 7748272099076415275020) (lf 122609439694991) (lf 122609439694991)) (lf 2007157) (lf 9371648634557661675544))) (node (node (node (lf 40134926082057) (lf 9150368773764572102686) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416622761) (lf 891801246435426318) (lf 12416622761) (lf 12416622761)) (node (lf 16577667287) (lf 9002920913168100835342) (lf 16577667287) (lf 16577667287)) (lf 14020102025499227422780)) (node (node (lf 117108525703317) (lf 7896107278036934131756) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564833) (lf 1157555959406379078) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 9076680879959936892964) (lf 16980353237) (lf 16980353237)) (lf 3440961)) (node (node (lf 270353) (lf 8043744285419708792884) (lf 270353) (lf 270353)) (node (lf 5235114059) (lf 909817289648668680) (lf 5235114059) (lf 5235114059)) (node (lf 131957033337000) (lf 9076707919149887209540) (lf 131957033337000) (lf 131957033337000)) (lf 1135020368882270286)) (node (node (lf 3288670225) (lf 9298122900026426048596) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 7305793435686459179020) (lf 7583965257) (lf 7583965257)) (lf 1135043461982863540) (lf 6862999526919656341528))) (node (node (node (lf 112711552835723) (lf 8043591156435308150824) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094124077) (lf 909815645347594260) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 8781388850795878055956) (lf 5973385241) (lf 5973385241)) (lf 140204578889951)) (node (node (lf 12215107736) (lf 9371927868729675431980) (lf 12215107736) (lf 12215107736)) (node (lf 1728707) (lf 1157555960211685458) (lf 1728707) (lf 1728707)) (node (lf 14967070927) (lf 9002956954059747770404) (lf 14967070927) (lf 14967070927)) (lf 3391835)) (node (node (lf 98967322140804) (lf 8043681236124437119030) (lf 98967322140804) (lf 98967322140804)) (node (lf 14027432139) (lf 891820483057057800) (lf 14027432139) (lf 14027432139)) (node (lf 62129856700463) (lf 9003056051943247773766) (lf 62129856700463) (lf 62129856700463)) (lf 9150296708473952649232)) (node (node (lf 3624304691) (lf 9372081028500401651824) (lf 3624304691) (lf 3624304691)) (node (lf 6040485971) (lf 9224317869750525509644) (lf 6040485971) (lf 6040485971)) (lf 136905775308983) (lf 7896044216647034552344))) (node (node (node (lf 43432789811215) (lf 8043699242826365239336) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684992669) (lf 1107975676205760545) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195859) (lf 7453376399873705295892) (lf 67626341195859) (lf 67626341195859)) (lf 2105597)) (node (node (lf 12550660235) (lf 9298113871936450363438) (lf 12550660235) (lf 12550660235)) (node (lf 47834058006599) (lf 76969169485832) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827033) (lf 909835981346619442) (lf 1827033) (lf 1827033)) (lf 3424633)) (node (node (lf 1044936280432255140) (lf 9371864826031473524794) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 44535523139599) (lf 1044946171204288520) (lf 44535523139599) (lf 44535523139599)) (lf 13577380161132323012656) (lf 9150485859658302554128)) (node (node (lf 134702859460773) (lf 141300398063624) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762089264516544363790356) (lf 7305649321597894688782) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905775554777) (lf 8043744270026546003992)))) (node (node (node (node (lf 13221798021) (lf 8043699236229295472668) (lf 13221798021) (lf 13221798021)) (node (lf 3825655833) (lf 1157533965281181708) (lf 3825655833) (lf 3825655833)) (node (lf 9002984002601856041108) (lf 9002893891570336563214) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139105067229371)) (node (node (lf 792721505079378060) (lf 9297969755648862617644) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 17114325167) (lf 1157552660737228868) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 891802890870865956) (lf 8389369947) (lf 8389369947)) (lf 3473693)) (node (node (lf 10551960982613844549646) (lf 9298059832039456702516) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128107132035271) (lf 738671705165299720) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 1099009158747635762) (lf 66527500509225) (lf 66527500509225)) (lf 954870333855924252)) (node (node (lf 11142328850567662002190) (lf 9372062992111659581512) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131405532684431) (lf 7305577262904345001996) (lf 131405532684431) (lf 131405532684431)) (lf 68727329169461) (lf 7895963151853741735960))) (node (node (node (lf 1171595) (lf 9371900839435329765406) (lf 1171595) (lf 1171595)) (node (lf 16711622825) (lf 945844441963970574) (lf 16711622825) (lf 16711622825)) (node (lf 16577650899) (lf 9076743918260092289038) (lf 16577650899) (lf 16577650899)) (lf 139105067245757)) (node (node (lf 99516339626117) (lf 7896125292435443646508) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548449) (lf 1157562556476244038) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 8560181053094384680996) (lf 16980353181) (lf 16980353181)) (lf 3547567)) (node (node (lf 1319057) (lf 9371927873127721943092) (lf 1319057) (lf 1319057)) (node (lf 113813212455051) (lf 1098968476816801800) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980517069) (lf 9224444001326417690692) (lf 16980517069) (lf 16980517069)) (lf 1144052856904466556)) (node (node (lf 11879702697) (lf 9372026969911710318676) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 7453376395475658784780) (lf 14027448521) (lf 14027448521)) (lf 2023543) (lf 7896017195049270280216))) (node (node (node (lf 95118293049477) (lf 7896026211044618059816) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074909) (lf 1157552657516003348) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 891794094777843732) (lf 14564384981) (lf 14564384981)) (lf 140204578693311)) (node (node (lf 14362787998) (lf 8043591159733843034158) (lf 14362787998) (lf 14362787998)) (node (lf 5100863557) (lf 1157559260223012968) (lf 5100863557) (lf 5100863557)) (node (lf 17114587351) (lf 9003056033251550101540) (lf 17114587351) (lf 17114587351)) (lf 3473761)) (node (node (lf 1425576) (lf 9298086854736732602422) (lf 1425576) (lf 1425576)) (node (lf 112713566560397) (lf 1071964470836232200) (lf 112713566560397) (lf 112713566560397)) (node (lf 69276682272814) (lf 8560235117180634153034) (lf 69276682272814) (lf 69276682272814)) (lf 7822194185559232315408)) (node (node (lf 64325255864371) (lf 141303216980001) (lf 64325255864371) (lf 64325255864371)) (node (lf 981902380739748034) (lf 6051198666989325418510) (lf 981902380739748034) (lf 981902380739748034)) (lf 1117028513516011702) (lf 7822320290746845429784))) (node (node (node (lf 113811198713999) (lf 9371873823335123632168) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341815) (lf 108860308766770) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 9002902902068126203924) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 119857371906186) (lf 9298140893534214635566) (lf 119857371906186) (lf 119857371906186)) (node (lf 113263121064130) (lf 1044912086343319560) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810649) (lf 1098987168514752562) (lf 1810649) (lf 1810649)) (lf 3375485)) (node (node (lf 475182) (lf 9371900854828492554298) (lf 475182) (lf 475182)) (node (lf 52232104534031) (lf 1044950569250865160) (lf 52232104534031) (lf 52232104534031)) (lf 16175194321) (lf 9371873810140984098832)) (node (node (lf 1098981675520925860) (lf 141300800765960) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771155) (lf 9002749776382260445198) (lf 134704738771155) (lf 134704738771155)) (lf 136905641107641) (lf 9371927857734559154200)))) (node (node (node (node (lf 581647) (lf 9298122869240100470812) (lf 581647) (lf 581647)) (node (lf 8120639541) (lf 1157559254048997388) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907539) (lf 7748524301755060109326) (lf 65427317907539) (lf 65427317907539)) (lf 1144052860663513306)) (node (node (lf 1220629) (lf 7822239236948668891180) (lf 1220629) (lf 1220629)) (node (lf 516145) (lf 1157559257807093828) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1098968476816916516) (lf 6241820701) (lf 6241820701)) (lf 3408159)) (node (node (lf 12819095695) (lf 7896134304032744914996) (lf 12819095695) (lf 12819095695)) (node (lf 8560262142083443769540) (lf 909808493555515400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 65977744687144) (lf 8560181070686570725444) (lf 65977744687144) (lf 65977744687144)) (lf 1135014319756378152)) (node (node (lf 12819226767) (lf 8855401038958056620110) (lf 12819226767) (lf 12819226767)) (node (lf 8781650092566125297806) (lf 7748371178268217606156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68177573347380) (lf 7822194189957278826520))) (node (node (node (lf 24740957921293) (lf 7822194198753371848744) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341811) (lf 1098966829294845966) (lf 4228341811) (lf 4228341811)) (node (lf 9076798002144061571270) (lf 9076842997451894620174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980549821)) (node (node (lf 810733705035423876) (lf 7896161321232462676012) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 2105529) (lf 1157555959674814538) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 7748542328248197529636) (lf 6376087583) (lf 6376087583)) (lf 3457359)) (node (node (lf 3489988645) (lf 7379535399074901999670) (lf 3489988645) (lf 3489988645)) (node (lf 981896882577490058) (lf 108856349179912) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16913400012) (lf 9002920943954426413126) (lf 16913400012) (lf 16913400012)) (lf 7600743184681767469072)) (node (node (lf 11879686289) (lf 9372026971011221946454) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 9076689873965052117004) (lf 16174948557) (lf 16174948557)) (lf 69277286588502) (lf 6863008534118911098904))) (node (node (node (lf 6346382602072256233604) (lf 7600959370658021179432) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8389107741) (lf 1157562553120800788) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 1071938082557018132) (lf 14564368585) (lf 14564368585)) (lf 9445881521099197104318)) (node (node (lf 12416393365) (lf 9150485876150976970798) (lf 12416393365) (lf 12416393365)) (node (lf 112713432342661) (lf 1157560360137310318) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587295) (lf 891820483057057842) (lf 17114587295) (lf 17114587295)) (lf 3375473)) (node (node (lf 57727112224777) (lf 9298140897932261146678) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432133) (lf 909835981346619400) (lf 14027432133) (lf 14027432133)) (node (lf 140203773255855) (lf 8781695125257353756746) (lf 140203773255855) (lf 140203773255855)) (lf 9150368766067990708240)) (node (node (lf 64324987412501) (lf 88520215609352) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 7748299121773691174926) (lf 1744981) (lf 1744981)) (lf 66528440393833) (lf 9371846792941266337816))) (node (node (node (lf 927828394321764490) (lf 8043744278822639026216) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8523341879) (lf 141302814277682) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 9002920916466635718676) (lf 122610245066955) (lf 122610245066955)) (lf 3383707)) (node (node (lf 1286173) (lf 6863008549512073887796) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 666610811518697480) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777873) (lf 1044946171204288562) (lf 1777873) (lf 1777873)) (lf 3506557)) (node (node (lf 97318390243469) (lf 9372062984415078187066) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 1099005860212703240) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9445818464106941382832) (lf 9371900831738748370960)) (node (node (lf 9002857885867424645268) (lf 127554154201096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 891790796242960398) (lf 134704470319301) (lf 134704470319301)) (lf 9445854497302006923448) (lf 6420178592157042720796))))) (node (node (node (node (node (lf 1597579) (lf 7822194192156302082076) (lf 1597579) (lf 1597579)) (node (lf 16577405111) (lf 135250735710216) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771093) (lf 1107963581577969678) (lf 134704738771093) (lf 134704738771093)) (lf 68727731871803)) (node (node (lf 26939175854093) (lf 9372080988917983051816) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819325103) (lf 135250735710258) (lf 12819325103) (lf 12819325103)) (node (lf 14698569931) (lf 9002956945263654748180) (lf 14698569931) (lf 14698569931)) (lf 3408153)) (node (node (lf 14832345237) (lf 7379535397975390371892) (lf 14832345237) (lf 14832345237)) (node (lf 57729796874309) (lf 909805195020582920) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445732885817342951584) (lf 1044950569250865202) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473791)) (node (node (lf 11611185293) (lf 7896161336625625464904) (lf 11611185293) (lf 11611185293)) (node (lf 122609439695047) (lf 1126034055449444360) (lf 122609439695047) (lf 122609439695047)) (lf 16577880275) (lf 9372080975723843518480))) (node (node (node (lf 22541666230281) (lf 7600842271570151194654) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639145) (lf 88520215904270) (lf 12416639145) (lf 12416639145)) (node (lf 14564384979) (lf 9224263827654508593166) (lf 14564384979) (lf 14564384979)) (lf 2072701)) (node (node (lf 46182978224149) (lf 9297996777246626889772) (lf 46182978224149) (lf 46182978224149)) (node (lf 1564861) (lf 945864784204152902) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 8560172045895129923620) (lf 16980353243) (lf 16980353243)) (lf 3391803)) (node (node (lf 270367) (lf 8043735278220454035508) (lf 270367) (lf 270367)) (node (lf 1044953874766045380) (lf 90163309215752) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136904835670185) (lf 7748542345840383574084) (lf 136904835670185) (lf 136904835670185)) (lf 927851487487967304)) (node (node (lf 7583703087) (lf 9372062995410194464846) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 1044912086343630860) (lf 7583965263) (lf 7583965263)) (lf 139104933028021) (lf 8043564126041450856472))) (node (node (node (lf 95117487743115) (lf 9150368779262130241576) (lf 95117487743115) (lf 95117487743115)) (node (lf 137451705696443) (lf 882786895388745748) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401625) (lf 7305649324896429572116) (lf 5973401625) (lf 5973401625)) (lf 115457138711704186097745982)) (node (node (lf 14429708441) (lf 9298122878036193493036) (lf 14429708441) (lf 14429708441)) (node (lf 1614019) (lf 1044950569250865185) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 9224281854147646013476) (lf 6375989279) (lf 6375989279)) (lf 3539285)) (node (node (lf 99517413499013) (lf 9371783759039157452854) (lf 99517413499013) (lf 99517413499013)) (node (lf 51132458639373) (lf 134148203626504) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 9076743949046417866822) (lf 1957999) (lf 1957999)) (lf 7379409277394614468624)) (node (node (lf 8855234388183685070992) (lf 9372063002007264231514) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 9076707888363561631756) (lf 1728595) (lf 1728595)) (lf 136905775538359) (lf 8043600154838469885976))) (node (node (node (lf 7527046286980976582788) (lf 7600977385056530694184) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685058221) (lf 1157555957124677668) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 7453367392674450538516) (lf 16711884953) (lf 16711884953)) (lf 1056889)) (node (node (lf 14698143901) (lf 9371873826633658515502) (lf 14698143901) (lf 14698143901)) (node (lf 954873085387358340) (lf 639588113840177160) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 663585) (lf 1098986069003108402) (lf 663585) (lf 663585)) (lf 3506545)) (node (node (lf 15637815465) (lf 7896107285733515526202) (lf 15637815465) (lf 15637815465)) (node (lf 14832738445) (lf 1107994367903711240) (lf 14832738445) (lf 14832738445)) (lf 139654017433774) (lf 9150404794865009737744)) (node (node (lf 101716973625493) (lf 90168610816008) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 9224038647673139658766) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955258445145505848) (lf 8043735262827291246616)))) (node (node (node (node (lf 13221601413) (lf 9371765730346996776988) (lf 13221601413) (lf 13221601413)) (node (lf 2023607) (lf 738678858970333196) (lf 2023607) (lf 2023607)) (node (lf 9003002018649834406084) (lf 7748515294555805351950) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204713140467)) (node (node (lf 82209907429036952849072140) (lf 7822230229749414133804) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292319) (lf 945863679390810145) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 9003083046053221351444) (lf 1810525) (lf 1810525)) (lf 3522841)) (node (node (lf 8117414157133615890572) (lf 7822320306140008218676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912455614661) (lf 1098956382188716040) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 1071984262045827122) (lf 66528037642313) (lf 66528037642313)) (lf 1135014318145765392)) (node (node (lf 7449485359) (lf 9298122893429356281928) (lf 7449485359) (lf 7449485359)) (node (lf 131405532717199) (lf 9002650696090946486284) (lf 131405532717199) (lf 131405532717199)) (lf 68727597867093) (lf 6420178589958019465240))) (node (node (node (lf 9597722763) (lf 9297942726354516951070) (lf 9597722763) (lf 9597722763)) (node (lf 12416622745) (lf 1157533965415399438) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 9224281842053018107918) (lf 122609976631495) (lf 122609976631495)) (lf 14020102025498824769596)) (node (node (lf 99516071190661) (lf 8043681230626878980140) (lf 99516071190661) (lf 99516071190661)) (node (lf 2105535) (lf 1098987171535028294) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 9224254832549881741348) (lf 14832803997) (lf 14832803997)) (lf 3473729)) (node (node (lf 1319071) (lf 9298122882434240004148) (lf 1319071) (lf 1319071)) (node (lf 6040420427) (lf 945846087204503560) (lf 6040420427) (lf 6040420427)) (node (lf 136355079848104) (lf 9224281871739832057924) (lf 136355079848104) (lf 136355079848104)) (lf 1135024766928781398)) (node (node (lf 7583703081) (lf 9371909876321398472788) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 8560172032700990390284) (lf 5436416017) (lf 5436416017)) (lf 1117027414004367540) (lf 7379508360984463310872))) (node (node (node (lf 86321394720901) (lf 9371756729744811786280) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094124061) (lf 1157536164841340948) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 9002749779680795328532) (lf 8120901705) (lf 8120901705)) (lf 140204578889919)) (node (node (lf 14362591384) (lf 9372026947921477763116) (lf 14362591384) (lf 14362591384)) (node (lf 1613893) (lf 1098993765584617505) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 9076743930354720194596) (lf 17114587355) (lf 17114587355)) (lf 3375457)) (node (node (lf 98967590576260) (lf 9298059833138968330294) (lf 98967590576260) (lf 98967590576260)) (node (lf 114912724082829) (lf 909834881834975240) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438094895) (lf 9224416980828165046342) (lf 69826438094895) (lf 69826438094895)) (lf 9297870661063897497616)) (node (node (lf 3892740147) (lf 9372081032898448162936) (lf 3892740147) (lf 3892740147)) (node (lf 6040502355) (lf 9003056020057410568204) (lf 6040502355) (lf 6040502355)) (lf 135805995245751) (lf 8043618169236979400728))) (node (node (node (lf 43433863553039) (lf 9371864816135868874792) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091053) (lf 107762944606258) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 7748524305053594992660) (lf 67626072694859) (lf 67626072694859)) (lf 2105593)) (node (node (lf 14698143883) (lf 9371900848231422787630) (lf 14698143883) (lf 14698143883)) (node (lf 5839069255) (lf 882782497342062600) (lf 5839069255) (lf 5839069255)) (node (lf 1827025) (lf 945864778902454322) (lf 1827025) (lf 1827025)) (lf 3449251)) (node (node (lf 3959808045) (lf 8855364999165921312826) (lf 3959808045) (lf 3959808045)) (node (lf 52232104534087) (lf 1098989367538040840) (lf 52232104534087) (lf 52232104534087)) (lf 111225898279995991730552880) (lf 9371846788543219826704)) (node (node (lf 134702859460757) (lf 108862456250376) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632852) (lf 7453223274187839537166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905775325369) (lf 9298122867041077215256)))) (node (node (node (node (lf 882795696851353733) (lf 8043735265026314502172) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8120639543) (lf 1157552656979132428) (lf 8120639543) (lf 8120639543)) (node (lf 9003002017000365523092) (lf 9076680867865308987406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139105067032763)) (node (node (lf 7674638256168252850316) (lf 9371756731943835041836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325151) (lf 1157555959272161348) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 909817289648783396) (lf 6241869853) (lf 6241869853)) (lf 3490077)) (node (node (lf 1302671) (lf 9371846808334429126708) (lf 1302671) (lf 1302671)) (node (lf 128107668906183) (lf 81367216062472) (lf 128107668906183) (lf 128107668906183)) (node (lf 65978214719560) (lf 1126030756914511922) (lf 65978214719560) (lf 65978214719560)) (lf 963877533110681628)) (node (node (lf 11879702671) (lf 9372081006510169096264) (lf 11879702671) (lf 11879702671)) (node (lf 8781650092566125297862) (lf 9002677717688710758412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68177774944340) (lf 9371702677753190219800))) (node (node (node (lf 13624270987) (lf 9372026940224896368670) (lf 13624270987) (lf 13624270987)) (node (lf 16711622809) (lf 1157540562485264398) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 9224317870850037137422) (lf 135804653068487) (lf 135804653068487)) (lf 16980599005)) (node (node (lf 117108525670533) (lf 8043699245025388494892) (lf 117108525670533) (lf 117108525670533)) (node (lf 2105533) (lf 945866983227408458) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 8781541981979301953572) (lf 6376087639) (lf 6376087639)) (lf 3539273)) (node (node (lf 1351717) (lf 9372026952319524274228) (lf 1351717) (lf 1351717)) (node (lf 981897982156300482) (lf 1107975676205760520) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16980517037) (lf 7748542346939895201862) (lf 16980517037) (lf 16980517037)) (lf 5756068777307456864272)) (node (node (lf 11879702673) (lf 9372062998708729348180) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 7748524300655548481548) (lf 16174948559) (lf 16174948559)) (lf 69827109511255) (lf 8043591147639215128600))) (node (node (node (lf 112710479093893) (lf 9371765736944066543656) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389107765) (lf 1098959680723755028) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 909808493555761172) (lf 14564384969) (lf 14564384969)) (lf 140204310388959)) (node (node (lf 10330573028833030774804) (lf 9297969756748374245422) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 5637734469) (lf 1157560359734657128) (lf 5637734469) (lf 5637734469)) (node (lf 14967038111) (lf 9003083054849314373668) (lf 14967038111) (lf 14967038111)) (lf 3490145)) (node (node (lf 1491112) (lf 9371900852629469298742) (lf 1491112) (lf 1491112)) (node (lf 14832738507) (lf 1098986069003108360) (lf 14832738507) (lf 14832738507)) (node (lf 140203907735759) (lf 8781596046065551425610) (lf 140203907735759) (lf 140203907735759)) (lf 7379481334988652527632)) (node (node (lf 33538661834789) (lf 141303619682337) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089988771796639938) (lf 666610813532012558) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 1144050661371592886) (lf 7896107267041817853976))) (node (node (node (lf 113810124955787) (lf 7896161319033439420456) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228341807) (lf 111061479538738) (lf 4228341807) (lf 4228341807)) (node (lf 14832853203) (lf 9224263830953043476500) (lf 14832853203) (lf 14832853203)) (lf 3482023)) (node (node (lf 119859250970780) (lf 9371927869829187059758) (lf 119859250970780) (lf 119859250970780)) (node (lf 117661167575234) (lf 1098955282677071880) (lf 117661167575234) (lf 117661167575234)) (node (lf 1810641) (lf 1107994367903711282) (lf 1810641) (lf 1810641)) (lf 3391869)) (node (node (lf 1417261) (lf 8043744288718243676218) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 1071972167417741320) (lf 61028197556239) (lf 61028197556239)) (lf 16175194289) (lf 8043735258429244735504)) (node (node (lf 1098981675520925844) (lf 115454224113672) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119311307530389) (lf 9076536752677232869390) (lf 119311307530389) (lf 119311307530389)) (lf 9445854497302812360920) (lf 9372026936926361485336)))) (node (node (node (node (lf 2751602697) (lf 9372026939125384740892) (lf 2751602697) (lf 2751602697)) (node (lf 3825541145) (lf 1157560353560641548) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 8560181040999756775438) (lf 65426781003847) (lf 65426781003847)) (lf 1144052860663513274)) (node (node (lf 29139004497941) (lf 8043600165833586163756) (lf 29139004497941) (lf 29139004497941)) (node (lf 499769) (lf 1107993268392067105) (lf 499769) (lf 499769)) (node (lf 6241755165) (lf 1125990074983792676) (lf 6241755165) (lf 6241755165)) (lf 3359023)) (node (node (lf 14966579343) (lf 8855364995867386429492) (lf 14966579343) (lf 14966579343)) (node (lf 972891882211819716) (lf 945837291111350280) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 540493534982635560) (lf 8781541999571487998020) (lf 540493534982635560) (lf 540493534982635560)) (lf 963877534184423468)) (node (node (lf 16040583343) (lf 9298122896727891165262) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125265038) (lf 882782497342373900) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104933028083) (lf 7895981166252251250712))) (node (node (node (lf 42333143965709) (lf 7895981175048344272936) (lf 42333143965709) (lf 42333143965709)) (node (lf 8254873651) (lf 1157559254183215118) (lf 8254873651) (lf 8254873651)) (node (lf 1777753) (lf 9224470993237368012814) (lf 1777753) (lf 1777753)) (lf 16980353213)) (node (node (lf 954848893111279748) (lf 8043735273822407524396) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1450145) (lf 1098989370558283850) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 8560199067492894195748) (lf 6376054863) (lf 6376054863)) (lf 3391829)) (node (node (lf 3490021413) (lf 7527109351664846848054) (lf 3490021413) (lf 3490021413)) (node (lf 981897982089117834) (lf 111055640870920) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16913399980) (lf 9076707920249398837318) (lf 16913399980) (lf 16913399980)) (lf 7822104113566684741648)) (node (node (lf 16174686381) (lf 9372062999808240975958) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 9224263826554996965388) (lf 14027432081) (lf 14027432081)) (lf 69277286588470) (lf 7379517368183718068248))) (node (node (node (lf 7526974222789667537028) (lf 7822320299542938452008) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685107381) (lf 90163309215777) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 1098959680723894292) (lf 16711885013) (lf 16711885013)) (lf 9445881518900173848766)) (node (node (lf 14563877013) (lf 9371846805035894243374) (lf 14563877013) (lf 14563877013)) (node (lf 117111478853765) (lf 1157562559160598638) (lf 117111478853765) (lf 117111478853765)) (node (lf 778329) (lf 909834881834975282) (lf 778329) (lf 778329)) (lf 3408241)) (node (node (lf 57728185999369) (lf 9371927874227233570870) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027432077) (lf 945864778902454280) (lf 14027432077) (lf 14027432077)) (node (lf 139654084813006) (lf 9224471026222716846154) (lf 139654084813006) (lf 139654084813006)) (lf 9297942718657935556624)) (node (node (lf 64324987297813) (lf 78073982730248) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369477) (lf 8559955861018387841038) (lf 48933972369477) (lf 48933972369477)) (lf 66528306077785) (lf 7896134288639582126104))) (node (node (node (lf 927837190414786698) (lf 9371909852132142661672) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228243487) (lf 141303216980018) (lf 4228243487) (lf 4228243487)) (node (lf 14967070931) (lf 9076707892761608142868) (lf 14967070931) (lf 14967070931)) (lf 3457297)) (node (node (lf 10478164998020239958036) (lf 7379517383576880857140) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 57729259987013) (lf 738668406630367240) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 1071967769371164722) (lf 2105561) (lf 2105561)) (lf 3539325)) (node (node (lf 11879686309) (lf 9372080998813587701818) (lf 11879686309) (lf 11879686309)) (node (lf 114912858300615) (lf 1126027458379579400) (lf 114912858300615) (lf 114912858300615)) (lf 16577896691) (lf 9298140877041540218896)) (node (node (lf 1499191) (lf 141302814277640) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 909805195020877838) (lf 117112149942421) (lf 117112149942421)) (lf 9445854496202495295672) (lf 9371702679952213475356))))) (node (node (node (node (node (lf 13020250244) (lf 7895981168451274506268) (lf 13020250244) (lf 13020250244)) (node (lf 1564855) (lf 141303753916424) (lf 1564855) (lf 1564855)) (node (lf 134705007206597) (lf 1125977980355887118) (lf 134705007206597) (lf 134705007206597)) (lf 69827243499579)) (node (node (lf 44531361898509) (lf 6862999537914772619308) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819325087) (lf 891820489163980868) (lf 12819325087) (lf 12819325087)) (node (lf 16846119123) (lf 9224317874148572020756) (lf 16846119123) (lf 16846119123)) (lf 3424537)) (node (node (lf 12684861581) (lf 7896044232040197341236) (lf 12684861581) (lf 12684861581)) (node (lf 44535120437257) (lf 945833992576417800) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 1071972167417741362) (lf 1990851) (lf 1990851)) (lf 3506559)) (node (node (lf 12684992653) (lf 8043735289215570313288) (lf 12684992653) (lf 12684992653)) (node (lf 131405532717255) (lf 639588116256112652) (lf 131405532717255) (lf 131405532717255)) (lf 16846315731) (lf 8043483061248158040088))) (node (node (node (lf 40133852274697) (lf 7822203200455068467230) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639129) (lf 882794047180668942) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 7748542316153569624078) (lf 135804250415303) (lf 135804250415303)) (lf 68727731888189)) (node (node (lf 86321931657349) (lf 9371783753541599313964) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564857) (lf 1044943976006484038) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 8781532974780047196196) (lf 14832853149) (lf 14832853149)) (lf 3375425)) (node (node (lf 270365) (lf 9298113875234985246772) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 882795691481792520) (lf 1663051) (lf 1663051)) (node (lf 136355549880520) (lf 8781560013969997512772) (lf 136355549880520) (lf 136355549880520)) (lf 1135017070347386952)) (node (node (lf 3288703017) (lf 9372081009808703979598) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 1071933684510507020) (lf 5436465169) (lf 5436465169)) (lf 139104664330421) (lf 9297942723055982067736))) (node (node (node (lf 112709673787531) (lf 7379508369780556333096) (lf 112709673787531) (lf 112709673787531)) (node (lf 1548349) (lf 882794047583322132) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 7453223277486374420500) (lf 5973385289) (lf 5973385289)) (lf 115457138711701987074490430)) (node (node (lf 14429905049) (lf 9371909854331165917228) (lf 14429905049) (lf 14429905049)) (node (lf 1630403) (lf 1157552661676752978) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 8560235096289913225252) (lf 8523603999) (lf 8523603999)) (lf 3359063)) (node (node (lf 98967590600869) (lf 7822320307239519846454) (lf 98967590600869) (lf 98967590600869)) (node (lf 12249052440094493409292) (lf 135247849472008) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69826572574799) (lf 9224317901636362715206) (lf 69826572574799) (lf 69826572574799)) (lf 7600770206279531741200)) (node (node (lf 32439284441139) (lf 9372081016405773746266) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 9224281840953506480140) (lf 50033618231379) (lf 50033618231379)) (lf 140204444672215) (lf 9297978751853001097240))) (node (node (node (lf 1171471) (lf 7822338313941447966760) (lf 1171471) (lf 1171471)) (node (lf 12685058205) (lf 1098968479837356068) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 9002893894868871446548) (lf 1794139) (lf 1794139)) (lf 1056881)) (node (node (lf 12550643851) (lf 7896161322331974303790) (lf 12550643851) (lf 12550643851)) (node (lf 954875284410613892) (lf 666609712007053320) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 106390194915959185433296928) (lf 1107993268392067122) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539313)) (node (node (lf 15637881001) (lf 9371846811632964010042) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 1126008766681628680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1974385) (lf 9371765723749927010320)) (node (node (lf 134702591025317) (lf 10804936712) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 738668407570071566) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955257345633878072) (lf 9298113859841822457880)))) (node (node (node (node (lf 11074183301) (lf 9371846795140289593372) (lf 11074183301) (lf 11074183301)) (node (lf 1515577) (lf 1157515273583230988) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 8560172033800502018062) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204713140443)) (node (node (lf 82209907429036952849055752) (lf 7896017206044386557996) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325175) (lf 945863682545041476) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 9224443974938138624020) (lf 6241869909) (lf 6241869909)) (lf 3391773)) (node (node (lf 1288081172622204942) (lf 7896107282434980642868) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 119310502125765) (lf 1107963581577674760) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 1099005860212703282) (lf 66528037642281) (lf 66528037642281)) (lf 878296495806578716)) (node (node (lf 7449600047) (lf 9371909869724328706120) (lf 7449600047) (lf 7449600047)) (node (lf 131406606491847) (lf 9224011624975863758860) (lf 131406606491847) (lf 131406606491847)) (lf 68727597867061) (lf 7600770210677578252312))) (node (node (node (lf 1155211) (lf 7600959365160463040542) (lf 1155211) (lf 1155211)) (node (lf 16711622837) (lf 909815644944941070) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164807) (lf 8560235084195285319694) (lf 135804116164807) (lf 135804116164807)) (lf 16980599029)) (node (node (lf 117108257235077) (lf 9371846803936382615596) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548473) (lf 1157559257941311558) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 7453376408669798318116) (lf 16980353229) (lf 16980353229)) (lf 3506497)) (node (node (lf 1319069) (lf 9371909858729212428340) (lf 1319069) (lf 1319069)) (node (lf 6040436811) (lf 1044925280483049480) (lf 6040436811) (lf 6040436811)) (node (lf 1117024664621220008) (lf 8560235113882099269700) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 1144046259834699888)) (node (node (lf 7583703057) (lf 9298140914424935563348) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 9002893890470824935436) (lf 7583965201) (lf 7583965201)) (lf 1135041812513849524) (lf 7527082313574408159256))) (node (node (node (lf 112709673787525) (lf 6863008542915004121128) (lf 112709673787525) (lf 112709673787525)) (node (lf 8389107771) (lf 945837291111456788) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 9224110708565712601108) (lf 5973286937) (lf 5973286937)) (lf 140204578824415)) (node (node (lf 14362787992) (lf 9372080991117006307372) (lf 14362787992) (lf 14362787992)) (node (lf 46734412161093) (lf 1126015363751493665) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 9224317882944665042980) (lf 14967070879) (lf 14967070879)) (lf 3408225)) (node (node (lf 12282355881) (lf 9371846809433940754486) (lf 12282355881) (lf 12282355881)) (node (lf 121509793849541) (lf 945863679390810120) (lf 121509793849541) (lf 121509793849541)) (node (lf 69276749652014) (lf 9224444002425929318470) (lf 69276749652014) (lf 69276749652014)) (lf 9371657637358869921808)) (node (node (lf 3892756531) (lf 141296773898254) (lf 3892756531) (lf 3892756531)) (node (lf 133605092925651) (lf 9224416948942327840780) (lf 133605092925651) (lf 133605092925651)) (lf 1144050661371822294) (lf 9297996766251510611992))) (node (node (node (lf 43433863667727) (lf 8855364989270316662824) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091037) (lf 108856349179937) (lf 16980091037) (lf 16980091037)) (node (lf 12765696389844770185298) (lf 8560181044298291658772) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 2105585)) (node (node (lf 14698373279) (lf 9298122879135705120814) (lf 14698373279) (lf 14698373279)) (node (lf 47284235075655) (lf 891789696731021320) (lf 47284235075655) (lf 47284235075655)) (node (lf 2105567) (lf 1044943972181000242) (lf 2105567) (lf 2105567)) (lf 3473785)) (node (node (lf 376876) (lf 8043735281518988918842) (lf 376876) (lf 376876)) (node (lf 61028197556295) (lf 1107996566926999560) (lf 61028197556295) (lf 61028197556295)) (lf 13577380161131920359472) (lf 7822338300747308433424)) (node (node (lf 134702322458773) (lf 141300532297736) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400518164) (lf 7748371179367729233934) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905641238745) (lf 9371909843336049639448)))) (node (node (node (node (lf 122889) (lf 9298113862040845713436) (lf 122889) (lf 122889)) (node (lf 3825639465) (lf 1157555955514064908) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834291348) (lf 9224254820455253835790) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204578660539)) (node (node (lf 936845490254913678) (lf 7379517379178834346028) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9371806279240076607646) (lf 1098986069003108385) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 945846087204618276) (lf 6241820749) (lf 6241820749)) (lf 3522845)) (node (node (lf 1564831) (lf 7896125296833490157620) (lf 1564831) (lf 1564831)) (node (lf 128107132035269) (lf 882786895388639240) (lf 128107132035269) (lf 128107132035269)) (node (lf 65978214719528) (lf 7453376426261984362564) (lf 65978214719528) (lf 65978214719528)) (lf 981891931620196380)) (node (node (lf 16040468655) (lf 8043735291414593568844) (lf 16040468655) (lf 16040468655)) (node (lf 8191291231262545068174) (lf 9224038646573628030988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68177774944308) (lf 6641602569237720039448))) (node (node (node (lf 1663115) (lf 9372062969021915398174) (lf 1663115) (lf 1663115)) (node (lf 1531963) (lf 1157552657113350158) (lf 1531963) (lf 1531963)) (node (lf 14967038151) (lf 8781695092272004923406) (lf 14967038151) (lf 14967038151)) (lf 16980598973)) (node (node (lf 117110136348821) (lf 9371864818334892130348) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515697) (lf 1044946175029739594) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 9002902910864219226148) (lf 6376087631) (lf 6376087631)) (lf 3457357)) (node (node (lf 29140078370853) (lf 9372062981116543303732) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043708269824413548682) (lf 1125990074983677960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16174915757) (lf 8560199086184591867974) (lf 16174915757) (lf 16174915757)) (lf 5829855753602429288464)) (node (node (lf 16174686383) (lf 9372081013107238862932) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 8560181039900245147660) (lf 14027448465) (lf 14027448465)) (lf 66528440148023) (lf 9297969744653746339864))) (node (node (node (lf 112711552835717) (lf 7379535391378320605224) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094009373) (lf 1098966829697499156) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 945837291111596052) (lf 16711885015) (lf 16711885015)) (lf 140203773386943)) (node (node (lf 10330573028833030774792) (lf 7600959373956556062766) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 5637767237) (lf 1157562558757945448) (lf 5637767237) (lf 5637767237)) (node (lf 17114587343) (lf 9076870031144286797860) (lf 17114587343) (lf 17114587343)) (lf 3514795)) (node (node (lf 1491118) (lf 8043744286519220420662) (lf 1491118) (lf 1491118)) (node (lf 121509793849485) (lf 1107993268392067080) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 9002956974950468698186) (lf 140203907735727) (lf 140203907735727)) (lf 7600842263873569800208)) (node (node (lf 29140480991253) (lf 141296639508488) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089990970819895490) (lf 7231790287708884205582) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 1144050111280234678) (lf 8043681219631762702360))) (node (node (node (lf 113811198828687) (lf 8043735271623384268840) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341883) (lf 115459526115378) (lf 8523341883) (lf 8523341883)) (node (lf 14832853195) (lf 7748542319452104507412) (lf 14832853195) (lf 14832853195)) (lf 3514795)) (node (node (lf 119859250954378) (lf 9150666020136072118318) (lf 119859250954378) (lf 119859250954378)) (node (lf 117661570228418) (lf 1107962482066030600) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105565) (lf 1126008766681628722) (lf 2105565) (lf 2105565)) (lf 3416479)) (node (node (lf 3288702989) (lf 9371909862027747311674) (lf 3288702989) (lf 3288702989)) (node (lf 61028197523471) (lf 1098993765584617480) (lf 61028197523471) (lf 61028197523471)) (lf 16175145169) (lf 9150539902853831098384)) (node (node (lf 1098979476296204436) (lf 115459526115336) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510330785989) (lf 9224110705267177717774) (lf 121510330785989) (lf 121510330785989)) (lf 9445854497302812360888) (lf 9372062965723380514840)))) (node (node (node (node (lf 4899086345) (lf 9372062967922403770396) (lf 4899086345) (lf 4899086345)) (node (lf 8120639529) (lf 1157506477624295438) (lf 8120639529) (lf 8120639529)) (node (lf 12617996333166656897094) (lf 8781541969884674048014) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 1144052860663316666)) (node (node (lf 46731190542357) (lf 9371765739143089799212) (lf 46731190542357) (lf 46731190542357)) (node (lf 466993) (lf 909835987185123398) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 7305793448880598712356) (lf 8389369885) (lf 8389369885)) (lf 3391797)) (node (node (lf 14966841503) (lf 9298086853637220974644) (lf 14966841503) (lf 14966841503)) (node (lf 1044949476249747652) (lf 1098959680723648520) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803273) (lf 9002902928456405270596) (lf 136905372803273) (lf 136905372803273)) (lf 1135014320024813612)) (node (node (lf 16040452239) (lf 9150666037728258162766) (lf 16040452239) (lf 16040452239)) (node (lf 8781650092016033906830) (lf 891789696731332620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641320629) (lf 9297933715856727310360))) (node (node (node (lf 42334217707533) (lf 7379481348182792060968) (lf 42334217707533) (lf 42334217707533)) (node (lf 11585104751533025091634) (lf 1157560353694859278) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973401685) (lf 9224480000436622770190) (lf 5973401685) (lf 5973401685)) (lf 9445872513900345000124)) (node (node (lf 954862087519273109) (lf 9298113870836938735660) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 2105521) (lf 1157559258209747018) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 8781559996377811468324) (lf 8523604055) (lf 8523604055)) (lf 3424597)) (node (node (lf 99517413531813) (lf 7822257256844736544822) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 115454224252936) (lf 1679437) (lf 1679437)) (node (lf 16107798700) (lf 9224281872839343685702) (lf 16107798700) (lf 16107798700)) (lf 7895891089861657165840)) (node (node (lf 11879653521) (lf 9372081014206750490710) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 7748542315054057996300) (lf 16174948553) (lf 16174948553)) (lf 65978684325942) (lf 7600878297068635340824))) (node (node (node (lf 7527046280383705464964) (lf 7896107275837910876200) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685107373) (lf 90168610930724) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 1107966880112853012) (lf 14564368537) (lf 14564368537)) (lf 2105473)) (node (node (lf 972878685320454292) (lf 8855364992568851546158) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 117111747289221) (lf 1108019656671526945) (lf 117111747289221) (lf 117111747289221)) (node (lf 761945) (lf 945863679390810162) (lf 761945) (lf 761945)) (lf 3441009)) (node (node (lf 11879653541) (lf 9372026953419035902006) (lf 11879653541) (lf 11879653541)) (node (lf 14832738501) (lf 1044943972181000200) (lf 14832738501) (lf 14832738501)) (node (lf 139654084812974) (lf 8781695129655400267858) (lf 139654084812974) (lf 139654084812974)) (lf 7379508356586416799760)) (node (node (lf 93089501971846011145191444) (lf 141296773742600) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327672045651) (lf 8781316789903305113614) (lf 64327672045651) (lf 64327672045651)) (lf 66528305946681) (lf 9298086838244058185752))) (node (node (node (lf 927837191354318991) (lf 9371927866530652176424) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8523341871) (lf 134151224066098) (lf 8523341871) (lf 8523341871)) (node (lf 14967070923) (lf 9224281845351552991252) (lf 14967070923) (lf 14967070923)) (lf 3490065)) (node (node (lf 85837127663781805736230924) (lf 7600878312461798129716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 78068681129992) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 1098989367538040882) (lf 1777825) (lf 1777825)) (lf 3359103)) (node (node (lf 11879686285) (lf 8855365006862502707272) (lf 11879686285) (lf 11879686285)) (node (lf 114912858300559) (lf 1099009158747635720) (lf 114912858300559) (lf 114912858300559)) (lf 16846332147) (lf 9371927853336512643088)) (node (node (lf 65424767508531) (lf 141303216979976) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470319253) (lf 945833992576712718) (lf 134704470319253) (lf 134704470319253)) (lf 2056315) (lf 6715389547731715719196))))))
set_option maxRecDepth 524288 in
private def p23312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1814235897b01fa207c07180a9106e1fdc088829901a9039e336866904b6093c40f80e712f538ce00882c507b60b9416684990136197c28084fd0b1a11241f786bd0d7e19c433986e90df218b414e85e70a160c8a544c2c51c6127ae5448a93060627aa718c01105cd38be07080ca9c5b03840664e2b88320f22714c66d0cd607bc2d542ed85da0b5270bc95f0612385a713c0990f01389628988809c47143c4314e218cda19ac05580a90b61386628084fd064a19bc33686690fea1fdc70c87da9c3f00a44fe4e1d8cd619a433689cd0cde272c28084fd064a2654286802713f9386e336866b0cd227342db89be9c3314344af8a931c2f0bfc5544e158cde19b4297866913921fd444089910a2600ac4fe4e138cde19b428084fd063a149a708c20d0ba9383e01289fc9c1b0afc15d816a9c1719b433584fd09ee16ac2d88581081d382628082c1057e0194031802d012d381e01780069c0b1404701c2c1057e02626dcc66f0cda058c2944ae38d1e1bdc34249618cea1b824afc9ef13d60bf44fe49458016001a298c66f0cda04fc298480d8cde19b429347678cda19ac15d82b50b620b9c008801303e11a560188006889b00dc003429f8096001a0d6cae30cd219b44b0866f12be19ac4b1865f09fa13dc29e853b035a0a7c26f84e3089211342288955129e1f2416c840d081e162c055880d04b618b437a86711bfa1b743b381af0add0a7e33586690cda25844b1894501360a7c2c6858f12aa240c05880b70f922034094849f04b61a54338868f01f91a56334866d12c20884094868501a90a7e4a2809b15c619a433689610cde257c33589630cbe140416082bf1b722034093849f04b62154316829f0dea1bec33886770dba1a542b780ff075e00e404c87669b732514337866b0a7614f457186690cda25844af865f1b72179c37586730dbe37f43b38e01835e0ebc2b74dff84aa18b26dcc22104361f240548902928b06b4337866b0a7614f433484f705820ad44a28db9101a01640864db995c619a433689610cd6258c32f84fd05820aec42a82211bfd2516334866d12c219ac4b184fd09ee162c2c6841112a9215612d849f0bce18b437487238dee1bd20d6cdb90e46026c334894510aa19b44b0821f15c6197c27e82c1057606b42f384511bff037c3e44db98e46026c33586690cda25844b182bb056a162c2c781f512051c8e334866d12c2251442a821f078a19bc335853b0a7a2b8c4b1865f09fa0b0415d8db912aa06b439185e70b1e240c6ff8dfd0ece00943e480b101bd37f628082c1057e37f26ffc66f0cda14a44fe47238cbe19ac33489630cda258457183c5128a215410f8db912aa1c8c2218959079e14220d6c6690cde257c0d6866b0a7614f4571865f0a020b0415f86eb0ce61b7c2b783af0ece37f602880989b73163422484990bce0fb46dc86e8950319b43378528928b19bc335853d0cd219b44b089630e460aec15a82ad1bfa14242c38da71206163c54089449bfb16042844dfb8dda1be2346c6790d192b8e57186690cde257c33689610a1a253c28788550cd6258c32f84f705820aec15a853d0a76369c481858f04aa37ec166836305b2255422484990c5a1be433986bf07de026c051810d10192b8e5718dfb8cd219b44b0866f12be14344a785010a1613f41924ae38cde19ac29d853d0cd2257c33689610a1a253c28788550a160afc15d82d91b9616c24a2c24512892a06571823d150129a65348a5903ae2a026fcc49f04b637de07e8df58d2a19dc37d862c9be700cc07c4df1822a03ca6f7c343065937b628084fd001a0c926f5c4311bb937a601980069bcf077409e4de582ea05ba6f1c66f0cd614ea6f0c5210bf936f624a84b51b79377e3328443096a139a6eec2c705ed37561dc8dd49b7b36f407f4dc589de19a46e240e781ce001a02fc02f00bd376e2738d951b621b3237fc6ff0e021bca6ecc12f04c20a0c161478d80da01ac3c64dd78afe14226eac2d90639374e22d84109ba30b141d984cb0f4220bc282833108b60b9a6e7c2d909520d9a3d0c4a109460b9a3c7c78f00d21e826e4c6a9054520be1d98dc90a09208e417806d00d6208a417c82f00d2235a6e6c2c505c936ce6d982a29b9704fc0b54dc9861e0e5a6e3c2c7000d37162af839c9b8700bc02d4dc18cf21b626dfc6730dd536f6273868f0dee1b3a6ddc48f096a36ea0efc27303bd36ee21f83c709ce0fac3678db98dee1af236ac6770daa139a6dbc4eb072d36d610885b9054636546d9c6a71b631c0437f41df849208440e382a303be1a7c37b86a89b5f11842fd4a0f8a4a17f2506c1b904ca04fc5078a0d058536b60dc8265027e06226d5c6ed0d4136a62c185089b4f04fc13281f29b4b09940dc82c29b470b641924da1833a19442b24d9f8ca2157a6cec1e51b3705840a54d9985920cf2323c661097e191a6cbc6490bad365633086469b271c0436346b98e021ae26c8c1ef0299363e337866b0cd2269c2a489a09b1b140416082bf00a202526c5c369065d362621880d29b0f003c0034d85867e0b5a6c1c66f0cd635d26c0c3e1079535fe00880069afb07440e64d7b88320f326bcc58f039935de18885269aeb0d4429d4d7383b607326b8c33f065935be1b7832e9adb00346b44d6b8cda19a421785ce9ad300b40034d6788620f626b2c2f10635) (q (ReplayFast.packedGroup 6 0x26cc05b89348adf0fb433b86c289bf19ac334866f139619b44e4858d0b1e26cc058893488d719e435143a58a0213dc235429d8de203a636b868a817306942b740478cde19b428084fd01d20c74293804680e7280c17f8a9a808f13f428080e9063a01cc023866f0cda19a416082bf04ea1ca44c8899313160a74569858f122a02c405c8e19074a218c056876d013235a404b43a581d209d427e8501063a19a4336899300e60a74569858f122a19bc33584bb0a790a7627b80e900e613f43348501063a09d433689930e5219bc33582bf0576138c0b5800f053a14ec29e8dfd097606143b6891506ce163c50d8083147a0b4601a8006853b19b4334899309c619bc33583a5140503a6337866d0cd2140427e84ef05820afc162801101d20c8c171835106c6026414e89930f06137c2ee89ef0bbe27fc16883970ab9177e33686690a0213bc2a285df072a26922eec3031426020c6f48a2c89bf0afc33686690a020b0404c878313fa28540418de9146d0db62888e1e853b0044162850109fa03a419182e306a213bc14e8397072a0b463378669033e157a14ec66f0cd2157403980e90a0213f41918011058a0b9415f82c105c60d8c04c82d106a219bc335866905760a740b584df0d3226443b6812b035e0db42ee836f074a2aba2eec66f0cd619a455f83a58b1e245409f853c86db19a43378991074a197c56c8aab157615ac2c785dd06da1b8448a8675016e1b4c407849f09cd1a6633786690a1a1e0434c83030bbe27fa34cc66f0cd22abc4f7858f004e24d405887f48bbf0c0c1b789f289bf2aa455c836f15a10b4633786691306268c3b9850d13fa2b4c013858f0fc202c4490429d8a0213f4191866909c62aa44fe8ab915a20dbc4c1887300521dca074c66f0cda149c023866f0cda19ac33484fd01d20b444da40e98a16011c33786690cbe140427e82c1057e03a46f183631baa02644d989ad0ef604ac1d781af0ade1b7436f86e10ce219cc33a86f50d0e1bac35685e112520a742ef84df044208543f480c70359137e04d86690cbe035426f45df8cd2197c22885df09bf1fa405480c5018e206441981ad04b609e4151429d8cd2197c2f0892909be18b414e825b0bce2064228869889bf19a432f84df093e179c40c82210d3302a43f445e18b1e086c29884df0bcd14be12d80fe81d3011c039852f0a1619bc33584fd01d20b466ea853a81d31064162809b0cde19ac334865f0a0213dc27782c1057e26cc718835106c602643bd812b075e06bc2b786dd0dc219c433a868f0da60b444d883d5091618740748819093e096c07e452f8a1619bc336866b0cd2197c27e85290a7614f46ea8dfd13661dec1d781af0ade1b7436f86710ce61bd437585e10a5e26b22f0c6690cbe13f427782bb0d3210ec2d985cd1b4e06b449482150b1e178234cc6690cbe0aec1e889b11b4e124c49485318b1e37fa297c6690cbe0aec2218da71252163c10d85e685a3124c6ef4073808e19bc336866b0cd2197c28084fd09ee13bc16082bf1bc601cc162801108160d441b182e5136626d42d48099064615f42bf85810ef6142c21d848b02560ebc0d7856f135a26c437084930cea1b4c6ef40738cda19a428084fd063a384c13a8073132509d670b89ea80e7384c27e8501063a378c2c58047013619bc334865f057e0aec15a82ad132201cc0b58135001e07bc714814d122a15fc6fe821b04aa078c122876d0d3e259c09581af0ce2077c35481ad0546053c13a88dc80e713f4280831d1c26378c19f84e305a22a4a023c66d0cd619a428084fd09de0f6c6f18073008e163418e852f0b6216a4709867d0afa160425d843b09c62aa454989fd15aa2b1c17f841d131d14be27e8501063a19bc33482bf0576280c54d8aaf05fe2644298852f10c6384c0b5452f8cde19b40ac850f0a5e2b4a298c6690e5219bc335800f000e1a6429e813f0a62138c56946998a0213dc060814d00b211aa33ec66f0cd614f2271c66f0cd2138c2868e2489c719bc3348e23132112ee15f82bb1b9502b62878e0e808f01cc02380ac81cf139c34386ed0da102b6334866d0fee140427e82c1057e0c744c980ad01321e0c0138e1312bd02b633686690e62378c00480ad0092001a056c3db0179011e33686690e6201cc6f1850109ee12ec0738593126e02b4003803706ce012c0238dc2898b19d433e40e78cda19a46f180730976207c12d80e70932026c32f8df6897719b433487310a0213dc0538007009211ae01b836681cf19b433481270252207c3fb8e21015227542c9893680e7378c33686690a020b0415f83631c6601cc09580990f0501ce33686691c66004416283db05ca378c1b1807309ba138c21f844b137a1fdc334866d0cde272432f850109fa0b0415f80c7018a026419181ad106e1e0c2858279035e15bc08886db00eb1c0434c40738cda19a4719866f1392378c1a88011059a0b1424c865f0a0213bc073846b00ea01cc27340759bc60b1400883511c6619b4334850109de01d44e284bb106e13144d286bd9bd20e5a25dc0ed000d01d633686690a0213bc25b84bb134a20dc1cb8075000d19ee6fd86be80e70e941d789a50f060e541cb80730abd11ae24c809b0cda19a432f84f709de1b3436786d10cf619c433986990d1e1af437a868707de0fac3158593078a17fc49b848b138a) (ReplayFast.packedGroup 6 0x37c3fc444f8cda19ac0e880fb1c1616c433489cd010a0274529850d0112265207dc67d089e378c33586690e66140427b80fb08160d9c01b80070cd619a42278de30a0213dc07d840b06ce00dc0a280af098103ee227866d0cd60afc15a80fb0b6113063fc84c11bfa1e12260c66b0cd21ccc00380111c263872227cde3009600241d2c66b0cd21ccc003436d810a19ac334850109fa0afc15d816b0646221419ec36d13290a76287816b11090a6e093825b093e37d42974299824e37e20a2c1450cf909e621880cc835719b433582bb056a001c16f801303e216c20a2c1ab058e0afc15a81891b0e051210fc1290442114406a829d0bcd086e2be8508828b001c0a280131c1506b616385811acd06ae6f182b509ee0b0401b81ab021a140415f8033012a000416380850cde19b4335866909de0ab41b386ab0436373c29e8189043e04d42d5857f0a4e0bd4245824501ea031406481ad04f20a6428689cd126e1e0c40f87f7093e096c04e8211089e009c0894299810a19a432f876d101e1f6c4b38915025606bc04e81de84f313bc27b848b0a020afc16080950cd2285455c89fd146e2b1c56b808308da1dfa10fc5a3043b0b1c284421b89ee14041b386ab056a0b040d5810d0b160b1c336866b0cd213f427782bb055a16c433e82e50b5236b4188857f01be122c122821b043e27344da878311061fdc24f825b0896027c012821d0225087e16082bb09fa037c042866b0cd2197c10f8451044209e43c282990ea1087e042866b0cd2197c3f487950ff2112410f82998a1e215213cc0850cd619a4056887f10f2221442c8605013e296a10dc0850cda19a440f87fd0e8602b43c541ab8cda19ac28084f7057e0ad46f18367081609e42d840fb83de0622042c1ab0d3e021407d8a1a810b378c34f86690cde021440e82b509ee0b04086866b0e5e19b410d8299053616c214cc6690cde021440e82b50d3e13dc160810d057e09e60f781890cf9086e336866b016602d42d840fb9bc619a43378501057e0b0434f80990f0206ac27b82b5010a2074086872f09fa280c0418a3d0066086c3fa8027132203ec0088367063a0e2419e80e500f503ee334866f006603ea10dc69f0cd219bc042881d056a13dc160810d0e5e029c00341ab856a1a7c27b82c10cd219bc042881d021a19ac4e5866d139216342c785dc8227049c06c8ae301f9043e0c4853c81f71cbc003408b856a0afc0c480878cde19ac2a040858cd619a433789cb093e021433880870cbe19b44e486f50a6224d412d862d0b1619da043c0850ce21a3c33586690cde272c24f81270d3e19b44e4850105820afc04c8781011626cc087858b0b1e24d4043852f0076233409f81131322385405880fa822719a43378501010a19c46f1808b136613f46dc8da2810f19bc334808b13661a3c27e84f70136021c0448416821f19bc33480850ce21bd433589cb04b6127c32f862c810f19a433782c1057613f404d80df0fea027449a8501057e1a7c04c878113223854043813f0076233207dc6690cde140415f82c10d3e02643c084fd0576037c4f080270fe9022e334866f0dea19ac4e5825b093e19b44e4865f0b1a18b2043c6690cde140415f82c10d3e02643c0866b1396096c24f812709fa0aec07f89d70136009c06f87f4810b19a433781270d3e19b44e4865f0a0213f427b82c1057e1a1437480850fea114411080d701aa026c04f809913661e04013899101120c94043841681130b646f140878b16142c2f340858d3e19a4337850105820afc71386690cda19bc4e480851376110c367869b0cd6272c24f81270d3e197c0448299042a06b406188350982139c089808b010e275a044c6e90cd219bc33689c9010a26ec22186cf0d3619ac4e5849f024e1a7c32f808909be178c2db81ad018620d426084e709c6043c04589d6810b19a43378085126a1ba4354866b1396096c093869f0cda272432f850105820afc06280c7106a06b410a82790546022426f80b1013226cc3c08449035606a42f38881119a142c25d408989fa0b0415d80de810b1aa434d86850cd619a433789cb04b6049c34f866d1392197c28082c1057e086c36187f501f6137422189bb018a031c41a81ad04f20a8c0898067012a1e0404280888537102c1d240858cde19a414d80850226031441a40898cd219bc33689c901f6110c4dd84dd0d0a1b0c3fa821b0d521a6c33589cb04b6049c34f865f018a031c41a81ad04f20a8c089808913ad03ee334866f0cda272434286c30fea13f416082bb01f6026c06f44e38d9e1a6c33586690cde272c24f81270d3e19b44e4865f0a020b0415f85b7035a030c41a84c109ce043c0338087012a1e0207dc6690cda19bc4e4821b0cd6272c2c7865f0dd2179c34286c30fea13f416082bb01f6037a1d2c3a5000d03ee28586690cda19bc4e4821b0cd6272c2c781d104b6127c09380fb057e0aec6f186eb09c605ac09a81e30d4219cc34880fc8dd7140427e832500220b6406046c38436049c228809d01a91ab66b680968d5719b433583fb0b0216a2351c2a301ae1aac343c6ed0d0d1a7e017866f0cd219ac4e5872f0cda272415d82b5000e002c004800d03e224d42c78e0b14d101ce0398aae8d33002400346798d560a8a33bc2bb056a07ca33ac66f0cd2157a2efc66f0cd214046e285628bbb))) (q (ReplayFast.packedGroup 6 0x116012804500660e92022c0450cd619a433689cd0582140427e84f7057e0aec15a800d00260044086809903f6037c410878512721fe404e8a5913c2164401389b705ba2652043c013000d01ce0098de8804b19ac334866d139a021415f82bb00e60094044808701160a7451b408b8cde19b46bb4087811201cc022866b0cd219b44e682c10a020afc06281ab010e022c04489cf010a197c28580e101f6030c01c808d015a380207dc3db004a02245148045147a05143358669015e277c3fc802705a903860228089147a009433586690cda273415d82b5136e16440f98938818b02245148045147a19ac33484fd09ee0c2c51a40c38cd619a43998007004a19bc335850109ee0afc15a803703120d9c2a04089804a01cc33586690e6619b41608501057e02240708311012e1e1407580fb042a031406189630baa386c5038083143a087e0048e06842b19ac3348839011201cc28082bf0582038404b878500d6269c17880d300d223e40a78a8081f7009415d8073011203841888215008a0ad427b84fd081a07cc07d42158cd619a433689cd0ff21144110802500e60224070831101d6026c0428501057e0b0404b8785075e06bc095850b05d2197c27783c5086237ac06a89bf0d061a2c38086d70d8e1b9420f856d096a15144e38485073503ee334866b12721fe401280730112038418880eb0136142c33689cd0cbe26dc2c8821e81d701143358669058213f427b82bb056a07ec06f8145082e24e43fc8a59014226da070c66b0cd219b44e6808501c2143c44280251c190386012804515a6298c335866905760ad40f98a7b03b224e2044c6690cd6021433689cd132a1434044880d13f902263358669132a0094336866f0582140415f82bb012e1e1401488850a4e05aa012c66b0cd219b44e68733010a0b0428082bf0112003c04b8785042a00944ca880d0a1a28dc0418e0714290096012866b0cd21ccc044800f000e08540428501057e0b0404b8785075e04ac04d8073008a19b44e6865f09fa36e419280fb05e226fc221833d01c203ac06180ed104225f42ea89c7049a021c0418dbc867b36e4012866b0cd21ccc044800f000e085428082bf0582025c3c280450cda2734042883901a60834043808300d223e40a788850296052428780b1142a012c17340fb9b7201cc01286690cd6140415f82c1012e1e14022866d139a1ccc4d382f7018a10e441c806b010f28f451b85db147d009633586690e6602240078007042a140415f82c1012e1e1403987f9004e00944ca888502c6387419e82f101f6053c7178086867b38b4043c0bd01760b6425d8086842b01cc6dc8214861710341f089b6842b0114501866b0cd219b44e689fd0bb6281c21c8e10811319ac33482c10a020afc044808b812e1e12044c08b001602220d5c5851ad5022e334866b05820aec27e80df0ff204d4022808509ee0ad4086830b1042027c04e89b71272105c045803b007a233c4cc813f05b22214540833c81170b3433586690cda273404282bb055a275c0d58025132a221416c8a0d010d01ce33586690582140427e84f7057e0aec15a80970f0a01cc04580df021a1fe4410830b013e26dc26e8dd51bc5022e334866b0a020afc16080970f0a19bc33684df06da08540458526842b0afc15686690cd6140416080970f0a13bc1ce81a101f5022e33786690cd6140415f82c1012e1e1426f836d098219b4294850b01360b340398085075e06bc09589cd0cbe13f427785450bbe15b40a786e112c61b8c10a808b0dde1a243608dd5136e11242f285e70b66386c2c8843b12720f1406a83eb0ff2126c054882089bf140427e84dd1b720c8a26ec0730cd219ac28082bf0582025c3c2866d139a02144ca850d101a28dc4fe808314291306334866b0a02113e337866d09fa0c744ca852704e90c2e50589e10106287a039c66b0cd21ccc0178e070d3201ca0d5c451075e06bc095850d004e023c18586810d661ad2039c0450cd619a428084fd001a002c18e814500e626520a2c0450cd619a433689cd09fa13dc15d82b503f6105c49c8591136d03ee3358669134e021447c854b0cd619a44d3866f11f2158c0368a38815b1b9436b867e811b06bc1d7808c808b03ec28084fd05760ad405680451c160c740a28089001607c2044c6690cd601263998e06808b02b4044866b0cd21ccc056844f0cbe162c022850b05820aec07d84fd01be1fe433689cd043e13dc15a89b705ce027c410810d009206aa227c2db05ba1d9a056c66d008a19bc293404581f619ac334866d139a1ccc04282c109fa13dc15d82b5008a043401780df0ff202b44ca850d13fa009c3c2804d000d02b63358669058203ec15a84f7008a043401787331bda001a022c6690cd6113c49c80fb0cda273439980850582140427e82bf0576011406f83250ff2265470e850d04ea1e144fe8145012e00ac016888502d6050c00340458cd219ac07d8045132a021433586690cda273428687330582140427e82bf0576037c4fe87f9004e1e143568098808b19a4335844f1272208407d866d139a1ccc04282c10a0213f415d80df06461fe40a2800d0982382425d8885015a1e14022800689831aac07d866d0cd619a427b84ef05b20d4c4db85a9013e15fc5288a5b149a122c23689c6889f19ac334882101f60b0427e82bb089e) (q (ReplayFast.packedGroup 6 0x285a1f5c7290cde19ac1f5813891b300c41ac83388bbf28b45138d830cea177a271c4e3067a113a2efc4fd0a020c6c13a85df063f19bc334831f067a23642a388dc945b360c7094a2982f204e22efc5df1555289e16482b50cde19ac29e82bf0a760d640c484ef0a0219d41ce803502a605040034a1f847a073a50ec2290bf5286e00982e2942b059c0aa4a13834206cc0aa4a0f8462037a506ca2714521412505c587090e0f5a503c5db0a2d280e040807b036a02624fec17502e127be17c82f493d7046c0cd808093c3116406f49df8e4637224ebc1fd02a927560b18154939f006458549cd99e2272e00c8b429393121c43849bd8596381a4ddc2cb1bd126d613281b1058526ce0ce8d9e9347176c28d49a18bb6165a4ccc43b0199264606584590875263e00c8b4e93070ed4179498182c6054a4bfcdb30c8925f6162807292f70f6c23383ca92db002c6b4495f879224de17c841905e924d626e8156908b006c57e406580322112030c0650002018247cc381105523de14581a091b7188430e828f0581235e11485f8919f0e0418982f2919b006459f488587f63732441c43105e91cce17c873291030034171487387f60f52438c58707b121be0b3885b8406055242cc019164d215608380f0908b005c5f5484386de0caa41fccb5107300645984837832e20d60b28152906303cc09781090a0920ae18682f290430c44179481f832205ba40ec36f05dd20663538698901f0c4417a480d88ae17e23c5c32b067e1e2c17047fd858a14223fbc2f907b63732364c6c90c891fd619683cb067e0f6c17347a183fa05640aa478f8bb616623c2c76b0f091e3608a80788f170f6c1e4476b84821daa3c2c57f0c461884328863305851e0e0f38d9a8f03076c0e5476d877a025a3b5c24305851d9e0f4814c84df12cc13780ea8ea3065c3a1c15f02a50d861b082e68e671aec179473182b604e2397c1fd02ad1b0e19784190d851ca60ac81528e03067c0a946f787260bca37ac3e507911bc60fe86ef82ae1bb60c5816e8dd707f40b9818b02ad1ba62bf86310c411b8e0cf83fe8dc307640e546d9827205bc0ac818b02a51b5e017800d058a001a369c2c51bad1b4600b8b508d9f07340b881d102ea0532366c2c71bad1b2e1f083c88d931b5438346c780260b9a361c3691bb91b062ed83e50b311afe16386b28d770da419546b78026053235ac02f020203da359c00b1c0d190632085ba8d6306d404b46af88162a22332c27b1b69178633285e08ccf1e343c740ff8cce03fa061c2c5018502b609480ac818b125c06240b98cce02e2023c04700491ab63368de08d5708ac6d246a98cda283a07ec12701f919163308644811f04ac04745698cce15a206cc12901b1035609480d481af04a406b46298cc618a2316c6630c5918ae331862a8ad7199c2b546978d661a5a353c6e30d751a9637186b68d431bb435f469f8dee1b2a34ec6f70d491a6e38086c889cf1b6427346998da6139a348c6d109cd1a3e36784e68d171b3427342a38d5e0a8a092c2c51ad90446092811085bb014c16e42c18cd20b0207dc66b01f51a263368dae85cb004c172408984aa0222342c00f1b211a0616287a08cff0ee46e74677801e3672339c33d1b1d02660998098812704cc04940978266025a171c2c505c50256099809486730b2419c457b8cde15ea173c2c505cd0f5616583d487a70b2c1e942e1858a0b8217ac2c705e90bce16382f287af0b2c1eb43d985960f6219ac2c90669037e09880de866f0b2419b433b85920cea2fec66d0bf91976334865c8bf719b42fd45f98cda17e22fbc66d0bed17d633685f48cb719a432d46598cd2196231fc66b0c7d07ee09981fa8ce30a8c2738dc10d61182e35382a28bcf0a8c35986b08bcb045403d42f7858e0e4c17b43ff80660ffa1cfc46d065d0e661cf84ed0731178e380869c8bbf00644ff45dd859614222d3c1fd0a99168e16585870a111646233832e8b1b19b43348085134a14344c1456d810a19bc335896d0c062682289c1151be51446415806b0eb5143e2ed85be889f19bc22785110a26143c4bf45118cde19b44cf8511130102be00380af0199138e33684e2889f19bc336844e8a5f16342b68aaa89c7138c29788450a1a20fa2c6c37506ee2a82034c83111b601a43b5456d86e22aea2b1c46707990c7e3378669063d153e321860a8a9b08dc0e744e38cde19b4271454b82f205c2298c18b02e514be287851111b5138e47b88430a26236226fc11501a513760fe81ce898310741e6444f90de21c4286885a8893190c2a944438cde19b447088df0a1a235a1ffc11501010fae0ba853c874b379429e436d867e0caa1a3c2fd05a50cf62a6854b01090c861b1853a863f235c4c1854912fd0c2e411876885bb02d413580ea8583133432e429d89a610ea10ac54f0a1e16f20fdc3c30386025a0a2c31f09f60c82086c3b90946141207fc1a50ad503ee2d384ab0c7d03ae097810c81c3115426883b30a09031616783a9068d030e29c8e30815b111406a408d801e052a045c12704ae00ec07f40898cc612642c9862c809307640ee8c52808b160416583ff07ad009601286690cd60124022800b001203aa012c66b0cde14ec28082bf008a009433586690e6619bc27e84f7056a0d9c044838905e60c946dc810e811319a43358501089e) (ReplayFast.packedGroup 6 0x10cc2c283d48d5308cc35440ad813a02b2108c27304223722349c351067119f6232823501bd19d60e180988ce7115423180ce8cdf002405d466d88ca17f2335c3190a5919a6241858707ad199e1b188808cbf15c42b04627894612a41eb45e58ae214fa2f0c167040a0552012c0251369177e01287848b6b009441845b3804a1daa086c0250219038601280e08b1f00946e8458d804a1aaa2b6c0251bb11416012882e8587009428241f9804a0b0a0fbc1f9055e07da2b5c9270f6e027c4054569935e24c405087f08a9308f40e6452f88ce35ea288c09700b514061f283ca85030a0432244fd9b62191227bc48701e51316262869289df062c49a44e38a361e842df44bb80260522228c0330bc9113e0ac813a888700bc080806287d7002408080c0875f06440b943ab806e121419d437380620d4c19c436b864a0bd219ec41d07910c8600882e2863f190c2dd42bf847a05ca15dc1dd02750ad61b4836c84eb05e46f342218b0217720d7c467065906ae2bf85aa834b275c0e5418f8bb616ea0c6cde50a810096012867d022305d4376410f8592142205cc3430655012e391868e808f0cfc1ed86c6804b011c1638509004a0fac335866f0a76012c1a8833f01720cf41958191006628c205cc66b0cde14ec025853d008e0ad41b182bf0312004c6e3404b804a0fac19e804b0cde19ac29d833f01720cac54540b9808e0fac02580250cde19ac29d850109fa13dc27783590172064450640ff8662122a063c4391bb901b621c82f48097011c025866b0cde14ec1ac8153059a14f4163850109fa0afc15a8189028236e4192806d05e502e601a83891c0a01f2025c047059a19ac337853b0a0213dc1b3853d00ae012c6e3406d8666001a012c675008e19ac337853b004a2aec6c18a950e5e29f419f866d0cd601b456c82d707b616c403ac1d1039501b619f806b159637ac218833107a60f6c16b406b87c20b5a012c72f064e011c33a866f0cda13dc277806b0b6606ac2c1857d15962b742458a7d15b211b403a80b9004a09fc063806d079a270425f83af031a3652063c27f0b6619bc335895b138617341d789b901fe12fc36d8db11b2900963368669004a27142c781ca817319d4023806b03562b2c2c18add08da13dc19384ef091619bc335853d0a7619a405c8dfd0efd02e6023866b0cde14ec29e832700d619d40d58acb0b062b7423680b914fa180c0e740b989ee06ac2778583091619ac6fe877c80eb19b4335866911ea23c4479806d8c0635e2035c3270cea274c337866b0a7a14ec023866d0cbe14042778adb01720e6c51c8d8d02ae054c1798ddd083237ac06380c9159601ac03687570eba1d6c39c875906d60dcc22880750ad2142c2ed810f15b219fc25d85b080eb1b9436a8493079901b633a866b0cde14ec29e8501064e13bc05c839b1472363402381571bba031c064806b13a619b4334865f00ea0dac1b9806f0e6e1d243a7874b0e9a09fc110845100d901d633a866b0cde14ec29e8501064e13bc05c839b1472363402381571bba031c064806b0cda19a43a387710e761dcc110845100ea1a0c00b80d680eb0a042638075022101b60d280ff0db61b943738db1031d01ae19f866700d601b4195406b93a619bc336866b0cbe09d41b583730a2201ac1108451105220b40d7856b0dca03a436a80d7093e020c3fd8059142d09d6337866d0cd619a432f88e511be238c47083af035e15ac36d86e50dce36c4412822108a2131c140818f8bce1b543138644821f19bc335853b0a0213f41b18324817302e402381530cea2b6c337866b0a7a14ec163810f031e00b402b8006831f011c17a82f902b20c9c337866b0a7a14ec33a866d0a0213dc1b3867f101e2b4425d85b113462b62087c0470cde19ac29e82c70cda0afc15d82f10a4e05ac0a08de88173011c337866b0a7a14ec6ee81571bfa01fe064807e810b11b41e640478cde011c33582bf056a36e4087866f008e19ac1908e12808f177c280867509de0e540238abb15422ae428084fd13e60c8c181831e808f19d402382750a0213bc2ef8395010a00040c78a390a5e02e2156c1790db1063e0198084831b03fc4b08704817328e45688aab0a0213f415f832313fe025c171830306c61da40418a16810b19d40238ad104ea0b1428084ef0bbe0e5427e82bf0576021451c852f000e004c191816b089d021613a850109fa0214006836306460b8a042c5010cea13bc2ef83951c0601f2023c5df0a0219d4277839509fa011c191831e808f0fac221836f04ea140433a84ef0bbe0e5433984e302a6011c04285b50559011e0c6818f13a219cc33686690cbe13f415d83ab0a9202e44d286e70dba1b7c3918dbf0bc2248402384bb01be22e43f082590442179a156cad7056a0ab42b644e38a0219d427785df072a19cc221836f05f209d427183030b1a15242da8a090c020cba2dac66d0cde267c162866b09fa13bc29d853d0da614241b185870b0636b421d891d1336163c2da8ae088870be413a82c50a0219d427785df072a19bc3368aa90e52110c2c68549133e23743698509155e160c2ed8ab091bb0ad41568ab30adb09142b64729867a0fae337866b074909d61f584fd0a020c6c33a84ef0bbe0e5413a831e87d7177c33a8a9515762aac56882fd07d62994169866f0cd60cfc1a18541030a)))) (q (q (ReplayFast.packedGroup 6 0x390600b8b149c7f005c59e4e3d8526156c3ac4e0b86ba382a34bc6970d8938ee1c88383058538e61c88ddc9c6f122426247a183ae1e8271ac375065d3876244833a85ef04c4159812f057207cc05f407f85ee0e4c0cf877f0e02387403f4dff8792106435d8ddc93ff0c2448649c19b3237fc19d483193fe20c24afc3e312be38b2418c9c1071220c2719c01916791a9611485fc8d331a9434c47a18f42072a718c369010138be17e8e2d87c60b52714c6a107d91e863d08e209c4f0f843a74e258de61a6c2384d9d9b3a29a2711c4891b3138860eb813a8a37176428d4e1f82ae08940a94e1d837e386e0a98157040605aa70cc0191611385e00c8b00814b08340aa4021857600840524e1585fe1cea709c4e909ea0e52708c3e705ad383e1f083e318e53836229840e9c170d9416147338e660b4a1a6c031069a0b0c1be83389bff0e141a6476d80b61db40314197832e0542288c26704ca37fc158826704ca1442704c453082d381e23183249c0b00645834e0385821872700c209033a055a6ffc063077a016a1abc28303f10d361a683569b4b368c6d24df9850637e26fec4f513a226926fdc157036605aa375c6eb039d1b7e6cc8a950dbd1d5e101875702a937e614281569bef13a427584169beb192430d4dd5870215cc2b040bb826204bc05d4be19baa2f840eb8c029bdb108418a82f49bc70a4c32d4de1830e05fc0fc4ddf83b206926ecc2ff05fa2c226eac1d903ba2f520d2c13b02b206926e8c6430b79373e21082f49b930bfc16a4dc5862a370621482f49b7f103422f80ba9b7b1284254833a9b7310941ea4db585fa268a20ace2b082920c64188d988c4f120c36e86271b3136ce0ec813a882b27bc16a4413882a13cc20941c983fa0722302c6050b350d5e1ab82c29b5f0e1c6d3c2f31bba0ce40868d989b4b2f6c1f38c309b470f841f18be09b3f0f2c6cec2d708ce0cfc19d4d9b9ada1502332c6610cc916d601785b486a700c41a948dd858a2372108c24904211d2618687489103220419c4d8d87623632504c225141129961a88a64815b086405642998cc60a626bcc5a51af1365e008840b1b99110e00484429563160c6cb46ad84661ab2528c26b156127fe01a8a5089af135c4ff4a7b852a29ea354c4610d5119b611a866c91c70b1447145cb88ae172a33ac3c30ce9283e2318a0e85bb12b416e4d95876e02526c8c5710a51363e0f581469b1b0ecc1714d83841a055a6bcc269045e18fc27985fc9adb129431f4d6b84c6184c31f4d67801606140a44c37983a30dc1b78c2881af1a1c06b4ce18dfa18aa626c21b0bf5127e24f862c96a315641cd4ae3825a04bc07a4ae1825a04c40664add8bb6056c28d44e38bb6138a56dc1d915b305e409e4ad78ae2157a56ac23d0a61170632185c095a708f40b844c580620d6419d408f898a023a568c46d0659131e1ba832a8503131c140458f8b0618821b9c439041a03421a9c353001a0dcc19d89c10b1e0b8a565c41d0de92b1e6e682f910392afe4eb82c28dd3128c3744abb9c56377255ccab9189a0f8c6544ab987c20f94621436b95360daa058c22d01622ace22f80de950706442a84a6b950607645354ab180b212c2557c1bb01312aae200840705852aa61a8833a954308343bf4a9b85ea0ecc6ee41f184ca07c20d8c26d0362062254ac33b07623662549c57f0c5e1882545c3b50af503ee29f80fb0a852a061fe8a8894fb00046f84a7b89b6196246ec4a305ca0ee446e4361801a0d82372c30f1b99189e1d885870c4e161c43886e507ad29a61f183ca87eb0fd421283d285cb0b141724a658d26132c19d4a63862214aa52dc1630a55296620c80cc94a704b4098820d01952946099812d071201ea526c1d7039909e6096813104f128fe18482fd13d928f6115822302a928e613282690a8528de1f38a3586120b52518c00b030a0532516c033022a289e2898a1781e2129c0754a0d8a5208bc2cf81f49413088c0a549ff858e0b242aa83b5072927ce22a843a93af116c22982f493a7175c2e884270bf9274627484f5073527160c1817d03f1270e0bd818103f1270601a8389067122e616382f11172286c25482e4936b1e144c1857a934b0bcc6ee84550649267e0db87290f0a0bca061c0c30b61266e1c6833892c3081c0ab493582aa0a2c1118024923b050c0a948f5844e0552478c16311cb08a40aa48e388c2117417248e189ae237e147865891bb1324161845508a60b9245cc0e109a20b9422982c29103004c173833b1436116c26584a107660b0a418c2f31bba0436264810c905f0ef404c482d86860b4a025c04b0c5120a623683ca896312c40754825895a03aa405c14d045605223fdc30905a51e161df857a8eff067c0ab477d99de0bfc670477389520b0a3b5c14904ca052a3b4c439019d1d761d8839a8eb717442eb84570bf91d6626b865a8eaf08c4065474f85fa0b523a6c26d03f1043622a810c8db71b6c50e474b89460d9a3a4c34f061e0b0a064c4d907320e6c1d980c905e91d1e0dc825f03f11cee1f382d48a5b058c2964739848a03c207dc01304d214cc07d82e68e6f14f429f8269095e18fa397c729076a15ec1ca83990386136403c4729876a15640db857a8dcf0eec2bd46e588a61b7e26882c28dbb120c19d46db8b8a14222e5c5cb11ad1b6622b85fa8d57) (q (ReplayFast.packedGroup 6 0x35c403040bd944a005c4f34057817a015c13c829f002e27b214fca2b026300cc15e40bd80ae02f457083d10bb902f6096812f01e600cc519408386a20b8a02bc05705d2294c27f84f1025a04c44cc405780ae1034096813114b2020a02bc0bd00ae13fc278812d02620014066821b087502f639c8056810704b4097856301e501be14f80ca80af1034097813100ae0bdc00880bd07b604b40988e2b0199015e20680831492295c15982b903ea04b409880cb019a01bc0fe841900ae1b845204057825a04bc1e483cd07c2119c52380f3002600cc01b80570299020e206812d02621d140eb81db14ce2ab435f82c71432033420c8a01079204cc097813107c602840518a990e6a004c0418de914751d160968131019615360fe81ca881b04b40988aa5081a07f4065440d881a15341b9440d858e001c019874485ef13fc27c840d025e04c405e800f05ed1ce63668503825a04bc15982ab09ee091401b80f086e70004096812f01e101a603483730a0601a427b85b58b0a1422281c4f1025a04bc27c80050596122c079437393ee36a2037c12d02620dca034c06f006601a21e7c03301e50c2e0c8844880df015c034c5b5025a04bc0788ecb01e5015e02b8111130200040968131019a10640348a2f13e22adc5028a9f04f2054c27b8ab5027e1b3405d8abd0dea292a034c131025a033406581fd00ae04444c08777000213fc278850309f201a427b843b0d9a054c09f80bb082201bc4d28369039e08dc2c88ae280df10646e682e705e20cfc29b856115920f3476681ce80d304c409680cb03fa015c08889810eee000427f84f10a0609e41cb8323061601a444284ff0a060c8c4f4806f13b501a627f8503130209e4191806900023734098812d079e0332034c4ff0a060c8c4f4801900d10c2e27f8503064628ac037830b150e37341fd83fd155a1e0452443cf879e1ce2519c01b13b700644ed477782ea1bb45428a2500ae279c00084ff057204cc27c89810bf629e45028a7104f2054c01784f714ee04fc50886cd0176020c2088a7f14860f942ed8776940b13fc278850305d20c0c1cb832300dd27a61858a91060627a239cc0050a1116d615e84f789e20acc27c82ab048a122c57142bd825a04bc15982ab09ee1ce202bc057057a0acc0c48133025e16d4017805c8b6b0af41598189000216d44fdc0030a11015e15982bd0312015c4fbc4ff09e204b409882c70596032c066829f841a10ea02bc057053d208e00d8a708eab160c6fa474593ee005c519406f826604b4037406989fe0ae42fe8133025a276c4fd8a051402176c034430b947e27ec17f8aa680df208c185875500de1d12185c133025a0c2a766c467046e2b8a564cac9098e28ca2dac12d025e0acc15585b51d9a161c39c4ecd89e204b409784f90916186407845b589fe13c409685030b693b2e30c84ff09e204b40978131043a13dc52989989d93100c20482c2896712cc0754ec782c205523a6c0131d7e05340af874c9d8b238c2fd4d658366055c14881f8959b004c75f8747029906ce0aa81b302ad2a5e22c80d2811b058c0464a8d88aa359252ac1bf013112ae22984ab0585293e134863e8d3f0ec4257c367095e14f2226c2c9089911c6347869f08e106ae31781aa948b29145468a4f07ce2b32522ca55148a0f9454b4a5587c20f8c52a435784ce03aa111c22306ad1d0e0ca87429d8706744b04ec1894213341614abf957e0e7275fc0130295182e279848a842f092410b43c3878615ea235c46b0e11085e10b860a9d7b16041eb4ebb851606dc0fc4eb988c217d275bc57f0b5e16a4230822f0bf53ad621480df01953ace2b88eb18a7e14ec757c26d095618fa756c4a108a613241614eab9b5a14aa086c10d1b993aa611480ce9d07088c11485aa9307091414380f2821b0b9c08683d68b373a0c2cd477389a20e6a293cdcd05c6114c3b943138626260c2934ea781e2133c07b4ea583de052a751c389138102ce02a80b30961199625f8664869b00bc1a64e7d801639f272dc0371cb5388e1648da891bb2374363429b8cc60a6a439c58110e5387601b8e1c938300dc711434d869a11fc4e04ea1820203c21a6c9c108ee0d3274fc2c71ad13a76317861a9d372c640078b289d330b246eb4e97800624d274ac2c905a120c601a88309d270dbc1e4881d059e0caa748c26903e93a3e00c8b0e9d1b15c42934e8b97f6005c59d4e898c5e14f2743c3e307913a1620e86ca9d0718947414d9f87c2367a741c1750a853a0631785429cff0f8c4144e7d829605340b089c29cf708240cd81569cf3006459b4e7787c60bb273ac019170139ce23384c485db0bb41e44e718c5e14ea737c1bf012d39b615482c09cd70f041924e698ae214aa733c01716f1399614a865c97ef2fdc00b8b369cc718ec2d84e4b8c5e392c5494e618c5e16ba72fc16302910bde27f84f9081a0bda72ec51103e9396e1be838505860d542d6c4770675146e0e8851b0b591b0e1f08414810b11b436180849cb31cdc0a64e57847a1baa72ac017167d394e269865a9c8f0e246ee439387261c0403f8e470a460bca55dc3e31575394600b8b2c8c6316b42d58631081d0cde23b8336926b26040b1814b126a0522727c3b91349393651e80249c97186c724c2890cb9391e1c9819f0ac139162d785a9045e1b62721c1db196d) (ReplayFast.packedGroup 6 0xea43cc86910f3620ec343802b01b11a6644f88951196231c45b88a7115e23040e383c7059e337a062c0c501cf225c45488891156228440088ac818b1984062879d117620f445988c3111e04a40158497075212e4073837a818b198425f88030752031404d86990f330ea433082cf092e12cc3cc889d025236ea259c4bf0cc209ec2dc8a9d1bb5031625980390189200e45888b51132228c4458801878e16e40e38d0a818b12fc33083a9018a1a6644d879b117a09ec2dc81290922376a062c3a9148a031424b86988fff1ffc4018801017e202424a8807100a09ec1d48a450cc212fc2dc8dda8167099c0594dbf802618526dec30d1b6f0d6c170434986920aca6d7c2fd0e75369e2bf8e609b2715fc74e442f8b0a10ba6c6c3fb1d79174e1be882a844f089c01a850306fe1a4a2e8c5d30ba20a247294d7784ba37e40d98d768cdf040433741a9885a0fdc159408b8352022a6bbca3d03f12ae61d983c100f50c5e17a82f3062e2ae26b8ca570a2635a613080ea9acb033c33e85d287030e3c1c04d0f89520aca51dc155029628ec0a94cc99cf606cc0fc496183362582571c67715c53166141828d01e12b8e39a8ae183d207e20fdc1fb012e0ef429f4acd819610ac06f485586e20db4173469d89f636da0ccc02d022a06640fc82c310a906660168199012201e2217c42f07ab0f6411fc3d51bba2a6c26584a113ae0aca108c249038e084434e823e9593118c22f84fb09e637341b3467b84260352314c6290cf60fb24f3c12913cd088e12e8222888b12f4222812907460bac20fc68b1b26107a55fc4cb07620aca55ec4610bf12ae62688526956f1ce42844225850605340a5822508192ad66c6882a955f203c4108311155b134454c4aab81f203cc13084b0954f05e40b74aa586ea02e254fc00f1d49024e0df8092944b0bcc6ee830f14492a6600882e31b9a0ec44404a9185e60bd41d884f0950f28e40a64a858a7e150c31d808e8e8f01e43a3808094ff258410382910195145e2b3851694eb0bf453a4a799ac607646644a77996207646a14a7586122d72047c1c1044a07e2045c08b0076023a538c6490abd29b633082490c0e25fa531c2a50562068232cc4cb07350d861fb82e107a61b1c27a84f305e20d8417383d714da00042c385850676384c32c8559036314ec0d8853e8cb313d417884e91c260e5c53186750132157c154865894c701e453d8ad6901b35dc5318233101a203a536c32305c1299e22a82b2893f0b2c16280031b7e030212dc25b093d2966261899787461b52291c1c10a461e1228fc51f0d11204e2b3853e8f2f08f469146c989721b222f7c5ef0565127671c831c813f00246b4409d813a1e5c04f888c813b028c04e879a892b125424e8811091e204a24ec491092e205224ac49b093a12544cb4253856616cc129405189f6013c02886750a79295e53e8de894a70ee41594a4b877a0142524c465046a17e2025c663092612e4300804a86f708641bd4a478a4a1aa42fd857d0b5d290e249862c9483097414281f88c1307341e585930c1128fe009815302aa3afc51dc149110b0a2c442455d8ae21572519c3f105651d1e1db8a548ac72a54218856307120e141e98dbd0e8d28be1d982b2945710d46ee4a25886e0aca50ccb3905fa2cea3bec77d04af0c0c1848cda84a710dc6ee424d849a095c129888690eb21d424b886887030e041594a1188ce03da502c3c7151e36ea500cab91946332c1f38c4893ef27dc0eb81dd1a1d27de64481d918b10dee05080d886530e84194837a93e3097c2a149ed822a03c24f4c4b5078e10fc714869093cf111434749db85620adc0fa49c5899637724e1cddd1536132c159499b822a03324ccc0f304c2091249ac20d0872377417a815702aa24d41b5852512df018471e85d4926b13ac23080610baa156c6f148dd91722c9459981db162522e645c8b4503ba2c5245cc1d903ae2c7a18bc3b1062e0b8a02bc58107f6015a086c4530875015e1ea80570219221602b8e4c8a4f015c293488180ae3b223a6c0570e9912ae02b84aa9047015c75d46df80ae1b7a3bbc0571d811d4e02b8eac8447015c111474980ae2b323a3c057157d1d1602b8d64869b015c1a6473980ae3a5a39ac0571cf9189e02b8e0a8c2b015c49a45df80ae396a2eec0571b4d16ce02b8e3a8b1b015c313456380ae36ba282c0571bc1140e02b8aaa86a7015c1a944ff80ae270a27cc057138913de02b88dc89e3015c45c440d80ae1d1a1e7c0570e910dce02b8880804b015c01242f780ae177a161c0570b65038602b80e0857b015c2c642b980ae1412159c057058507e602b81f8855706f43c2405180a22aba14fc9af1362180c4b742798026052450d85370a55089e01a8a64826700cc08e8a028263045426f812f819a089c06f412d858a086a05ec3510d26000417140bb806a266a034c2370a9d01862c185d280af018402b812d025e0f3a02bc057017900f6402803d0ea5018602b8061026204cc512406180ae09e40308a6d058a01a40098de9017901a613c84f700ae01845368a7500d2119c05d83730c2a0cb419f8542817713fc15c82b309f206bc19f82e70a8618bc0f980bb082109e624284890a05018602b80611422119c6f78a748267015c13c882280c3119c099812d025e0acc155802f01e20914244806914ea))) (q (ReplayFast.packedGroup 6 0x28c3318a430df21bec35083e9017e03fc09386d514ea2b12093c2fb060a350207fc91503c61f6a05fc663096a18045678d471ac21b54180851c81470f1c24780a3122624e43db8661025203fc2b680bf0ad606da07fc8d5112605b448440a381fe019c1e3848f015a1fe43ec87a70cc2049c15080a30ada064a051c3c7091e02fc3c480a3036f27a4640830118d9049e24780ad0f4e068c13f8661036e15b43c48127014615bc15141b78f4e064e0b687ce81ff0f1c247879f015b028410c83ed0d8a025634680d480cf091c0fc828300ce0254128824911490256033889304962422033c25904aa093c443405180a2019c12c82551121019e4648251126101460fe80510ad223cc3f889c7119224c413f81a30252086433086791b5607840b681ce80a310f433184990c5a1bcc3918db10bc6014448887b511a624cc448812904fe068c25f868f03260eb403387630d3a0d6404a405183c61e943f9827f097e191430187cd0ada06dc3c34027838215ec2758da70b5e0a1c2c085430b161514067814f0aca012c02880ad004e22f43f289af124a26c447481290cc6086425f827f0346179c07386fd053e096c2b68814815b02b445f8251124d02b612c82551119009e0568129004d02b63f480ff0fcd009e2c580ad118226dc49488ed0cc6290c10c81a30dfa179c13e8027106502b625a81c10af6151433080ff117e249c475821904fe068c1518a6d01d225c42b680ad102d03fe25a81c10b1615ec2a2860114861bcc6d882810c8a09fc013882680a326ac45d8923135a1f8c47389a904b204a410c827f034612e430080e6809713ac27980fe804f070414681f9048e15ec2b285430b1610f4279816b0d6e0534518805106ce0c9c1988027025604a439e40278096112c25f840d09260dec3f28987004e1dd2249c9890fce009c3bc444b936e26c43bd8663096a124c521872313160eb4347440d8cc212fc225837b117a1f9420688e88897198445f87e711d6103610c827f03461a8a1bdc4930c023894521404b924e243449489250ec20eb402542b785d60e8c1bc42878aae237c0ab427784663134356424d850e03420f1c0a10432022412a86f91b5605ac09a81e2846b0704119857b046a3b0c0fc4217806e0ce20f9c4b9097e26e20dbc59301460a6206cc1c10af608cc0158507036e16bc2fb824d041a03620dbc217046611742fd81c10af606dc25081f31c02001420680f6849b17242ab8156842f08cc0e0857b036e11742fd82b3038208cc10b8235830605aa10bc1c103f2067432a85070aca134410485d683e709ac70081f8836f000c0e08233042d0366283875b0bed00ae015826301b208cc0e08df903f10366015826302aa08a44118152805703640f988e50bfa06dc06c8639056618ec2bd802b000a17ec1078655046a208c1468565099603e211ac0d902aa07ce11981c10d5a17ec107857b033a07cc0ab420b800a3a9a0dbc1b702a507ce11481c1046903660f9846508ae036406785f3041503660f985f301b200ac00181c10a6a085e0a6816a8417054c0db828b041d07ce0f9846508ae3aa42fb41f38056119422b85eb0bda085c283820d0eb50366015800304d208bc6bc85a501b217f422b8535041605240f9420b838215ec0fc820b156108d6105820e842f1724067420f8c7607e20efc6610986139a089c44b06f5039e330897e81b308bc2d285f6818b05240a3800f13b500ae01585090afa170c2e280c481af315c62e83e118a1031633680ce813b09ec323402b805617dc2ce850880570adc157820f046a08bc11982290af614cc29a85450a12051c2ce8eb90bea13cc21e845708ba18fc6b582e10bfe18342c38611013a00ac06280d71216213448a89191266240c494892f049609cc0d383a909220b3c25a83c7151e19c206bc0e701ae253c4a8895d12aa1f2406c895881cf21b443f887910c621f43ca80d987520b3c0508a0481af069c09b80d712e6259c4bc897712d60f1c1678ca281af071c1398a5f0421031609487c90f721e543e88137038e2972015c0c501b200ac06b80e70b7229ac56f40e782521e443e087c5026e0f1c53040d784a212fc33080d7034e19940738943127a24fc3dd83a9059e02846dd40e78cc209dc27e821681af198406b86450e0e1c242f381a301ce044c248849710ed044e435848f10cd039e33086d514b20ea443287291081035e13b827b109d00ae25f866101ce191438380d70056212c424849107521b5206bc12909c213943d487af0f620b3c259402b834e12fc07386450e1219842f3824b0f5600ac06b40e784ee09ec47d40d7897e191406b870281b3198407381a701b224ac48b87b3120e12e424883a9025209dc125867081cf1984429886910ea1e4c43d827b075204a436440d984a2069c09b80d91282255c3e18277097204a453640d98cc209ec06c897512d21f2c25c8491075204a433840d9838e324464d86cb192d031633080c51292243c4c287d512ca217c09480a1034e04dc0ef40c58cc212fc06288fd120a211c3d6827b0496069c094897e818b031442b885110ba200443040c584a2069c09b80e7018a251c06c87d281cf252c3eb80d982521992062c4bf078e333453085b9127609dc536409d8d32031424a87ff01ce0274126812701b21e7441e802b0225036633084bf1006) (q (ReplayFast.packedGroup 6 0x1d0401f8810807700ec020876e874f383c1d38d42888b097c0fc443d886e271220fc36903160ffa206c0b301ed0ff613780f687f300dc2c643ef806e122407c43e987c20bb212ac5990b2a095431543c386861cca1d9c18b154d0eb625e82eb0882107a15ac65f056a17921d3c3e718d90dee00b8b5c86f32d7400b8c1a86bb00bc750432985921a52190c5db0b790c761798aad05e90c6e31b853c862f2a5419d835505650c2e1c582b2860f005c5f34305861e373a180c23111e90bee5318e1a857b005c5a542b7802e2d3a155c01716a90a8e00b8b3885432c9c00b8be8853f11cc159429b83b209ca14cc5ab0b5e117450e42879d6a034a140c65b0b06197213fcb8b02f22fba13ec195024e332213dc20d01a509de00883fd1b9909ce0ad813a84cb13b424e41f38b1607ca12bc257143104ce276813281f703ec35b425b8592086a128c28509f1038e11580e280630b24018404b80960942013c521004d035600480d484b30ecc546425189462afa127c4db1cc9092e2bf8630849315fc72542478cce0d8c0c28d670a4614fa11ac1670be214a2117c3c11cdd08664cf815284270b146bf42119612006460e4205876a1592100c6490eb5075e0ed81d683f709bc2a141f381ae0f941f38cde83730f8c19e41b7896e06e2024c1b719e6012464941f1880a07c20f0c6370c39070e0e183c283af075c66a41df84e608420dcc329092220620dbc1b703ae076463941b79c8631120c9c293050a1872012c0251bad03be2698e4881cb1884266861c81c706e46e5405989e613ec1b34029837a15ea012cda7005209942bf862f0b5208bc071853b01ca03bc012815304ca0af409f8058804b0a4c0124059800a0aa414482950312016407840ef858a0b24317857f0c3a364c12184a30a0a0d9a072c62f0afe16a46d3822f00520994071853b06ba039430e82431b5a03ba072c53b07720d7427d822f01ca0af4077c02502a50396117864d1d5617ea071c62f0afe06f416181f90c42187432886530c9a11e404584fb0aee17ea045c5ef0af500a62bf862f0b523a0429e83bb1bae0b240028003058e0b1416581e1032603bc26d8295005218843748367056611942f5899b01ca0b0402d857503f500a60c98e811bae0b2c077829509b618bc29e84d70afe16a41dd82c703c20b146d3822f0b1617fc12e861703f215e42ba81c10386077c73285eb0b920acc06780e3091a19f404d81b700521c5c389870f0e321c441e3844704b218a2014c2990e4e1cac38f871b0e1a0e9c014808a836f1c74396870b036e1c52077c62f0afe18740778d92832715fc31785a91d0214f41dd8dd7058e0b2c0f08da70776034c06684650326364c25181e389020aca0c9c22f051e172428f8a1d032615c432e41e188ae06d46c985c7053906d625184c9056501ee002808100f606d452041df88c20c6a0dbc03b0535068e736857a832712042758d931526192c1118a1d0af20594295416d86ee0c2a095c47d056504a623a83f907a5018603680c7087208346c180a501a6149414885d50ab60182093c209040a07e2089c483066903fe1a8808308b60b9a074c3510d262994544832107662202018c031128903665258a5507820b8a06ac1011b850186063843900c21d642ea40bf877202b6230831c81470e141be801111022a641e782e68143005c575409d86220c5a04ac62f05c63a04155853a8113181c2a94067859616d2028c00100ad00ae0ad89f6804f036413b845708ca009c015814f019d00ae1198d830bed009e0e0857b01b209dc230846508ba115c21e84eb046a1514119802b0b1617ac2d78da70a861604143802700a2019c04a87b30faa1fb404484990de61bec6d880a10e52012c3d1809d0fd5028633085650fba067c52c812b0d621cfa04ac1c10b16019c2a1843d0a8a028c462892d131a02840568565133a053c04a848f093626e440d80e501a102561d18219025202540ef40ad8432028412881290cc210f4394804b11de26e40f9827f0346123c2f382a30ce21b1407483ef060e044a051c1290cc210f40e0849903c6223c4878259017e1bcc37d8db114b2246c394804b11a224ac04ec27f097218043224067937e24bc0f187ee80a300ac11980d9046a07042bd827708ae117423284610bd6009c2758da70b5e0a1c17a85810b1610f427985450bb2159c0288729029e06740fc824700ce028c04e80ad01aa26544e38939134e122c05084bd064e05b433d40d58252198c24c80bf03c603fc37d8921097a265a056c90303c6258a04ec1f9048e12fc04e80ad024e24044a9895b0142086424580d5064e05b634186b9056d049e3308129093202fc0f186fb14b223fa056c94d03c623f204ec5b904f6084c04e846b0401028e05180ad0f7a1f6404e86ff017d02b625f80ad0de602fc3e387f1013a122c38283270d4e0adc3ef40bf893218b2056c4bf1b621ae404e87bf0f8a0bac1d1848b064e0de2051c7f30ff203fc3f0848b093218b425e82eb07460c9c37986b906f102762dc809c80cf07e4123848f078e019c0518661015a1f643e387df0b720bac6a240ad815a244c222891e814724e405687f880cf12d41e3848f02b2198c52186f90df61c8c35083e9017e03fc09386d513ce2a8c17587e080a3150c21e854502b215940ab804b00a2123c1e384b500ce) (ReplayFast.packedGroup 6 0x2804621838583b61e3a1bec0af19460f0c5cd43779bbe355a16cc59d199d04a6282855d0a8502be21880af1336377417a8a9b0722118c09482b28573056c15d4129825204c2095c173065e062c7184119821603da077ce090c6a03ba076c2370dd5032600b8b46815f02bc2188377075502be09580ed02322ff408c80ed09fa30b411e8431015e032417a836b09ba19ca076c12b015e032407641fb87ce16520d4ca3103f6359a076c42f02320ae427e8119083603b466e8cfb19fe0eb42188deb05ea062c39482f902de0b4c0ba833f0a7d03b60578119058e10c417a8a9b064a19cc22d846303fa0f4c06680ed1b0e287c6ae878118fd02be05781a9025602ba15cc01716dd06a60d482b905b10dde6ee83770666371a15cc2f51bba0e141e740af823202bc10b837d192a10bc680843105ea106c15c82f919fe33ec4d1815b1679125e29883ac86fb0464057821706fa2fb420d8562885b005c59543d1802e2dc21bece57015e085c08c801709fa2dc2057c49706ee000421882c7015d0dde0008485085902be2738a9b1bd60f441cd837709b202bc1be43d187a2377454d86588beb2af429445f3855a2e3a24bc44d092d15f60bc8ad28ac7377c6154497823226f427e8497197e32545f682dd1989125e08c849708620bd46ee8a9b05f219641e983db05aa302c69382dd1a59125e1568ba089272ff472b8c2c8897282c24382c3015603d21f8c57110190bee15882fa87b32b840a6413b82b60c2409d43ad82ae054c0fe8159089508ae0ec878e823313f408c42158bb6190c18f8215083227bc4d1412b9bd604ac44141fb845628e40fa40c982c637b44ea81530c2a003c217886f1bd6106c24985f901921564294411387e2044a05ac0b503f50e8e1f883d887430e8c1d641b7874206da06bc2cd01ad12361fd849684db0d44136426589d60992216c5631bd50d861b085f487ab1e1424643b5876a2d421a7c3510a850cd61a78334846708cc5234305802e2d6215cc431085a377208cc32708620bd46ee812b02320f52095c431060a04ac540849309b20ae21eac4311bba0da41b589d70af906b6275836a823310c41ea81ad1bba0bd454d83270596203c21689d10cb20e6c1bb811906fa3624066821f040e02ac33f80f51ad627c412243618bf2235c50a42b9857211d41b0442d9bda10b41c045f1855a2e1a2f7c033087201b44cd8a9b08c6381c109813087070e0c41545d79722049462844ad8bae12b22f6cc7909862f022f5c3db07ca009469445518aa20cfc2f1c1751025035e06b81f307c634222ebcde9016a295a256ca57095a35c21c3c6d706220b140198115070e11e45558a57095a0b82241c1150905173e0198481023a03ca247c4a9081d11c65d0827519fd03be30d80ef0c41092e0e8824a888f003404e44419b522c3a1f6c4671add0ea600489bc81fb0b5c16a83c901fa0f2a0eac3eb12f61ad207ec4b5092211041d48470808705e41a18def027a010c16b82d3091e07640ea80fd088e1a5c1f645cb942e03e22e4c5670aa1171e54980ef1b25064e2bf862f032517161658dd6840b19241028a708b7b0f8c1f08c7a8b7337a402a8a568b6b084c6b845b3802211322d4ce1d13820e141a483cf1b81169600c8b248b3b0f6c0128a008b270064578458d80120ca222bc22705c103a601a80e908ad15f62c883768af7065441a456f86de3a4c17683c7065d15761b2855c8ad70f8c51a408983220ebc71a8375011115a60fe8a1e8abb0e0423e442d906e15c44378ec3086207e4216863d0a75156e1f088288aa7160c3fe45258b121ff2290c36f073d147e18189a28a3b197c4708ad68a370d0c16b441b886206b2073c41b01cd12fe1b484be89fb161c273c43107a9139617c89a289c30b1c6d444db87b6009226bc4f90e6e1ada269ca911435030e0f786850816030a03ac075028d04ee16a83db0a3604ea266c57d0439130e0048e9e842b05640a98155031607f410a423f87b60cf20d6c581047e06b225fce8d0aba176432044bd8762343a1bbc43107a50dc661b83771ab60dc46a4437786ee0dd469b44b98992299a05cc36f017112de4cc80f88967097412244a590420da41cf449d87c2166224dc5cf0d4a175a249c431025d02f61da83bf017903861fd887301c20b82136cd75155209b429f430b86fe0c2a1dcca1b0d8e36fc22d832284db09b46b642d987720b62246ca8b01790fde27484eb08210cd6239836106690f661fb829f0566124c1ec43b987e20c3c17042d98ba6126c14f8385091904be09780d2825710b41dc82d9061e04ac1e94499895228ca216c4a309520f4a027c1bf077a013c04c442187e20a7a1bec3d907a616046fb41a9893210b4210834906fa0bc40d482e0893320ac21684210692126224dc5d309330a7c19a44978b0239142528d8c892b13d427d84111b79044e1a483f7022628bc1714349869e0d2216ec23d075d07ee16e81fa892713242688334891b0d8415944838066280a1c3c8211b8a16ca14fc47b053d085e1c38483042d0d561aa834b056500ae01588b889070e1c6ee842906aa11f61798ddd086e294a235c15f02c207e2232c15f02c21cd422ec1eb03f101fe03f83110ded115e01a835101fe2aa41738681044e1042114c5cb04522af417a444b934624dc28740418afe18cc2d5403b8076))))) (q (q (q (ReplayFast.packedGroup 6 0x310464e8e7f19210e4619b83cf02e50cde0b9822707060cdc64b8c9d08da04946c58482866f089c0b9832704970e0c0198125022a120c3ab8391050e07f40e782370496144a0b9c22701c2324c0708cb9047a32c42368e3517d60cbc20f8172844f089c19b442d885a2fb21e7ce57079d161e1f18bd2866f2fdc72b8307860e2c9216dc0370592001c2e98ddd05e610a421b82db066e0aca25ccbeb095b005c59443cf999e32b44af8c4e844f089c1e78cbb188e32841f180e1082a32ba1e7c3cf071237741798421859200cc08a8261157211dc25c43cf81c20e8c65c8ccf195a313c1c48aba844f03841138caf192a331411e81150eae137414343a39cae324a113c03301c2089c256858707120bcc1d183cf066e10822c3cc9300921522113c03315521a4c1a8822708ee0dfc18582e10972118a256c12519720e242e9848288430e242e982f3061e0aca1f9c27b019e0c043a243ed873a0f5e27584d109b204ba1e9c46d0fe90b4627984eb09150a16264848b09e610ea070c0e110710a0e233812a81df0b2c16884ad07a60a12074c58107e636e2070c3350b4a03a421080e10c8a019c1b782cb00320cac1a18ae9013e0fb42c3887107ae171c07742619bd204542898a57009a098412280150506029c065464586de1644242c2cb0a26295c1fac261075737e41224285806a121408a8aab075503a61fa80e8809b0454016851314ae09840268245050a01e21fac42101c20cd41fa84ad8596121432243f59d2a00541e9c035059612142568a7d07ea0f4c08286de8c8b16e41d546338c5e236a2dac0371c3a12245554421907210842d280190ade2cb22d2c0e110b1108621080e8886704544c884de88430cd407082c91bd210840048019164e2cb473b8b128843045401b8019164a0df40c58173046e08f42898489166d0386070883887471b5c09941138b0a08342198d6481c30384089836f058a0ba419784670036006457e8de9001a0a7e16280330b6a13d4709848282270384074c0191655038641c85a501d203841a885870dba19a41d1800109da044a070c63301c20d443498aa904da02f414f842105c20c64291872902a5190610684de81d30d4470e80e88c6700d419a40e98c6639e400c823d0c82004407488448c8323740e646339d320b1410d8019166e2cd411e801b15fa153c01a863280df045406f812f00de0e2c21d406f822a04c4099806e8c7b10742e04639847a35ca1eac037155209b423b80bd07aa00a4158863f069d118e231899a8c67119c554433580322112070c35100a20cd40704631946a2ca2070c0e10d25186e01a830b06aa0ce22f2c4310b6f16dc2f1c20d0ed116de180820d1bf602922ccc0111bd110c63d084310bc60d841638e57055a16645f28125172d1666008821f1bd22e3a011c5b70b310076011801d0ebd10c600b84308bc71e842f18361101e20841b4841906221e2c03f45e39bbe178c2f286cd191117962f185e5058e0ab410f8bcc8bcb17941b045e388620a6c21883610bc61b3415686d71729178e0ad80110bfe0b1c00b8139043e37a40bc85e28b7f09bc127861e886316fc3d082ad058e395c21845bf86c20ab42df45e59b2e102c3178eb68b7f1b5c6ef86cd15e912be1f58ae488632be410f8b22862b0c540984361886216fc2f2807f12be005c1b08631002e0c9c6ef80af0dd6395c11b84af0a2600cc30d4631805e0b1c10f8327015e1bac72b823717ca18b6289861b822a10f4125436180fe179400b81a5058e1b341b0821f17c21bac11b85131b8a14bc09843619bbe179400b85ff095e1b346e283610dd60c4c11b861b04a5179603f895f058e1794316821f0bb118b66ef895f058e179410f8dd7163d04a610781288c5708f428c46299b8a21bc08a812f050e10640fe85c08c3711e42894607858607e408180f08b7f0b1c2df8607043e395c1568bb08b7f377c3d086cd058e319c156821f175d1466236854e895f1ccc1a185e2886301fc21885bf095e0f0c6ef82c71cae1054399833f059e14645e68dd7179d178e5c686cd171d10c62df84af08620b1c14d82ad1cae2ebc6eb8bb08b7f01fc30d84af058e087c4af8e57034a1054399833f059e16fc28cc15b0e62178c28c461b858e087c303ce571bbe1e8463486cd18cd16fe64586cd13ed12be03f84af0b7e17966ef8733082a0d0c1ed8af5004a395c57c45bf855a2bb2257c07f058e087c257895f0b7e176672b8b228b7f12bc4af8ddf0d9a2c7a257c7a1162d0b662b884af0bc9092e24584a701e101fe0578607165a0b6403f8aaf002e2fbc08a886f070e0a1c2b48cce80ff0b64057860704962cb400b8bef00fe00cc08a82130eae0df414381950336267c0fe81f9039e08dc078826f04d614f21bec74702a50b66303837d04971b5c0578607165a0b1c10f8c4905b224d44378dc5199a005c5f7811502620a1c20c81fd0b7e395c3c081cb0bb2333c1258cca85b302bc3038b2d1946331c1848e5705b20b52303c607015e377c1568e5717921b345e54607858e087c0578ddf0f42395c30346178c6a150a303cc870d9a3212301c0af058e2ddc6eb8b788c0304543a345f7815e39422cacc91055a2e721c2c3e50709157637886e08aa30dd440f8551065513f60bc881e89cf11b46f74431855a2eb220dc41b195110be08280f48837) (q (ReplayFast.packedGroup 6 0x87c08a82a10eae2584125819503f2040c0788237050a04c413d428589ba10ca13ec0e11961029e03780330426029c1c984c3013624d408a80f306fa0594233843d031618b4245823709ea120c1b4827d050a0cbc67e84491a010a161978d0284fb0e4c13e836105060a142a7857d0bd90a162be8bc485070ab45e3427d84fa0e7c65f8449198509f61978cc484bf09f407940a7814e0454079852f04f5029e053806f05060a144e6819f0672387c2bd811501e62584371835d03f2012c12f8442850b01bc141821f0592040400480330426029c08a80f312c20d742338237048a097412f83eb00c60f6c19f828519ea153c67b428585ae33a42908cdc8507029c17089cd01e604cc21980a70506324c1568b9e850707f420f40a781e60a14053427d843e141c0808009022a1d5c6c1820d15420d740b5827d0ba209742f48282850b119c08a8d7b04f5029e079806f014e087c1648285022a137c2d3835c814f0b84079813300de10cc05382270707122c27a8482814f045423380331d2a137411b80a685c3067c16dc11504950a0e06084a1093d089e70982268267132c09942619bbe0ab45dc424b80660df20b9c23702e5071670d807901220df20b9c28509ba137a0b5cd83014a1d5c0ca816a814f03c40538d7b133504c6215861a817738cc675406f81760c9c0378033058e0b6c08a862d04c208dc14140bb826201bc1c980bb1062355205dc13100a6071405d413180aa04c403781c500660e4c0b98c5b18be3154630846d00d218b20b9c06f072607140988173058e10c463e8c7918fe08f4125854f08ce0982098c06f038a0e4c163838b05b60b8417c8383071a0994130860b02610e3620c82f108aa3a1c2288ce719c618a473543839c5a33a2170c2f505e610641b482e1073e3a1c66e42e19d0e33a216dc06f024a0e0c16d806f05e60bd41c18125006604544b083a50eae0ac4143841b00961d4c170438b8f4205ca16dc30f09060bc409841c582ca01ba0b9c06f0726014c66c8e57193105961c482f31c8e0b6c21040f3822a00cc1fa85128177356463b80bb19f101be02a8115006601bc0b281c50a2605cc079810707550dfe00c8b7086731c040cf80331c3606fc3c643318e02067c01981250c010c666ef8d42861734543d08c8e841f00645aa41cf87c6367203ec5f50a5501be74a804f00de01f465a8cf11a9e31c405dc23d149901f602a806f00fa073c05d8d0718b6338c7178d0c8177038403780bb0f42320a05dc0e1017613142338330817702ec0e7c07d006a0494532835107aa0c2c18c83388177005474a404f806a0e340cf804f017501f602a8e9500fa23641ac838b10de10cc103820e80df015403781250592014c74a804d08ce11fc21981fd06fe073c67684298f4231b20e7c1cf0852314a0e7c7a1039e08f463a437f86fe014a214ca6919b50dfe214837f119910a6198841f885218f400c8b4886631e841e6841d00322c82107c5050a8614fc4fd8579041e162218cc9f308c501f601a8115083e21bc74a801500aa01f418587fd06620c6422b858886731004170430b806a0ce41c5830b069216b219cc03502660d2419c437f8f42287c643408b89ea13ec208406f806a045420f847708fe151474a801500aa10cc101820700fa01bc1d2837f06620ac404c8079029e022c39481b0885300645a3408b8ffa0c64295866b0116162203ec055090613ec037404f80fa013c0a9442789f214fa20fc0f907eb0fd4079441b81f215b407943a5848a289a14bc20703360a5a150c03509da0e2c50141c5850a122c275813082e7045401985131ad203ca0b2c4e909e610ec09740538a8a014c2d1817280a7059418381c500a60a840b2817300fe08641d1c017074908665f486cd0d862fca0e2c17300a6059415083a300fe086458981c5165d08661d1807f0aa61b3400b83f2838308640e089b487e72f4c5f98bf1070a2fd21d1c327101e2084268839b0d9a1252150c053074605940b9842d006e38dc15043a382ca014c0b985a90859059602981730746325c0b28c910d9a1b0c64d43a380a605cc418839102ca0e8c1d2cb270d9a1b0c59943a3874620c41c886cd0b3a17bc1d28ca50d86334a1d2ca35083632aa1d1c0331b8e0054129c2c71b521b3408a87571b8a0a1c2fc8131040e0c4c21b850504a6189c30b41c58aa61b3459a88dd0d822cca0b2c17300a604943fe838700660454032837d0c22062c4cf83a480cb00cc08a87570a260df40ca82c280a70384594806501c2324c0b9805300ab0454106827b0eae2b32029c0e1188a32c41d18c9f07c62ca41f98caf083e28d4659886f00a6141c02a8df9058614140ca8579012205940e2405581c232c42898467090236042198633196d014e01980070dd608dc08a80330a2603c4233805500a636047408cb6883f03846228cb1193e0f8c28d8b9887e70b242448e951c3a16e400a43a3824a0e8c09281150b6a0a7c30c87fc874704542da803301e203e4516826f090209ac29e85430cea0eec1ca845082e703840b980af074632e21e7c9d709790e4603f8cba866f049c21385d486030c042148203019d0a8600a8dc6844f132c245417382e6089c19b830700fe0e445fb846d054220a471a8586872301fc5fb862b08da129471a82fb17ea083421c83f2866f089c19b8391192e) (ReplayFast.packedGroup 6 0x18440d880f114a214f200ac06f000e039400a84c30231005600380331b8e0b34037839300a6167400a8b31146a094c66840e5800e023c0038393058e03cc64880e5193103ce003806f0066371c079800902330b6c0cd8195006604543ab860681e7001c03786cd072603cc0298c4b19ae33540eb83e5070e1e3c66840e58b32014a055cd2500fe337a047c4390c81015623c82c3023100ae2bf80250c5e0394281400782ca001c015805519da02ac67c8c970e0205640cf8d0b023a337c0478d09027205d415a8db51a0904763808159024a28a45d140ab954200aa02ac05500561c040ac8007011e02ac0cc806e815736cc5148bc880ab00ac003816519622a8465d806f199a0cc4651819917360d0c416834706560be417584bf198d00ae003802b04f501061b68e808057001c13e80410632001c020827d005602ac68c82ad176a01bc012862f01720f6c6c28542808300ac003827d00aa010205cc17502fe061c09386ee80ab015405c8a79089e029205ccd8300de065409e404180de0594003827d005602e40208d2480ab015403740418f4231dc1bb802500820f6c3a78d52817300ac055c55300dd00ae003827b000e09f4037802b0156346405c8d4314ee2b645da8b5d053635041c18428817300941ed816705aa02d653a8d40815709f40378125176a02d453b8ad88057001c13e816500de02ac015816b0172164c4c781bf023a07146b18d5f05362dd20e2c5ff1ade210c00c849106820b3c40e843f096a11bc34d89f513f21a2a0dfc57b0f4204f41c18c82827b0e346b740b982f204f40ec8a79017234c20b5c02b000e01bc01283db02ce263c08ec74f1b922dca05ac62f0afe152c5148aa7046e05640c588db02a100ae003827d005604940198213038902ae03780ab1a4a02d46ab81d915b22efc5b4829b1c2a354c1c18c76816b00941ed874f02ce354a055c125177e00ac56d8d56805702d4037400782ca00ac0038aa10156047467540ab811e0cc4055811d833e387c380877f0066045403c8081037e03f61b48591083502ae66e8d011d0a33fa047c19f1c3e1c043bf806f0afe1424012862f000a023c08a8079010206fc1db82c305ee187405585550eee0a640f88e88800f00ac03780fd03aa04740b58cf303c2001c66d83e119b60b5c16a82ad067e2e7c0f6825719dd07b673d857b0bc207e428286370a85001e66d83e105ae0b541a18b9f005a2cec003877c83c304945cf827518a6070e019821282d700ac08e816500de05ac66d8055004a0f6c16b833f0066059c738872f038611420b5c6d300dd047601581d5023a05ac0f08ce307d2344a0f0c56f02e504760b2802b023a07520b5c06f03c2015602a804102d507860f0806f004a0f6c0b381ed067a1d3c68841ed867a339a0f0c06f025a02d20eac02b02ca02ea08ec125139635bc233829e81fb0384649402b80de03f4015408f833e387c380877f0b0639ec5388649011d03f63bf819f1c3e1c04019811501f900ae015806f023a06f607681318dd60694130823703a20754024411d806632d40298213193e04c40768cb707c20a8408e4131806632d40298213193e04c465b86cb1b02106423384df022a169c6f94131996a00cc0298213193e00940b383db023b18c465940419cf615ec2f085e903f207b4020408f8aea023c16181e0805701bc1b0802a81db00941ed83cb08ce03b4549402b806601bc015819f0efe1c0408a8e1f01fb01e40df841b067202ae56b85710c1e14f4525853a805703f4113816500de02ac08e802b0156377c00c8b550ade2dfa015c033024a084c00c802b02f22b9c57a8acb15ed0476019811d000f04c42838007031315ec019811510de258416181f901e2040c0838014826315ec437896102620b0c0fc82c103c10476019812504261ff408e8619053d047612584810c2200cc08a8a2d01e209ac2a1835b072a120a055c06f0afe009431783db02ce02d41e483cb0832119c12484e909d6173c08e840f016e02ac14c80d0816b18bc012857f00660b14092800705be02d47408e710b9e06f40c48249054a090470141678c5e15fc2bd828502ae05540cd81670586380c54942858c5e15fc74182c311b503f607e816500de05ac2c187fd1cf615ec2f082c303f218dc3108467079600cc142839081fb089c0b2806f071603f21c8c3db004a16f42f58c64871b119c09840fd8bfe03f426d8ddf00322db207ec33d15822b0c07e8d2a871700cc10986d30f42377c63d43838af6045443782c306b904c608a81310a250d86150816b822a05aa150c57b0bc20b0c2bd8e7b0bc207e40198055050b040c4f6425f80322d5a125c03301ee16fc6f9422781c20ce4070819f1c3e01bc2bd8ad70ae219440fc86370a7a061c16d4199833e387c7618198805704e4015813c838b006458e8af104ea2dda014c34f005235d20b9c019167105960b28e3700dd0596037848900c904c63ab82c281e7014c65340a780322d62027c04f1d2901be053806f0066084c07984c3026204cc0b28cf919be0f0c5d1416580fe35642be8bbe82670e4464b413182ca03ce053827b00de00cc08a80f30262067c3718ec31c3e0714125804b0af60d742228442826301bc07981150262089c099825f02e60d72099c133070504c6053813104f72334676413180de00cc16480f308ee))) (q (ReplayFast.packedGroup 6 0x10600680491cae005c02085e507a1012600680491cae085c00e404980920b74028404985ba0122028c0af1cce257c00b82ad1646163457c40498f42005c5ac85b3164501060308b70803b005c5c0400d801a0104183400d801a0104745400d8d9a01040288049180600345fc80af0d862ffa006c32715fe300c04080bb155e02741888821106e2f545f081f7001a365400e82ba810316dc57f8c0102b630144d182ad05f2199c5c3404980820124034c0af1ca9012602489350aa60126020804900a20c9c020806907e202ea03fc381144901a6029800d0cce0d8c17382f907b6032400b8b41168a0eb44d1878f031604dc0b74053855a0282028c0af0082014467c80af17fe085c683881f02ea05e45d188d906b20da44098a8280a301040288c0317fa16a43618bf880a3010471f80410b52012615186c3011d01060208051097101060288041009203b41108c1a8093014402080490b46306a024c0510261011600680568083014c022808100fe014402480410ae226cc11a85051d1101061cc8dd7002e2d840c8837500820384390404580a2035c022822106f50116034837b14160f6c02280170456019c5b240e1832605fc0d040d780a206f2040c05101020ab42d18bb481030144076826080ff014403f8beb1bbe3a64610407f80a212b474c805380a2014a037c3511c39014e00b8ddf16c50146057805300de014403f8c2680a3014457e82190d9a2fb41638081017636a41f8408197e6288451185ff17e2154c1f98bf500220c7424b83ad0bb60be411d82390fea062c27189a308d205bc1e381a702ba277c12a405180a21b3436b80e118562b6c5c4406f80a601bc36680af17de30c4040832900121e845ed4081815e2fbc13f855c80df014c03785a9043101be02986cd00de0ca40048be1034901be6ef82ad1719014e057806f01ae020403f8052810301bc1d1806f01ae0202030c0610861035e06b85f701ae1b340578ddf002e2dda06bc3a3002e035c19480090d9a23740d240d79d32377c1568af480df02bc037807f0b52014a037c5a901ae01bc00b80e481cf056427240e58da60b1c59986d715d203946d483f1165d03964f189e50a8a0b1c2ff8da9166a125c1d6823b0472062c0b7817701ca077c0ff878f1342179c1ef8ce081cb072c287832103a6039a037c01700de03862a9843080df1b4c03740d781ae005c5988b2b0322154206bc0170d9a02ec2f2806e817702bc557880f104212543b940ab802e2fea047c0171689014636680510ac50206366801700a201be6ef8b6c80d3005c5af4065802e3062029c01716d1014649a8430809b005c2638b608093005c5ad4045802e2d8a021c00700ce0052010caa1002b001c2d18021000e02bc021801519de2cec00380af19260b2c0ad827314522e7c04f81250092336c2c0813a802b010c19c80150042001c32289ca8087008400380af008a324c02180af19e202bc67a8cf7006615ec028886f12c212140fc84670099014616d83b3173d01160218044809b041c03489ec808b001c24284670af621bc4b081f9022a00cc0708021002a0cbc6b7836907fe04ac0c58237154e27b40838ba680871dfc0cf851c8043008419c8021033e1dfc2bd80151c3e00cc08a80fd0101008602180070042395c05782cb055a1e845de809f18e9010e02280150042001c165805300a2010c11e804d013e14c416d404d847a1e8415f8c8d031607640e48156808726ec16583c5009a34cc04d809f00862f42028c0510029014e01980150042049410982db0316014415f830a80a319140034045800e005402880211cae26ec165804d008a119c6b78e74809b0c2c1b78d6f0f420cac2338c69068601345cb40218042067c3bf851d0671008600380af01c220fc00382cb00a6027c0578cb915aa0b6a00ac0150b46001a00ac00700ca00540328007059600840cf877f0e02088428e81fd02b201bc71081cb03b231ec04f80aa80df02bc6608caf198632f44d1878105f20bf46238277194100860328007015e0084165806f013e02bc047823d149a2c6c00c8c6a811f02bc04740ab9aba15f45e1408f86fe34fa037c065000e02bc010806f08ce1212037c283055a08f45e0854f178901466c6887309920fec028842500de123408a82b3157236da037c3fb00a216042bd886f12c207e431d85af04ba099c4f6406581de001a010c0e1195d005605780ba800f01bc0038831002a04cc366802100fe0ab45d1812501561ccc19f84c31a12035c62b81dd0b36379a010c37719f10056003808f00de001c00a802100ca10c416686cd058e0f0c08c84c301ca2bac1f08a35174a06246f44119800e01bc36680150042019421880d70829019641886cd00ca03ce3618cfe80cb377c4af8c7b09860ab45e14021800e023c032806f000e005421886cd058e03cc6728b390b2a087c62881f303ba0082079c007058e166403780070d9a00540328431024a039407982ad0bae2e9415c8aea81e701bc1c3800681cb0ab45d44065802a01bc00388310d9a01942a980e519b90196003801500de20c436680651a02337459e8cff01e63154557831d19f60be456e40f3824a11c2032c01500ca03cc00382c70b31019600a806501e7001c03786cd106203966ef8d2880cb0494003806f0ffa0e4c01982db070e045403281c10c32) (q (ReplayFast.packedGroup 6 0x1a41c28bd90cee04da00fc00d0266306c00f8da9058a1ce4011cc09047e094a00fc133001a306c0118c0900a6004c6118b0304c200ac0e886b71d7e052c0ba80d902b205847628bfb0356307403485db134605c400f81c7040e1d92015c13318362fec0118c0904c2072c60e800d0026308c0fe811102b205840ee8ec500d2030c0f08025012a00ac0e98ab308020d6c0da824c822307f400684bb02220542011cc23001a0b3411f82530e72375c5fd80690d96063c01181ca831f00340e881db011a2f62099c133031e3814138827305fe2c3a139c23f05a909c619e823f87b60f84138418f9c0a3a3c006818f1b7e385a0c7ce17139e0034009818f00d20784121802a831f003420e823f00261b1c172835105f2063c5638c28831f176c177818f0a8e1452099c00d1b52388c39c89cf058a05141cc81331602302c12a836f0e4904ce162814507323764392836f06e22c1451a83db026609c6012806884d707a411a425585fe0c0c607406984aa01a461c82619b7e0032034c069000e2c341358255002601a4618850b04c228fc124816102be09c45078a7f08d6011c61e814b09f218dc51c853d03ee1b9a138c25504db09241878a3f02c20c34009820501c2045c10382b3086e034a135c019184109866158261186201a6057806884c3098461e82550b5201a60348c2084c309542ff8261002618541a8822d005109861e2800684b706842bc852884ab096c12a8b8c84b701a461086bf001909566098069184202bc618825500d230840068c13001e0f0c2268c2a84ab368c20a42539606302451a8c1c844f0584113414b829605340c1846a8497005c6054249815e134c003422d846a060c54341c98196034c4f0822d039108d63a88ec303f2080c11a423b829e1d1a11cca97019504363a9810d09561d52109c203042508d6761846b02a90086010800c81530b0c0fc8207022e032c07880d308b2037c00780a9029908ce4f6876c805702541ad802a8463006403241038c6e060c0f4810304e108be1168231029504f600681610279056e005878308ca056a115c16110b5089e51e814682cb058c0b24083842e020a10fcab70b0607c210cca090427081c27c420588d613e43b342018cee003c09bc7511d8604da0ffc5a3000d07de7618013147e01fc0b0835f0c6a13e42a141f1956e058c2bf81659b2223c40b241ed801e28ea0f3c00b0c290786009878309f212ec35b81eb08d5077e0b18ebf058a142413c8d9111e2167c55e404788da011a0dbc2fd083a0f2400d83dd079a0bbc0db82d283bb1e3c3fb89a283b302bc5c583c3184d075e5ee8e77185d075601a861b08e60c5a0e9cd9305122a4a0b4c1e702d2051a02bc01300ad073630281cc839308c40a340538016359c0c2836300a6199a0e2cda9184506fe0ba86b6837b110458841b1847a1b3a0d3c1f90aea109a0adc00b02b500f6326875a807709bc33a803b007902c605880df15920b9a0d2c019162d00a61a8802905ce3abc07d4079823601e207fc3e705aa29d45b98d411c2a34ba06bc82509620b9a05ecbb70f1e2eea041c01306a203fc06b8083017a0b9a0cfc35f080e0b9a0ccc57f13f5064e1a8837283230164247418995fe00645fd41879bb20b520bfc00f089905ee0178df082f3040401789830d6905de00781e9030205320b5cde9183d059e0fc82c302360d720b2ce69157a36420aec11701a5056e27f8148827b053c2c18200827719242c182050aca1a741cb84d1093504e6328860d09f214f209bc4f907b104ce61383e1181504c600884030dc904b60bd84ff0586045c1ae412b806612da094c4d51bb902f675880bd064503f620586851b2e2a7c35781ef018614e407e407f91f201fc4eb86e4808f0cb402388288243238c2fe4055855e015208ec121052d046601989ea8087010c0064015802a0032003c007001903f6230823281cb132424540e186be102454440d786a215c4759826d00020b9a064c53f0ae615644d240bb8612268a05cc0191705023e2908b048083005c5ab40299aea02f4014400d80820cd400640458ae60c8a020c00d011e010405d800d008a088400c8b07160239dc57d81a505da07441ed82ad095d011602080bb001a03241fd8045141602e2064c0c9008202ec00686d300322c1c588846d098204b458740c9808202ec00680611d320064588823d0afa2b94526858d15f502ee00680411bbe01a205cc019162215f457240a19c2e0fa4702409d8c7e14ea047c0410103006457f406980322c32030c0191609017e00d805180322c42020c01b001b01041838e57001a2fdc020c0411d16010400680511cae3092029c22f00bd014600680410093395c00b8b6680830104024800d00a2301c5fe80af010a2ffa028c0af17fe17c41a98bf90b1a2f541f180af082a2ffa024c04100d2005c006804100a60144024844705462d2459e846d0ab62d146e2886f1c6a2d0c41b8ec30251014e020804900a637141a64053842e005c57584fd1685012602080af1caa0034020804900a2014c00b80851679014e05782170382014c683819105f60d6446c84c506d2112468580b904b6366a029c2170382014c2c68017162a0f8c73983ca80a70d4c10b8ce3103e05d41ac853e80a301040294049801a010400b8b488083395c020800d058e1e845f2821f0be5) (ReplayFast.packedGroup 6 0x2a541f6405185d2009c00f844d0032017c585808f160d008e02885a30b16018404e8b091622009c585802305d2019c58786430bb60c842dd81fd0832034c06780bb14f629240a28b011bb2264a05dc00d00a6004c01480a1042612ec07d815f0dce3962050c01301a6033c08b822f022202c40a5406180a2162c013800d02c6019c05d405180460ba4013801f001a02846df858b002600a40308e0507a60142050c0a1004502ee0a9886f13aa298c03ec82300f9027600c8022805700340be814102a623dc0aa402380460274087802b023e162c05780c8813b162c08f80270046061c0e0802b001a050c0998dfd02ba28ec0ac80e3029a062404e8c0515fe300405d8bf88313084c0064187801a058c06c415d801a003c0a1811f004602bc57f8c0117f207cc51a4143801a050c007811f004600ac2c5802701b2057c0b18141136a04cc6fe85410c7e298c0ab81fd126a1e045ef8be517ba08545f14143823e008c015800d0b16009c30a81c1026637f406c80e3029a052c09ec1750277081c37740e3949e038c2a040d981b20552099c0e70eba13440d6409d801a05540b081b302ae0684149815513a602742e186a905e902760d9815703420a4c53181c102661754179843513a21d7404e41338382055c53181a10526175419b8259064a039c27a809c823f008c006802709a628fc291809481c3047c07a4095801a28fc0b084d3061a0c3c04a8a0f14fe13e429f835f08fa0f5c159409584da0032040c745050d00ae1638da9004e162c01580af0266025409d80e1010104ee2c5800d18662c1c6068309146a268c6d2815903d90386013858b058e00346d4802b026602540e086c3182a0eb41c2818b17ae0444103829101c2379429f4095815e30bc04a8c0e8267003451f8161004e162c1638da9005607040898117040e09b414340e181a610dc11c813306aa1d7427a80e1134904ce0698239086e11f41aa875c8227058423584f9063503660068153051606840be80c4805700340b189d5130208a4145825a804700340158bd9001e185460e80d91846176c06c8c23004e00340888c1f040e008c2d181128047081c0138c1f0046044e612831f0832057206ccbfb00ce030e72b8023184900ae2c5809b018600ac0898c1b00462fec1f28501184a076c0e640c3804e00340b1898113aa298c109886f03ea051a015cc2317f630740ed83851836168c2a48c24804f030c06c8027027601a40158bd902ae07f43c08bfa8057009c6c18e8f027600ac006813302c601a4013816102b2036409e8b0915f6268c50382f91bb2159c5658b0109ae157c2b08b0700260b8c17286570762126209ec13d027601a409981590a3e003409d813302c601a406c8bdd1c2a303c0098ec3029504f609d802b001a04cc0b1806902b2038c39b8567140e386209dc00d02763b0c0f0413b801a04cc110816301b2030c09e813b1c3104f660d8bd918120f8c129413b9c2e009c099800d046a3b0c0ab834703060cfc5424027801a04cc0b080d9033a053c23584f902761adc0a689fb027a160431d85430a7a15cc0138e63156612a470680ce827b00340998161033a13e409d816301861adc0a2818b02b203640158069027a019c2098143183a075c60741438286306c5fd8b0317b230241f281db13fd050e0a18daf17f20afc60b414397ae389c5ed413d89f21adc03481870312281c4d185db0ace109c29e833f0c4a165c12b81db17ae0d1c5ec413b801a04cc0b0819d09f211ac0c5816302b20364061802b03a2050c13481eb0a7a01a42b3813b027a061c5038189983a2c246078e1517b9061e6118be3187636bc60a413d80d208440ee8c3f057e301209dc00d0266050c0b0819d09f211ac13480670a860cfc01580c3031204ec60d8c2515a2113460c413b8032395c5884133801a28fc0aa800d01b207f409981831b1e051c03481d114720cfc0e58bf91c222f52099c23500190446007867709f208140a440d984020032061c00d00fe0874057802b0186032649a8588818700340618ec302b5030e00680c3042e087405782c7005603240a981571baa26941c7811101b201641e786db06d6173411a858903d6398a088c14104310366064802b02ae08740a9854301b20bd42e681111d862a12088c0af0b1103660648dd5001a030c10e802b064a13cc06c814d0b42293a06cc2170056003406180c91baa26941c780af064a13cc2458001001e09bc11a826301ed032600680c301b2032410b80e70ab21a7a073ce4f05e5036600681830469030e10b81631b7e233c4c08d911ace0b640ce88f109f101fe009807f06be08b2015c5a30056030c70280228187168c006821f005630bc16386cd042e13840348c330186303435981d88187134c0738a3e8057003401581f700561b34034800d09c2087c0408095182a303c1c2820117ad025611f8414805703642d1802b0046003410f8545012a030c12a827318290366006821f1b52388c0018e010ea2052c51e84f903f205240f5813d0275030e2d1802b00462c0411f8186812b00645808b0913b227740db408197f2300457f823f146900ae0118081003e0034011802b055e08d2015c6d300d20034162821f0bfe00ac00c81bc805700340098e19001a00641c2813715f5008e006801f043e306c5fd8c1d00460b1400986d3038a)))) (q (q (ReplayFast.packedGroup 6 0x141c24086bc811707fc01c804d801e185201cc00503fe00e410989d4807300142d181ff030a01140c1817d001200e401ecd1f1a36318c68c83851a4100e61d382d706862ee45c981db01790026093815502c200f4235400583fe0c9c004803901320d0c0018111001e00146f48023009a1aec6d040058cee090c1a18005018606bc07c403d8b06082401e4003808a168c003809f0142000c2c189fb029a202c0fa8637004f024431040038b46001c022809f0142009c0f8808b000a000c0a6880b0ea207d431b80b28117168c00381f10a1202540008751044e022c059c0450122187c2a1853d016603dc3278059077607e408582b2812b168c0038045013e0534405814903ea0a9431b81130122187c2ab815703fa03442898022804f01142d18007013e036c72f85a3000e011400080950122187c013854281b70b5c1698e0f0169028611b8241048611ac6be81468133011404c85a31a310266022800900720c9c1e2800716960284088800f054a090c0a48e5f0166026429f823505522a2c00b81190045026602282a9067e14cc4d98d1d0132131c01140b38552150c29e80910dce194430f40a1808a0f14003809f1a3e318c0ed83e5014200040018da91a420e1468d816313aa02540a380c50446024407b80b30a8502860228007013e347c0a6880b1cbe276c0fa8d1b058618dc3c780910b1e348204fc0251d021a140c84009808a00245d5805d00de0d9404f80070016359c518880b1cbe057c16180d700ba00bc0fa81070465027e0228a0b139208847044009808a027c19f80a100ba0d9406a80db0012001c00a8a0b1392108c20b400980ba00246368e111a85036e110800702b606bc0e940d5878a001c0058d671462202c72f815f0586035406bc57f0c5e056c744861d0ca21b9a06ac02f00ba383c0fa83cb020e2842050c09f067e0c9c02285a3000e02845db8e5f156e058c4ea8095000215fc0a380c50446024420640a18ff62bba04fce8100de2ee42a185a3000e2ed41f08aef012a28d45db40959cbe2adc000800f0c26022e30883fc80ff28d4577406f80ba07fc740800b1462150c405863703e9002650589c908a60114004802f0016061451885c51016276c20b805503e9011616280451b520052022c5a3003d009e1278aaa803f007c0fb807f003e0b146d481df004e044420180951366011450d402780fe007c369806f01160fdc086897d004e014c04f80d103fa0282068c0170191027e00f897d0036009a03fc01f058a36a436981df002601bc1738dcd06b637a411a8ec300fe009c3b5811102960c8c0ac81d10ce607f404f801710aa032658c8b3b0f022d8a04ac1110486032200fc095003d03261ad88810902038432980b70c3e14e435b40bb81160ee204cc6e7105e01e4089409580260b14049c01b007f37a4011401f8026185400f8247058a36a4009806f013237a40308a3b02c2024c762809515de2d945b08b5b16be0e641ba85db0656207c01f8770812b070404a4099803e1ff42bf824700262d8c1248a3f03820c3c186816102be044c05d82c3054a030c07a826d01ad007e123801f049228fc186852302be02640898079002e0182061c2a5051a1d1203cc033033601e200fc2c5002601bc00f8de90461007e0098615058a004c0618de9003e131c19f82e71436116c19183bf0a7e05d440f40c3802e05aa04fc01b1a7a34ec0ee8d36812f00cc4f640918a8614f41dd874a80f70f8c16b405780ae0fec355801480bb00241d4800680130024080817b00b9002602e80090122133c265835d012e0534405807b013d025e04884cf06ba1324240805d020200bc0c0824518b2137a048c091030a110a048c05d012e02442c683a90012128c525848b02ee202c0b340978202002404b405d8012040402e8097830a370a02ec05d077a39bc6b3405d81860ea4221805d030205e404b84f509da163424540c38012032409680d5018639bc0a440c981b6079433740c381aa0ef4221405d820200bc004805d0376110a05dc68103c5027646b852880fb0b2c00282c909160424078406982c6275403e898080571b6434482f4804700ac011805117f600ac01180510185008e011822100d1012e0c184f901d631640a8829104a2172a015c0bb015e00ac0118069001a012c16386b30139012e0068a3b09a603f40f0819f156a0c3c507804b0565027601180690d9a02745c78c17078630b204ec09d1cae2e1a04ec09d1cae0f0c5fe409d813a009c5fc8c11181608f449a8519182902ee057802b0899027672b80af17fd012e0918437040e0342015c02300d2009c006800f013a012c0b189d5130200ac531814702d2208c506821c809701840258c351cae2ffa025c00d0026018404e800f00962f944af8c1680970034007804b1cae2f52025c00d0026012c5fc8c010ad62bfa025c0bb047a009c04e802b001a004c60881c1001e018401180690016000449a8c150a32012c24940bb92be0272025c21d0bba14fc29e804b1556168431d811708d6051a04ec00d00c2003c0098051183630245ec8bfb184a0f8c129800d011f15a44ea4061804601a401386cd003d014601382e9003e0184702800d00a2002c00984931c2e006402f84e715c901860068051001e000c000802300d2009c10d82e90032017c5858b0f15fe08f42a784671b32) (q (ReplayFast.packedGroup 6 0x10c00982cb0125005600a8029015e168c00980730046011600b81b116cd00a602b85a3015e324c67980130c2a33bc0148ceb00ce33d42ed808319e2011476182af0ed6135c0ac85168107015c0578cf30b4633dc04489bb023d00a6041802880e70b2c0394087826a010a03ac04313aa07f40b1821300e902060d88bbc80f306540cd81f880ef1614087406988f60752032c2230449018601e85b080b3080c10381f880ab0b140434029802600a2010c1370041014615380c2808b08d40104041802e008a01ec13f02aa22140a9403b80322df201cc4d9025100560338014804b05d4377400980360af2001c0390012000c02281ff0e72375c6d48025041e02e41e2801b00a200cc6c3801903722c7a012c3e904be0fa420e8739078a006c02880331b0e1bd40d24009804a00e4001804503fe01040b18739043e36a46eb803b138200241c480d88077058c01d8cdb13aa28ec06c8229001e00f429682f1062900ee02a803b01e633aa02acb9f0d862ea201dc34302c601ac6798d1313aa054c06c8229031600f429483690b9100e6001804503fe00e40128163156e168c10f80410afe33b466f80d9174620c41e18cf880730ba40ff8003008a1ce455b821f1b5201042bf800900ca058c17489810072275401d84fb0aee027201dc9d50516120c0d04039873200cc03b89d500720e5427584d104ca235c29640398aee2ae452d400980062adc2bf80650082058c022848913823874199803b0a6e05240a3800f147a247452080988007000c1fc84891382387474c834b000e00e40328009001e19dc0888e9505860fbc26c8295073a187c29989b28013000c1fc80071d3201941648da91c3a27041998e37091201a41fe8080800701140ff80410006088405e809e8007000c2d1805903fe010402a8008800707fc02c800303060194030813d03f1018633b800480b308dc4fe81ff00c2019402c406180820114110809e80b301a400140278036008a004c045004a009a001c5a30006002402ac1ff003601e4028400983fe01040228025001214fc01381c11d86089c0d3402799de2e7c66d8ceb04ae20b2004c025008a0cfc01c8cef19b6095c169400383fe00240208045055e18dc08180910a86168c30f805900720a7406f80cf03fa009c00180c919de33cc66d8a3718a5009e0ff82af00ca18dc2a180550b46006c030400983fe019402080451b52160c00482c9004d020630f8621008203e41278235055e060c09c80b30aaa270203cc041008a144c0198115091227b403785cb04de060c048406f92c20442025c3570096051a034c22b0585009e0c186370482009a032c17d02be031202ac041105e011403c81f90c6e0244289404180ba00bc0c2800b1ace28c4037880b02be0b0c02081f5020e27b428840419ace057c00581851cbe035a01ec45105e60f0424140258006009401cc0af000e138436682c7008a1acc01c8163043e27540c3822900663a8c3a1852906260d9c29b8055044e01a201cc2c7015e001c359804501ce0ec401c82b1030618dc120853d0dce155410b874b0c3d00e602280af000e0b1c359803901ce1b34258803d006e122441882170bbe03dc06c830102be0b0a01ec0e7076202bc00382c700b21d2c1b5823514ae1dca01cc0af000e0b1c6c38111006e00cc15282350265009616380af000e138436680451c3a009402e8d870222003c0198615004600e40ba804100ca020400b803d16da0f0c57a4081815e005c5b58af316e62dec1a183e11bfd019600b8b6f07862bda020c0af000e003c30a86d100820aac01ec6ed075900e605780070c2a14fc0a681c103a206742a68156804b02bc00384e1058e142436681a9000a089c2a1853f0c6e09bc309861100d203d40e080c3034d001605780070306084c0aa81610101000e002802503fe000c0ba8183030a00f401c8e1d02e208dc5ad8a2d00c900f674c808a807300e401280030a6e07fc19f80450b46036c01dc16314b602fc2944039800614dc01281ff0b4600140228d1705923a641a58da9007a058c52d80ad0a51000e002802503fe168c01c803b012a000c70e8489138200dc0508099955603dc26c826f0a7a032c30f8555050100ee022833f1c3a3a042a1853f1a2e2ecc69a84130b7a00ea04ac1ff156e009402285a300060b2474c8da901b600f2001c025008a00e400280031a2d00e60ff85a3000a0114018806f1a2e035469a402583fe001401c85a30222090c012800f1cbe19dc15482a5001205340e88045012a00dc05440959a2e34ec69b8d3d1a6a176c24e40398222090c0128005008a00e404c84870129026612186210c46026414a8df30045025623384891a2e34ec6c08d34807305d4088800f0a0e37a401180990196122404a80388197090c30f828f0526055a04cc1750a7214d470e89b30073207c69c40258cee04442bf80250c5e07bc2028ab701310016193800503fe00e405ec57f004a18bc55b808b022219dc0f78405048602662d5861d0c9a17ea045c1ff0afe2adc3178025044205f40c2804503220664738878309f20b0c0e9861d08f2193432881a309f6103a01cc00503fe060c0be8185064e011401c8111001e19dc121808b0012025410981170196034c06e844b053a0474011801715de2d845528b4a812b090c3288da1136614d42b9861d0c3e) (ReplayFast.packedGroup 6 0x10c007800102ae062c0b78175022a0722000c001001607ac3a1805880170004115800f03ea097413380968003084c0058115028e05340a780010e8d002e00589610e69002e115896d007a1d0c018800b00420194029800300c2014402e8118804300b46bb815700f2099c02d807101e1003e007868502ea04ec088400f800604440078615040e19dc01082a9054a01bc011844d0052055c4da81331bfa062c31f818c8067009c00f402f926a007a004c043005e00cc00f80191672010c0178b4d00620b24019800900463a5401a804f001e2d4c0018b59047a017c10d8b5700ee153a019c033169a085c4188b530046000c5ac82dd167100ce025804d0066371c0058003002e008c0028961022a01ac02b84b3028d00ce02582c7000200ca026c04b058e003c019cde9049500be021804d1bf2000c019804d005e12cc0348244809b00cc0078003000200bc1938063009a008c035c11500d501a60c1814700d20134011406b802a12dc07882d1094e03940974069822a015a031c2a5022e172a026c063001100ce193802f0066008c001804d00c70c1400a8085056d0136193802f010e00ce00180330e860134088814b0966018451e803d03ea099c134809101ed01863c1845c809b00cc152811b1bf201342e5402f80060c9c005805302b600bc0118de9023604646fc805d9be6132c03e402f801600bc6e3800880a700540058185101601740178a310006014c0fa8de904ba099c07b806304160b443134055821e20c410b81a114c615e40be8a0d028d012e4188040807328fc12480fd141e0584186806d14fe3b1423581eb0d6e1d340308503007210dc066404784920c34278896f02ad011651f816102be004c6fc80651aee1d2201bc249061a0c3c0518a2b008900a600d801f802a001c01b801f0096005400f803700aa2ee45da80291766011c2368d811755015601b801f00aa2e4c0078b9f00d2020202ac015006e007c5da8b9f00522ecc02a8bb900d22ef4023808f17562edc1f1807e80d3005401b801f173e03b45da4055806e007c5cf81db0a92012e0018bbc803f01a4014801f0096015468b404b80d6012a00fc04b0052007c047806b000634fa00fc04b0052007c0358d37061238b4118806f18d5012e00a80291a6a01cc6a180551a320d0c16b82d307ce31b402580b480e7005403980551a3101ce00a834300e635043fd8b5c80e7005439c8dd7011e351a035c00300d2015400f807300ea0d0c3fd806b1a96023c6a840758f2e348c68f846d0c1101ce03980550686348c03482bf00aa0d0c034879709dd01ce02a807315a2348a039c069003e1fec0398075011e01ec63a407589ce3532039c1ef011a2b446a64069802a01540148ced19b6000c0414055803e004c1628de90081007e00a802916b62d7402a8b4b008e007a02ac02916b600541a18b5d00d62d8c56882d709b62d9a01bc015006e0154092837880ab005401b8379002a00dc68c81e70e862584571815b18da03fc6a140538016359c51881611cb900de02a805303ce002c02e8c6f18a6061401b8c630ff628d40d8833f1c1e3a0463a405380a6015659d8a3103a21524039405383ce014c01b8cdb0efa38b2029c1e7006e1bac72b80030f2e15ac6a64037824a014a014c037005201d466d4029806e022459d806901160f8c51a8cef02c6005c5fd87430052275201bc093006e0152049c0891d32395c034808b1a4600dc0e74069859200dc0348d8718a501a601b82c9026a00c42268d871d36005c5ec81150b6a01a463a408b802a0b2401b808b1b0e31b2045c01519da026c5ae8031002e113460d81150b6a351c034ca1f03fa015c0344089802a02246a1803703263464001808b01fe058c55b80a50b11022e00a808902fe31b2044c0370326022400181cf19b6347c31c8d228113064c1648d8718e6367c6314075967601d405540878012008a041cceb09ce33da03bc467022a2aac19d4075802a001c0098e9480db01b40528a0f0bc501ce0018b6680cf005400381630149013600a80070e8600cc33b81f900f201441be404b802a0134003400d833a003200fc015000e007c5b34049838609241868131018e004600a800700220e6c1598881020a09ac060404591020d24363400d8efe0034235819703f100ee5a18b471ba22d2200ac0430442011401d80af1676010405780150076011466d8cf300ce33d42d18a7314de33dc16583c512da37a45cf800f1676314c1f38a3519de26040b289d5031633c40fe84491c220b542e083450741011616580491bd2008c05785a300760112024c03b015e168c024800f00020b2c35985a3022a015c03482130406081c0a3812b096611d4025809680d30454007800102a207240cd8183048a172a02bc00f0002050411d81c880930124011403b802a168c02b80430076006c011806f014e088400c805f96aa18e458b403b808600ec03780268077015c0218e570596168c01d896d00bd00ee03985a300760bf416a801907b62be4591873b105a2e145b880e900d23af201dc0750b4600ea039c5a300bd015e165804300ae25b40058185101628c4110802f00ba397202bc05713960b8401340578032015c02182cb00e62cf442183430d662baa039c5a300322d2403b8b4702da03bc0114057802a05ca014c2131b1e016200ac087002a))) (q (ReplayFast.packedGroup 4 0x12200cc0150036001c00982c5007d003600a80070cee002c0ab818b001a005e0b781e9037d001636b8004801f283c55982e4800b005400380130c2a002c0078005002e0d6c1af801905ca19cc1914019802a002c003801307ee374c208852708be033a00bc015000e02ec363400f802a001c00986b710163a4400a80070026202c00581c90d6e0d3c05880cf09aa000c07d835f06b60acc22a8526801700540038013058a37a400a8007006608346df803900061492004cb41168a268c5a3400180860024000800b003e003c00d801f002e006400a8021160d005e00a8dd905fe019c5838afb03722c3a005c01500860024000800b004e00a401180170d7e2bc2013c00f0052010400a81fd163a009c39d8603143e2cfa013c015163a2c1c17c82f505e613440158981004e0ed452d402b802a0be4179836903fa2dcc01581c116ea0ebc40f81751506143429e802d0c4a07ea016c01516ee180c74484cd047a00ea015c015042e0f0c5b440298046257c001800f1c82005c2ec402782c626041458054801700040058042804338b457d400b9d8e0554005800f02c6009c00f81570042284c1488286804300540ab82c7042e086c0ce800d005613e40ad81eb0c76398c0c885428017008c005821d0051002e00a80230006162400d802e8003) (q (ReplayFast.packedGroup 3 0xe00a8003000e001433b800b02ae062c00b8078800700cc00a8003000e001433b8dbf0242002c0aa82490036056417c80410011000e00a8007000a19dc0058019003e055c0c5816f02ea1adc0f4874500f20924186830f008a004c2268003002222041598ddd09ee10ba001c015000e004c22680050cee006400f800b02ae062c0b781750d6e07a403c8745057e0924187804509d200346ee89c306d203d405b86c7067e0cac011800307a1003600a80070026113400286770016055c0c5816f02ea1adc0f480790e8a003415f8045099203d405b86c7067e008c001801d098e0f4200dc015000e002c01b80471456) (ReplayFast.packedGroup 1 0x1002a001c00484bb00061adc0f5846b000a004c3c1800f14fd00260058024800b005400180fd000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23312 : (runProg 6 (evenMask 217) (s23312,get4 s23312 0) p23312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h68 h75 h77 h83 h85 h89 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s23312 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5092,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1385 u11 11) u19 19),(R Z6018 u68 68),(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2176,(R Z7122 u89 89),Z2176,Z2176⟩,Z3108⟩,⟨⟨(R Z352 u67 67),Z5414,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1582 32),(R Z6524 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u77 Z2337 77),Z7272,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3399⟩,⟨⟨(R u77 Z702 77),Z5596,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1824,(R Z6738 u68 68),Z1824,Z1824⟩,⟨(R u112 Z2484 112),(R Z7710 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3881⟩,⟨⟨Z1138,Z5765,Z1138,Z1138⟩,⟨Z2009,(R Z6880 u68 68),Z2009,Z2009⟩,(R u113 Z2927 113),Z4900⟩⟩,⟨⟨⟨(R u3 Z149 3),Z5192,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R u32 Z1432 32),Z6113,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,Z7142,Z2217,Z2217⟩,(R Z3156 u117 117)⟩,⟨⟨Z475,Z5454,Z475,Z475⟩,⟨(R u32 Z1637 32),Z6572,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2375 112),Z7523,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3566⟩,⟨⟨(R u75 Z767 75),Z5631,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1868 u68 68),(R Z6762 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2672,Z7739,Z2672,Z2672⟩,Z4392⟩,⟨⟨(R Z1198 u85 85),Z5833,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2032 48),(R Z6984 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2979,Z4971⟩⟩,⟨⟨⟨Z267,Z5331,Z267,Z267⟩,⟨(R u77 Z1502 77),Z6178,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2247 48),(R Z7204 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3211⟩,⟨⟨(R Z510 u73 73),Z5493,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1657 96),Z6621,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z7543,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3712⟩,⟨⟨Z921,Z5657,Z921,Z921⟩,⟨Z1925,(R (R Z6833 u68 68) u89 89),Z1925,Z1925⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7776,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z4761⟩,⟨⟨(R u96 Z1245 96),Z5863,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z7012,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z4995⟩⟩,⟨⟨⟨Z297,Z5377,Z297,Z297⟩,⟨(R u96 Z1548 96),Z6373,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R Z7247 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u77 Z646 77),Z5563,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R Z1759 u114 114),Z6704,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2464 48),(R Z7691 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3829⟩,⟨⟨(R u83 Z1017 83),Z5706,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1968,(R Z6852 u68 68),Z1968,Z1968⟩,⟨(R (R Z2836 u115 115) u117 117),Z7822,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4831⟩,⟨⟨Z1330,(R Z5964 u68 68),Z1330,Z1330⟩,⟨Z2144,Z7050,Z2144,Z2144⟩,Z3074,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5101,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u83 Z1404 83),(R Z6028 u68 68),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2180,Z7128,Z2180,Z2180⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z359,Z5433,Z359,Z359⟩,⟨(R u96 Z1602 96),Z6536,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2341 77),Z7280,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3436⟩,⟨⟨(R u77 Z706 77),Z5606,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1834,(R Z6742 u68 68),Z1834,Z1834⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R Z7715 u89 89),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩,Z3886⟩,⟨⟨(R Z1142 u85 85),Z5772,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2016,Z6893,Z2016,Z2016⟩,(R Z2942 u89 89),Z4919⟩⟩,⟨⟨⟨Z160,Z5231,Z160,Z160⟩,⟨(R u96 Z1446 96),Z6132,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2224 75),Z7146,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3181⟩,⟨⟨Z497,Z5466,Z497,Z497⟩,⟨(R u96 Z1645 96),Z6580,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z7528,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5637,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1873,(R Z6797 u68 68),Z1873,Z1873⟩,⟨(R (R Z2676 u114 114) u115 115),Z7745,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z4588⟩,⟨⟨(R u32 Z1215 32),Z5838,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),(R Z6989 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2993 u114 114),Z4979⟩⟩,⟨⟨⟨Z282,Z5343,Z282,Z282⟩,⟨(R u32 Z1520 32),Z6198,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z7208,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3248⟩,⟨⟨(R u75 Z557 75),Z5501,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6638,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2428 112),Z7548,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3733⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5666,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1951,(R (R Z6838 u68 68) u89 89),Z1951,Z1951⟩,⟨Z2796,Z7783,Z2796,Z2796⟩,Z4780⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5870,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7019,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3032,Z5001⟩⟩,⟨⟨⟨Z308,Z5384,Z308,Z308⟩,⟨(R u96 Z1558 96),Z6392,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2300,Z7256,Z2300,Z2300⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u77 Z654 77),Z5567,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1765,(R Z6717 u68 68),Z1765,Z1765⟩,⟨(R u112 Z2472 112),(R Z7696 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3859⟩,⟨⟨Z1030,Z5719,Z1030,Z1030⟩,⟨Z1977,(R Z6856 u68 68),Z1977,Z1977⟩,(R Z2861 u54 54),Z4860⟩,⟨⟨Z1350,(R Z5990 u68 68),Z1350,Z1350⟩,⟨Z2157,Z7085,Z2157,Z2157⟩,Z3080,Z5041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5158,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1414 32),(R Z6058 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2185,Z7133,Z2185,Z2185⟩,Z3137⟩,⟨⟨Z382,Z5438,Z382,Z382⟩,⟨(R u96 Z1606 96),Z6546,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),(R Z7512 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3454⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5612,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1847,(R Z6747 u68 68),Z1847,Z1847⟩,⟨Z2647,(R Z7721 u89 89),Z2647,Z2647⟩,Z4152⟩,⟨⟨(R u21 Z1164 21),Z5785,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2021,(R Z6906 u89 89),Z2021,Z2021⟩,Z2962,Z4940⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5274,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1456 96),Z6140,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2230 75),Z7155,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3190⟩,⟨⟨Z501,Z5474,Z501,Z501⟩,⟨(R u96 Z1649 96),Z6596,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z7532,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5645,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,(R Z6802 u68 68),Z1899,Z1899⟩,⟨(R Z2680 u114 114),Z7751,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4728⟩,⟨⟨(R u96 Z1229 96),Z5846,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z7000,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2998 u114 114),Z4984⟩⟩,⟨⟨⟨Z289,Z5353,Z289,Z289⟩,⟨(R u32 Z1530 32),Z6208,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),(R Z7238 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3252⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5515,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z6660,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2432 112),Z7553,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3760⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5679,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u118 Z1956 118),(R Z6842 u68 68),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7795,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4798⟩,⟨⟨Z1307,Z5930,Z1307,Z1307⟩,⟨Z2121,Z7033,Z2121,Z2121⟩,(R Z3047 u115 115),Z5011⟩⟩,⟨⟨⟨Z334,Z5394,Z334,Z334⟩,⟨Z1570,(R Z6498 u89 89),Z1570,Z1570⟩,⟨(R Z2319 u13 13),Z7261,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3331⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5578,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1796,(R Z6724 u68 68),Z1796,Z1796⟩,⟨(R u112 Z2476 112),(R Z7701 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3863⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5736,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1990,(R Z6862 u68 68),Z1990,Z1990⟩,(R u118 Z2867 118),Z4880⟩,⟨⟨(R Z1354 u89 89),(R Z5998 u68 68),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2164,Z7089,Z2164,Z2164⟩,Z3093,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5177,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1425 32),Z6090,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,Z7137,Z2189,Z2189⟩,Z3150⟩,⟨⟨(R Z405 u68 68),Z5445,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1628 32),Z6558,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),(R Z7518 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3460⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z5624,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨Z1858,(R Z6755 u68 68),Z1858,Z1858⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7734,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4184⟩,⟨⟨Z1184,Z5816,Z1184,Z1184⟩,⟨Z2026,Z6950,Z2026,Z2026⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z4954⟩⟩,⟨⟨⟨Z247,Z5312,Z247,Z247⟩,⟨(R u21 Z1471 21),Z6156,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u75 Z2235 75),Z7160,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u118 Z3201 118)⟩,⟨⟨Z505,Z5487,Z505,Z505⟩,⟨(R u96 Z1653 96),Z6608,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z7538,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3680⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5652,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1920 u117 117),(R (R Z6829 u68 68) u89 89),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u118 Z2780 118),Z7772,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4737⟩,⟨⟨(R u96 Z1238 96),Z5855,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z7006,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3018,Z4990⟩⟩,⟨⟨⟨Z293,Z5372,Z293,Z293⟩,⟨(R u32 Z1534 32),Z6224,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),(R Z7242 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3260⟩,⟨⟨Z591,Z5547,Z591,Z591⟩,⟨Z1749,Z6692,Z1749,Z1749⟩,⟨(R u112 Z2436 112),Z7563,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3764⟩,⟨⟨Z989,Z5697,Z989,Z989⟩,⟨(R u118 Z1960 118),(R Z6847 u68 68),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2823,Z7802,Z2823,Z2823⟩,Z4822⟩,⟨⟨Z1316,(R Z5957 u68 68),Z1316,Z1316⟩,⟨(R Z2135 u73 73),Z7044,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3052,Z5019⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5402,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1578 32),(R Z6510 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2331 77),Z7268,(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3339⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5586,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1818,(R Z6730 u68 68),Z1818,Z1818⟩,⟨(R u112 Z2480 112),(R Z7705 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3876⟩,⟨⟨(R u21 Z1101 21),Z5746,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1998,(R Z6868 u68 68),Z1998,Z1998⟩,(R u118 Z2879 118),Z4887⟩,⟨⟨(R Z1358 u89 89),(R Z6003 u68 68),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2169,(R Z7118 u89 89),Z2169,Z2169⟩,Z3101,Z5056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5093,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u83 (R u75 Z1394 75) 83),(R Z6020 u68 68),(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨Z2177,(R Z7125 u89 89),Z2177,Z2177⟩,Z3109⟩,⟨⟨Z354,Z5416,Z354,Z354⟩,⟨(R u96 Z1599 96),(R Z6525 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,Z7274,Z2338,Z2338⟩,Z3432⟩,⟨⟨(R u77 Z703 77),Z5597,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1828,(R Z6739 u68 68),Z1828,Z1828⟩,⟨(R u112 Z2485 112),(R Z7711 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3883⟩,⟨⟨(R u118 Z1139 118),Z5767,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2010,(R Z6881 u68 68),Z2010,Z2010⟩,(R u113 Z2930 113),Z4902⟩⟩,⟨⟨⟨(R u3 Z151 3),Z5225,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R u96 Z1440 96),Z6115,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,Z7143,Z2218,Z2218⟩,(R Z3157 u117 117)⟩,⟨⟨Z478,Z5455,Z478,Z478⟩,⟨(R u32 Z1642 32),Z6573,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z7524,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3579⟩,⟨⟨(R u75 Z769 75),Z5632,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R Z1869 u68 68),(R Z6763 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2673,Z7740,Z2673,Z2673⟩,Z4512⟩,⟨⟨(R u32 Z1203 32),Z5834,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),(R Z6985 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2982,Z4973⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5336,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u77 Z1508 77),(R Z6190 u89 89),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2248 48),Z7205,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3222⟩,⟨⟨(R u75 Z544 75),Z5494,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1658 96),Z6623,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z7544,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3713⟩,⟨⟨Z923,Z5658,Z923,Z923⟩,⟨Z1931,(R (R Z6835 u68 68) u89 89),Z1931,Z1931⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z7779,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z4767⟩,⟨⟨(R u96 Z1247 96),Z5864,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z7013,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3028,Z4996⟩⟩,⟨⟨⟨Z298,Z5381,Z298,Z298⟩,⟨(R u96 Z1549 96),Z6380,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z7248,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u77 Z647 77),Z5564,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R Z1761 u114 114),Z6708,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2465 48),(R Z7693 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3830⟩,⟨⟨(R u83 Z1019 83),Z5707,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u118 Z1969 118),(R Z6853 u68 68),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2838 u115 115),Z7827,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4833⟩,⟨⟨Z1333,(R Z5973 u68 68),Z1333,Z1333⟩,⟨Z2145,Z7051,Z2145,Z2145⟩,Z3075,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5125,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u75 Z1405 75),Z6036,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2182,Z7129,Z2182,Z2182⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z360,Z5434,Z360,Z360⟩,⟨(R u96 Z1603 96),Z6540,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2342,Z7282,Z2342,Z2342⟩,Z3437⟩,⟨⟨(R u77 Z707 77),Z5607,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1844,(R Z6744 u68 68),Z1844,Z1844⟩,⟨Z2628,(R Z7716 u89 89),Z2628,Z2628⟩,Z4028⟩,⟨⟨Z1148,Z5773,Z1148,Z1148⟩,⟨Z2018,Z6894,Z2018,Z2018⟩,Z2946,Z4920⟩⟩,⟨⟨⟨Z161,Z5232,Z161,Z161⟩,⟨(R u96 Z1450 96),Z6134,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2225 75),Z7149,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R Z3182 u54 54)⟩,⟨⟨Z498,Z5467,Z498,Z498⟩,⟨(R u96 Z1646 96),Z6588,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z7529,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5638,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6798 u68 68),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7746,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z4644⟩,⟨⟨(R u32 Z1218 32),Z5841,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z6992,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2994 u114 114),Z4980⟩⟩,⟨⟨⟨Z283,Z5347,Z283,Z283⟩,⟨(R u32 Z1521 32),Z6202,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z7211,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3249⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5502,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6640,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2429 112),Z7549,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3735⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5667,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u118 Z1953 118),(R Z6839 u68 68),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2797,Z7784,Z2797,Z2797⟩,Z4781⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5871,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7021,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3035,Z5006⟩⟩,⟨⟨⟨Z309,Z5385,Z309,Z309⟩,⟨(R u96 Z1559 96),Z6393,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2307,Z7257,Z2307,Z2307⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u77 Z658 77),Z5570,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨Z1770,(R (R Z6720 u68 68) u89 89),Z1770,Z1770⟩,⟨(R u112 Z2473 112),(R Z7697 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3860⟩,⟨⟨(R Z1041 u68 68),Z5724,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1981,(R Z6857 u68 68),Z1981,Z1981⟩,(R Z2864 u54 54),Z4865⟩,⟨⟨Z1351,(R Z5992 u68 68),Z1351,Z1351⟩,⟨Z2158,Z7086,Z2158,Z2158⟩,Z3081,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5160,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1419 32),Z6068,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2186,Z7134,Z2186,Z2186⟩,Z3138⟩,⟨⟨(R Z400 u68 68),Z5441,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u96 Z1607 96),Z6548,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),(R Z7513 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3455⟩,⟨⟨(R Z749 u11 11),Z5615,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1850,(R Z6750 u68 68),Z1850,Z1850⟩,⟨Z2648,(R Z7727 u89 89),Z2648,Z2648⟩,Z4164⟩,⟨⟨(R Z1173 u19 19),Z5787,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2022,Z6908,Z2022,Z2022⟩,Z2965,Z4946⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5297,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u96 Z1457 96),Z6142,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2231 75),Z7156,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3191⟩,⟨⟨Z502,Z5475,Z502,Z502⟩,⟨(R u96 Z1650 96),Z6600,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),Z7533,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5646,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1901,(R Z6803 u68 68),Z1901,Z1901⟩,⟨(R u118 Z2774 118),Z7765,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4732⟩,⟨⟨(R u96 Z1232 96),Z5849,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z7001,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2999,Z4985⟩⟩,⟨⟨⟨Z290,Z5357,Z290,Z290⟩,⟨(R u32 Z1531 32),Z6212,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),(R Z7239 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3253⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5516,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6664,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2433 112),Z7554,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3761⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5685,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1957,(R Z6844 u68 68),Z1957,Z1957⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7797,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4806⟩,⟨⟨Z1311,Z5938,Z1311,Z1311⟩,⟨(R Z2131 u73 73),Z7039,(R Z2131 u73 73),(R Z2131 u73 73)⟩,(R Z3049 u115 115),Z5014⟩⟩,⟨⟨⟨Z336,Z5396,Z336,Z336⟩,⟨(R u32 Z1573 32),(R Z6499 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,Z7262,Z2326,Z2326⟩,Z3333⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5579,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6725 u68 68),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),(R Z7702 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3873⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5737,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1992,(R Z6863 u68 68),Z1992,Z1992⟩,(R u118 Z2869 118),Z4882⟩,⟨⟨(R Z1355 u89 89),(R Z6000 u68 68),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2165,Z7092,Z2165,Z2165⟩,Z3094,Z5050⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5181,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1426 32),Z6092,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2201,Z7138,Z2201,Z2201⟩,(R Z3152 u117 117)⟩,⟨⟨Z459,Z5447,Z459,Z459⟩,⟨(R u32 Z1629 32),Z6560,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R Z7519 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3462⟩,⟨⟨(R u77 Z764 77),Z5626,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1865,(R Z6756 u68 68),Z1865,Z1865⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7735,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4308⟩,⟨⟨(R u83 Z1191 83),Z5824,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2027,Z6952,Z2027,Z2027⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z4959⟩⟩,⟨⟨⟨Z261,Z5320,Z261,Z261⟩,⟨(R u21 Z1477 21),Z6158,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2236,Z7161,Z2236,Z2236⟩,(R u118 Z3202 118)⟩,⟨⟨(R Z506 u73 73),Z5488,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1654 96),Z6616,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z7539,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3684⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5653,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1922 u117 117),(R (R Z6830 u68 68) u89 89),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z7773,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z4743⟩,⟨⟨(R u96 Z1241 96),Z5859,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z7007,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z4991⟩⟩,⟨⟨⟨Z294,Z5374,Z294,Z294⟩,⟨(R u32 Z1535 32),Z6232,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R Z7244 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3261⟩,⟨⟨(R u75 Z594 75),Z5548,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1751,Z6696,Z1751,Z1751⟩,⟨(R u112 Z2437 112),(R Z7688 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3826⟩,⟨⟨Z1005,Z5700,Z1005,Z1005⟩,⟨(R u118 Z1962 118),(R Z6848 u68 68),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2833,Z7804,Z2833,Z2833⟩,Z4823⟩,⟨⟨Z1317,(R Z5958 u68 68),Z1317,Z1317⟩,⟨Z2136,Z7046,Z2136,Z2136⟩,Z3054,Z5020⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5403,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1579 32),(R Z6512 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,Z7269,Z2332,Z2332⟩,Z3341⟩,⟨⟨Z671,Z5587,Z671,Z671⟩,⟨Z1819,(R Z6731 u68 68),Z1819,Z1819⟩,⟨(R u112 Z2481 112),(R Z7706 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3878⟩,⟨⟨Z1133,Z5751,Z1133,Z1133⟩,⟨Z2001,(R Z6871 u68 68),Z2001,Z2001⟩,Z2891,Z4888⟩,⟨⟨Z1359,(R Z6006 u68 68),Z1359,Z1359⟩,⟨Z2170,(R Z7119 u89 89),Z2170,Z2170⟩,Z3103,Z5059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5095,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u83 Z1395 83),(R Z6022 u68 68),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2178,(R Z7126 u89 89),Z2178,Z2178⟩,Z3115⟩,⟨⟨Z356,Z5417,Z356,Z356⟩,⟨(R u96 Z1600 96),(R Z6526 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2339 77),Z7275,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3433⟩,⟨⟨(R u77 Z704 77),Z5598,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1830,(R Z6740 u68 68),Z1830,Z1830⟩,⟨(R u112 Z2487 112),(R Z7712 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3884⟩,⟨⟨(R u118 Z1140 118),Z5768,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2014,(R Z6882 u68 68),Z2014,Z2014⟩,(R u113 Z2933 113),Z4903⟩⟩,⟨⟨⟨Z158,Z5227,Z158,Z158⟩,⟨(R u96 Z1444 96),(R Z6126 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2219 75),Z7144,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3158⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5462,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1643 96),Z6574,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z7525,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3591⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5633,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1870 u68 68),(R (R Z6795 u68 68) u89 89),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2674,Z7741,Z2674,Z2674⟩,Z4560⟩,⟨⟨(R u32 Z1210 32),Z5836,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),(R Z6986 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2985,Z4974⟩⟩,⟨⟨⟨Z276,Z5337,Z276,Z276⟩,⟨(R (R Z1514 u85 85) u89 89),Z6193,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z7206,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3235⟩,⟨⟨(R u75 Z545 75),Z5497,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6629,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2410 48),Z7545,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3715⟩,⟨⟨Z926,Z5662,Z926,Z926⟩,⟨Z1942,(R (R Z6836 u68 68) u89 89),Z1942,Z1942⟩,⟨Z2787,Z7780,Z2787,Z2787⟩,Z4774⟩,⟨⟨Z1250,Z5867,Z1250,Z1250⟩,⟨Z2083,Z7014,Z2083,Z2083⟩,Z3029,Z4997⟩⟩,⟨⟨⟨Z299,Z5382,Z299,Z299⟩,⟨(R u96 Z1556 96),Z6388,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z7249,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 Z648 77),Z5565,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R Z1762 u114 114),(R Z6713 u68 68),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2469 48),(R Z7694 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3831⟩,⟨⟨(R u83 Z1022 83),Z5711,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u118 Z1970 118),(R Z6854 u68 68),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R (R Z2839 u115 115) u117 117),Z4846⟩,⟨⟨Z1347,(R Z5975 u68 68),Z1347,Z1347⟩,⟨Z2146,Z7052,Z2146,Z2146⟩,Z3077,Z5037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5137,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u83 (R u75 Z1406 75) 83),Z6046,(R u83 (R u75 Z1406 75) 83),(R u83 (R u75 Z1406 75) 83)⟩,⟨Z2183,Z7130,Z2183,Z2183⟩,Z3132⟩,⟨⟨Z377,Z5436,Z377,Z377⟩,⟨(R u96 Z1604 96),Z6541,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,Z7287,Z2348,Z2348⟩,Z3439⟩,⟨⟨Z723,Z5610,Z723,Z723⟩,⟨Z1845,(R Z6745 u68 68),Z1845,Z1845⟩,⟨Z2645,(R Z7719 u89 89),Z2645,Z2645⟩,Z4044⟩,⟨⟨(R u21 Z1152 21),Z5777,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2019,Z6898,Z2019,Z2019⟩,Z2958,Z4923⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5233,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1451 96),Z6136,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,Z7151,Z2226,Z2226⟩,(R Z3184 u54 54)⟩,⟨⟨Z499,Z5468,Z499,Z499⟩,⟨(R u96 Z1647 96),Z6590,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),Z7530,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5641,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6799 u68 68),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7747,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z4688⟩,⟨⟨(R u32 Z1219 32),Z5842,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z6995,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z2996 u114 114),Z4981⟩⟩,⟨⟨⟨Z284,Z5351,Z284,Z284⟩,⟨(R u32 Z1522 32),Z6204,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z7212,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3250⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5505,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1712,Z6641,Z1712,Z1712⟩,⟨(R u112 Z2430 112),Z7550,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3758⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5670,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1954,(R Z6840 u68 68),Z1954,Z1954⟩,⟨Z2807,Z7786,Z2807,Z2807⟩,Z4782⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5872,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7024,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3041,Z5007⟩⟩,⟨⟨⟨Z310,Z5389,Z310,Z310⟩,⟨(R u96 Z1560 96),(R Z6494 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z7258,Z2312,Z2312⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u77 Z659 77),Z5571,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u3 Z1774 3),(R Z6721 u68 68),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2474 112),(R Z7698 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3861⟩,⟨⟨(R u21 Z1044 21),Z5728,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1988,(R Z6860 u68 68),Z1988,Z1988⟩,Z2865,Z4867⟩,⟨⟨Z1352,(R Z5994 u68 68),Z1352,Z1352⟩,⟨Z2159,Z7087,Z2159,Z2159⟩,Z3088,Z5045⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z5173,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u32 Z1420 32),Z6080,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2187,Z7135,Z2187,Z2187⟩,Z3141⟩,⟨⟨Z403,Z5442,Z403,Z403⟩,⟨(R u96 Z1608 96),Z6556,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),(R Z7514 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3456⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z5616,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨Z1852,(R (R Z6753 u68 68) u89 89),Z1852,Z1852⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7729 u89 89),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4168⟩,⟨⟨(R u83 Z1180 83),Z5788,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2024,Z6914,Z2024,Z2024⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z4951⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5309,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1458 96),Z6144,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2232,Z7157,Z2232,Z2232⟩,(R u118 Z3192 118)⟩,⟨⟨Z503,Z5476,Z503,Z503⟩,⟨(R u96 Z1651 96),Z6602,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z7535,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3660⟩,⟨⟨Z883,Z5649,Z883,Z883⟩,⟨(R Z1918 u117 117),(R Z6804 u68 68),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u118 Z2775 118),Z7769,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4733⟩,⟨⟨(R u96 Z1235 96),Z5851,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z7002,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3005,Z4986⟩⟩,⟨⟨⟨Z291,Z5362,Z291,Z291⟩,⟨(R u32 Z1532 32),Z6221,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),(R Z7240 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3254⟩,⟨⟨(R Z588 u11 11),Z5519,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6668,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2434 112),Z7561,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3762⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5692,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u118 Z1958 118),(R Z6845 u68 68),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2821,Z7799,Z2821,Z2821⟩,Z4816⟩,⟨⟨Z1312,Z5942,Z1312,Z1312⟩,⟨(R Z2133 u73 73),(R Z7042 u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,(R Z3050 u115 115),Z5015⟩⟩,⟨⟨⟨Z341,Z5397,Z341,Z341⟩,⟨(R u32 Z1574 32),(R Z6502 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2328 77),Z7264,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3335⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5580,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6728 u68 68),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),(R Z7703 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3874⟩,⟨⟨Z1095,Z5738,Z1095,Z1095⟩,⟨Z1993,(R Z6865 u68 68),Z1993,Z1993⟩,(R u118 Z2870 118),Z4884⟩,⟨⟨(R Z1356 u89 89),(R Z6001 u68 68),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2166,Z7093,Z2166,Z2166⟩,Z3099,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z5189,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u32 Z1430 32),Z6096,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,Z7139,Z2203,Z2203⟩,(R Z3153 u117 117)⟩,⟨⟨Z471,Z5449,Z471,Z471⟩,⟨(R u32 Z1632 32),Z6561,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2363 48),(R Z7521 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3536⟩,⟨⟨(R u77 Z765 77),Z5628,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R Z1866 u68 68),(R Z6757 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2653 u51 51) u180 180),Z7737,(R (R Z2653 u51 51) u180 180),(R (R Z2653 u51 51) u180 180)⟩,Z4348⟩,⟨⟨(R u83 Z1192 83),Z5826,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2028,(R Z6982 u89 89),Z2028,Z2028⟩,Z2973,Z4960⟩⟩,⟨⟨⟨Z262,Z5321,Z262,Z262⟩,⟨(R u21 Z1484 21),Z6160,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2242,Z7171,Z2242,Z2242⟩,(R u118 Z3204 118)⟩,⟨⟨(R Z507 u73 73),Z5489,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1655 96),Z6618,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z7540,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3708⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5654,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1923 u117 117),(R (R Z6831 u68 68) u89 89),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7774,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z4744⟩,⟨⟨(R u96 Z1242 96),Z5861,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z7008,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z4992⟩⟩,⟨⟨⟨Z295,Z5375,Z295,Z295⟩,⟨(R u96 Z1546 96),(R Z6357 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R Z7245 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3262⟩,⟨⟨(R u75 Z595 75),Z5550,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1753,Z6700,Z1753,Z1753⟩,⟨(R u48 Z2457 48),(R Z7689 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3827⟩,⟨⟨Z1009,Z5701,Z1009,Z1009⟩,⟨(R u118 Z1966 118),(R Z6849 u68 68),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7816,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z4824⟩,⟨⟨Z1327,(R Z5959 u68 68),Z1327,Z1327⟩,⟨Z2138,Z7047,Z2138,Z2138⟩,Z3066,Z5030⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5407,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1580 32),(R Z6520 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2334 77),Z7270,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3395⟩,⟨⟨(R Z694 u13 13),Z5588,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1821,(R Z6734 u68 68),Z1821,Z1821⟩,⟨(R u112 Z2482 112),(R Z7708 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3879⟩,⟨⟨(R u118 Z1134 118),Z5752,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2004,(R Z6873 u68 68),Z2004,Z2004⟩,(R u113 Z2921 113),Z4896⟩,⟨⟨Z1360,(R Z6008 u68 68),Z1360,Z1360⟩,⟨Z2171,(R Z7120 u89 89),Z2171,Z2171⟩,Z3104,Z5087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z5096,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u83 (R u75 Z1403 75) 83),(R Z6024 u68 68),(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨Z2179,(R Z7127 u89 89),Z2179,Z2179⟩,Z3121⟩,⟨⟨Z357,Z5432,Z357,Z357⟩,⟨(R u96 Z1601 96),Z6534,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2340 77),Z7277,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3434⟩,⟨⟨(R u77 Z705 77),Z5602,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1831,(R Z6741 u68 68),Z1831,Z1831⟩,⟨(R u113 Z2518 113),(R Z7714 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3885⟩,⟨⟨(R u118 Z1141 118),Z5769,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2015,(R Z6890 u89 89),Z2015,Z2015⟩,(R u113 Z2936 113),Z4916⟩⟩,⟨⟨⟨Z159,Z5228,Z159,Z159⟩,⟨(R u96 Z1445 96),Z6130,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,Z7145,Z2223,Z2223⟩,Z3168⟩,⟨⟨Z496,Z5463,Z496,Z496⟩,⟨(R u96 Z1644 96),Z6578,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z7527,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5636,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1871,(R Z6796 u68 68),Z1871,Z1871⟩,⟨(R (R Z2675 u114 114) u115 115),Z7744,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z4584⟩,⟨⟨(R u32 Z1212 32),Z5837,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),(R Z6988 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2991,Z4977⟩⟩,⟨⟨⟨Z277,Z5342,Z277,Z277⟩,⟨Z1519,Z6194,Z1519,Z1519⟩,⟨(R u48 Z2253 48),Z7207,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3236⟩,⟨⟨(R u75 Z548 75),Z5498,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6632,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2411 48),Z7546,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3716⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5665,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1950 u54 54),(R (R Z6837 u68 68) u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2795,Z7781,Z2795,Z2795⟩,Z4776⟩,⟨⟨Z1255,Z5868,Z1255,Z1255⟩,⟨Z2084,Z7015,Z2084,Z2084⟩,Z3031,Z5000⟩⟩,⟨⟨⟨Z300,Z5383,Z300,Z300⟩,⟨(R u96 Z1557 96),Z6390,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,Z7254,Z2295,Z2295⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u77 Z652 77),Z5566,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R Z1763 u114 114),(R Z6714 u68 68),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2471 48),(R Z7695 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3832⟩,⟨⟨(R u83 Z1024 83),Z5716,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1972,(R Z6855 u68 68),Z1972,Z1972⟩,Z2840,Z4848⟩,⟨⟨Z1348,(R (R Z5986 u68 68) u89 89),Z1348,Z1348⟩,⟨Z2156,(R Z7084 u89 89),Z2156,Z2156⟩,Z3078,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5156,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1413,Z6048,Z1413,Z1413⟩,⟨Z2184,Z7131,Z2184,Z2184⟩,Z3134⟩,⟨⟨Z379,Z5437,Z379,Z379⟩,⟨(R u96 Z1605 96),Z6543,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z7289,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3452⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z5611,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨Z1846,(R Z6746 u68 68),Z1846,Z1846⟩,⟨Z2646,(R Z7720 u89 89),Z2646,Z2646⟩,Z4132⟩,⟨⟨(R u21 Z1163 21),Z5778,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2020,Z6900,Z2020,Z2020⟩,Z2959,Z4929⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5269,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u96 Z1452 96),Z6138,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2229,Z7152,Z2229,Z2229⟩,(R u118 Z3189 118)⟩,⟨⟨Z500,Z5472,Z500,Z500⟩,⟨(R u96 Z1648 96),Z6592,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z7531,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5642,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6800 u68 68),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2679 u115 115),Z7748,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4720⟩,⟨⟨(R u32 Z1221 32),Z5845,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z6998,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2997 u114 114),Z4982⟩⟩,⟨⟨⟨Z286,Z5352,Z286,Z286⟩,⟨(R u32 Z1523 32),Z6205,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z7214,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3251⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5508,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1723,Z6649,Z1723,Z1723⟩,⟨(R u112 Z2431 112),Z7551,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3759⟩,⟨⟨(R u83 Z967 83),Z5671,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1955,(R Z6841 u68 68),Z1955,Z1955⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7793,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4783⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5882,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2112,Z7026,Z2112,Z2112⟩,(R Z3046 u115 115),Z5010⟩⟩,⟨⟨⟨Z320,Z5393,Z320,Z320⟩,⟨(R u96 Z1561 96),(R Z6497 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2318 u13 13),Z7259,(R Z2318 u13 13),(R Z2318 u13 13)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u77 Z660 77),Z5575,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6722 u68 68),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2475 112),(R Z7699 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3862⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5733,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1989,(R Z6861 u68 68),Z1989,Z1989⟩,(R Z2866 u54 54),Z4869⟩,⟨⟨Z1353,(R Z5996 u68 68),Z1353,Z1353⟩,⟨Z2162,Z7088,Z2162,Z2162⟩,Z3092,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5176,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1424 32),Z6088,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2188,Z7136,Z2188,Z2188⟩,Z3147⟩,⟨⟨(R Z404 u68 68),Z5444,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1624,Z6557,Z1624,Z1624⟩,⟨(R u48 Z2359 48),(R Z7515 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3458⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z5619,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨Z1856,(R Z6754 u68 68),Z1856,Z1856⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7733,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4172⟩,⟨⟨(R u83 Z1181 83),Z5797,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2025,Z6916,Z2025,Z2025⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z4953⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5311,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1466,Z6148,Z1466,Z1466⟩,⟨(R u75 Z2233 75),Z7159,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u118 Z3193 118)⟩,⟨⟨Z504,Z5480,Z504,Z504⟩,⟨(R u96 Z1652 96),Z6606,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z7536,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3675⟩,⟨⟨Z894,Z5651,Z894,Z894⟩,⟨Z1919,(R Z6805 u68 68),Z1919,Z1919⟩,⟨(R u118 Z2776 118),Z7770,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4734⟩,⟨⟨(R u96 Z1236 96),Z5852,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z7003,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3009,Z4989⟩⟩,⟨⟨⟨Z292,Z5363,Z292,Z292⟩,⟨(R u32 Z1533 32),Z6222,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),(R Z7241 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3257⟩,⟨⟨(R Z590 u11 11),Z5543,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6672,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2435 112),Z7562,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3763⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5693,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1959,(R Z6846 u68 68),Z1959,Z1959⟩,⟨Z2822,Z7800,Z2822,Z2822⟩,Z4818⟩,⟨⟨Z1315,(R Z5956 u68 68),Z1315,Z1315⟩,⟨(R Z2134 u73 73),Z7043,(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R Z3051 u115 115),Z5016⟩⟩,⟨⟨⟨Z346,Z5398,Z346,Z346⟩,⟨(R u32 Z1576 32),(R Z6506 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u77 Z2330 77),Z7265,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3337⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5581,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6729 u68 68),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2479 112),(R Z7704 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3875⟩,⟨⟨(R u21 Z1098 21),Z5742,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1996,(R Z6866 u68 68),Z1996,Z1996⟩,(R u118 Z2878 118),Z4886⟩,⟨⟨(R Z1357 u89 89),(R Z6002 u68 68),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2167,Z7094,Z2167,Z2167⟩,Z3100,Z5055⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z5191,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R u32 Z1431 32),Z6104,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2211 u11 11),Z7141,(R Z2211 u11 11),(R Z2211 u11 11)⟩,(R Z3155 u117 117)⟩,⟨⟨Z472,Z5453,Z472,Z472⟩,⟨(R u32 Z1636 32),Z6570,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),Z7522,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3564⟩,⟨⟨(R u77 Z766 77),Z5630,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R Z1867 u68 68),(R Z6761 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2671,Z7738,Z2671,Z2671⟩,Z4364⟩,⟨⟨(R u83 Z1193 83),Z5832,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2029,(R Z6983 u89 89),Z2029,Z2029⟩,Z2976,Z4964⟩⟩,⟨⟨⟨Z263,Z5330,Z263,Z263⟩,⟨(R Z1489 u13 13),Z6164,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2243 48),Z7172,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3207⟩,⟨⟨(R Z508 u73 73),Z5492,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1656 96),Z6620,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z7542,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3710⟩,⟨⟨Z920,Z5656,Z920,Z920⟩,⟨Z1924,(R (R Z6832 u68 68) u89 89),Z1924,Z1924⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z7775,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z4745⟩,⟨⟨(R u96 Z1244 96),Z5862,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z7009,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z4994⟩⟩,⟨⟨⟨Z296,Z5376,Z296,Z296⟩,⟨(R u96 Z1547 96),(R Z6359 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R Z7246 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3264⟩,⟨⟨(R Z617 u68 68),Z5562,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1756,Z6701,Z1756,Z1756⟩,⟨(R u48 Z2461 48),(R Z7690 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3828⟩,⟨⟨(R u83 Z1016 83),Z5704,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u118 Z1967 118),(R Z6850 u68 68),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7819,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4828⟩,⟨⟨Z1328,(R Z5960 u68 68),Z1328,Z1328⟩,⟨Z2142,Z7049,Z2142,Z2142⟩,Z3068,Z5034⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5411,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1581 32),(R Z6522 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u77 Z2336 77),Z7271,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3397⟩,⟨⟨Z697,Z5590,Z697,Z697⟩,⟨Z1822,(R (R Z6737 u68 68) u89 89),Z1822,Z1822⟩,⟨(R u112 Z2483 112),(R Z7709 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3880⟩,⟨⟨(R u118 Z1137 118),Z5764,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2007,(R Z6878 u68 68),Z2007,Z2007⟩,(R u113 Z2924 113),Z4897⟩,⟨⟨Z1364,(R Z6016 u68 68),Z1364,Z1364⟩,⟨Z2172,(R Z7121 u89 89),Z2172,Z2172⟩,Z3105,Z5090⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23312 ok23312)
