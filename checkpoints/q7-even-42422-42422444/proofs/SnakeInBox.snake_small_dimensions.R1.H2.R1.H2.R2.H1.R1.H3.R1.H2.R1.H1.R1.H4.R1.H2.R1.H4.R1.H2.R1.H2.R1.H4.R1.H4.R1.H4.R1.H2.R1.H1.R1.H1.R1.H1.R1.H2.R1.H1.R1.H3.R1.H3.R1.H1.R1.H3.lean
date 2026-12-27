import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36725 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3457297) (lf 9076536749378697986056) (lf 2113602)) (node (lf 1026915284316102788) (lf 963880284506996808) (lf 7453232293481722200100) (lf 1026915284316102788)) (node (lf 1663171) (lf 7822257243650597011486) (lf 1663171) (lf 1663171)) (node (lf 6241869909) (lf 17248092168) (lf 6241869909) (lf 6241869909))) (node (node (lf 95117487743109) (lf 3473729) (lf 8560235083095773691916) (lf 95117487743109)) (node (lf 11611185293) (lf 6198808653873847435288) (lf 9224263857341322543172) (lf 11611185293)) (node (lf 1663051) (lf 8043744278822639026216) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 108856349040660) (lf 1777825) (lf 1777825))) (node (node (lf 1243022086335823893) (lf 3375473) (lf 891797393312530452) (lf 1243022086335823893)) (node (lf 3691307031) (lf 7896044216647034552344) (lf 3691307031) (lf 3691307031)) (node (lf 14027448521) (lf 7896107282434980642868) (lf 14027448521) (lf 14027448521)) (node (lf 1974481) (lf 1157540563961659428) (lf 1974481) (lf 1974481))) (node (node (lf 120409073868947) (lf 900827138058944536) (lf 7453232285785140805654) (lf 120409073868947)) (node (lf 12685107373) (lf 7896017197248293535772) (lf 12685107373) (lf 12685107373)) (node (lf 118211661586583) (lf 9372026955618059157562) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 13557309514) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 10134560903) (lf 3195163) (lf 7748542312855034740744) (lf 10134560903)) (node (lf 26940786663461) (lf 6198790635077291409424) (lf 9076689887159191650340) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 9298140884738121613342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832803997) (lf 882782501436162060) (lf 14832803997) (lf 14832803997))) (node (node (lf 43432789811215) (lf 3424585) (lf 7748308128972945932302) (lf 43432789811215)) (node (lf 12819226767) (lf 6420178589958019465240) (lf 8560199086184591867974) (lf 12819226767)) (node (lf 42336231399437) (lf 7527082324569524437036) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 141303753916436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118208171548823) (lf 3539321) (lf 909818389160312852) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 9372026936926361485336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211795902611) (lf 9372080995515052818484) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672243) (lf 1157540564095877158) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85837127663781805736280076) (lf 900805692213452828) (lf 9076707893861119770646) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 9297996768450533867548) (lf 4228243487) (lf 4228243487)) (node (lf 5973385241) (lf 9371909871923351961676) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893308837950) (lf 17248878696) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1188989886728896521) (lf 3195173) (lf 909804095509004300) (lf 1188989886728896521)) (node (lf 97318121824393) (lf 7379400270195359711248) (lf 9224480012531250675748) (lf 97318121824393)) (node (lf 927851487757353094) (lf 7527082322370501181480) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 14967070927) (lf 1157507577135939598) (lf 14967070927) (lf 14967070927))) (node (node (lf 783713206245908614) (lf 3227987) (lf 9224119712466432475150) (lf 783713206245908614)) (node (lf 11879702701) (lf 7527028270378879615000) (lf 9224416983027188301898) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 7822338316140471222316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020815994978472) (lf 10805755926) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 31337759301641) (lf 3408255) (lf 1107994367903711252) (lf 31337759301641)) (node (lf 12416622761) (lf 9150296715071022415900) (lf 12416622761) (lf 12416622761)) (node (lf 51132995510293) (lf 8043699250522946633782) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445145505848) (lf 945863684692525124) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882882575) (lf 981871586225709086) (lf 9076536759274302636058) (lf 52228882882575)) (node (lf 516129) (lf 9150566931048665137180) (lf 516129) (lf 516129)) (node (lf 51133398278171) (lf 9372063002007264231514) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 7748263089678137262088) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261243017) (lf 3522861) (lf 7231871351402665394188) (lf 110512261243017)) (node (lf 12550791341) (lf 7379472327789397770256) (lf 111061815083046) (lf 12550791341)) (node (lf 128107132035271) (lf 8043618178033072422952) (lf 128107132035271) (lf 128107132035271)) (node (lf 729169) (lf 10805690382) (lf 729169) (lf 729169))) (node (node (lf 79724190736521) (lf 3440993) (lf 9224317870850037137422) (lf 79724190736521)) (node (lf 3825639461) (lf 6715425574329711493144) (lf 3825639461) (lf 3825639461)) (node (lf 14966972615) (lf 7379508373079091216430) (lf 14966972615) (lf 14966972615)) (node (lf 138554572898476) (lf 1044923634571608090) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 50029859676187) (lf 918813493921603600) (lf 1126035154961088532) (lf 50029859676187)) (node (lf 12819325083) (lf 6862963500321660567580) (lf 12819325083) (lf 12819325083)) (node (lf 65426781003847) (lf 8855337977568157040698) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731871803) (lf 1157540566243360838) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270361) (lf 918829986596020270) (lf 7748524308352129875994) (lf 270361)) (node (lf 1548449) (lf 6715398556030482104350) (lf 1548449) (lf 1548449)) (node (lf 138003542139083) (lf 141296371138568) (lf 138003542139083) (lf 138003542139083)) (node (lf 3547567) (lf 5682272789415183171592) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 7748380183268449107976) (lf 1204359)) (node (lf 30239724216359) (lf 963882483530252364) (lf 9224119724561060380708) (lf 30239724216359)) (node (lf 11953868503918762827842) (lf 9150422816960100646942) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6241820749) (lf 725157614727577612) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293049477) (lf 3178821) (lf 9224479999337111142412) (lf 95118293049477)) (node (lf 1417357) (lf 6715317487938654404632) (lf 9224281871739832057924) (lf 1417357)) (node (lf 58829979639883) (lf 9150566937645734903848) (lf 58829979639883) (lf 58829979639883)) (node (lf 23757406274) (lf 111061479538708) (lf 23757406274) (lf 23757406274))) (node (node (lf 30238650343447) (lf 3482023) (lf 1125984577425457172) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 7600959361861928157208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948557) (lf 9371864822732938641460) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 11006148641) (lf 16846348531) (lf 16846348531))) (node (node (lf 981886983818403986) (lf 963853888912908312) (lf 9224119716864478986262) (lf 981886983818403986)) (node (lf 12685058205) (lf 7527091322972686172188) (lf 12685058205) (lf 12685058205)) (node (lf 135804116066455) (lf 8855401035659521736776) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144052860663316666) (lf 1044950573076250706) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 8560235080896750436360) (lf 11208351879)) (node (lf 57727649128487) (lf 7379382255796850196496) (lf 111061680865316) (lf 57727649128487)) (node (lf 1630279) (lf 9372080983420424912926) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 945844441829752844) (lf 1826911) (lf 1826911))) (node (node (lf 1216014782356914191) (lf 3162443) (lf 7748326143371455447054) (lf 1216014782356914191)) (node (lf 12819226791) (lf 7526983234382605828120) (lf 115462009143366) (lf 12819226791)) (node (lf 114912724082885) (lf 7379517379178834346028) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621357445551554600) (lf 747686058896179222) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 118209782145171) (lf 3277179) (lf 1107976775717404692) (lf 118209782145171)) (node (lf 3825655833) (lf 6346391615862070296604) (lf 3825655833) (lf 3825655833)) (node (lf 133605361377491) (lf 7896044233139708969014) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672183) (lf 11141390374) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 990879889489084556) (lf 963856087936163868) (lf 9224317875248083648534) (lf 990879889489084556)) (node (lf 12819325103) (lf 8043681221830785957916) (lf 12819325103) (lf 12819325103)) (node (lf 14564384981) (lf 9372081008709192351820) (lf 14564384981) (lf 14564384981)) (node (lf 17114783967) (lf 1157562558757945448) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 110510650499207) (lf 3162407) (lf 6125012663782550487052) (lf 110510650499207)) (node (lf 128104447402121) (lf 6715326490739862650896) (lf 8560172046994641551398) (lf 128104447402121)) (node (lf 44535120453701) (lf 9297969753449839362088) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587351) (lf 738668412871671822) (lf 17114587351) (lf 17114587351))) (node (node (lf 927837191354310790) (lf 3391829) (lf 107761669537806) (lf 927837191354310790)) (node (lf 11879686313) (lf 9297915701458217795608) (lf 127557442535506) (lf 11879686313)) (node (lf 100948774286038799349235726) (lf 7896161321232462676012) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175112397) (lf 1125988427595989014) (lf 16175112397) (lf 16175112397))) (node (node (lf 84628054252200188107194376) (lf 3539327) (lf 13556596756) (lf 84628054252200188107194376)) (node (lf 16711622825) (lf 6641584557038233780252) (lf 16711622825) (lf 16711622825)) (node (lf 119311307530437) (lf 8855401025763917086774) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775325369) (lf 1157552660737228868) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86441664369572614550765582) (lf 878300894658461736) (lf 7453232287984164061210) (lf 86441664369572614550765582)) (node (lf 466993) (lf 9372026939125384740892) (lf 466993) (lf 466993)) (node (lf 52232909905947) (lf 9372081028500401651824) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 7748272096877392019464) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7379454317793297612932) (lf 3277107) (lf 91268860657676) (lf 7379454317793297612932)) (node (lf 1523884) (lf 7379508356586416799760) (lf 115459861659686) (lf 1523884)) (node (lf 128106595147913) (lf 9371783751342576058408) (lf 128106595147913) (lf 128106595147913)) (node (lf 106390194915959185433296928) (lf 1157560353694859278) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7674566190327676371080) (lf 3539297) (lf 137448483930126) (lf 7674566190327676371080)) (node (lf 11363464596172608667668) (lf 7822230218754297856024) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8191291231262545068174) (lf 9372026949020989390894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16174932143) (lf 1107974029354909722) (lf 16174932143) (lf 16174932143))) (node (node (lf 1270064574955225115) (lf 963849490866397200) (lf 8559982887014198624278) (lf 1270064574955225115)) (node (lf 1126004373065261210) (lf 7895981168451274506268) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426780905495) (lf 8043699252721969889338) (lf 65426780905495) (lf 65426780905495)) (node (lf 67627146502203) (lf 13288128545) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1319065) (lf 900818886352986164) (lf 8560199061995336056858) (lf 1319065)) (node (lf 2105529) (lf 6715425577628246376478) (lf 2105529) (lf 2105529)) (node (lf 122610245066907) (lf 747686057956655112) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 8559964864919107715080) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 9463472261) (lf 3277079) (lf 7748515291257270468616) (lf 9463472261)) (node (lf 161631833538599) (lf 963886881576763476) (lf 8560172045895129923620) (lf 161631833538599)) (node (lf 117111747322053) (lf 7600977379558972555294) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 725162012774154252) (lf 6241755165) (lf 6241755165))) (node (node (lf 774704907479523460) (lf 3293509) (lf 945833992576466958) (lf 774704907479523460)) (node (lf 1360121175547961358) (lf 7600761203478323494936) (lf 9224317900536851087428) (lf 1360121175547961358)) (node (lf 12175328519692063694914) (lf 9372026945722454507560) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16242213058) (lf 127554154201108) (lf 16242213058) (lf 16242213058))) (node (node (lf 1252030385236410391) (lf 3252619) (lf 909817289648668692) (lf 1252030385236410391)) (node (lf 105015642742935) (lf 7896134288639582126104) (lf 105015642742935) (lf 105015642742935)) (node (lf 16174948497) (lf 8043744285419708792884) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 1125990077601628196) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 878288799225069596) (lf 8560172038198548529174) (lf 33537051025429)) (node (lf 16980091037) (lf 9371765730346996776988) (lf 16980091037) (lf 16980091037)) (node (lf 9076798002144061472918) (lf 9298239987019668127816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025499227422780) (lf 14093918290) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 127552476479496) (lf 13356032135)) (node (lf 57727112224777) (lf 7895891089861657165840) (lf 115459727441956) (lf 57727112224777)) (node (lf 1468220762355195970) (lf 7822194198753371848744) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 6376087583) (lf 10805673996) (lf 6376087583) (lf 6376087583))) (node (node (lf 113809185431687) (lf 3342667) (lf 9076536752677232869390) (lf 113809185431687)) (node (lf 3288719405) (lf 8855148807692109463576) (lf 9076843028238220197958) (lf 3288719405)) (node (lf 14832738507) (lf 8043600165833586163756) (lf 14832738507) (lf 14832738507)) (node (lf 128108474212521) (lf 891801246972297238) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6715326495144419672198) (lf 3391869) (lf 945863679390810132) (lf 6715326495144419672198)) (node (lf 8120639541) (lf 6862900449926877265948) (lf 8120639541) (lf 8120639541)) (node (lf 8929188018558074372242) (lf 7822320307239519846454) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310192311) (lf 1125991177113255974) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 1144000075715338268) (lf 137449020801046) (lf 1302559)) (node (lf 12819292319) (lf 9371864809538799108124) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 9372081013107238862932) (lf 14564368585) (lf 14564368585)) (node (lf 1056895) (lf 17248993398) (lf 1056895) (lf 1056895)))) (node (node (node (lf 84122371432581) (lf 3309863) (lf 7231862344203410636812) (lf 84122371432581)) (node (lf 128104447385737) (lf 7600770206279531741200) (lf 7453376409769309945894) (lf 128104447385737)) (node (lf 57729259970569) (lf 7527091329569755938856) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587295) (lf 891801246435426318) (lf 17114587295) (lf 17114587295))) (node (node (lf 26939175854089) (lf 3359063) (lf 108861181181966) (lf 26939175854089)) (node (lf 16174686377) (lf 7527046284777389129752) (lf 137453047332946) (lf 16174686377)) (node (lf 114912858300559) (lf 9371909854331165917228) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174915757) (lf 747686059164614682) (lf 16174915757) (lf 16174915757))) (node (node (lf 119309428007049) (lf 711647910458277904) (lf 14093533204) (lf 119309428007049)) (node (lf 4094124059) (lf 7527028272577902870556) (lf 4094124059) (lf 4094124059)) (node (lf 120960776315090) (lf 9371927874227233570870) (lf 120960776315090) (lf 120960776315090)) (node (lf 9445854497302006923448) (lf 1107993268392067105) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7010483411371519295630) (lf 954870334661230632) (lf 9224119719063502241818) (lf 7010483411371519295630)) (node (lf 96718788214909369626001440) (lf 6862945487022662680606) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 50033349713947) (lf 10805583892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 882780298318872584) (lf 3293443) (lf 3293443)))) (node (node (node (lf 24740957921293) (lf 3522871) (lf 7748515293456293724172) (lf 24740957921293)) (node (lf 11068316686594672459788) (lf 7527172381168909221904) (lf 135251071254566) (lf 11068316686594672459788)) (node (lf 119310502109321) (lf 7600977385056530694184) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105567) (lf 88521021014036) (lf 2105567) (lf 2105567))) (node (node (lf 10403111059) (lf 3260771) (lf 909809593067159572) (lf 10403111059)) (node (lf 12349513892) (lf 6863008534118911098904) (lf 12349513892) (lf 12349513892)) (node (lf 5436465169) (lf 7896026217641687826484) (lf 5436465169) (lf 5436465169)) (node (lf 16107815086) (lf 747687708901818404) (lf 16107815086) (lf 16107815086))) (node (node (lf 102815008792731) (lf 878287699444989976) (lf 7453223278585886048278) (lf 102815008792731)) (node (lf 8389107771) (lf 6862972507520915324956) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415315) (lf 8043744288718243676218) (lf 135804250415315) (lf 135804250415315)) (node (lf 13946306040904549089338) (lf 1157560357452955718) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1315079681447624741) (lf 963877534721294388) (lf 115459056353306) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 8043591150937750011934) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 120410684874907) (lf 891801246032773128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 9224065665972369047560) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 13221601413) (lf 3424537) (lf 9224254817156718952456) (lf 13221601413)) (node (lf 95668787273862) (lf 1144046259834699888) (lf 7453376408669798318116) (lf 95668787273862)) (node (lf 117111478853765) (lf 8043735266125826129950) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353243) (lf 1157515273583230988) (lf 16980353243) (lf 16980353243))) (node (node (lf 918828892453707908) (lf 3227975) (lf 5682272792713718054926) (lf 918828892453707908)) (node (lf 11879702695) (lf 9150287705672744402968) (lf 135253084520516) (lf 11879702695)) (node (lf 119860459299010) (lf 7600842279266732589100) (lf 119860459299010) (lf 119860459299010)) (node (lf 1876165) (lf 1318932) (lf 1876165) (lf 1876165))) (node (node (lf 87421443301523) (lf 3424633) (lf 1107975676205760532) (lf 87421443301523)) (node (lf 855785096552431766) (lf 8855419023669752184856) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1522266157712302146) (lf 9371927873127721943092) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69826975031351) (lf 891803996489564198) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 51131384569877) (lf 878300893853155356) (lf 9076689879462610255894) (lf 51131384569877)) (node (lf 4228341791) (lf 7822257242551085383708) (lf 4228341791) (lf 4228341791)) (node (lf 8120901719) (lf 7896161338824648720460) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606779068) (lf 1157562557281550418) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 40133852274697) (lf 3440927) (lf 9224479997138087886856) (lf 40133852274697)) (node (lf 97318121824421) (lf 9297843639466133225488) (lf 9076843009546522525732) (lf 97318121824421)) (node (lf 118210990497927) (lf 9371720700947792756776) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523604047) (lf 1125988426924900364) (lf 8523604047) (lf 8523604047))) (node (node (lf 96217938911367) (lf 3359055) (lf 7748380186566983991310) (lf 96217938911367)) (node (lf 3288702993) (lf 6346436649659320827928) (lf 115462277578826) (lf 3288702993)) (node (lf 14832738501) (lf 7896044227642150830124) (lf 14832738501) (lf 14832738501)) (node (lf 136904835670185) (lf 1157540563022135318) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7896026205551489900678) (lf 3506557) (lf 1126007667169984532) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 7822131141761518780444) (lf 12416639157) (lf 12416639157)) (node (lf 48933972369477) (lf 9150485880549023481910) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144050661371592886) (lf 891820487016497220) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 34636696870927) (lf 918841536971112478) (lf 7453223280784909303834) (lf 34636696870927)) (node (lf 17114325151) (lf 9371900838335818137628) (lf 17114325151) (lf 17114325151)) (node (lf 14564270233) (lf 9150666044325327929434) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 1126035157578367094) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261111941) (lf 3391789) (lf 8560027917512914272268) (lf 110512261111941)) (node (lf 8560081976655523119240) (lf 9150296708473952649232) (lf 9076689888258703278118) (lf 8560081976655523119240)) (node (lf 114912455614661) (lf 8855256902879259574312) (lf 114912455614661) (lf 114912455614661)) (node (lf 778321) (lf 909805198712061966) (lf 778321) (lf 778321))) (node (node (lf 82208726765350394861289480) (lf 3440987) (lf 9076707889463073259534) (lf 82208726765350394861289480)) (node (lf 20535754804) (lf 7379481339386699038744) (lf 20535754804) (lf 20535754804)) (node (lf 13893198023) (lf 9298239971626505338924) (lf 13893198023) (lf 13893198023)) (node (lf 16980222125) (lf 1157533966220705818) (lf 16980222125) (lf 16980222125))) (node (node (lf 7969822190145161576584) (lf 783705504496336912) (lf 1108013059601661972) (lf 7969822190145161576584)) (node (lf 11585104751533025091610) (lf 9297915703657241051164) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1761367) (lf 9372062982216054931510) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 909835987185123398) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843072142) (lf 918841537910636588) (lf 107762474844186) (lf 8191210140627843072142)) (node (lf 1564833) (lf 6862963501421172195358) (lf 1564833) (lf 1564833)) (node (lf 104576584825608357357895706) (lf 1157502079175065608) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3416479) (lf 1044909887320129544) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1206988891270283277) (lf 3350935) (lf 7748524300655548481548) (lf 1206988891270283277)) (node (lf 11879686309) (lf 8043708236831480463376) (lf 7748524331441874059332) (lf 11879686309)) (node (lf 8560226109437932765320) (lf 9371864816135868874792) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2105565) (lf 91270269943828) (lf 2105565) (lf 2105565))) (node (node (lf 29139004497941) (lf 3211625) (lf 1125982378402168852) (lf 29139004497941)) (node (lf 3825655847) (lf 8043600154838469885976) (lf 3825655847) (lf 3825655847)) (node (lf 7583965257) (lf 7822257255745224917044) (lf 7583965257) (lf 7583965257)) (node (lf 1657395039200477232) (lf 891802896977936420) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 120409073885339) (lf 783709902542848024) (lf 9076536757075279380502) (lf 120409073885339)) (node (lf 4094009373) (lf 6862999529118679597084) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415255) (lf 9298140900131284402234) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067229371) (lf 1044946171204288545) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 99517413531813) (lf 1144021519950659638) (lf 135250265948186) (lf 99517413531813)) (node (lf 614467) (lf 9150404802561591132190) (lf 614467) (lf 614467)) (node (lf 8191345281055680184474) (lf 1157540562082611208) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244303) (lf 7453223270889304653832) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 1106053) (lf 3490065) (lf 9224110701968642834440) (lf 1106053)) (node (lf 1026919682362613892) (lf 981894683016511560) (lf 7748380198661611896868) (lf 1026919682362613892)) (node (lf 1728707) (lf 7896044219945569435678) (lf 1728707) (lf 1728707)) (node (lf 6241869901) (lf 1107974028146950152) (lf 6241869901) (lf 6241869901))) (node (node (lf 95118293082253) (lf 3506497) (lf 115458116829196) (lf 95118293082253)) (node (lf 1417381) (lf 6346382606463792283672) (lf 7748542345840383574084) (lf 1417381)) (node (lf 50033081294923) (lf 8855401018067335692328) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 108862456250388) (lf 2105553) (lf 2105553))) (node (node (lf 1243039680132481045) (lf 3408241) (lf 945840589646282772) (lf 1243039680132481045)) (node (lf 7986405415) (lf 8043618169236979400728) (lf 7986405415) (lf 7986405415)) (node (lf 16174948559) (lf 9371846808334429126708) (lf 16174948559) (lf 16174948559)) (node (lf 1974449) (lf 1044925280483049505) (lf 1974449) (lf 1974449))) (node (node (lf 837756402579759250) (lf 918817891968114712) (lf 7748380190965030502422) (lf 837756402579759250)) (node (lf 12685107357) (lf 8043591149838238384156) (lf 12685107357) (lf 12685107357)) (node (lf 135804116164759) (lf 9298276008120105762874) (lf 135804116164759) (lf 135804116164759)) (node (lf 138005018534075) (lf 17248632906) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 11208302727) (lf 3244315) (lf 8560199052099731406856) (lf 11208302727)) (node (lf 31338833174565) (lf 6346364587667236257808) (lf 9224263839749136498724) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 9371927861033094037534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353229) (lf 891801246301208588) (lf 16980353229) (lf 16980353229))) (node (node (lf 43433863553039) (lf 3457353) (lf 8559964868217642598414) (lf 43433863553039)) (node (lf 1564847) (lf 6641539518842936737816) (lf 111063962566726) (lf 1564847)) (node (lf 12249052440094493458500) (lf 7822230229749414133804) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66528037642281) (lf 137449758998548) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 118209782161559) (lf 3187075) (lf 945847186716147732) (lf 118209782161559)) (node (lf 1107989974220062870) (lf 9298275989428408090648) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 133605361361107) (lf 7379535399074901999670) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775538391) (lf 1044926383820439590) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 85837127663781805736230924) (lf 918820090991370268) (lf 9224281846451064619030) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 9371783744745506291740) (lf 8523341871) (lf 8523341871)) (node (lf 8120901705) (lf 9371927886321861476428) (lf 8120901705) (lf 8120901705)) (node (lf 17114816759) (lf 1108013062487457896) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1188989886728962057) (lf 3260709) (lf 945832893064839180) (lf 1188989886728962057)) (node (lf 128104984289447) (lf 8043483056850111528976) (lf 7305793449980110340134) (lf 128104984289447)) (node (lf 963880284776317062) (lf 7822230227550390878248) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17114587355) (lf 725164211931660302) (lf 17114587355) (lf 17114587355))) (node (node (lf 927828394321764486) (lf 3277139) (lf 7305793436785970806798) (lf 927828394321764486)) (node (lf 11879702697) (lf 7822176175558769311768) (lf 135253487173706) (lf 11879702697)) (node (lf 1695823) (lf 7896125292435443646508) (lf 1695823) (lf 1695823)) (node (lf 1117024664621220008) (lf 17248206870) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 84626873552489231146975240) (lf 3441023) (lf 1126008766681628692) (lf 84626873552489231146975240)) (node (lf 12416622745) (lf 9297870667660967264284) (lf 12416622745) (lf 12416622745)) (node (lf 12544200349672429731908) (lf 9371864823832450269238) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13872528070709319761976) (lf 945863682545041476) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 86441664234464075638292494) (lf 1144021518340046878) (lf 9224110711864247484442) (lf 86441664234464075638292494)) (node (lf 499769) (lf 9298140883638609985564) (lf 499769) (lf 499769)) (node (lf 51133398212635) (lf 9372081016405773746266) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 76974940848136) (lf 3187075) (lf 3187075)))) (node (node (node (lf 6198790635083801870468) (lf 3457327) (lf 7305658327697637818380) (lf 6198790635083801870468)) (node (lf 12483674284) (lf 7895981161854204739600) (lf 9076707902657212792870) (lf 12483674284)) (node (lf 114912455614601) (lf 8855274917277769089064) (lf 114912455614601) (lf 114912455614601)) (node (lf 729121) (lf 17248141326) (lf 729121) (lf 729121))) (node (node (lf 97316510998665) (lf 3473761) (lf 127552879132686) (lf 97316510998665)) (node (lf 4094074917) (lf 6862999526919656341528) (lf 4094074917) (lf 4094074917)) (node (lf 122609439662223) (lf 7600878309163263246382) (lf 122609439662223) (lf 122609439662223)) (node (lf 138553767592108) (lf 1157552657918656538) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 50031738724379) (lf 918841536031588368) (lf 6051225692985136201750) (lf 50031738724379)) (node (lf 16845889723) (lf 7379472334386467536924) (lf 16845889723) (lf 16845889723)) (node (lf 47834326425623) (lf 9298059835337991585850) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243630683) (lf 1044943972181000225) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 270353) (lf 954858784151855150) (lf 8560181047596826542106) (lf 270353)) (node (lf 2105533) (lf 6862972508620426952734) (lf 2105533) (lf 2105533)) (node (lf 121510733373595) (lf 725162012505718792) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 6051207670890045292552) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 91268592222216) (lf 1597575)) (node (lf 1324087980348211239) (lf 1144026463994478659) (lf 7305793448880598712356) (lf 1324087980348211239)) (node (lf 1459208065542299714) (lf 9297996769550045495326) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8389369941) (lf 1157503178955145228) (lf 8389369941) (lf 8389369941))) (node (node (lf 112710479093893) (lf 3195205) (lf 747675606019375118) (lf 112710479093893)) (node (lf 12684992677) (lf 6862891440528599253016) (lf 8560235113882099269700) (lf 12684992677)) (node (lf 12175256455500821782594) (lf 9298140890235679752232) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1990885) (lf 115459526115348) (lf 1990885) (lf 1990885))) (node (node (lf 47830836387863) (lf 3506545) (lf 747687700647411732) (lf 47830836387863)) (node (lf 101717107859607) (lf 7822320290746845429784) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432081) (lf 7896161325630509187124) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 11007172644) (lf 16577880275) (lf 16577880275))) (node (node (lf 981886983952621714) (lf 1143997876692082712) (lf 7305793441184017317910) (lf 981886983952621714)) (node (lf 16980091061) (lf 7822239228152575868956) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061571270) (lf 9150548940839411433544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135045111048782010) (lf 1157552661676752978) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 115457848393736) (lf 13355835527)) (node (lf 57727112241161) (lf 7526956208386795044880) (lf 9076707901557701165092) (lf 57727112241161)) (node (lf 47834058006599) (lf 6641602578033813061672) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 1157540562351046668) (lf 6376087639) (lf 6376087639))) (node (node (lf 1216014783430656015) (lf 3195211) (lf 84671925010446) (lf 1216014783430656015)) (node (lf 11745419407) (lf 7600770210677578252312) (lf 9076743949046417866822) (lf 11745419407)) (node (lf 14027432139) (lf 7527091331768779194412) (lf 14027432139) (lf 14027432139)) (node (lf 132506789388489) (lf 1157516373765963798) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 118208171532423) (lf 3309947) (lf 1125991174495322132) (lf 118208171532423)) (node (lf 8120639543) (lf 6420178592157042720796) (lf 8120639543) (lf 8120639543)) (node (lf 120410953375891) (lf 8043618185729653817398) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775308983) (lf 17248337958) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 990895282853224602) (lf 981870486714081308) (lf 127553416003606) (lf 990895282853224602)) (node (lf 12819325087) (lf 7822338307344378200092) (lf 12819325087) (lf 12819325087)) (node (lf 14564384969) (lf 9372026966613175435342) (lf 14564384969) (lf 14564384969)) (node (lf 17114783935) (lf 16509747233) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 92919001325703) (lf 3211559) (lf 7748326142271943819276) (lf 92919001325703)) (node (lf 128104984289445) (lf 6862900443329807499280) (lf 107763280150566) (lf 128104984289445)) (node (lf 57729259987013) (lf 9371756729744811786280) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038111) (lf 747686058359308302) (lf 14967038111) (lf 14967038111))) (node (node (lf 1187857) (lf 3424597) (lf 9076680867865308987406) (lf 1187857)) (node (lf 11879686289) (lf 9371702677753190219800) (lf 9076843034835289964626) (lf 11879686289)) (node (lf 12322848423588720590862) (lf 8043735273822407524396) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175112365) (lf 1157562553255018518) (lf 16175112365) (lf 16175112365))) (node (node (lf 101715094462601) (lf 684626312694005776) (lf 1107996566926999572) (lf 101715094462601)) (node (lf 16711622809) (lf 6715371533333206204444) (lf 16711622809) (lf 16711622809)) (node (lf 121510330785989) (lf 9150548930943806783542) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315186392) (lf 13153894433) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 87421577519247) (lf 878301994170105896) (lf 7748380193164053757978) (lf 87421577519247)) (node (lf 466977) (lf 9298275991627431346204) (lf 466977) (lf 466977)) (node (lf 52232909840411) (lf 9372081032898448162936) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 675614712372822024) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7379454317793767399558) (lf 3309875) (lf 9224119711366920847372) (lf 7379454317793767399558)) (node (lf 1523886) (lf 7379517363785671557136) (lf 9076743931454231822374) (lf 1523886)) (node (lf 128107132035269) (lf 7896107275837910876200) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827037) (lf 1125988427059118094) (lf 1827037) (lf 1827037))) (node (node (lf 7674638256168252850316) (lf 3162467) (lf 738672804676943892) (lf 7674638256168252850316)) (node (lf 103366442524836) (lf 7896017195049270280216) (lf 103366442524836) (lf 103366442524836)) (node (lf 1712209) (lf 6863008549512073887796) (lf 1712209) (lf 1712209)) (node (lf 17114456239) (lf 1157560354500165658) (lf 17114456239) (lf 17114456239))) (node (node (lf 1270064576834273307) (lf 981863889644314640) (lf 84672461881366) (lf 1270064576834273307)) (node (lf 4094124085) (lf 8043555121041219354652) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038939215151126) (lf 9371864826031473524794) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13946306041455445884986) (lf 13288874054) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1319057) (lf 900827139937992756) (lf 111061009776666) (lf 1319057)) (node (lf 1450145) (lf 7379508364282998194206) (lf 1450145) (lf 1450145)) (node (lf 138003676356811) (lf 1157516372826439688) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293449) (lf 7231817306008113594376) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 11074084997) (lf 3326231) (lf 8560172030501967134728) (lf 11074084997)) (node (lf 100617059377319) (lf 1144030862041055299) (lf 107763145932836) (lf 100617059377319)) (node (lf 125907840344261) (lf 8043699237328807100446) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369885) (lf 1157507577001721868) (lf 8389369885) (lf 8389369885))) (node (node (lf 918820095555379332) (lf 3342661) (lf 1044913185855012878) (lf 918820095555379332)) (node (lf 11879702695) (lf 7822122132363240767512) (lf 127556503011396) (lf 11879702695)) (node (lf 120410416455883) (lf 9298275998224501112872) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908965) (lf 127552006717460) (lf 1908965) (lf 1908965))) (node (node (lf 1252047977422454807) (lf 3309943) (lf 945846087204503572) (lf 1252047977422454807)) (node (lf 135802505322663) (lf 8043708241229526974488) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728595) (lf 9371909858729212428340) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 1157562554194542628) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069845) (lf 878294296783290396) (lf 107762206408726) (lf 51129237069845)) (node (lf 1564735) (lf 7379535384781250838556) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 9372026963314640552008) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227422780) (lf 17248698450) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 7305658333200028598407) (lf 3522845) (lf 9076842994153359736840) (lf 7305658333200028598407)) (node (lf 89462576903014139050622984) (lf 8043465042451602014224) (lf 9076743930354720194596) (lf 89462576903014139050622984)) (node (lf 1468220762757849154) (lf 7895981175048344272936) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 6376054863) (lf 17248124940) (lf 6376054863) (lf 6376054863))) (node (node (lf 96217938927759) (lf 3391821) (lf 7231871352502177021966) (lf 96217938927759)) (node (lf 3288719401) (lf 9150296712871999160344) (lf 135253218738246) (lf 3288719401)) (node (lf 121509793849485) (lf 9371765739143089799212) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803273) (lf 1157533965952270358) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 1044942872669356052) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 7379409283991684235292) (lf 3825541145) (lf 3825541145)) (node (lf 8929206032956583854226) (lf 7896107283534492270646) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1144050661371822294) (lf 1157562554328760358) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 17044242358287) (lf 819741998096760862) (lf 9224480004834669281302) (lf 17044242358287)) (node (lf 17114325175) (lf 8043708243428550230044) (lf 17114325175) (lf 17114325175)) (node (lf 16711885013) (lf 9150666042126304673878) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 16778215457) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110510650499205) (lf 3326247) (lf 7305649320498383061004) (lf 110510650499205)) (node (lf 128105521160329) (lf 7822131135164449013776) (lf 7748524314949199642662) (lf 128105521160329)) (node (lf 99135164195684672269221896) (lf 7600878305864728363048) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9371950412022486253726) (lf 1157533965415399438) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 44533509398543) (lf 3424599) (lf 9076689875064563744782) (lf 44533509398543)) (node (lf 16174686353) (lf 7822194189957278826520) (lf 135255500439656) (lf 16174686353)) (node (lf 14027448519) (lf 8855419034664868462636) (lf 14027448519) (lf 14027448519)) (node (lf 16980418765) (lf 1157516374034399258) (lf 16980418765) (lf 16980418765))) (node (node (lf 828750302635278472) (lf 878288798419763216) (lf 1108000964973576212) (lf 828750302635278472)) (node (lf 67624059232283) (lf 7822176177757792567324) (lf 67624059232283) (lf 67624059232283)) (node (lf 118761551708356) (lf 9150666024534118629430) (lf 118761551708356) (lf 118761551708356)) (node (lf 1153058409375531192) (lf 1157560357318737988) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8191075032088930599054) (lf 1144021519011135528) (lf 7305793443383040573466) (lf 8191075032088930599054)) (node (lf 1564861) (lf 7895963155152276619294) (lf 1564861) (lf 1564861)) (node (lf 67626072694811) (lf 1319041) (lf 67626072694811) (lf 67626072694811)) (node (lf 3318163) (lf 891787497707831304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42333143965709) (lf 3359035) (lf 107761535320076) (lf 42333143965709)) (node (lf 1351112876781576228) (lf 7822320286348798918672) (lf 137450094542886) (lf 1351112876781576228)) (node (lf 128106595131529) (lf 7822338313941447966760) (lf 128106595131529) (lf 128106595131529)) (node (lf 1826977) (lf 141297579147284) (lf 1826977) (lf 1826977))) (node (node (lf 14161207443) (lf 3309923) (lf 1044917583901540372) (lf 14161207443)) (node (lf 12617949348) (lf 7379517368183718068248) (lf 12617949348) (lf 12617949348)) (node (lf 5436448841) (lf 9150404814656219037748) (lf 5436448841) (lf 5436448841)) (node (lf 139654084542638) (lf 1157516374705487908) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 120407194837147) (lf 711652308504789016) (lf 7748371183765775745046) (lf 120407194837147)) (node (lf 4094074925) (lf 7379481341585722294300) (lf 4094074925) (lf 4094074925)) (node (lf 119311441748119) (lf 9371909862027747311674) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140467) (lf 1126008769299300422) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 160531650773029) (lf 981891933230809140) (lf 9224317877447106904090) (lf 160531650773029)) (node (lf 1597507) (lf 6863008537417445982238) (lf 1597507) (lf 1597507)) (node (lf 138003407855771) (lf 1157533965012746248) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244301) (lf 6125057697579801018376) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 13221798021) (lf 3473689) (lf 7453376393276635529224) (lf 13221798021)) (node (lf 100066833784966) (lf 1144052856904466556) (lf 7748524313849688014884) (lf 100066833784966)) (node (lf 125907571875973) (lf 8043744273325080887326) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832853149) (lf 747686058225090572) (lf 14832853149) (lf 14832853149))) (node (node (lf 7527046286980976582788) (lf 3260743) (lf 6051207674188580175886) (lf 7527046286980976582788)) (node (lf 12819226791) (lf 9371648634557661675544) (lf 137452107808836) (lf 12819226791)) (node (lf 119860593516738) (lf 6715425585324827770924) (lf 119860593516738) (lf 119860593516738)) (node (lf 1876133) (lf 1056788) (lf 1876133) (lf 1876133))) (node (node (lf 100615582834835) (lf 3449251) (lf 1125990074983677972) (lf 100615582834835)) (node (lf 1107989974287311014) (lf 9150566928849641881624) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1522266157846519874) (lf 9298239976024551850036) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1684415537923153974) (lf 1157533967026012198) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 85835946946058649289785356) (lf 819740898585133084) (lf 9224263832052555104278) (lf 85835946946058649289785356)) (node (lf 8523341883) (lf 8043618171436002656284) (lf 8523341883) (lf 8523341883)) (node (lf 5973401625) (lf 8043735291414593568844) (lf 5973401625) (lf 5973401625)) (node (lf 2089087) (lf 15570108449) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40134926016521) (lf 3490079) (lf 78074720927756) (lf 40134926016521)) (node (lf 101716168335525) (lf 5829873768000938803216) (lf 9224416962136467374116) (lf 101716168335525)) (node (lf 118211393151111) (lf 7527055300772736909352) (lf 118211393151111) (lf 118211393151111)) (node (lf 6375989279) (lf 88520215658510) (lf 6375989279) (lf 6375989279))) (node (node (lf 113810124955783) (lf 3457359) (lf 8560036925811680657422) (lf 113810124955783)) (node (lf 3288670225) (lf 6641584554839210524696) (lf 9076743951245441122378) (lf 3288670225)) (node (lf 121509793800333) (lf 8043618180232095678508) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621449416) (lf 1044917583901630486) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7896026205551422750854) (lf 3539325) (lf 909835981346619412) (lf 7896026205551422750854)) (node (lf 12416639145) (lf 7895918118056491204636) (lf 12416639145) (lf 12416639145)) (node (lf 51132995625029) (lf 9371846809433940754486) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050111280234678) (lf 1157533969039278148) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 52228882915343) (lf 954870333990141982) (lf 7748371185964799000602) (lf 52228882915343)) (node (lf 516157) (lf 8043744272225569259548) (lf 516157) (lf 516157)) (node (lf 16711884953) (lf 9298239996915272777818) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 1157562559697469558) (lf 2105597) (lf 2105597)))) (node (node (node (lf 92919001391241) (lf 3440941) (lf 90169349013516) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 6715371526736136437776) (lf 9224263840848648126502) (lf 8560118005452542083208)) (node (lf 119310502125765) (lf 9150404808059149271080) (lf 119310502125765) (lf 119310502125765)) (node (lf 778273) (lf 945844441963970574) (lf 778273) (lf 778273))) (node (node (lf 82209907429036952849072140) (lf 3318163) (lf 8560235084195285319694) (lf 82209907429036952849072140)) (node (lf 20535787572) (lf 7527055291976643887128) (lf 20535787572) (lf 20535787572)) (node (lf 113813078204559) (lf 9372026947921477763116) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554573095116) (lf 909815645750247450) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 972878685320454280) (lf 837748700024881168) (lf 1126027458379579412) (lf 972878685320454280)) (node (lf 12685107355) (lf 9371702679952213475356) (lf 12685107355) (lf 12685107355)) (node (lf 48934106587207) (lf 9372080996614564446262) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827377979451) (lf 909835985037639750) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1318945) (lf 954870334929666092) (lf 9076680874462378754074) (lf 1318945)) (node (lf 2105535) (lf 7527046288075924013086) (lf 2105535) (lf 2105535)) (node (lf 121510733439179) (lf 725157614459142152) (lf 121510733439179) (lf 121510733439179)) (node (lf 3449251) (lf 9126969352) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1207006483456327693) (lf 3375425) (lf 108861046964236) (lf 1207006483456327693)) (node (lf 11879686285) (lf 9372026932528314974224) (lf 8560181070686570725444) (lf 11879686285)) (node (lf 8560262138234951729288) (lf 7896161319033439420456) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1810593) (lf 91268122460180) (lf 1810593) (lf 1810593))) (node (node (lf 46731190542357) (lf 3309929) (lf 738675003700232212) (lf 46731190542357)) (node (lf 4228309031) (lf 9150404799263056248856) (lf 4228309031) (lf 4228309031)) (node (lf 5436416017) (lf 7896044232040197341236) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161131920359472) (lf 909817295487451172) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 102815008776339) (lf 878300893584719896) (lf 9224110709665224228886) (lf 102815008776339)) (node (lf 8389107757) (lf 7379508363183486566428) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631495) (lf 9371927876426256826426) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 1044946175029739594) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125905692598437) (lf 918836583665786938) (lf 137449289236506) (lf 125905692598437)) (node (lf 680003) (lf 7379535385880762466334) (lf 680003) (lf 680003)) (node (lf 9224371956933029675162) (lf 1044923633363648520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375377) (lf 7748371176069194350600) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 1204357) (lf 3522833) (lf 7231871349203642138632) (lf 1204357)) (node (lf 1026919682631049348) (lf 1144024269602144328) (lf 8560036937906308562980) (lf 1026919682631049348)) (node (lf 1613893) (lf 8043618172535514284062) (lf 1613893) (lf 1613893)) (node (lf 8389369947) (lf 1157560353292206088) (lf 8389369947) (lf 8389369947))) (node (node (lf 112710479126669) (lf 3522881) (lf 9076842996352382992396) (lf 112710479126669)) (node (lf 12684992653) (lf 6420169582758764707864) (lf 111063828348996) (lf 12684992653)) (node (lf 58829174317131) (lf 9150548923247225389096) (lf 58829174317131) (lf 58829174317131)) (node (lf 1712289) (lf 108860308766740) (lf 1712289) (lf 1712289))) (node (node (lf 1243039680132513813) (lf 3441009) (lf 1044919782924828692) (lf 1243039680132513813)) (node (lf 7986405399) (lf 9371783742546483036184) (lf 7986405399) (lf 7986405399)) (node (lf 14027448465) (lf 7822338320538517733428) (lf 14027448465) (lf 14027448465)) (node (lf 16175145169) (lf 1044925284308811812) (lf 16175145169) (lf 16175145169))) (node (node (lf 981871590655615122) (lf 918841536568459288) (lf 91269531746326) (lf 981871590655615122)) (node (lf 16980091067) (lf 9371756723147742019612) (lf 16980091067) (lf 16980091067)) (node (lf 135804653068487) (lf 9372062984415078187066) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663513306) (lf 1107996569813041226) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 13355786375) (lf 3277083) (lf 111059801817096) (lf 13355786375)) (node (lf 22542605918217) (lf 6420151563962208682000) (lf 7748542328248197529636) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 9372026940224896368670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832738461) (lf 1157533965281181708) (lf 14832738461) (lf 14832738461))) (node (node (lf 43433863667727) (lf 3490121) (lf 82472901722126) (lf 43433863667727)) (node (lf 1433743) (lf 6862900447727854010392) (lf 9076707920249398837318) (lf 1433743)) (node (lf 12249052440094493458444) (lf 7896017206044386557996) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129453998121) (lf 725164212468531222) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 100615985488019) (lf 3219847) (lf 1044926379994693652) (lf 100615985488019)) (node (lf 1515577) (lf 9372080980121890029592) (lf 1515577) (lf 1515577)) (node (lf 120410819158163) (lf 7527109351664846848054) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775538359) (lf 1157552658723962918) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 121506572230797) (lf 954848888547205148) (lf 115458787917846) (lf 121506572230797)) (node (lf 8523341855) (lf 7527172387765978988572) (lf 8523341855) (lf 8523341855)) (node (lf 5973286937) (lf 9372026965513663807564) (lf 5973286937) (lf 5973286937)) (node (lf 17114816735) (lf 1157560359734657128) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 84122371432583) (lf 3309861) (lf 9395404812) (lf 84122371432583)) (node (lf 101716168335497) (lf 6198817656675055681552) (lf 7453367402570055188518) (lf 101716168335497)) (node (lf 963883583311200390) (lf 7896017203845363302440) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 14967070879) (lf 738668406630522894) (lf 14967070879) (lf 14967070879))) (node (node (lf 927837190414786694) (lf 3293523) (lf 7453367389375915655182) (lf 927837190414786694)) (node (lf 11879702673) (lf 7895963151853741735960) (lf 137452510462026) (lf 11879702673)) (node (lf 43435743043599) (lf 8043699245025388494892) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266891) (lf 1107974029086474262) (lf 8255266891) (lf 8255266891))) (node (node (lf 84628054252200188107210772) (lf 3473791) (lf 945866977925742612) (lf 84628054252200188107210772)) (node (lf 16711622837) (lf 9371657643955939688476) (lf 16711622837) (lf 16711622837)) (node (lf 102762089264516544363790356) (lf 9371900852629469298742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775456473) (lf 1157540566109143108) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86441664369572614550798358) (lf 878296496611885096) (lf 7231871359099246788634) (lf 86441664369572614550798358)) (node (lf 499761) (lf 9371927859933582409756) (lf 499761) (lf 499761)) (node (lf 52232909905995) (lf 9298276037806919712880) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195139) (lf 9224002615577585745928) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7379382255801213173892) (lf 3162419) (lf 7453232280287582666764) (lf 7379382255801213173892)) (node (lf 12483674284) (lf 6715398548333900709904) (lf 9224281855247157641254) (lf 12483674284)) (node (lf 128107668906183) (lf 9150422822457658785832) (lf 128107668906183) (lf 128107668906183)) (node (lf 1056849) (lf 1107974028549603342) (lf 1056849) (lf 1056849))) (node (node (lf 114908697043081) (lf 3490145) (lf 9076842997451894620174) (lf 114908697043081)) (node (lf 3557072917) (lf 7379508360984463310872) (lf 3557072917) (lf 3557072917)) (node (lf 13893165199) (lf 8043618181331607306286) (lf 13893165199) (lf 13893165199)) (node (lf 17114734799) (lf 10805788698) (lf 17114734799) (lf 17114734799))) (node (node (lf 50031738740763) (lf 954842291477438480) (lf 7231817313704694988822) (lf 50031738740763)) (node (lf 138001528610971) (lf 7527046286976412385308) (lf 138001528610971) (lf 138001528610971)) (node (lf 65426781003799) (lf 9371846811632964010042) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243630651) (lf 1044943976006484038) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1319071) (lf 963865983540813870) (lf 108861986488346) (lf 1319071)) (node (lf 1515697) (lf 7527055295275178770462) (lf 1515697) (lf 1515697)) (node (lf 122610245066955) (lf 725164211529007112) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 6124994647185017716744) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597587) (lf 3326229) (lf 7305793433487435923464) (lf 1597587)) (node (lf 161631296618535) (lf 1144026468625399884) (lf 7453367401470543560740) (lf 161631296618535)) (node (lf 1459212463588810818) (lf 9371783745845017919518) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6241820701) (lf 88520081440780) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552835717) (lf 3227973) (lf 882783596853755918) (lf 112711552835717)) (node (lf 11611185293) (lf 7379400274593406222360) (lf 115461874925636) (lf 11611185293)) (node (lf 12175328513094859710530) (lf 9371927866530652176424) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1876163) (lf 115457378631700) (lf 1876163) (lf 1876163))) (node (node (lf 47832447000599) (lf 3539313) (lf 882795691481792532) (lf 47832447000599)) (node (lf 135802102669479) (lf 8043681219631762702360) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948553) (lf 8043735278220454035508) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 17248321572) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286173) (lf 1144021517937393688) (lf 7453367393773962166294) (lf 1286173)) (node (lf 12684992669) (lf 8043600157037493141532) (lf 12684992669) (lf 12684992669)) (node (lf 8191327264458147414166) (lf 9298140907827865796680) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052310303523002) (lf 14093533217) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 11208417415) (lf 3440925) (lf 9076743914961557405704) (lf 11208417415)) (node (lf 26940786647049) (lf 7600743184681767469072) (lf 9224281854147646013476) (lf 26940786647049)) (node (lf 12027664488512367419458) (lf 6715389554328785485864) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6376087631) (lf 1044923633632083980) (lf 6376087631) (lf 6376087631))) (node (node (lf 1216014783430770703) (lf 3244363) (lf 7748371179367729233934) (lf 1216014783430770703)) (node (lf 12819226767) (lf 7895918115857467949080) (lf 9224317901636362715206) (lf 12819226767)) (node (lf 13758980293) (lf 7822239236948668891180) (lf 13758980293) (lf 13758980293)) (node (lf 136904835899593) (lf 882794047717539862) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 118209782210711) (lf 3342715) (lf 891820483057057812) (lf 118209782210711)) (node (lf 3825639465) (lf 6641539521041959993372) (lf 3825639465) (lf 3825639465)) (node (lf 8929206034056162730178) (lf 9150422830154240180278) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204310421719) (lf 1107976778603741222) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117414157133615939724) (lf 981891931620196380) (lf 9076843001849941131286) (lf 8117414157133615939724)) (node (lf 17114325179) (lf 7896125283639350624284) (lf 17114325179) (lf 17114325179)) (node (lf 16711885015) (lf 9372081009808703979598) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099733975230) (lf 16510099574) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110511187370119) (lf 3227943) (lf 84671790792716) (lf 110511187370119)) (node (lf 101716168319113) (lf 7379409277394614468624) (lf 9076680881059448520742) (lf 101716168319113)) (node (lf 40136939708425) (lf 6863008542915004121128) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587343) (lf 1157516373229092878) (lf 17114587343) (lf 17114587343))) (node (node (lf 9346855575561) (lf 3490133) (lf 7453376396575170412558) (lf 9346855575561)) (node (lf 16174686381) (lf 6641602569237720039448) (lf 9224416987425234813010) (lf 16174686381)) (node (lf 114912858300615) (lf 9371900847131911159852) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517069) (lf 738678859909857306) (lf 16980517069) (lf 16980517069))) (node (node (lf 119307280507017) (lf 878285499884830736) (lf 1126010965704917012) (lf 119307280507017)) (node (lf 9150418326558640242840) (lf 6862945485923151052828) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 990910679573217476) (lf 9371909859828724056118) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153058410315186360) (lf 13154656324) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 105014031999119) (lf 900827139132686376) (lf 8560036932408750424090) (lf 105014031999119)) (node (lf 401441) (lf 9372080982320913285148) (lf 401441) (lf 401441)) (node (lf 67626341195803) (lf 88519813898248) (lf 67626341195803) (lf 67626341195803)) (node (lf 3260675) (lf 738665108095533064) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7379454317793767399556) (lf 3326259) (lf 7305793435686459179020) (lf 7379454317793767399556)) (node (lf 1417261) (lf 9371765723749927010320) (lf 9224317884044176670758) (lf 1417261)) (node (lf 114912455598217) (lf 9150485872852442087464) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827033) (lf 88520752545812) (lf 1827033) (lf 1827033))) (node (node (lf 7674638256168252850312) (lf 3195235) (lf 747680004065902612) (lf 7674638256168252850312)) (node (lf 103366442524836) (lf 8043591147639215128600) (lf 103366442524836) (lf 103366442524836)) (node (lf 5436465229) (lf 7379517383576880857140) (lf 5436465229) (lf 5436465229)) (node (lf 17047617742) (lf 1125988427864424474) (lf 17047617742) (lf 17047617742))) (node (node (lf 1270064576834289691) (lf 1080943082922860560) (lf 7231862349700968775702) (lf 1270064576834289691)) (node (lf 4094124077) (lf 9297933718055750565916) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038939215052822) (lf 8043708259921224646714) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13946306041455445753914) (lf 17248600134) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1351717) (lf 918841538447507508) (lf 9076707896060143026202) (lf 1351717)) (node (lf 2105521) (lf 7822230222052832739358) (lf 2105521) (lf 2105521)) (node (lf 122610245001371) (lf 882794046778015752) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 7748326140072920563720) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 13221568645) (lf 3375385) (lf 107761266884616) (lf 13221568645)) (node (lf 96218610196615) (lf 1144030866671910996) (lf 9076680879959936892964) (lf 96218610196615)) (node (lf 112713432342661) (lf 7896134291938117009438) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853205) (lf 725164211797442572) (lf 14832853205) (lf 14832853205))) (node (node (lf 918828891648401540) (lf 3162439) (lf 9529622542) (lf 918828891648401540)) (node (lf 11879702671) (lf 7895909108658213191704) (lf 9076843027138708570180) (lf 11879702671)) (node (lf 981897982156300482) (lf 9372062974519473537064) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15638241477) (lf 141302814277652) (lf 15638241477) (lf 15638241477))) (node (node (lf 1252047979033067543) (lf 3375481) (lf 1044925280483049492) (lf 1252047979033067543)) (node (lf 135802505322647) (lf 9371900836136794882072) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033618231379) (lf 8855419039062914973748) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 882796797234806822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 33537051025421) (lf 878296495806578716) (lf 7453376400973216923670) (lf 33537051025421)) (node (lf 4228341815) (lf 7527109337371195686940) (lf 4228341815) (lf 4228341815)) (node (lf 5973401685) (lf 9372062992111659581512) (lf 5973401685) (lf 5973401685)) (node (lf 1711438235534327868) (lf 1108000967859552338) (lf 1711438235534327868) (lf 1711438235534327868)))) (node (node (node (lf 1122313) (lf 3359007) (lf 9224416946743304585224) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 8855121781696298680336) (lf 9224317882944665042980) (lf 89464347826477860678582280)) (node (lf 118211393167559) (lf 8043555127638289121320) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604055) (lf 1107974028415385612) (lf 8523604055) (lf 8523604055))) (node (node (lf 113810124972175) (lf 3457357) (lf 7305658328797149446158) (lf 113810124972175)) (node (lf 3288719377) (lf 9297870665461944008728) (lf 137452242026566) (lf 3288719377)) (node (lf 13758980237) (lf 7379535393577343860780) (lf 13758980237) (lf 13758980237)) (node (lf 136905372803241) (lf 909815645481811990) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7896026205551489900690) (lf 3441021) (lf 13153894420) (lf 7896026205551489900690)) (node (lf 8120639529) (lf 7526983236581629083676) (lf 8120639529) (lf 8120639529)) (node (lf 8929206034056095482002) (lf 8043681236124437119030) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1144050661371822262) (lf 891820483057057825) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 34636696870935) (lf 878304192522305566) (lf 7231862351899992031258) (lf 34636696870935)) (node (lf 12819226783) (lf 7896161312436369653788) (lf 12819226783) (lf 12819226783)) (node (lf 14564368537) (lf 9372026971011221946454) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 16778535034) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92919001325701) (lf 3424553) (lf 7453223273088327909388) (lf 92919001325701)) (node (lf 6789194545579406164104) (lf 7895918111459421437968) (lf 8560181054193896308774) (lf 6789194545579406164104)) (node (lf 99135754527527676485877768) (lf 7822239234749645635624) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 778333) (lf 909805195020738574) (lf 778333) (lf 778333))) (node (node (lf 26939175837705) (lf 3539287) (lf 7748542316153569624078) (lf 26939175837705)) (node (lf 3959873589) (lf 7895981166252251250712) (lf 137454523727976) (lf 3959873589)) (node (lf 114912858267791) (lf 9150566939844758159404) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980418733) (lf 882794047985975322) (lf 16980418733) (lf 16980418733))) (node (node (lf 972865490711134344) (lf 756683906732064784) (lf 1126015363751493652) (lf 972865490711134344)) (node (lf 67624193450011) (lf 7895963154052764991516) (lf 67624193450011) (lf 67624193450011)) (node (lf 120960574963908) (lf 9372026953419035902006) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056315) (lf 1126007669787672644) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 878300894926897196) (lf 7748515301152875118618) (lf 8191210140627843104918)) (node (lf 1564857) (lf 8043537107742221467678) (lf 1564857) (lf 1564857)) (node (lf 67626072629275) (lf 137449759055994) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326211) (lf 909801896485748744) (lf 3326211) (lf 3326211)))) (node (node (node (lf 42334217707533) (lf 3391803) (lf 9076680866765797359628) (lf 42334217707533)) (node (lf 1351112876781576204) (lf 7896107262643771342864) (lf 9224480013630762303526) (lf 1351112876781576204)) (node (lf 8560262142083443769540) (lf 7896125290236420390952) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1810649) (lf 90170758299668) (lf 1810649) (lf 1810649))) (node (node (lf 14161240211) (lf 3342691) (lf 10066509844) (lf 14161240211)) (node (lf 103366442524836) (lf 7822239225953552613400) (lf 103366442524836) (lf 103366442524836)) (node (lf 7583965261) (lf 9371765743541136310324) (lf 7583965261) (lf 7583965261)) (node (lf 17047339182) (lf 882795691481792545) (lf 17047339182) (lf 17047339182))) (node (node (lf 102814874558611) (lf 878288798956634136) (lf 8560027923010472411158) (lf 102814874558611)) (node (lf 4094074909) (lf 8043564128240474112028) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415303) (lf 8855419042361449857082) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140411) (lf 1157562556476244038) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 160532187643941) (lf 1144013269854871604) (lf 127553684439066) (lf 160532187643941)) (node (lf 565315) (lf 7600878300367170224158) (lf 565315) (lf 565315)) (node (lf 138003407790235) (lf 909815644542287880) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326221) (lf 7231862342004387381256) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 882795696314450053) (lf 3490073) (lf 8560181037701221892104) (lf 882795696314450053)) (node (lf 100067236438150) (lf 5756068777307456864272) (lf 8560181053094384680996) (lf 100067236438150)) (node (lf 117111747289221) (lf 8855419026968287068190) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832804045) (lf 1157516373094875148) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171471) (lf 3293511) (lf 6124994650483552600078) (lf 1171471)) (node (lf 11745419407) (lf 6198817661073102192664) (lf 9224480030123436720196) (lf 11745419407)) (node (lf 1679437) (lf 6862999537914772619308) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 2105364) (lf 15369543845) (lf 15369543845))) (node (node (lf 118207768879251) (lf 3473785) (lf 882796790993436692) (lf 118207768879251)) (node (lf 1107989974287310998) (lf 9371927857734559154200) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 120410953392339) (lf 9372026952319524274228) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684412239320891446) (lf 909818394999078950) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 85837127537679366701088780) (lf 837755297094647836) (lf 8560199059796312801302) (lf 85837127537679366701088780)) (node (lf 4228309023) (lf 8855274910680699322396) (lf 4228309023) (lf 4228309023)) (node (lf 5973385289) (lf 9371900864724097204300) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 15570575464) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40134926082057) (lf 3522847) (lf 747674506507747340) (lf 40134926082057)) (node (lf 92919941079177) (lf 6641530507245635469328) (lf 135250937036836) (lf 92919941079177)) (node (lf 963883583378350274) (lf 6715425583125804515368) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523603999) (lf 141296773791758) (lf 8523603999) (lf 8523603999))) (node (node (lf 113811198697607) (lf 3162451) (lf 91268994875406) (lf 113811198697607)) (node (lf 7583703081) (lf 6715371531134182948888) (lf 127556905664586) (lf 7583703081)) (node (lf 13758931085) (lf 9371783753541599313964) (lf 13758931085) (lf 13758931085)) (node (lf 1117024664621449384) (lf 1044923634303172630) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1253401) (lf 3359103) (lf 1044943972181000212) (lf 1253401)) (node (lf 12416639129) (lf 8043492070646436053020) (lf 12416639129) (lf 12416639129)) (node (lf 51132995624981) (lf 7822338321638029361206) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 909834881834975265) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431771) (lf 963857187447791646) (lf 8560027925209495666714) (lf 52231030431771)) (node (lf 516153) (lf 9371909845535072895004) (lf 516153) (lf 516153)) (node (lf 9150562459341049888920) (lf 9372026973210245202010) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105593) (lf 630578715964833800) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110511187435657) (lf 3457325) (lf 9076536751577721241612) (lf 110511187435657)) (node (lf 8560118009301034123400) (lf 7379454313390888255504) (lf 7748542329347709157414) (lf 8560118009301034123400)) (node (lf 128106595147973) (lf 9371765736944066543656) (lf 128106595147973) (lf 128106595147973)) (node (lf 761937) (lf 1044923633766301710) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849072136) (lf 3375457) (lf 115458251046926) (lf 82209907429036952849072136)) (node (lf 20535787574) (lf 7600842268271616311320) (lf 20535787574) (lf 20535787574)) (node (lf 14966972619) (lf 9298276000423524368428) (lf 14966972619) (lf 14966972619)) (node (lf 138554573095084) (lf 945844442769276954) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 1269787) (lf 900799095143686160) (lf 16509747220) (lf 1269787)) (node (lf 16845873339) (lf 6641602571436743295004) (lf 16845873339) (lf 16845873339)) (node (lf 48934106587159) (lf 7896107285733515526202) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732002907) (lf 945864778902454305) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 270367) (lf 981891932693938220) (lf 9224254827052323602458) (lf 270367)) (node (lf 1548473) (lf 7600833264370896437278) (lf 1548473) (lf 1548473)) (node (lf 138003542139091) (lf 1157503178686709768) (lf 138003542139091) (lf 138003542139091)) (node (lf 3482023) (lf 1107960283042840584) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1207006484530069517) (lf 3408193) (lf 7748542315054057996300) (lf 1207006484530069517)) (node (lf 1450157) (lf 9372080975723843518480) (lf 108864805060676) (lf 1450157)) (node (lf 8560262142083443769480) (lf 8043735271623384268840) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1777873) (lf 141298384551956) (lf 1777873) (lf 1777873))) (node (node (lf 46732801155093) (lf 3342697) (lf 747682203089190932) (lf 46732801155093)) (node (lf 4228309015) (lf 9371765728147973521432) (lf 4228309015) (lf 4228309015)) (node (lf 7583965201) (lf 8043618184630142189620) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161131920359472) (lf 945846087204503585) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 120407194820755) (lf 819738699561877528) (lf 7231871356900223533078) (lf 120407194820755)) (node (lf 8389107741) (lf 7527082315773431414812) (lf 8389107741) (lf 8389107741)) (node (lf 122609976631447) (lf 9150666026733141884986) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578857179) (lf 1157552661139882058) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 810742502202318980) (lf 981891933633462330) (lf 7231871364596804927524) (lf 810742502202318980)) (node (lf 1614019) (lf 7527109338470707314718) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029609626) (lf 1157552656710696968) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408145) (lf 8560027915313891016712) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 1597573) (lf 3178773) (lf 7305658325498614562824) (lf 1597573)) (node (lf 1368103) (lf 954875284275494988) (lf 91270471270436) (lf 1368103)) (node (lf 46734412161093) (lf 8855274911780210950174) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869853) (lf 1125988426656464904) (lf 6241869853) (lf 6241869853))) (node (node (lf 112711552868493) (lf 3547567) (lf 135249326424076) (lf 112711552868493)) (node (lf 1548461) (lf 6641530511643681980440) (lf 9076707919149887209540) (lf 1548461)) (node (lf 58829979623499) (lf 9371909852132142661672) (lf 58829979623499) (lf 58829979623499)) (node (lf 9445732885817342951584) (lf 141300532297748) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1237015) (lf 3457393) (lf 10334978068) (lf 1237015)) (node (lf 65424633159703) (lf 7527172385566955733016) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 7896125296833490157620) (lf 14027432137) (lf 14027432137)) (node (lf 16175145137) (lf 1157552658589745188) (lf 16175145137) (lf 16175145137))) (node (node (lf 981886983952629915) (lf 954870333587488792) (lf 9076545764274534137878) (lf 981886983952629915)) (node (lf 12685058221) (lf 6863008536317934354460) (lf 12685058221) (lf 12685058221)) (node (lf 122609976533143) (lf 9372080998813587701818) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144052860663513274) (lf 1044950569250865185) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 10134610055) (lf 3293467) (lf 9076707886164538376200) (lf 10134610055)) (node (lf 57727112241189) (lf 6641512492847125954576) (lf 8560199067492894195748) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 9298275992726942973982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353181) (lf 909815644810723340) (lf 16980353181) (lf 16980353181))) (node (node (lf 1215997190170869775) (lf 3539273) (lf 7231817309306648477710) (lf 1215997190170869775)) (node (lf 105015105872015) (lf 7379409281792660979736) (lf 9224281872839343685702) (lf 105015105872015)) (node (lf 12249052440094493409292) (lf 9371756731943835041836) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66527500509225) (lf 738678859641421846) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 118208171532435) (lf 3244411) (lf 11140382740) (lf 118208171532435)) (node (lf 3825655861) (lf 6198817663272125448220) (lf 3825655861) (lf 3825655861)) (node (lf 133604958691475) (lf 7822257256844736544822) (lf 133604958691475) (lf 133604958691475)) (node (lf 140204444672215) (lf 11140382753) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 846764701413228684) (lf 954870333855924252) (lf 9076743922658138800150) (lf 846764701413228684)) (node (lf 12819325111) (lf 7822320292945868685340) (lf 12819325111) (lf 12819325111)) (node (lf 8120901657) (lf 9372062994310682837068) (lf 8120901657) (lf 8120901657)) (node (lf 17114816703) (lf 1126027460996972648) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 92918464454791) (lf 3326245) (lf 82472767504396) (lf 92918464454791)) (node (lf 128105521160359) (lf 6346391609265000529936) (lf 7748515307749944885286) (lf 128105521160359)) (node (lf 1646665) (lf 8043591156435308150824) (lf 1646665) (lf 1646665)) (node (lf 14967038159) (lf 738678859104550926) (lf 14967038159) (lf 14967038159))) (node (node (lf 927837191354318991) (lf 3342675) (lf 7748515294555805351950) (lf 927837191354318991)) (node (lf 16174686383) (lf 8043537104443686584344) (lf 9224480033421971603530) (lf 16174686383)) (node (lf 52232104534031) (lf 9371864818334892130348) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980517093) (lf 1157560354231730198) (lf 16980517093) (lf 16980517093))) (node (node (lf 84628054252200188107210760) (lf 3506559) (lf 1044946171204288532) (lf 84628054252200188107210760)) (node (lf 12416524441) (lf 6346436651858344083484) (lf 12416524441) (lf 12416524441)) (node (lf 12544200349672429731860) (lf 8043744286519220420662) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775456441) (lf 1044942876494856260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86441664369572614550798350) (lf 783718698635870248) (lf 7305658335394219212826) (lf 86441664369572614550798350)) (node (lf 499745) (lf 9298239962830412316700) (lf 499745) (lf 499745)) (node (lf 67626341195859) (lf 9372063014101892137072) (lf 67626341195859) (lf 67626341195859)) (node (lf 3219847) (lf 7305550239107557474312) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7379454313395251101828) (lf 3195187) (lf 8560036924712169029644) (lf 7379454313395251101828)) (node (lf 1425580) (lf 8043564121643404345360) (lf 8560235097389424853030) (lf 1425580)) (node (lf 119310502125705) (lf 9297996775047603634216) (lf 119310502125705) (lf 119310502125705)) (node (lf 663585) (lf 1107963582316724238) (lf 663585) (lf 663585))) (node (node (lf 6493974569610265067656) (lf 3514795) (lf 135249460641806) (lf 6493974569610265067656)) (node (lf 33538661720085) (lf 7527082313574408159256) (lf 33538661720085) (lf 33538661720085)) (node (lf 14966972559) (lf 8043708253324154880046) (lf 14966972559) (lf 14966972559)) (node (lf 17114734767) (lf 17248239642) (lf 17114734767) (lf 17114734767))) (node (node (lf 1270046982769180699) (lf 954870333050617872) (lf 7305604289999667413014) (lf 1270046982769180699)) (node (lf 16845856923) (lf 7822194192156302082076) (lf 16845856923) (lf 16845856923)) (node (lf 65427317907527) (lf 7896125300132025040954) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827243499579) (lf 1157552660871446598) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319069) (lf 878301994975412276) (lf 9224263834251578359834) (lf 1319069)) (node (lf 1515681) (lf 8043564129339985739806) (lf 1515681) (lf 1515681)) (node (lf 138003676356819) (lf 738678858701897736) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211529) (lf 7453160220494521352200) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 106662426886276) (lf 3211543) (lf 7453367386077380771848) (lf 106662426886276)) (node (lf 161631833489447) (lf 963883575726948419) (lf 7748515306650433257508) (lf 161631833489447)) (node (lf 1459212463857246274) (lf 8043681222930297585694) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 8389369933) (lf 141296639574028) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552966797) (lf 3260741) (lf 909805195020632078) (lf 112711552966797)) (node (lf 1433647) (lf 7526974227183351070744) (lf 9076743947946906239044) (lf 1433647)) (node (lf 12175328519691929477186) (lf 9298239969427482083368) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 1990851) (lf 127550328414228) (lf 1990851) (lf 1990851))) (node (node (lf 47832447049751) (lf 3211639) (lf 891802890870751252) (lf 47832447049751)) (node (lf 135802102669463) (lf 9298059816646293913624) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027399313) (lf 9371900851529957670964) (lf 14027399313) (lf 14027399313)) (node (lf 137455464243410) (lf 1157560355171254308) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 15944730714125) (lf 711654507528044572) (lf 7748515298953851863062) (lf 15944730714125)) (node (lf 16980091053) (lf 9150404801462079504412) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061571222) (lf 9371927884122838220872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 14094180434) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355901063) (lf 3473693) (lf 9224317867551502254088) (lf 13355901063)) (node (lf 57727649128485) (lf 7822104113566684741648) (lf 8560235096289913225252) (lf 57727649128485)) (node (lf 1468216364308684866) (lf 7527046293573482151976) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8523604059) (lf 1157552656979132428) (lf 8523604059) (lf 8523604059))) (node (node (lf 96216999387271) (lf 3293515) (lf 90169483231246) (lf 96216999387271)) (node (lf 1450033) (lf 8043492068447412797464) (lf 127556637229126) (lf 1450033)) (node (lf 112713566560397) (lf 7896026213243641315372) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899561) (lf 882787998994300950) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 118209782145159) (lf 3375485) (lf 909834881834975252) (lf 118209782145159)) (node (lf 3825639449) (lf 6715326497336932417564) (lf 3825639449) (lf 3825639449)) (node (lf 8043744303020015894674) (lf 9297996782744185028662) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204310421687) (lf 1157560355305472038) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990895282853224588) (lf 1116978477548462108) (lf 135249997512726) (lf 990895282853224588)) (node (lf 12819292335) (lf 8043699236229295472668) (lf 12819292335) (lf 12819292335)) (node (lf 14564384921) (lf 9372026969911710318676) (lf 14564384921) (lf 14564384921)) (node (lf 2105473) (lf 16509837430) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261111943) (lf 3260711) (lf 6125057699778824273932) (lf 110512261111943)) (node (lf 128105521160357) (lf 7526983229984559317008) (lf 9224254833649393369126) (lf 128105521160357)) (node (lf 57729259986953) (lf 7379517376979811090472) (lf 57729259986953) (lf 57729259986953)) (node (lf 14966972575) (lf 882794047180668942) (lf 14966972575) (lf 14966972575))) (node (node (lf 26939175854093) (lf 3539285) (lf 7748524301755060109326) (lf 26939175854093)) (node (lf 11879653521) (lf 6715389545532692463640) (lf 135254024044626) (lf 11879653521)) (node (lf 14027448523) (lf 8043744281021662281772) (lf 14027448523) (lf 14027448523)) (node (lf 16980517037) (lf 1157515274522755098) (lf 16980517037) (lf 16980517037))) (node (node (lf 119309428007063) (lf 702640711203520528) (lf 1044950569250865172) (lf 119309428007063)) (node (lf 1531963) (lf 7379454319987958022172) (lf 1531963) (lf 1531963)) (node (lf 990910679573217476) (lf 9298140897932261146678) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153058410315055288) (lf 17248583748) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 122606218043535) (lf 918841537642201128) (lf 91269800181786) (lf 122606218043535)) (node (lf 1056817) (lf 6715371534432717832222) (lf 1056817) (lf 1056817)) (node (lf 67626072694859) (lf 88520082333708) (lf 67626072694859) (lf 67626072694859)) (node (lf 3285391) (lf 747672307484491784) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155085) (lf 3391797) (lf 7453367388276404027404) (lf 1155085)) (node (lf 26941055082509) (lf 8043618164838932889616) (lf 127554489745446) (lf 26941055082509)) (node (lf 128107668906181) (lf 9371846801737359360040) (lf 128107668906181) (lf 128107668906181)) (node (lf 1827025) (lf 141297310679060) (lf 1827025) (lf 1827025))) (node (node (lf 7674638256168252833928) (lf 3228003) (lf 891795194289242132) (lf 7674638256168252833928)) (node (lf 12617973941) (lf 9371756720948718764056) (lf 12617973941) (lf 12617973941)) (node (lf 5436465225) (lf 7527091336166825705524) (lf 5436465225) (lf 5436465225)) (node (lf 17047617710) (lf 1157562553523453978) (lf 17047617710) (lf 17047617710))) (node (node (lf 87421711769747) (lf 1116971880478695440) (lf 7305649325995941199894) (lf 87421711769747)) (node (lf 4094124061) (lf 9371720694350722990108) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 9371900854828492554298) (lf 119311441748167) (lf 119311441748167)) (node (lf 13946297033705294348346) (lf 1107994370789785670) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 29140078370853) (lf 954870335466537012) (lf 9224281848650087874586) (lf 29140078370853)) (node (lf 2105505) (lf 7896017198347805163550) (lf 2105505) (lf 2105505)) (node (lf 138003407855819) (lf 1157532865501102088) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178765) (lf 84671522357256) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 11074117765) (lf 3408153) (lf 9076680864566774104072) (lf 11074117765)) (node (lf 100067236446375) (lf 1144031966183538774) (lf 9224254832549881741348) (lf 100067236446375)) (node (lf 125908377215173) (lf 8043708244528061857822) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853197) (lf 738678858970333196) (lf 14832853197) (lf 14832853197))) (node (node (lf 918828892453732493) (lf 3211591) (lf 1107963581577723918) (lf 918828892453732493)) (node (lf 1450159) (lf 8043483061248158040088) (lf 9224416979728653418564) (lf 1450159)) (node (lf 113263389532354) (lf 9372080988917983051816) (lf 113263389532354) (lf 113263389532354)) (node (lf 15638241445) (lf 270356) (lf 15638241445) (lf 15638241445))) (node (node (lf 1252047979033116695) (lf 3408249) (lf 11006148628) (lf 1252047979033116695)) (node (lf 135801968320663) (lf 8043744270026546003992) (lf 135801968320663) (lf 135801968320663)) (node (lf 1522263958689046594) (lf 9150566944242804670516) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528440148023) (lf 1157532867514368038) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51129237069837) (lf 783712101566103580) (lf 108861718052886) (lf 51129237069837)) (node (lf 4228341807) (lf 7600896313666168111132) (lf 4228341807) (lf 4228341807)) (node (lf 5973401673) (lf 9372081006510169096264) (lf 5973401673) (lf 5973401673)) (node (lf 16980599005) (lf 1157560358258262098) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 22541666230281) (lf 3408159) (lf 135249057988616) (lf 22541666230281)) (node (lf 89464347826477860678565896) (lf 9150269686876188377104) (lf 127554355527716) (lf 89464347826477860678565896)) (node (lf 113812943986823) (lf 9297933724652820332584) (lf 113812943986823) (lf 113812943986823)) (node (lf 6376054815) (lf 1157560353560641548) (lf 6376054815) (lf 6376054815))) (node (node (lf 113811198713999) (lf 3490125) (lf 7453232281387094294542) (lf 113811198713999)) (node (lf 3288703017) (lf 9371657641756916432920) (lf 8560235117180634153034) (lf 3288703017)) (node (lf 14027432133) (lf 7527109346167288709164) (lf 14027432133) (lf 14027432133)) (node (lf 132506789159081) (lf 945844442500841494) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7896026202252887867526) (lf 3473789) (lf 1107993268392067092) (lf 7896026202252887867526)) (node (lf 8120639513) (lf 7600770212876601507868) (lf 8120639513) (lf 8120639513)) (node (lf 1744981) (lf 8855337975369133785142) (lf 1744981) (lf 1744981)) (node (lf 1117028513516011702) (lf 891820489163980868) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 52228882915351) (lf 900827138461597726) (lf 7305649328194964455450) (lf 52228882915351)) (node (lf 17114325167) (lf 8043735265026314502172) (lf 17114325167) (lf 17114325167)) (node (lf 16711885001) (lf 9372081014206750490710) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 17249026170) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110511187370117) (lf 3522857) (lf 7748371178268217606156) (lf 110511187370117)) (node (lf 8560118009301034123428) (lf 8043492064049366286352) (lf 108862791794726) (lf 8560118009301034123428)) (node (lf 99135754527527676485861384) (lf 7896026211044618059816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 778329) (lf 909815644944941070) (lf 778329) (lf 778329))) (node (node (lf 44531361882121) (lf 3391835) (lf 111060204470286) (lf 44531361882121)) (node (lf 168229171806260) (lf 8043555118842196099096) (lf 9224480049914646020200) (lf 168229171806260)) (node (lf 122609439695047) (lf 9371927868729675431980) (lf 122609439695047) (lf 122609439695047)) (node (lf 15369609389) (lf 891801247240732698) (lf 15369609389) (lf 15369609389))) (node (node (lf 972878685320454294) (lf 878294295977984016) (lf 15570108436) (lf 972878685320454294)) (node (lf 8254873627) (lf 8043537106642709839900) (lf 8254873627) (lf 8254873627)) (node (lf 120960776315076) (lf 9298276005921082507318) (lf 120960776315076) (lf 120960776315076)) (node (lf 69827377979499) (lf 909835981346619425) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8191210140627843104910) (lf 900827139401121836) (lf 8560172040397571784730) (lf 8191210140627843104910)) (node (lf 1564849) (lf 6420241643651337650206) (lf 1564849) (lf 1564849)) (node (lf 104575551798932480008470554) (lf 725156514947497992) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3350935) (lf 945830694041583624) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217805837) (lf 3473723) (lf 7453376395475658784780) (lf 42334217805837)) (node (lf 11068316686594672459788) (lf 8043681215233716191248) (lf 7453376426261984362564) (lf 11068316686594672459788)) (node (lf 7969930299079227113608) (lf 8043699242826365239336) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810641) (lf 141298250317844) (lf 1810641) (lf 1810641))) (node (node (lf 115459056910483) (lf 3178857) (lf 1107967979624251412) (lf 115459056910483)) (node (lf 1499191) (lf 7896026202248525037592) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 7379535397975390371892) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 882795697723179044) (lf 1974385) (lf 1974385))) (node (node (lf 120407060603027) (lf 756688304778575896) (lf 90170020102166) (lf 120407060603027)) (node (lf 8389107765) (lf 6715425576528734748700) (lf 8389107765) (lf 8389107765)) (node (lf 119311441649815) (lf 9150566947541339553850) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067229403) (lf 945866983227408458) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 160532187676709) (lf 1144021519816441908) (lf 9224416956638909235226) (lf 160532187676709)) (node (lf 581699) (lf 8043600158137004769310) (lf 581699) (lf 581699)) (node (lf 9224371956933029675210) (lf 945844441561317384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 7305649318299359805448) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 9597689991) (lf 3522841) (lf 108860778528776) (lf 9597689991)) (node (lf 1384489) (lf 5829855753602429288464) (lf 108862657576996) (lf 1384489)) (node (lf 8412670172896167502018) (lf 9150566932148176764958) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353237) (lf 882794047046451212) (lf 16980353237) (lf 16980353237))) (node (node (lf 25840603766799) (lf 3342663) (lf 7231799294908138962958) (lf 25840603766799)) (node (lf 1433767) (lf 6346391613663047041048) (lf 7748542346939895201862) (lf 1433767)) (node (lf 44535388921925) (lf 7379508371979579588652) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 135250735710228) (lf 1908841) (lf 1908841))) (node (node (lf 100615985504407) (lf 3506553) (lf 891803990382395412) (lf 100615985504407)) (node (lf 1107986675685179542) (lf 9298239960631389061144) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 133605092925651) (lf 9298276004821570879540) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684415537855774774) (lf 945847192018108454) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 85837127663781805736280084) (lf 878304192388087836) (lf 111060741341206) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 9150422815860589019164) (lf 8523341879) (lf 8523341879)) (node (lf 8120901717) (lf 8043744298613848326220) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893577273406) (lf 15570313320) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1188972293469110281) (lf 3178789) (lf 882782497342128140) (lf 1188972293469110281)) (node (lf 128104447402149) (lf 6862891436130552741904) (lf 137449960325156) (lf 128104447402149)) (node (lf 7896134315035445444742) (lf 7379508369780556333096) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14967070935) (lf 725162012908371982) (lf 14967070935) (lf 14967070935))) (node (node (lf 113811198828687) (lf 3195219) (lf 9076545759876487626766) (lf 113811198828687)) (node (lf 7583703057) (lf 7379454317788934766616) (lf 9076843030437243453514) (lf 7583703057)) (node (lf 14832738445) (lf 7527172396562072010796) (lf 14832738445) (lf 14832738445)) (node (lf 1080992018976014504) (lf 1157552657650221078) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13745439023113) (lf 3383707) (lf 13288128532) (lf 13745439023113)) (node (lf 16711622839) (lf 8855148809891132719132) (lf 16711622839) (lf 16711622839)) (node (lf 46734814781461) (lf 7896125297933001785398) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259286072) (lf 909834887673495620) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 34636696838159) (lf 963877533244899358) (lf 90170288537626) (lf 34636696838159)) (node (lf 516145) (lf 8855419025868775440412) (lf 516145) (lf 516145)) (node (lf 1794139) (lf 9298276025712291807322) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 7453115184498247565320) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110512261177481) (lf 3506477) (lf 9224110704167666089996) (lf 110512261177481)) (node (lf 8560118009301034107016) (lf 7895963147455695224848) (lf 8560199068592405823526) (lf 8560118009301034107016)) (node (lf 110514274869385) (lf 7379535391378320605224) (lf 110514274869385) (lf 110514274869385)) (node (lf 761889) (lf 1157552657113350158) (lf 761889) (lf 761889))) (node (node (lf 82209907429036952849055752) (lf 3408225) (lf 9076743918260092289038) (lf 82209907429036952849055752)) (node (lf 1482805) (lf 8043564126041450856472) (lf 1482805) (lf 1482805)) (node (lf 13893197967) (lf 9372080991117006307372) (lf 13893197967) (lf 13893197967)) (node (lf 131956697825452) (lf 1157540563290570778) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 32437673631771) (lf 900827137522073616) (lf 16778215444) (lf 32437673631771)) (node (lf 138001394393243) (lf 6715389547731715719196) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232641470535) (lf 8043681238323460374586) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727732002875) (lf 945864784204152902) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 270365) (lf 810743594935025710) (lf 7453376403172240179226) (lf 270365)) (node (lf 1548465) (lf 8043555122140730982430) (lf 1548465) (lf 1548465)) (node (lf 121510733439131) (lf 88519813005320) (lf 121510733439131) (lf 121510733439131)) (node (lf 3514795) (lf 1125974681820758024) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1207006484530167821) (lf 3440961) (lf 111060070252556) (lf 1207006484530167821)) (node (lf 12684992677) (lf 5829873772398985314328) (lf 9076689904751377694788) (lf 12684992677)) (node (lf 8560262142083443753096) (lf 9371900844932887904296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2105561) (lf 107762944606228) (lf 2105561) (lf 2105561))) (node (node (lf 46732801187861) (lf 3285391) (lf 882790193923571732) (lf 46732801187861)) (node (lf 7986470967) (lf 7379535382582227583000) (lf 7986470967) (lf 7986470967)) (node (lf 14027448525) (lf 9371783757939645825076) (lf 14027448525) (lf 14027448525)) (node (lf 1974505) (lf 945846092506480676) (lf 1974505) (lf 1974505))) (node (node (lf 120409073901723) (lf 900803493190197272) (lf 7305658333195195957270) (lf 120409073901723)) (node (lf 12685107381) (lf 7822230220953321111580) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164807) (lf 9298239979323086733370) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578857147) (lf 13556596769) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1026919682631073957) (lf 954873085252239432) (lf 7305658340891777351716) (lf 1026919682631073957)) (node (lf 1630403) (lf 7600896314765679738910) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 10805641224) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 90169080578056) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p36725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x840ad531f8f7227e433c83ef07d20f8ca0c800f1d3a06bc5c8931f1e1a0bd4a0b54199c661ee4a0e94191721507633c83ef07c606baa0dc1af17215066a0c87b90cfe0fbc1f483e301e20bbc0ab8e9d19ea03e457e54199dce063c74e541785ca33d298fc7b90cfe0fbc1f4931f002635140ad80fb15f9505673187b90d060fbc1f68e0101da0334536541387c60f6c3e38368a8230b9474e540b8e1a502a246c3f90919230e28d87cd8002230c47f87cca81f0104a06c8490fcb248c3f2540b8f761ee43c285f30f8d1f4e42987d3086150261809362a80f16042225405805e1112a01c0f5001d50063df87bb0db54ffe3dc864d0d0d4ff635a8752a7f70b240fc825496db4fec1b8836d16d94fee5b0837b17414fe63da85990c5619a2222c3ff08894f8e28393e2a7ef4e840d153f58f721bba9f9c501001e4f1c1fe8476a7e30f6c33881d6a7df05d400753ed83ce06aa9f4c66927d21e729f5c66927164fa649e88dca7c3079c30d93e0a7cf079c1c183a707e14f969e685f89543028c0508aa0a7c7104423b53e18c821a1a9efc5b10aa14f761fe85010c824f4c9e48687092616c421353db842a09529ecc6710ce60fc29ebc70906394f56208861d09814f4e30a8617084d39de73b8e7507e14f4624984e895bb2aac04f8adca79f21f41e853c98a024f2434353cd8a5e14c438685fca7970ff421253bda77a0f429e4c45b09d14f1e1ff8437001d4f163848732a7871f84474532b84260c62407d32b101d4f063ed8918a74319a4415893311bd1516300854483374e840cd48c9926621622a2c62b0b2a1454334854511be24cc46448e58fbe239433453bf8cda13a2019c437006522de47388b6864f0c9c38c83d127164ef643d893d927e24f29ddc4930bf14ee6492880ea76f48d42e8922ca76b0974018847c9047244441153b38d2a10929d8c51301ed4ebe35c87529c330b241c381f91c2f386470b83f0a75b10442a64f119e223c4c1f853ab83d24e6433f83f0a7531c2434853a783f20e1c17653a58d261a420a9c1e902a507460f281d0a747104423f53a190620f443ef8882a73f39e473e83f0a73b07940f48a9ca7371e9c377539983d205629cbc1e5075607429a6d34d10954e5645688c0913302b49c88898a0df0ff4200906ea72702b4426c84d272324443fc538f8802126a3d0c7b10c6a1e829c6c7a30e7521ce49f8872887b0ffc21e538b8f621e829c4c7b30c260f440d1887d270f24cc415538587a2241c4848880a70724cc481492791822444493538187fa117421e537f85020242468c93f11a122e649f88b8a6fb4ccc106537b91da1a229bcc84f102323fc40853258d060fbc1f6808701d51d5e3dd87b90eae1d7c3b287691b85318e3df87bd18ca317c3508c628ebb1c2c99247578f761ee43ab8d7b0eba361a3abc7630eae35e29bbd35b085d4dd646d889ca6e7007c0615371a61a21229b7c7c910454db626192e2a6d706c40b64db38f7e1ef46d947d78fae214a9b4c85326cf10cc3e9c7d7113d1f1e10387bf0f7a1eec3dc86790ce21f4c38487850f0e4c9437687330e6a16fc1a785f90986156417b84d905ba4cbc4338f610f8e0fdc44b8432a6a30fec9a847d38f7e1eec3dc87d30d161bbc3c3828f069e4c6c7d84821836605b405688210fef24943fb53658b0200bc09d47d38f7e1ee43e986eca6c74c8c10847d38f7e1eec3dc87d30f121bbc9b0c2610db94c6e181931b26254d7e1fb87bf0f7a1aec35e8447043e10bc106935b913a236c42847d389861efc3de935b080217bc26c84931eda0fdc3e987c50f8e225c217844710d21aec7d24869888e112c2278f531c0a005421147d387ee1efc3dc83030dde0a3c10888510fa6227421985611f251f3e43487cf26bb1f34000535b8cf219c42fc935988064d5e3868690a6ab00540074d538f7e1ef435286a71aa536ce35286a71b654d4e079800ea6a310cc28d934f912e4d3649288be915b24444564889881e1f0e44487c30f831f0400048478fae211a9a5c7bf0f764cc29a4c401003212bc213451987f614629a3d30111794d161f483e305dd4cde3df87bb266d4bce00092f303ed201e4918806a687063c0b5534185de080a99fc3030ac24cba99ec021001d231646d88c491e323c4344533b8d121464478c8f1267323fc461533785061b7299ac45d0d754cce344884b124a23b2998c4ad0db54cbe1fd851b05ba4cb646288db10d54cae4928866a653089c107530b8d124c2c16e53278032003a992c7bd0f720fa41ed87330e6a160c18c532390961f1c43382dca64303f474e531f8cfe19e400d8556a63b063c082531b84224c6696f8866a62f1f1c425820ea62b0c04763531386060b72988c8f10d114c3e432930d924620fa3f7c9230fdd4c2e478930991fe21a23e4c9110f914c1e02480eca5c74b8c24848af91b622ba982cf0d044e3e823e5c48f115a1f2c981c7c900014b8e97188ac915322a4980c92311114bfe3de87b90afe1cca97ec3f90d114bee10892e9a5d2212a97cc68911e61f463e987d100014bde013800ea5eb0004979c83f12461f02978c18f00fd4bbe00f800ea5db10cc975c89725d31f1c3e2c7c500014b9e47692e5924a225a971c7cb25c323bc34452df924a212a96ec7bf0f720a7c37752db89f20af435286faa5b30fb41f4821304ad) (ReplayFast.packedGroup 6 0x2ee184809d046a4ed434f87b90f7e04645908a7b05d21ef46e383370b4e078403787af017602f46128ce907420ad419580db01b2196409f81c9106a1f8c48a874286571ee43de87bf1b8e0cdc2d387af0ffe1f6c48c874286131ee43df8119164229ec11a83090cfe1a0c23b80030ce20fb41f4832109d24fd42578215012a0a0412a43218f7e1ee437643098012000c3df87b90f7a19c41f783ed07d20f6c017802b0062076412e8255184a1a5c19586bb1b6a4f1c0858dab0142390211ac7b90f7e29ec004800302322c840f0806f192200dc15d886f288e08d43ed87ff01be0364278809d1b564f1c1844235857600dc3dc87bd0f7e371c19b85a703c21ebc341867f1032215448c8147020e282c23e869f046a1d0410387110641282e00480030f7e1ee433883ef07b64f1c0158dab1bba07640508c2490df1ee43df8a7b19220aec08c8b21006e0ba400187bd1b8e0cdc2d381e100de19c41f783e907b6007c0108025004601b40ec8c2510de037c3ff87db1032051c466c10906322412437c7b90f7e046459087bd0d0619fc33c867107d20f8c27b84f1141636ac27484af08ea1af434b87df85ea155c68e80fd1b5d0ba63dc87bf14f6002400187bd1b8e046459083370b4e07843d786830cfe19c4174886f09ee13c427d8a0b1b56364c9e3946b192200dc0a48de1103a007c01080230fbe13a4737891f095e0c844668474a8d7000c3df87b900124f1c0278309017a1bba174c7b90f7a1efc6e3811916420cdc2d381e10f5e0fb41f482b505760ae46748c9119b6085417481491bc2207401080250fbe39bc48f82810642095c466c7110d3e1d02437c7b90f7e29ec3de8dc702322c8419b85a700de0fb41f48871006a00e401b8d9319224ed434f946b04aa0ba466d87bb0f721efc6e4837b03da1ef46e3811916420cdc2d3806f0f5e1d0c48b87d910b209c2174c03507d20fb43dc87bf006e3244a35825503da00e46c993b50d3e1ef46e383370b4e1ebc46693fb1a3a21bc174546b8f7e1ee433883ef07b600a401682151c7a0764674809f184923363dd87b90f7e372433c83ef07d20f8c1be837706e22f2468e8d8103564fec0b88029042a309471e809f19d121c60f0814901be10ee40c891b0ffd0c863df87b90cfe19c41f483db0b220c846da810d120910e63ef88cc86571efc3dc868307de0fb421d8025087236ac0768d9314f600e40508ddc86131ee43df868307da0fbc0768a7b0cfe19c427884fb09ee36ac6c98a0b09d212bc23b4119a82e51a4a3681070f7e1ee43de8dc70f5e0464a35811d023603c46128bc91b6a241439c85990e2e0cac1ce8eeb02be360439f941312420c243f08870a8db51b4a37c7bf0f722864007546d8cfe0fbc1f4801102b551ae33c83ef07c651a407881aaa8d30fbc1f4867f02ad4e869d081a0a8cf0cdc39f8149123e5196473881c9e8b112c7a985611e89513e700844d1e9d512e352944aa8930df40d14f3b86621d0a6f7d4491bde3cec2278f48a87f3cac1f483db1d860c64a1f544d8f7e1ee4a2686a1289d51363df87b9289a364aa1bc6a3286d518ea2d88dca8c319a4a2fc819123623823eec7dd1001517641a81c6a8b724fc41a5459829250cc0d154578e3e219c487c925121d51561ab930aa8a74cb416c54499bde1144a24545181de29eaa27c6a7192151363518c6ea89700ec6fe40b18f7a1eec3dc8dcb0e2e36da057c0af01621bcaa24c44d1ecd511e3df87bd0d861ee46e38b211922364c353803d1bf94c5698a8f2ea88b0da4135486f8e8621bc4998916a88700b4007544188e6108aa0ad41503e950fe1808904a87b1f84402543b81f23a72a1cc873122950de01b8dfca5cf4b9c3445383a70621629dac6830cfe0fb41f4804f2769369e48e87429b4b23ac3444a0b8f761efc37087b914161ef46d38da505061eec3df86e104da3c34a0086930d323e847a786a10d46102ca1ad41503e550ce4158933102d50c63ee8906a85f0fa41f182f4a85b1efc3de8fa11e1a09443614def9be637bc2258dfca8571d0c22b891d11472424451542981fa03ec5c2542788ae10142ab48578fc2215aa12c251040150861408094a83703c400753ad84ba4c7e0188d59853e08725c8d30111292416a1089050d263e82482c7b90f7a35643df87bb0cfe19e436d89051722167c2d18d45275a34ea6aac2bf09fa1bf262ec3770f292e463df87bb0db61b743dc867907de0f8c62e8b91011e06ba62ed4210f721ef46ac87bf1aaa1eec6ad87af0cfe0fbc1f4861306fa1e5498f893107920cd419b87d918ba2bf4481815b0dfa018427c8d3aa63f0df430987430f2a29b648b89f9926624c2482c7bf0f761b6c36e94210f721ef46ac8d551ab61ebc33c83ef07c64c7c62e8335057a27e43a1891712321f643ed8931120a1bf432e84fd0f2a29b41be8087283527e63dc87bd1ab227e433f83ef07d216642cf85a30b4e35346a28d3b15fa14840ad941700ae003aa11c893108e07daa0ac8451123236c448531fa63e1ef43df94210d763e8298fc7bf0f761b741f683e9266e0a2498f8e33009e50540148254a8431ee43de8d590f761efc6aa86a318ba0fa4a1186dd274e4cdc3dc9420a8471ee41f483e30d360bb4a10ccf528235044786481f8fc2207aa0fc1f905d5506649188eaa82f19fc1f783e902ae)) (q (ReplayFast.packedGroup 6 0x154206bc11d0f7e1ee405d8dbd0be2015408383ed07d20f8c1ed93ab05d22c8205dc7bf0f7202ec3158db500aa041c33f86710c5a36ac1ed83ef0c6230940ec84db0b1a04742c8870b143216fc07a85330cf212642568556817704740ae80bb00aa041c05787bf0f7219fc1f783e902ae383c06b8b208177015408387bf0f7219fc1f783e907c6055c59080f90175047602a81070f7e1eec3dc867107de0fa41ed81d5184a04746de81610ffa2c8408489050b323bbc9eb87848b331eec3dc87bf1b920f8c1ed87550ec2233206bc7b90f7a1efc6e383370b4e1eec6e4837d0c26077c05787af0d060fbc1f6819f10561f6440b88df029219a401a80d728a1047602a81070f721efc33f83ef07d21c5c3dc87bf023a16646d780fb1ce51ff602a810728d11f8e2cc871782ae2c822ccc7b90f7e0f6c3388055020e0fbc0ea8c250f7637243de8dc70f5e19fc33c85a7066e042c6da851d0b1e17ec388875506fa184c3c88a6d0e7d04763dc87bf07b619c402a810707de075461281b503be1ef46e387af0cfe0fa42cc8daf0b3e055c08e8b21006a042407d9467120a1c4418e45998f721efc1ed8671020e0fbc0ea8c250cfe19e41f481571642042c6da851d0aa10bfe28e854e823b1ee43de87bf1b8e0fbc1f48055020e19fc0ab8b21066e1a0c1f680af01de29ec3dd8dc906fa077c3d782ff023a1f647078de110fa03541e84377a6a6153a195c049001d048634e842480ab1efc3dc80550fb2048217fc7b90f7e048649887bb1b920df430987af0f2904763df87b90cfe0fbc1f480fb02b62c8202ac7b90f7e015408cd3451a39015643e8837102e1eec3dc87bf1b920df40ef80af0f7a371c3d7868307de0fb419881191642015432b85990b4636d46c994690242048c6128905073a0f440e4809d01d629ec08e87bf0f7219fc1f483bf0576033c64881c900c230940909398823b1ee43df87bd1b8e01542d18d930b3236d432b881702322c84198887d106e1eec6e4837d03be02bc3d78e130242048c6128905073a0f440e482bb01a232440308dd880ab1ee43de87bf1b8e0cc43d789170e7e1d0c40b8119164219fc1f783e902b6055c02a82ff023a046c6da87171209015602b805528990bfea0b946e82330cc40ef85a701f20512057c7bb0f721efc6e487bd1b8e01bc08c8b2103c2169c19b93451a3a1ff448a87fd06561ee43df82ff184a02bc08c8b2103c2286433c83ef07c606ac0ae93ef06ee003c6c0892f02ee0e643f18dbd106a18c40e243778f761ee43df8dc9268a34741bb832b015e28643d793ef001e36040bb8dbd0c0a1d843c847fd8f761ee43df8dc90f7a371c9a28d1d06560bfc61280af02322c8419b85a700de28643d783e907b6041c0848905063a1c4439f89170fb220ac6748bc914161ff40074ce983c2184c07c9448941719e41f783e3035521fe0f0945890df0f440a3887f1033246c40c42ff815e1efc3dc8a1907d20f8c1ed82ff10de0c74092800f002e0baca088d1c90df02bc3dc87bf02322c8450c86830cfe21bc007932700220ba438592ff08ee364c48cd44f1ed921be3dc87bf07b619c41f782ff10de0c5c0ea811916421ff607a82e885ff1ee43df811916421ef417f87350e160ba63dc87bf0cfe19e41f483e305de154417442ff920a02bc3dc87bd0f7e371c08c8b21066e169c0f0806f0f76372450c867907de0fa41f187fd001e005c00882eb1a3a246408382ff035624565e4861301f25124a19814485ff041c3dd87b90f7e37241f180af14321ff400783e9002e0bac68e8377122a00443de8dc702322c8419b85a703c21ebc34183ef07da072c0768a7b1416051471e8de110320bfc06887db19b721fc1e84a0b8f7e1ee40578a190ffa003c1f183e9002e0bac68e8119164203e45e4817105aa360248ccec310b3380409f8e9c8ffb1ee43de87bf1b8e19fc33883ef07b61ff438b8db5024e163c07a81d48ffb1ee43df8119164219fc338885901e203d4763858f0ff9216633883ef07b621640ea416f8cf20fbc1f1816f035524563df87b907d20f8c00b82eb1e1e3a841728d1c90b31ee43df8858919b0da46c0486f8f721efca1f832b015e2864007885982322c843dc87bf0cfe19e41f783e907c603cc07882ef0aa206ac6d794291d391ff60868db48fbf3cac78682251c010cae3dc87bf02322c8433f867907d20f8c00b80190aae0bd4174cdaf26423472138c6950d7508d6177820481770bbc68e40af8f721efc08c8b21017602bc3dc87bd0f7e371c341867107de0fb41f483db01da00840118049008e0764a2686c3184a233475f40bb8f721efc08c8b210f7a19fc33c83e907c60ba411a80bb009e09c412886bb0d2a1f7a138c7b90f7e29ec11a80bb009e364c27d8023006a0fb41f4825703da1ee43df81191642078403787bb1b920a0466d837b057209c406f885912661ff2184c7bf27e902ee11a87bf07da0fa405d80bd04ba08549fa40bd8f7e1ef43dc83ed07d21aec34b93db0ddd02ee11a82e90f721efc53d87bd1b8e046459083370b4e07843d7867907de0fa41f193b50d3e0c2404e8029017636ac278832b19d202e4612863b017a0efc15c8cdb27f6347407c8743179224540d587e302ba517205ec7b90f7e046459081e100de02f2195c7b90f7e046459081e100de0ad405ec32b01b5) (q (ReplayFast.packedGroup 6 0x29f40458bcd103a19fc02a87bd1b9601bc1f4815b164a101441e8d9708fa1a543a087bf1bc2026c35e483d8b4e13f415f81e30d4200e406f8457100a221c453481d8f721eec1f783e90cfe056c59286830cf211dc2ab8d971b6200e407d8de08e831eec3dc86830cfe006423b89191b2d022e02387bb0f72286c40e800f011602243a08cde903b1eec3dc881d1b2e1a0c1f683ef017a03b453e8047000a1eec3dc8a1b07de19fc33c867107d20f8c0ad81ab164a506c07a8177007215442c68dc31bf236c428a8db6903b011c05e867f0d0611dc00c88030f721eec1f683ef01da29f450d86790ce20fa41f183db02b637840d58b25006e506c64b81d91cde0c2461481092656356a401c7bb0f72286c1f7867f0cf20fa41f1815b03562c9400780f527be0bbc0cccdb101fa348205ec0470f761ee43de8dcb143601541f786830cfe19e433883e307b600d405e869f0d421a8c6cb8c97042a11d4030805f00b22c9453e81e1066e169c27e881d01be21c440188051002239c4438909110623a440d8147020e0764614810b1b6e16340cc809b280606aa04dc7bb0f720fa41f18bcd01f603e46d88d2108220bd40fc809a83331eec3dc867107b60fbc08381d918521ebc33c83e31c1606bc0df81c1179a0f440cc8668903b1ee43dd80550f7a372c05e86a11b2e1a8c64b805f14fa018459283ef0cf20f8c037881d1d3a06bc5e6807101f2337c0fc8d20903b01bc02a87b90f761ef46e580bd0d42365c3518c9700c22c9474e87bb0f720fbc33c83e907c606bc17a8159979a03e469040bd8f761ee43de8dcb02b221f40ac82151f4211cc05e87b90f7620f44838909123a1ef46e587af103a325c0308b250b4e1d0a41ec0550f5e1bea40ec21f0f7e1ef434986bc8e831eec3df826d0dc102f601a87bb0f721ef46e5805507de1a0c33f867907da198432e84fd09ea29f46d480eb00be0174043808500de325c5928cdf179a0cd41bc887f01f602f210ac0550f761ee415e82bf192e017c53e41599f421ee43dd8159164a1ef46e58d970b46015427c87bf0f5e0fa41f186c304a2016c17a8a7d1a420afc19886fb120e24246d3415982b2041c3dd87b90f7a372c6cb85a3006a1ebc0f08337028e2074473891f0e8505667d087b90f7651a45928d97006a1efc3de86c304a21eec3dc87bd1b960cdc02a87af0cfe19e41f483e305ea348442c8e9d080a03f405e40478f761ee43de8dcb00aa08546cb86a1008e3e8205ec5571b61011e3dd87b90ce20f6c1f780bd0042076461481dd004a00d402a87bd1b9608546cb86a109f21efc3d780470d8629f402582bf164a1bec3dd87b90f7a372c19b85a300aa1a8427c87af0cfe19c4483890b1212239c48e881b114a1d040a384550e2215a449840bd80aa1eec3dc87bd1b9608546cb86a107de1a0c33f83ed07d203b453e883d005e05645928039017a37f241ec0550f761ee43de8dcb042a365c35086830ce2282c72f8f67107a3df427484c51b59282e10a80bc907b1ee43dd868307da0fbc0768a7d00aa1ef46e582151b2e1a840018a1b1cbe37f441e8def019a1a7421184af1c5d02f63df87bd017a1b0a10ac7bf0f761ee43418671164229f419084c3086e13a4505821527e9282e190843700aa1ee43dd8b2114fa13f415f81e30f7a372c3d783ef0cfe19c41ed80350042013c02681d9192e2c9461486a3066a169c37d89071212247440d8741028e1c445054215851e2c843df87bd0d0619fc1f683e908fa11dc34a86bd042a09545e48c2518d24d7c6f580cd1c3931a66f980cd1c4930960018281095e02525e4ce5326be39325d1c8e710052c861f7868307da4c1a023c7bf0f7a0fbc34183ed01da012402386c294f70afc27e80da943307640e08c289417042c498c5911b6d0dde3dc87bb164a286c1f7867f0cf20f8ca0d81ab179a03ec1bb8db0922f1ef43dc873281631eec3dc83e907b602c248ad437192d2336008800e90fb0cd419b8c9700c22c9242cc4f90d42168ca1540b1863a02c46ad483d80aa1eec3dc86830cfe0fb41f4825f08fa325c41bd44b1b2d20c62c0813290571efc3dd86e08fc30ffc00a845f084502c63dd87b901621f846db47fd91ce20c23f1c7bf0f7a1af23f0c10d1d8d1f6e1f183db06d102ee05d8bc5174605945a247d989b24e3a05dc0bb181a05846bd47919c5e3b8c0c78e948e2f0ffc26c84968dfb1eec3dc87888b331f8441e42e9a70a1bf208cc45f00cd035e02a87bd0f7236143518c688177058c0af8c22815f3c941818fa480ab1efc3dc867907de0f8c0578055035e2f2202ac7b90f7e0fb41ed83e307d2015408380bb2756216459040bb8f761ee43df8dc90c260df401a80bb1b5e035c3fe8b210f7a371c2d38337023a03e408c411d83be0ba206bc055020e1efc3dc867f0ce20fbc1f483db02ba075461281610fc636f205dc0bb00aa041c3dd87b90f7e37241be86130f7a371c3d7867f0cf219c41f783e907b6167c06b815d03aa30940b08dbd0bfa17e43aa85130f2224d43ed88cb0a8e03ec38b40d78f721ef43df8dc70f76372402a810706fa184c33f83ef07d2166205dc055020e1eec3dc87bf1b920df430987bd1b8e19fc1f783e9023a057406b8035017636bc2ccc7170b3e077c19b80fb05d30524a19819e817704743df87b9017636f42f8867f0cf2) (ReplayFast.packedGroup 6 0x515476c48f19ec20fec7ba8ed90ba623c2642c4c3271d320e9b3886c98d30d5c7714c5b9f763cbc6128eea98530c0c612c35726c52f265e48c291ee12f266128bc898b30a3c9b14c299ec215947594c258ac215a475c4b258f7e2c92533ca671d560c1498a4919926224625e6c9310f7e1ef4477875b18c635f43538d6091df1efc3de87bb11dd2f267cb85631d8d2c966418db31b1124c63de87b900aa513449886a51b292c8649288bf0a3529f62f885348ebf0fdc97640478ebe1d9402348f191e2146a50cc7bf0f7a28646a98d370d4634e2533c3032629286e79280af26c528663df87bd18b2316c3508c4e94174ccc107493f9a92315c3518d4a92631ef43dc944d1929247601381cb019124661f483db063602bc48249178d42321248ac8f50d11241e009800e91df371464786a71b21229e00f935490fb1eec4828d2b0eb234ba42cc7670ec2011a41ec8ef25f91fe63e48a57014a299a3e4c0a101462f9a036c1b3015a00043e487f880d701b4001806a906f077c07d8333029120d61c681ae90570b2c075447b8a220b4c076447988f219f423d480589fe4f42401c5070c2e1a1a37dc7b70df5200628780ea8fa7187c3cc47918f760d143a741af83ce06ba3a0c37d0f25048e00a86952881026e091833d0135168e34c84228b3f1a6421345278b56191c28086868a43101c27984a689eb009c06044538cd2518c0e443778b3a101c229421583be0de403881a2835700049b7816682df0cdc2d3866928be051204dc5af02ad011e3dc87bb09ea0ddc023809d0f761ee450d805507de19e41f1809b006a007c070800f14fa08540f182bf09fa03745e687fb03564fbc0b78177127e05746c38c291b8620d41cc8631038d026e3dc87bb07de0fa433f815b164a026c33c85571b620ddc0238a1b07c6380474e80fb027e2f3476181ab09f3009ca0d43778136004400b837689eb507410a8bcc884b1c243c3421581361eec3dc867f0cf20fa41f185571b623a7407f88588137026c3dd87b907de19fc33c83e907c6005400c801b035e0bd40ad8bcd1a4250ec592409b808e1eec3dc8a1b0136003c0148027287d02c63e9820e81373a74004809b0f761ee41f7867f07d20854239815b164a02c46d880fb10062f32058c67f0cf21544293852101e6245c058421581361a543df87bd0d75026e023809d0f761ee43de8dcb00aa1a0c33f83e907c6026c2128db10b3e3e8435086a31b2e325c23e805f00c200d410a8a7d164a078c27e80dd066e2004484881b029203f442c44259f42026c023809d0f761ee43de8dcb14360154341867f0cf21a843518d97192e11f42088419009e017c01a82151b52003c53e84f503c60374402888711d2154429085251b6e370c30193f883331a64212409b80aa1eec3dc87bd1b96026c6cb86a11f41056614e826a8137011c01587bb0f72286c22f809b0036003c3dd87b907de19fc33c83e907c6056407880f502ae3a74177855103322c920acc7bb0f720fbc33f867907d20f8c0ad8e9d03560bbc0ac8b2481371eec3dc87bd1b9601541f683e904be026a138c45f04bd09463df87bd011711741384047808e022c12884f908d211741bbc7bb0f720fbc33f867907d20f8c17a815b0aae348459283771d3913e6128804701161eec3dc87bd1b96015433f867907da0fa41f182f51f4234843518c9704be117c0308e9d0aae2c941bbc0fd1b61094612880550f761ee46cb84f90f7a372c2d1808b08521a8422a88a511ce247c02387af07d20f8c17a8f3b1a4109463dd87b91b2e0fbc34183ed006a03b43a08a7c817b1a6c99b404783da022c3dd87b90f7a372c02a83ef0d060fb40238a7d01da02f46cb86a1285902f63dd87b90f7a372c02a846900be026e64b86a31f41011e04587bb0f721ef46e5805507de19fc33c83e30136004c05e81af179a011c22f84690aae36c47d08e9d1c6603fc35180711a42325c0fc8cde808f1eec3dc83e30cf20fbc04d8013017a06bc5e680550196011c3de8dcb143619fc1f48d9700ca019c350815704a2506c3c840bd806a015427e82bf03c6022c21487bb0f721ef46e5806f01be20144008887121223a4453881b017a365c35085a308a902f601a808b008e1eec3dc87bd1b9601543d783ef0cfe19e433883db08be11a42ab8db10b3e3a747318fa11e9e1a8c2a08c970cd201845928377066e28640a3409b817a005c04d8e9c8fc71c2c97f409b8f761ee43a08d9707de0fa433f815b164a032c04580470f7a372c02a867910062f3407d8db10aae117404d89148e831ee43dd83ef07d219fc0ad8b250072380205ec7b90f760fbc1f4867f02b62c940f680550cf20f8c0d78741179a03ec07c8db11a42155c34e80bd00e201cc66f8da903f2104464b87e3106d02f620287bb0f721ef46e5805507d20f6c6ec883d006e365c64b84111c3220aa045c7bb0f720fbc341867f0cf20fb41f483e3017a03b453e808b02b606bc5928bcd0e8203e442cc2ef1a411d067078de1019a38f2045c0bd008e1eec3dc8a1b07de19c41ed808b185207640eb874128352076257809281171eec3dc808b179a01bc34183ed07de02f40768a7d0f7a372c02a867f07d2056c5928741103a101441e8d9708fa1a5442c8037192e026c71e8e87013e02849af92dd1cf9216605e87b90f761a0c1f683ef01da)))) (q (q (ReplayFast.packedGroup 6 0x214e1a7884b84da09a224dc401093605fc064475d802a11f23abc08d001d10be14e802904391096200869087df0d9c13541fb8f8e02be1b387bb0f721092023d2dd1e564b743dc87bf0dde1bb4023875d09860a3c43486830f721efc37686710dde0a9427481fb008e10bc96e83ef1e4a02bc799442f8f761ee42fa87090f0902be96e8f1b0f721efc3778f2103f6011c42580f11b521bb426187bd10a610bc34587350e6615640968433015e062a217c6830f721efc37686710dde0a9427492dd0986011c6d48f1b10a61d5c4928897085e112c9a58f1690a71ef43dc834f04c231a434587350e660bdc2ac8c8305b90fbe1f78f6c8eaf36a4476875687df1a0c3dc87bf0dda19c437782a509d207ec50d8fb70f721efc37684c30dde0a3c0238da907de249447688990d16214c3abc6890f721efc37782a50dda19c448b875690a7011c3dc87bf0dda130c377828f11321a2c3dd936090971ef43dc867f0ce20fa41ed83190b1a1ce21f7c7bd0f72225c42584331b2e0842023d2dd008e3caa057c8970b7e2c82023c1fb0d061ee43df86ed0ce21bbc15284e9051e130c96e83e907b60c6c50d80af008e1a4c9af40af8d061ee43df86ed0ce21bbc15284e903f6286c96e83db07d20c6c14780af008f3dc47ba83030422214c4258879124a23d443380470be221f41a79362808f36a40239312815f1a0c3dc87bf0dda19c437782a509d207ec200889d0d1602bc2ac83ef01ea29f21f7c6830f721efc37686710dde0a9427481fb08020a3c26192dd07de03c45928fa51b120fdc219842f1e8a113c6ad8e04964b22743dc87bf0dda1bbc96e83db07d20c6c14784c307da316c6a78303192e111c7a28a190d3a095a44ec3e30cf231a434187b90f7e1bb433886ef054a13a420081fb143622742f8849901ea09846c8818894371eec3dc83671b021e2244ec7b90f7e1bb426186ef0ce20fdc152868309d2227463480af1a9e286c1818d89085e4d2c7a24a1b8f721efc377826125ba0f6c1f4831b0dda19c4152887d122f2014a00489d9f762c9462d40af87ee1ee43df86ef051e1bb426192dd19be10cc0578c5b1b110fbe5338bc919bd07ee3dc87bf0dda1bbc14784c325ba07ec1f78f2b10d33db49af868b11310fbe0fd83ef0f721efc37782a527e21bb414784c325ba1ef41f483db063621a47268f1b1da60fdc44e86bb088e23c6975842e913b3c6c1fb86970d2a36b4036875f1d5615646a480211b2521a60fd87b90f7e1bbc14786ed098621a49af868b113921a63e38868913b07ec34187b90f7e1bb433886ef054a13a420093a483f74b7479592dd03f61d743de87b90cf219c43e394130bf622747ba875711e2365c647489d8f8e1ee43df86ef054a07ec34186ed0ce213a414784c30f7a2264345889d0ab21ce417b8c97122e3ea46128ee2922f112c9a58f4e913b1ee43df86ed09861bbc14781fb25ba1d743e38da90866225c44e892511b622fc428820d122e3e2c7d48da71dc5245e3e383ed07d20f8c1ed8227017a3c447808da71d9d22663de87b90e6a1ccc17b855919bd07ee96e8f2b0f721efc377828f0f8e07ec434cf711eea30a476c41fba5ba1ee43df86ed09861bbc14782a511321a0c33884e9282609a43e3840107ee286c0fd868b122e3eec6c4842f088e21a4227844b100a4c947028f530eae008400a8d6100cd245e0fd92dd0f721efc377828f0f8e286c34186ed0ce20a94274941304d20f6c1f4831b07de4fc433f867907da0f8c62d855917f206b41408daf04ae245a5fcd4130f8e1ef43dd8303120a1c4c6968bf91aae2e3c3ad815f1ddd36be34584010cf219c425793490932148c2fd41fba5ba1ee43df86ef051e1f1c50d83f70dda130c15286830ce213a4200869103f63624217844b0d323d4a6c4c7b90f7e1bbc147889d11b621441068227017a3c3a0fdc6830f721efc37686710dde0a9427484010d224b7414787c71436504c13483db07d20c6c33f8c5b0ab2362434e81fb122d3626341867f07da0fa412b8699122f11d448b4a1b94363ea262dc7b90f7e1bbc14786ed09860c0c66f4899a8261f1c533889918b63dc47ba8ed906ae362262dc3db07d20c6c533890528261f1c3de87bb18b6362438985691aae1d6c76548999b5e393478d8eab1da60fdc21981b3113136be66f8e531db23acc0d99393042136b63df87bd0d0619fc1f683e904aa11dc3614dab8ad210ca48bc917126136a61fb83fb1ec1369e2e9851a9b130f6c1f4831b0f7a19fc3388a670b22241469487131a5931a63df87bb0db9286e6348a1a922f362448b4d978ab20bdc39c4d958be2126a6c9c0f30275364604781ae9b17219c989492991fe24a26c4c7191431361e1f7867107b6075c07881d89b0317d43e34d7d8606286249fc7bf0f7a24fa6b0c21f26f92c967ba8b251f7535266a48f2e9ab7005499e4d53851209a26a7cf671f4a15847c54d499e36158479049178f7a245c6a44b258ac23e6248bc7bd164a36cc48b4d4b87ee10ba6a4cb251b161a8c635483f8d12506441f4d398f7a1ee402a8dc10d46323269bc6790ce217f4697c0f50bed21f643e88590f76241443e875b1a9d34863df87bb00aa36ec3ad8d749a3b006c1004047808e1a2266fc3f726d2084264bc3f726ee084264ac923107e07ca648d2df1115323e7b083fb1eea) (ReplayFast.packedGroup 6 0x4c5e98b8840a7ab0a2426053d3a5d2083a7ddd2df1f754f46a188944a79b08f49da53c388960c8a9dec4b5092d4ed60118218a767112c6fe53af9722352a6fecd4b1d2a22526f5d3af1bfa089c6f553af844a08c4792530583da4c1496e8f2aa75719d433685b50b5e4f929d3c6150bf94e6e05f9384a727006c2115389806208729c2c3b503ad4dfe030834702b54dde2d885a908794dbe38685f301ea14ca9b4c01304093afe11f8f990436080c19c83af06393af675f8ebd07e14d9e2b28dc8a6bf16bc0ad535593f24f3a9a9c2f704354d2e181820ea6930c1c10753458a6e14c299ec5590a6e14b299bc5f301ea3a82999c64f03ad4cae1ef83e505dd4c9e18282dca6434d744128168a62b0e1c16083f098b70fe462d4e2b9c5638a41f84edf9dbe3b741f8530785524e6a97fc30304154bf618182d8a5db0b7c10152db8dee1aa27ddc2f7041d3e962b084309f3308fc10c4f97a77a1e7a7c5c34104b93dd66c0891a9ee324cc88f4f6d8b7e14627b3c50b10553d8628b8f53888e15642214f458ab210ca70ec4731c393cbe2c08bc9088614047974f3b802203aa797c4431d4211947614c5ba6063a1c4568c5a9e43134c71e4f1b8c02103a780c01100d13bbe19f874e864750d4205431f86460f5418f4eeb8896102a771c28f04213b66115820e9da71a5422e842298b7111c62d4ecf86921d3a765c2530e9d3b1e75585329d8717742f386869d7300642114eb3a61a3892755c005084d3a8638685349d2b4c042054e878f86102a73ec2470616086a41ec48d115a20f2739c447083d398e98482dc9cbf0a641218218834b06140f381a50d0d394e0188e008feb1fd44494e4d802a117c9e54e41866e221271ec459088138ce22e84409c4b08940f94e1d802a23d270cc4ff0845384e1fc87d09c1f0c1c1084e0b90760f42700c45d088537e62d6874e9be716fc28d4def87fa1a543484de186360cf40994ddd888e14dc9e54dd98e3a1a9c1074db7888e36dc9e54dcb889610c2647cc8f0f3d372609f8dc7822a20449ae4dc38fa221ac16c4dbd839613d26dbc5370a2d0d9619d831c86bf0d7c1b24db58d3a30a21b2c36507e136ce3b986909b63189c1c881ae9b5f0a6411c8218897712ec2134dad819a01f26d4c4c50ebd369e226843098b7316c2204d97a426364e29f91169b2308c40f94d89843e07ca6c0c559098611126b0c4470815355e1728d489aab514c28b49338a7e24ca6a7c0cd26061fcc03e4d4985b234b698781f6915322a42054c9785ca4bca64ad4310df1323e47289469907218c3ea4c698d3a006c2134c5d87f60002491c02f07fe248a62dc4c3091930a600d820495bb1f14550d2e5086124ce28b9347081d249622f802500c9248e00b941a9237174428d4911898a10ca484c6f911ff50c446f4327873e0c9a47cc1df27ed066e0ef819a83330ff40cc416f83c205ba47bc403279923ce0ef938891d32a8456e48378b4220da1bbc4f306ed046600a81188a43182429047418f661d02473c7b518b9236e3de93fc914b0cec99548878f7a4eba207c3f5081d1d0e3da87428343077c0d0419f83be067a0cec1df0339068e0ef81a28f3b1ec43ce479f8f621e7a06cc1e301b110261fa8408881b0fd4206440b87ea102a39fc7b50e7d10b61fb842c88630fdc21840df83c6037a06dc1e301b505260f08148828b07840a2414383c2050a0a3c1e1028d1e563d987948f271ecc3c9448f87f2123a245c3f9091512461fc84908df31edc37c4861910e2182419c887106521e647388a49077239c41d400190f20002436c87910d9204e43c8812901b21e440647f590f21fd23f6c8790fd9209e46d88269017236c40547eb91b61faa45dc909117522d648488b490c72424431485d92122172469c91b11a5232e48d88ca9143246c45048d79266235a459c933116521d64998874904b23fc412480991fe20223f9c9110fe5238e49288f88fcf24943f348e1924623da344c8f30d1119a6474866891bf238c33448dd91c219a2441c8df0cd1220646e866887a3220c1e847d591020f42000c7d50001145e1fd85168a370fec28d483587fa4c9a0e1c1dd038507160ee81c4838f07740e340dd83c60372219c3f7086507260ee81c88113022441a48058c8220123e9c7bb0fa520ae0f5882a900307ac400481d80322072090c01b0241168e1fe85a28b3f0ff42cf4a7b83c629ea5fcc7b71aa92f260179406964b0ff49e94b218b624f8a53ec34127f5286e28393d4922f005c9bf48f587fa4eca476c341274d03be0f580ee81d307ac07440e783d6039a076c1eb01d9108e1fe842281d707ac07541a983ce06a20d3c1e7034d06b60f381ac892f100424b41d983ca07620eac1e503a910861fe8420884f0ff42134531880614c2297c4030a5d14b6201852c91d71edc96d441f87fa107a221c3ff088510fe1ff843e88830ffc2204533880614ca29ac4030a69056e0f4815a82ab07a40aa415783d2055a24ac4010929126620084988ea71ef43a947518f7a1d423a7c7bd0e9d1d363de874c8e971ef43a541d383ca074a0ebc1e503ad1eb63dc87ac8f331eec3cc447b83d611ea091c3fd0245026e0f4809a90ab246c42a488587a219a49e18884913b1a2464a88ea90f721ec1e8489987a2221c442489789ca00ac222486981c20252058c3f70161)) (q (ReplayFast.packedGroup 6 0x1c5698681f48dfb00c410d4683a62219fe98482d88cf30a3c13343ed805a08621f4c3f725f10f8e98681f687b7008c007437b8be21262190cc0317e6043455243098eb23032176c03910e109c6018844284a30a0400b820083f70e943cf41198e221e7205ec01304e102be1ff869080b3077c1bc8077274101562ac851a808f505c7c192dd1e56015422383210986011c05e92dd04a20fb41f48257015e127402c83090d3204643df87bb0dba098413683e31262089c33c8c630d8a0dc41cd887f0f8e05741ac887310ea24bc4a087930caa1e7a08cc3e907b63bcc41e86c51e2607ec18d8d7d1e1d0166057849d00b102be02a8047017a09441f683e925ba095c1f1844712620c243df87bd0f761b84a03826110fe2f343ad86a50d42319202cd2dd0642130c41e86c51e560dec7db40478642130c1288047015e016441e4047808e0c84272825125ba3c9405e83ed07d2095c78384c306120a3c3df87bb0d32500436e849d264a0bb445592df041a37ac0128118815f09440578f488cf30fe444e437ba8160dea338c22704190f8e22387bd0f7623bc35286a1192509c611e820084a3015422387bf0f7a1a4c35d405584e20154128804680ab01547d042eda82e3df4246848b0d8a16fc37e8fa884e3505c3df87bb0d0619e413886930dba4f5436d427180aa3d24057840b26020164a0b93f71ef902bea0b8f7d0f7e1eec24e84a10dc20a247174059a82e3df43628fa925ba0deca058f2480ab0bb46a9941700aa02bc37e8047017a1a7c341867907da0fa41f184c11f6e358c138805887c71a7c18487bf0f7a1eec3dc86db0d163edc39a92d900b10bb602a830904c21ee43de87bf0f761b74345873505ee1a6434f834f05ba21ac4328891261a3c346c78f4e815f011c3f186790ce217dc05785f883374f6c16d40558f7e1eec02a87af0a260dec34c86dd04da19e4a0b86710dfa17e41f480bd280e12f424e804703361a7c18487bd0d060fb41ed832125ba0a9412b831b01d60f8c08c82ed0fb6286448c867f0e2a1f7c636467f87f238dc7348d4f1c090f8e1f483db063610dc0178a6714310bb61f483db06361a7c1f6825707c60bb428983ff0cfe19c4007811901e205dc0ad858f14ce24fc7d889050f7a1c4c2b28b8f15f633cc07c8e6e80ab01547db487f84da0c2414780bd25ba3c4c799887d844e07cc42cd37104191ebe02a8fb71f26066c386940b08061ee43dd87850b7e501c348849d0d321efc3dc86ed25ba130c78b88a9091510261fc87ca86f7505c34186790ce2501c37e84c10bf20cd61b38d528337505c7c140d7843e4bb202ccc6701ad015620487550d3e505c3df87bb0d0619fc33c8671008e02f40cd83351aa61ebc00187db08fe130402c86db0d16015463385f7283610d419040558eaa505c33f86790ce20fa41ed80550bee155c298858106f51f6e34c841528011ebe9e3832080ab015434f83ed07d2361435187af08be097c06bc0d710b234e23d7c3ff0f721a0c33f867907d20f8c23f8025001e016417a8557035e3a745ad8c4b01fe31fa19ac04707fe505c18487bf0f761a0c33f867904c21b8436e841308fe130415ec0251199066e05e84090eaa1a7ca0b83090f7e1eec341867f0cf20fa41ed8005001234dc43e82610dc21b74209942f08fe130415e809101c2017c6c3819b066a03c41bdc31d120a086c53343358eaa1f6a15ec009000a011c1ff867907c64fbc9f6419b80de00d43df87bd0f761ebc048805f00ba0dec3ac83351926347c66e8dc51796309c59182bd06e60cb40b083a501f2066a19ac7bb11e60cd45ac8ac91892181c1bc8c88866b1efc3dd86a3066a346c58f8bc706e6169c07c860710fd23ce3df87bb186e1a8c66c437b8f7e23cc645837b19a61a8c61a4c8b8f7e1eec6dd86a319150dee1bd8cd516ae311c563861319130cc46444cd58d460cd45df8b191a2a184c644c5a701f221fa479c7bf0f7a1eec6dc8dbf1912307c5e08cd51636345c15e83a506f20cbc07c88f290fb505c3aa8d37017a1a7c18483ed07d2354ca0e887d1b1a319c96e825698cf1efc3de87bb1a4221643ac8d7f1b061a8c6334d218f7634846e086a319161d6c6304dc18f7a1eec6df875b1aed21f6004804707d20f6c6c3829d017e0c6c222887d024e299a6c6c7b9030e02ec7734d858f7a1ee46e088591b09358e34c83090f7e1eec6c686dd04c2358a6c6c69907fe1d54a0b83090f7e1eec33c86710d221b741308d8d0bee148c29493cb25c3000c22144098d3e505c7c183f90d8a3c3448a92e11b4a211c45693010812363c7a78699280212742474d8f8f7e1eec205849d260a504c3704409a82e3e0c18487bf0f7616fc6b185cf0baa09847c98ee70dc21b7407a849d0d161a6429984091e9d358e42c87bb0f72358a6c6c7bb0f72357c6c7875b1b193c3605e8f0c9ac735943ac8d62881314dc2045417a82e011a9e8d3d10df137ce6f9938ea85306bc0c2541b8cfe19e400285570a615066a11840aa82f1efc3dc84d90dd9504e13681f2a8231274205540786121efc3dd87b90dc21b6c130868b0f0d1bf618487bf0f761ee43c286fd0d164d82a01c86b05b94ff64948770a7f7009422153f98512099a9fbc3f91b494fd634d8690a7e3009400753e393f2220a9efc5cf0a354d9e1fd9366a7b74cb428c53d783e6) (q (ReplayFast.packedGroup 6 0x304a608b7297d707a40f28de7027e3a9c098803707ce07ac1f580f9297e30fc5f582550426030467094c1813e391aa5fc3e707c20baaa5ec7cf05b92bee07c82d695e703ec07c8afa85ff1a0433d82fe957f160c18d4a6b83d607a46278af3006e29aa534c00500060f9c0f581e503ce0fac0f4801b002a00647068dd714d229045998a8d027e00dc7088b4f0262095410984f5297e2dca534c0150032375c534821f157d29a600a80191bae383400d800500060f9c0f581e507c20fac0f494bd027e03e4708813105d629a45f58c3f04aa084c27a8ce1297f027c70454bd802a00646eb81e912fe010ca5dc7e70f892afe00c801b157e52ec70683d907d60f9c1f08e1703d20bac1728ae4a97738341f381eb07c203e401b82eb14d12afe70683e707c207a455f80f905d630faa5cc451089637c2a5bc4b50dc21dec24c54758a0a51d2a5ac3410672086aa59c68b070e0e2c37154b187ea1f42a57c017051a0812a56c1832957186c0d754a988d2009422054a780c601a4287882a88770cdc2d3814708760372a52c5ab0b15528e1ff84010a0213a2a50c4f70c122372a4fc3fd07fe19bc3368474a93b0cec161821304b94e5e9cb83ab03ae15f43228534a937174c28c54998b6216a422154978a2e4d1e9a3840ca92b0e2c3e9549389b6125aa48c4df092d523e3f28040862300b4188821ca91b158c28b548b901a224aa44c50f01d9521e10d83af0672011aa42c69d0405520e1408268a90311fc221547f877219440eb4dfd889a37f2a3ec23b06860cf40fe8003043509fe134826b04fe09e414d82f2a8930a04a24547b8dd20a0c133547985061a6c36f5477867e0bcaa24d44904cd51d616280b701d551ce32187810f5951c61db83ad04d551be2db85b3024151b61d78f06a8d71934a34c3b30f59519e3269463875a1eb2a1bc49700361a74a1b545f892e4e3c220844525db18fc976545d867607faa2cc2830d361b8aa2ac64b270951261518269002e0a04128943b28920812a29c3670dd61e22a28c6ff0db9513e001944b84d2099c100820528820dfca25544d8dd2099aa24c37f2891512e1d4944985860bcaa23c625035d51061028341040150fe228840aa8770a0400b825106820812a1bd39309be303424c543580621102a19c0cd008150ae009823d285550be2db8752a85b18741f8542b84020e1c101541d8b1204daa0dc0310889505e13f8268a82b0e141345413853e4f6aa05c37f04d1501e1c18268a8031cd439d85ad0ea54fde3f68892a7d30d1c09853e7827e010a96ec5cf25b94dfe2dc937ea7c3190432385349e930a740148f4902b14f762f78ea0a7b709ac1c08266a7930a4c1668266a7430a7c133539586b64c960c19315871a09a2982c24927694bb62d58802a5bb124496cd3950a353ede14f82189f630a7c1f74fa989c211127d0c33f0ea53e4e1438f8386ba09a27bec2891aa6025c7a7c38302f24fb2799c0311e653d2610c8267074e0cec7874f3384320cec13583a71e273c4c1354f2f876204b4795c64b03b13c9614f8f171bd60eac0ec8267005a087410c830b1e1d3c5e32786510de93c4e1338f0f85920e041794f0d853a00a410c4f07874e09aa779c27904cd3b9e0148e6e9d6707ac0f480231d653b0e768818f1cf13ace0098eb29d73063c6ef4eb3847a018a74ec1eb03ca39ba734ce69081d39be14e80c09cd34d1c28c4e63888e01aa71bc56326a12c46112820d155b3acc4244a3183d607940f48b11146202845564e2f8dba1b7c1c58e058c461e626f5c29f04d5371632581d29027045c2198813113d37062d48dbf8c8e0fc26ddc7a30e651fc603e80410fce1fc26dcc3ab0c8a05fc0ea4d8f8d8a17542484d8d86024f4a3d7c0e100221ebc0498d87871a4fb26c2c0ef1b070b141334d81867e3bbc3a98725274935fe3958eee9afb16a428e858e9ac703cc2c1870b0a61221e1a488869a73232413a4d37823e055a690c64907661cc43d64d1f895a125a68dc5bb0696056a530cd1b00e601dc5304d1b96c601d45204d1785a603ba68ac5bb02ad1ac6358869099e700440d74cdd805e16242224cd9a866051266ac5bb0ea5334e55d8c4301f62d2209cc69703fd04d609a80090271324e2f7849899170a7c9fc4c89897a3ae2642c267075209a2636c6ff0de1319e30b861d0a65319604c8093059603b225fc693097e318e37f86de98931fdc9dc80ad1b02045a61bc247061a086a023c047262930d60238f2e834b011c0d24c27808e3b0a1afc04706bd200e02388028a4f011c2934c0d808e4f725efc04727c12f6602393e68d0f011c9e443f1808e1a1a179c04707e10bc617983dd05e12f362b0842c979709f41334bc7808e099c10c821d04fa0cec1f847c38f8610325d0c5bf19092e3e24e8b5b8986125a5acc34f04d52c8e2df938e8f7f1efc6104b1f82c22e8257dd41508192b2610f820295130fd497c4a678c7a0e949f44a199676042454a493f965e042c5444931927a1e7a48ccbaf1826057c6b4490581ea17cc0c248f396522f7c0b18bd891df0d9c13448ab87f24be244ec22b041921fe1fc92e280ab12442618055088921d65e78c5702162af2434c4471a951f8e97a8e248fbf0fd448a47db869e398a3e3c58906351efe6bc815f17851ef62c085348f771fdc05547b98aa210823d7c01110d1) (ReplayFast.packedGroup 6 0x14d2a90c4df271d547e15f86f892130afc27e89089c83169c72053c3896a126253bc33314ed4b6614f93b498474b642474761844e4f0a184c3090ec21d6c611430986123012a8ec1e503ce061c772551b83ce07940f48a7f0b36169c59d872716815466975842caa0b207ca1e95049ef7079421a84d917f61a847bd491f923e1d0a6b6c10927a529ee1d283a101761b9c67241fb9ada1ba467241bd8c7a07ea0cbc1bd09fa0afc44283d10326065c5d1946514f606cc0a241bd857e06f239fc2bf0b4e0cdc1be9519037b06f40dd81b707a22e8ca32873eaa330df430984fd057e169c19b88850cd206e40da943d14f6063c0b7551783ca30140f383a5073a02ec3948d2aaa2b51945d185a52a0d544e34081e50666221c5ea55118d020f9c4a4950f8f3a1c443a747278d020f9c393874eaa1b07940f3839507362fdca85c7290175540e19982bb006e0f4453b8ba32a0554263408eee8e531a043948eeeaa0f00e427d95058292540e0c780de94ef00dc15d8a770291540601a847ca9ff2374469856aa9fb07940f3816502c61d845a14bc383d6079452582bf180d2f060f281e7181205845cf4b1f83ca079c58f4a8b83d6079452584fd09e2301c3728bfe924307940f381e915160584552473f94f6063c0a2435383d6076c0f381e917362f0c5e08a43152e2efc1a983550f660cdc2d382bf1132248439f4c1f9782057c60f54fb82be184c61054f983ca079c0f48aaf02be2a5a705c1090652382c0e454f783ca079c3b3875b0f7d302e0f281e70eb22c7e58f8c0aa9eb092410d80690d820cf468a4ba19116223c97293391a962e8428c54978012110422284470ab2525a6c3c61b1b0d53ce3e68518a903538ca4054f183be078c0ee8a3b00ba2cca0b9c17329df186c0d654ed825a192e32581d49e0303ac78080eca9d7023ca2354e9868a1d4aa73c2cb01dd53962568498a9c7110c2808444a9c31c243c654df893213fc9c754dd89560deaa6dc015084153669ae880926120414a6bc16305b54fee22f93faa9ab22c424854d3881a223c99c94c2a9a319443d64d9588023652150c2a1052a0bca25dc019097505d600281750131533e17294cd83ee532e42982daa9930d3c134544f8d36513a6e0c45b2795319e27f870d18ce1c347508dc10a65531e20584851a9553162a488f4a98714fc28c412187fa0482493c6c50b9e1464493876ea6770fec99d54c18056030aa5fc2a507dd4e7e22e86950d7d4dce002809290d321a42114e7785ee4cba737c1eb03ca3b9a3e3c3e703ca0f640f4802f02621f1c0994e6d8f461bb26f2c53f1d21374610882dd1a5b0a3c5ac4ce180d601940098256982b0a7c3784beb87ce0f6418e4aab83ca07a4555810d18292dce0f281e9005a03c418b8130969f0c049974b0f83d607949b94a7394e63d7a584c68103d61a140f4806300d6005423a4aff83d6079415284df018d2b660f581e50056136c0614a7586d209a2539c5f11dad29a61f383e107d60f6471585f11c29290676b844d1bc928a6172897f9a5a0b6a418c2a501811f0e180821085ff07940f480f3106108b6152826a838f002c0cec70b0d21050634081eb03ce19ec0f48a69033a2904514814101f6155c539414183d606740f48a2903ce29047188011002e29a4002800307ce0f841f583d91bbe374473f8e7712fe1f0c17f814114e618342d08a7503d625740f48a2903ce29040ed81c719c20ccc1168375028a29de40c8cda94eb0eec1de89e999b2068a3e1c1eb03ca29340f38a41030a29dc0b08e708283000c1f38e3107c20f641f580171cee00446ef819d14d239fc3e18225273e08b40f581e5149a07a45148141000a25fc6e8895d03ce29040ed82ff14e61834670837503461ff41e881bf13d125fe0f581e5149a07a4514813314ea042c736419d9c6200444bf8ddf033a00dc1f083e7002e0fac1ec8e7714d2071c73f49e99cde38ea3e1c3e107ce0fac1ec8e77038f0fd40f581e70f823a1c986849d17d607ca0cece3112fe29a473f81e903ce2a340f28aa7033a057c57f8003038e0fd40f58261012e127474341c783d2079455381eb01822b6404f8e3a833b07a40f38a8d12fe29a40e3860d0339071e73f83f50f8506764bf81e903ce2a340ce882f0fba20b4465882928b627a42898e7103ca2a9c5348e7f07ea00142a386570cc22c240e383bf01b52c260f281e7030a17cc75185f11d121b142df81e9154e028497149e9800a079c0f28e3112fe39c40c1818503d22a9c5468a690d0219cc0f5867b0a9e2c2c306819d0ffa24e458785f713d2027c0508ad9161209842498096961f1d543bd8741161d27a60f2897f000607ac71d84df018525fe7188a6913d2000c002801700222d3c0f481e7151a25fc5b980ff0f852dce1f383e103d22dca670c7c1261a07ac0f38e8703ee12745f5c26d012d2d3e0f4897f1bda3bdc5a7834f0fa221ac3e087e50086087c1128f1504360bdc17282d696e70bac5724b4f83d2079455381e7151a060c57f815f1da927a67188011002e29a40028003169e2dcc6f6813f1d5a0b940f481e502620bdc1f383e105d627a46e14b7380060014718801700222d3c1fa81eb03ce00043e08e8711264c3424e840d012e03f413681f6969f0f9c0f581e503ce0fac0f48de7027e00dc753813117d62ccc5a782550426))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba40de93d1177d036e0f381e501b22cf40f58a4301b62ecc1be809f0dd62dd21bec0d903ce036c5d987bf042a182c5db81e52a3a183c48c865517360dc43d98197167a0e640f48a9703d6290c0ed8e0b171a1ca45f983370faa0f443ee883b01ba072401a803902162ea45dd84351641036e0f380d90f7e08543058bb703ca547430789190caa2e6c1b887b3032e2cf41cc81e9152e07ac52181db0142382c5c6872917e60cdc3ea87dd1176037406d8035007201bc5d48a1b1642120421484c886ab07940f380d9167a07ac5218193176602847308353854a031a10ac1e701b22e6c3df83710f66065c0f28b3d073207a454b81eb148654740ed82150eb602ec0c98bb3014218ec7058e41171a1ca45f941938eaa19cc1ec81e503ce54743df80d917361d6c05d87ad0e2226b434083e703260d4c3a98721274908560f380d917360dc43d981e5167a0e640f48a972a3a1a041f381db0f2624bc49d893d11320ca419b8b8d17e61ca405d863d2a1d065e0f380d91736079459e839903d22a5c0f58a432a3a1a040ed86650cba13dc27e84f112322efc5d986d10d9a1efc5b681930f2624ec44c833306520cdc5ab8b8d17e61ad47d04193aa3a07940f3875b03231b9405d40d9aa3a07ac0f2819129f2057c52b89c1032e08540c983bd06aa0e5ca868bf30b4e0df43df94fb0e8224d449b893b10321f741e181492a0a051c0c784f100da03621e1d51d0322057c0f281eb14ae53e40cb821503260ef41aa837d29f61efc3a089392a2a303c49b9431072e2f9c1ca8bf7006a00dc5ea949d0d3e1adc5fc8bbe86fb54740c894f902be065c10a81932a1a2fcc2d381e503ce0e6c05d839717ce0e545fb81eb14ae0dbc0ed86e7177e13f41be88f30db2304c03986110786242c5d188b711ca036c25284c70dd6305a1e1c1eb03ca295c1cec4fd2a3d0df627e807104ea217c4648ba31206037c37d8035006e1a7ca4e8bd4842b07ac0f2951d0322057c52b81e70f6e1ecc5df8c210d9a1b3c609809700e6373a0cbc1eb03ca54740c8815f14ae0ad415f8be7177e1b9c0f581e52a3a06440af8a57057e2efc0f382b911e61b4460980730d9e1efc3c483091aa638e20c9c1e52a3a06440af836f29f2076c0f383e10cf6064c32b859b0b4e169460d8bf3181e1c9ca8980bb113254443aa879929ed064e0f2951d0322057ca7c81e703260ca419b832f17ee2fcc5f88729017606543df94fb29ee1d0449c892f127a065c31a8c1b0e5654220cbc1eb03ca54740c8815f14ae076c47284fd0f3a2efc3888750832b1a041f0867b0f2253843cc419383d60794a8e819102be295c1b794f90d02076c0f386850faa22649e783d110ba22d4a18893b270e5194a8a8c0f032a540c0cb8215110a53ec30881930c1a24640a48c190d9a00d42088bbf08fe1a7c1744215aa3a06440af81e503d6295c1b786550df22efc10a87bf0f260c2437286e70f92305a10ac1eb03ca54740c8815f14ae0dbca7c81e70d9e1b344798c1300e209dc10a8af3094d065e0ed819106de4f3c0ca87d528621f740f581e52a3a057c52b81e701b601c403988f312321b44a8f8bbe832b07ac0f2951d0322057c52b836f03ce13dc27e8919177e1b4447980711a7106460f48b0307862fcc2d387b506fa06440f58a6f03ca30144fe951d03b6079c1f0867b032a35d439f82bf09fa065c6bc83a5037206d41d0839d0f3202ec21d8ce5170e1dcc01a8037007231846af86b1293906560f28c052a3a079c53d819483f71c249d2419587862fcc3da837d032207ac53781db03ce065444c81fb127632ec0388e31012e1b343df86130f2906560f48b0307862fcc2d387b5032207ac53781e5180a54740ed81e705720ad465d8ce5032a1b4437387bf1ad202ec309879509ee18f49f143c386fa06440f58a6f03d22c0ca8e868107ce076ca8b8dd30ea61a7c1748d7511b61acc630806b006e37fa1bec1e916060cdc5f98329170e27f43408d8083f706543df81eb14de0794602837d1aea1b446b484f700e60f0c3ee80db013e02840fd43c383d629bc0ca87bf06fa35d43688d6900e607a458183e707c220bc674952719f90df630987b3032207ac53781e916060794602951d0d020f9c0ed81e70e7e13f45f987532a2e1a7c5fc890b121a50c45d188991aee0ca46308b87110e1ca46af80bb0b4a18f446f4195832207ac53781e916061b3c36c8d751ad201cc3088195105e068c1be80f919f90df61f383e12a4d06560f58a6f09fa0afc64a4191aa3a07ac53781e916060f0c1e28379032a0dd40c8837d197633f46bc86cf1aea21c401b88ed18c121c60f58a6f09fa07a4581868101be21c45d185a712162fcc37d869f29d10ba615f84fd05d130760f381eb14862e6ca8e82b9057e2dac3678bbe91ff13f447f8bf8977f07940f38bbf02be30726bbc0370666037c0ca88988ea31a041f386ff0ea12fcea8e8bf31aed1efea8e81e503ce1efaa98c39b0f3933e634083e707c219ec07d80f905de154467c552f8ba23e0260fc28304c92fce0f281e7183d2e1ea8e81e503ce34ac5f98161170d36ce0f281e90006001409946d38da636caa95c6932a5554b636d87730dd954ae37f93a52a4a1dcc36d55298f465382a93c28305e9339e261887e94f307ac0f28c1714f2027c67355258dfe1bbaa91c70b0afe) (ReplayFast.packedGroup 6 0x79c598860703d6292c06c951d12420cdc3da81db01b602ec0a1816f09ee13f42788bfd180e2ffc36886cd0dd223cc58f8be306f21e4c1d1935482df547406881e503ce02ec0a1862f1662181c06c89210b4e1ed4340867307ce076c1f0867b07b207a447289390e822c7c3cc94e10f1a1c3467c816f020e0c742c7832082870f8433d87550f32302a06dc0d103ca079c598860703d6292c06c951d12420cdc2d387b503b6036c0a1869f0dfe23fc603414383ca079c59881eb14961a040ed86850232301c3728a8b0dce2ffc440866917c622e4a1e881f2a0a028c2659507006a10a423e8bfa8233076c48440db83ca5474068892101b219642e5862d0c562ffc60180db0dca301c0f281e7166207ac52583370b4e1a043428f7b2a3e242c48695152a0a54045fd40db83ca196434f80db0df61bfc60340db83ca18b45ff85cd03ce2cc430389b507c219ec48189f90e822c7c3cc86d30dd654aa06cc0d12a3a1a041f381eb03ca076c0f381e901b20584303816314962a946048119110e1d4c46d8bfb0d3e036c6038bc30b4a1edc5fc890b2a2a2394194862f2a162e1a08cc0d12a3a03640b081e502c62f44a8e80d101b2058c0f481e502c22a940f58a4b006e0aec60489b50d020f9c0f3874f0ea6036c08c80df00e201cc4798bfd0db24e9458f87210e4a1c8c3848309064204d4764411983ca07ac52583e70d021d4c06d869f03d22a9401b82bb0cf61ffc5d188191142242c41b86fb1802301c3598bfb0b4a509a06dc4fd09f6301c3598bfa81b30344a8e868107ce07ac0f381190ea6036406d8921147e050c0c984fd09f62e743598b92832707ac0f38a3f169a00dc15d819301b9050e0f581e7147e2d3401b82bb0666079459883e70d021d4c34f81db07c206cc0dc86ff173a1edc5fc82e912162434a328857028608dc0f682e705ea2de20c9c1eb03ce28fc5a6803705760794598863107ce1a043a9869f03b619ec0f487ff174650f4450890b0df62e74359806b172637342d284570cd2101430085571731036e1f3868101a21d4c34f80db0e2254740f281e702ca064c59381950dfe2cfa0cac1e503d2079ca8e80d102ca29fc0f58a3b006e0aec199898f03b61edc27e8bf91202242c486893d1746215c06f823726ba4c0c40487f3032a546c05d87672a610656a32833311ca05243018601263a07bc03f40d9aa3a034408c83e70d021d4c34f80d9110e06540f581e503b6079c4908a3f133a2cc45ce8b930c621edc27e8bf90b4a00e4485887911ca115c3018601111106561f3868101a21d4c34f951d03d607940ed81e703d2059451d898f14fe2cfc59987b709fa2fe42d28039121650c443c84570002224c0c988df0c063c6a0c9c0d12a3a07940f3862f0c5602ec3938b3a823307940f38bc102ca2d0206dc68107ce1d3a06cc68107ce079c06c88db173d0366068951d0d020f9c0f281e702ca236c5a040d1aa3a1a041f381eb03ce03645cd8a4301b60aec15f8b57177e034446d8bf281a3036406d951d03ce2e6c0f58a43057e2efc06882bb16ae0ad45ba83c903ca2cf40f48a9707b2169c08c8147020e04244528b8c8233036406d8c1d0f7e079c0f58a4305722daca8e8b9b057e2efc3688baf0c1e13dc1e283cf03ca2cf40ed8817103227e446e87930c76064c5d940d5836606eca30814681a3079c0f58a4305762d5c15a8b7505722dac0f48a9707ce0fac01a803901aa03445d486b704be097414682ab1c11036e0f380d9173654741a881e503ce547406c80db032a2cf40f58a43013e2dd40508bb30dd602ec3d881b7037606cc5cd839903d22a5c34083e703b6065c0fc8bf3023221ec49e950e83f3169c19b886e832f06dc0f380d903ca2cf40f58a43032a54740dd80db17360e640f48a97135a0f9c0ed83eb006a00dc01c8b571752065c5f987b5066e21ec49e82150f3e0d5405d41b781b60f8433d81b6832b036c1f0867b032a06de3aa8798832b079c06c8b9b03d22a5c0f58a431356065401a803716ae1f4442281b706da0dac5b581f3170629f40fc81591c8d06de0f481e701b22a5c06d81eb1486065401b8b5700722ea40cb8bf3066e1ed45cd81e5167a00d41cc89ad07ce076c1f583d1107608540db83558ee61ac49fa825e836f079c06c8b9b03ca2cf41cc81e9152e54741f381db07b202eca70863d0392382c08381b6842b0f8433d8798832f1a0444341958d020f9c0ca837d03ce07ac06c8a43032e079459e81e9152e0f9c1ec843b020e04240dbc31d171906560f381eb01b2290c0cb80dd0ff624f45d18b9b03ca2cf41cc81e9152e5474388819517e610ec084810b036e2e345dd879d0e6202ea0cac0db03ce03645cd81e5167a0e644d681db023208541e8836d06d62dac5c186d5032a1c84348421583ce03645cd89ad2a3a07943db87b11baa2efc05d8773037b1b1c348411983d2079c06c8a9706520cbc5c68b830e52065206dc19703ce03645cd951d03ca2cf41cc81eb14861efc10a86550c1e182c48c8bb706aa036c05d8789037a0f0c06e87fb077a24f408c43c383d2079c54b81eb148626ac01c8ba91d0e10447aa43bd83ce03645cd87bf06e21ecc0f28b3d073207a454b868107ce076c5d183d1066e0df63a78bf2837b03640f381e5167a07ac52180a11766027c5ba951d01b602ec1aa81971736)) (q (ReplayFast.packedGroup 6 0xbdca36833f05e6079c0f58e3b01221abe1368d5682eb1e8c7238175213616942ac83b928da0c3c1794285850a3e0a0bac3010ac6145c45f92e525be10cc10884c3051e1bd2072c5cd01ca12d46a9828902e903962d285630ab20024002827b0a261a2c85286f90e761cdc3d4947128fe04d40f4834b1a36053419082f30da61ab435782850706019c04c80e509660fc237cc2f728da0c3c369836917b20a149ed8099051e12741088c91081d1b4e134828505e64f6433d86b58bf602ea359c3570ba6066a358d2ed271d19a61ef8381070603563468499092e035404b46658bde4f0a32bc5af087918f624b938f093a16fc734462d918e526a309c5bf0c1f127424c460b893a181622384fc8b9b14fc84a427b84f60a5c13345a78ac6169628b88bf117a4b94980840f171e10ca27ec3f51d0d0c9e3d8832689ef078c48444f183c629da15cc1dd14cd01663088058832b0ae40ca44cb83c65282264c3f52605065e27f8196898f0fdc00044a7a9ce3612252cf33271110ee1498ef284b70fdc6d5425984b60f9412c442f88de53121e7c283289d0f2607987bc87870cf469b43bf9e9210ba1dec63f1af90eee0f28f2487731c249c643a38e1236ea1d0c29f0de90e661a488da86fb0ebc452416f805a05ba1b8c3b129d90d561c694ea86a316cca7442ff805e0bfa19bc69b295d0cce1dc94d086430d2c66a430987fa51ba174c5ad1afd0b9e2888d16857f1a6464442bb8696345215ac3ad28e50aae34e9392851b00b473e40898c42022210ac451081907e628280ea83731bfc35e41b783ea06d61729094832f19dc33e85010f71064e1eb83e5063106462b4843082df0c5c10e411987160d1406ec7990cea1d4a06dc6190f3103661c287790f31035628280ed01d600440078099004a2012068c501092d02ee0f281e72a3a034406a816302ca046405d80db01b2195432c862d166e03745a183710f2624dca1881e703d6079451d86e52a3e2cfa06ec1e503ce547408c80bb01a203540b28163132208543b986910daa09a206dc3e10cf61d543cc94fc81b307940f3951d023202ec06c80d101aa058c0f4816514fe169c0f58a3b0f6a076c0b783bb072e2cac0c880db16861e4c49c88e509fa1b9c59f40db81b21ed4a8e80d101aa058c0b281e503d2079c53f85a702de0eec08c80bb0322037443083bf03d628ec0ed80db166a06540c988f2832b01d413a419183ca079c4c883e10cf618143018b43166a1b4c3cc416f83ca079ca8e80d901a203540b181e902ca29fc2d381eb14761ed40b7890d032223cc1b682b901ba1974302860316862cd436686f9167d037649d81e503b6079c334879301ba2d0a0c8c1e703d6079451d81db032219a427b84fd166a1b4459f419183ca079c0ca416f81b2547406880d502c607940f481e702ca29fc19b81eb14761ed40ed819111e605bc0cac6050c062d0c36c8b3482df54740f381e501a203540b281db01b21ed40b181eb147607a453f8337032223cc2d3816f1686064e3678909167d06461b682b9113105be06c951d01a203540b181e503d2079c0b28a7f066e169c0f58a3b0f6a076c1b88793113224e415f82b911ca2cfc47984f70da22cd208cc0d92a3a034406a816303ca07a40f3816514fe0cdc2d381eb14761ed40ed87670c5e0e6c08c8b430c0a0dc43c989391276239444c84f709fa0ae459a8b3f0da223ca08cc0d507360344317876701b254740b181e503d2079c0b28a7f066e07ac51d87b503b604643018b350d9a1b6459f88f3057e0db47cb4119aa3a034406a816302ca03741cd862f0ece03640f281e903ce29fc2d387b503b6323a06ec1e703d6079451d84f709fa2cd43668b3e81b71b6413440d583d6079c068951d01b6058451f892107c219ec08c86050c0618042e08b1f17321e6406a803702de2d3206ad51d01a2046406d816103ce180c5ca8601173207ac51f80d5173a13f415f80d912420cdc2d380dd0366051c64a881a82df079c5ca899f133a07ac51f803902de2e4c74386b108221c347a040dd83d6079c51f84fd057e1a0433d80dd1746242c5fc86a10aae10445c9416f83d6079c51f86810d0a00d401c93a3172504660f581e701a2547406d8161147e03545ce863101b224842d387b50231050e3e880df90d60b6a06ac1eb03ce0344a8e80db02c228fc31880d912420cdc2d387b503ca076c0c980d5169a050c33488df11ca50f445a893903222d8415c80df172a1b340b78b1f16da1d6444280bb07421b9c5b841918326079c1f383e10d9e2c7c473941f16f1037e0f581e7147e1a0434282b900ea037c2538035007210145c986b708fd05be0c981e70da21b345b68793163d050e068951d01b605840f381eb147e036449083370f6a079427b84f1172a2e5c3688b610dca0ae405d83a5028605ba06ad51d01a205840c981eb03ce28fc31880d912420cdc2d387b503ca076c06a84f709e22e545cb86cd163e06543ac8190832b05840f381eb147e076c49086310326035427b8b950d9a2c7c3688b6d006e0aec0b78793036a24d440c81468327079c3028603163e1b345ca40d5806e0aec06a8669287a03720b7c1eb03ce28fc0ed865d09ee2e5436886cd16da2c7c44c893b0f25036e0f281eb149654740f380db17860ae415a88f317c61b445fe84f70dce05ba06dc0d103ca) (q (ReplayFast.packedGroup 6 0x7d26b4d31703e9357e979867900d934e622584fc96b7112c26384fd113e12745ad8d4a9a6f211443594cc9a2f112c44f88931a962e3c7754d1586022d0e1728b42980f09ec14f941307b2511206acc0701aa03c40028281290612cc57984b5013133f68648cf9249512ce00284b30932186c04c4c078d32301a67cc00917dd33561fb87d0980f3354603921299ab3354678c3f719d31f4462c4ce5844e07d266ac699180e44d265dc693252532563e88c9081ab1a6c28980d5011e03dc26f938f030208b206ac09d01a93246113884510a232260f986790ce1319e1088c65851e0fba630c2e5001222e262cc86b108a533a06ac6d301a93086a38836897ff089c5ff427b801209ec14f8c1d843a0cec10c47c98ac64dd446287c91765306629f83f700022224463849d050a530a603c69b180d305e08380f6980f12d424c8c070b7e304e1fb8c08980f12d424b84c3093216fc6038d930a3222fc9728d4b08961a4c88a4c07896a301c25a849709860fdc3e292e51a96112c607c69322ad302e3d186ee980f12642df8c069813000446394c2980f221ca614c0581e246fa600d0eb01e243ea5ffc301041d2ff687a80f1220d2fee186821c97ef041c9d84bf387ee2fc600087d5913e231c3ea4bef9d3a0efa5cdc84710da5332438c44b1ff912be6dc80c882fb086410e833b04bd05de29f8887298616fc24c849d081e224c072c84710e1023e072817d011e12bc864408f800a126424b808f0a0a03b463283df02ee2e6a5f4c31704351ebe9888da5261a4c24a67408f800a2fbc04a8093071a023a0bec7af17d203845f7817d2a411a0e172868282fb0024249817d01852fbe002849902ee024a5f4c69901ca4322238c47129b51ebe3d780e50d321ebc8644bc18002536446385188f5f12d4070800509322f043d74be78462206e3e8881a97c7158c1fb8804975312745d44b91889a14fc5c84bd58b5e05525e8c44d1a952f0e2e894f29783186c0494bbf827e114410a93f700852ece2b184329753111c2104ba38a7e44fa5d0c26d16570a9413348958ac6112c5cc8b2b112a127474a463d8a7e18f25cfc7cd29192e7629f844b172310345c88b998ac610c2047d3ed011e2e625cdd3ed010a2e6630d849882a7054c0ab85b900cd2e5e04880950c4a4fb25cac641274d2e4e2ac941a971b16042214b87a71e125c31f86170bf52de6004800508d201a25bac1e703d602425b8c7eb10892db624b86410bf52d861238216870f0e1ca054b4da91a11349a34b4385b23524433826d25be3b8c13347358d161cd259fd32d0a2d2cdea11840e96670fd4000889f1126531c48a4b31889a13f2595c499092e16fc261851b269e10b2590ce6111f90a6e14d821c84f70024a09829f04f608741358b1f874e0bca1b2c21d06ca0862480c009053e2402072cc8b01c92c0e1d38b0295171a2c5454b0387524e22579c38327d929f63bd8a7c951715bca4c853094fb0e143cc4a7ba71e537c6df4a77805a0c2c9f4821a94df0ea410e4a6785b204340814a57855208741d986f494971e8c3c24a3f8046086a50dc245043527f634586ed0d8e1e124fcc893081927066788be902162b824dac64503a526b6349868b0cda1ea44d5c73b1f421cca4cfc99f17de0424575499f821e0434551490b8a62242c29a491989a61c04378490d858a03b2485c6150aad242610f82f7042d240e0fa867f8cfe210a0c6c18d01312406135826704320874123946d1e1d23fe2268dda91fb0a7c25248f38dd21b82476d3db05e5236e08d800e9177103c30985188e6b1e8c39a48b9908a21ac45bc1f5114b087c9a982d8910f22f4463930d10e321b4a6741758b1205d466e486f89b2517a430c29f02dd215e226840c907700bc23285770885206e42281f4902f185430e8498900b0004463891a8fff354c9fc87fb869e31623f6c5cd21b91aae23286ab07e2190c37642858b7e1262072c0e505091f763f688fc8fab10cc3e4c4c31be50a1685e828521cd1efe225840d17223e923ded3af08191ed6133828f04191d061128e25041a19e61368678850b354c9fc834f051e4c6a0dbc5ef1926319c9c740e581ca1d0485787b521ae42f434983f504f64fe415190d121c6089c3de8e61050a43a40db86c5107d1ef62bf90dc8f7318541f847b58d264fe4144828f0546173413d83f521ae42f48688e6121c61ee43de828511221ed487447b98ab21ee433847bd84f6103c206849d088e110c21e8003004a134c07680948f734d3428b47b58d8a1a22142c3b9050a51dc1d14793804a11a422147918012316a3acc26d29920b5a38ac2d9044a1c5443247518b12155601784428aa7155433a85528e83039434990bd21ae42bc871822708961d0414793f88e830fd49be820d10a24dd444894c68e7f0c046e8472b890e53ca394c2f70ab20ee2334c5cf0d8a4cea072c0e50cd11c9e48a83010fae4c2c37ccd2d042119a606a866521b9039607285cd0cd1035613d84b51aa64ef49fc93c3051203541d4818106d21ba41c286e08cd31be42df8669271d1be628c88bd2602103c24e84970cd3136486840e581ca19a4369cd53277a4fe414486e9296d19a613d80d5896a354c9fc93c3051219a406a83a902f20da22d2cba1081905d6375873a81cb42f407285cd050a1e8c002827b02ea16942ac83b9278a) (ReplayFast.packedGroup 6 0xfd4981939126ba20443e0930d0f8a06cc9968dbf271a09ec9aa82e105c6044c0ef860d0a8e233c21c881f014e36440f98149043e08bc0888a6705fa39ec1e840a784da01c4133828f014d299e004821b04320bdc53353d9888a15fc931535587ea4d7440881b3265a36fc9c6827b05c6044c3068547034620cc46741138b2a16840894c1787ea023c3e8913f18c2495a271cc170e7d135627184d507e124069348f8f11f91cfe39f9355265a24047999106a6ab4cb439f80f512023ccc8a8473f8e7e473c99680f524d11cfe9aa910707ea1cfa9aac0f5265a0fd43e88c6122a14cb634d935527b2481c047921f222e4cb47795355a7d214fc9fb8f330a7e4f64047935524ad4fde349808f26aa4aba9f4d3d907ea449c64a8c0ea7c718642fc535587ea4d52603cc0705b94f6634d840527b2365c1fa808f26aa487a9ecd3d907ea00043e8808f268e318489f53d98a7e023c5d193d19d3223f2393c3f50e4d4f161fa8ce88b0b16147d453b18bea1262644c22719114ebe33c81f2a74709b4147887ca7272144107538d87ea06cc9ae8889104a127424c84970b7e130c0b6936b9a5a01b29b1c53f1be70fd46f9535580024d1a9a9c3f511114d3e0b6934d821e0b72624c82502d9299e1478c489267002411682a509ca05ec064480d9266103c449880d10da299a3fdc7fb04cd4d1e0048f60a67715d423384428d632b6435844db89b62b64a2f40d5a8be03542524f61918e224c7b0532d8a7e002444888c51ec33d84206531b9aae3d6c02c531989b218f2976d38f25da125a325c00909ca08b444b82a501920eac32552ed892650d4976941a8d63524c26d94350d62506a98bc69923b13c6e3e68f1aa62b131426394d4982f057460b530f8a7e4522985c30123571f447644cf186c609aa047ccf1011e3a1e34d8e869f070a947c150fba2da03c48da50e9a2e203c48dc4cf199e2023c87450ed916a237a875d0ed01e6448a874c699226942960ae80f69f07002413580c9069e4daa7bdc4890a3532ee34c8cba9e4b21ac16e834f1bd53c6e2b1891a9cfb448c07a90fc9c8309247864bf782ba2fda6c2c3f7098a01b26c0c69b1b0134de95b80f523d133f68df869723e92e6691280f52371240672080f5120127e62258b98911f1a6c88b408f811e2ccc73e47bd9a6e03cc34d91768e7f1f44630408f811e1a6c9148d850e7e27e404792b901e6467c67e8f3324c11cfe4fc83f70a7e1cfc73e844b081a223c44893390d12530c24487bc9cfb1a4c34d89f907ee33a491b473f93f2023c6c2844b0d361cfc9144d85811e36126e8c69b1ba1390634992c893f327e46078b3388962cca6e8c693244d361634992bc99fb335463049f9811e45223acc84510d61d640fb473f8a7e03944fc45a58fae21b46e8408f9b0a169439f8e411e36023c73e80f51d2a063c34e80f31e4a0fdc3e8827b1de633f2720cf7b0b4a0fdc3e88d8501e603d439f808f1e4a3a5482d818f04f63bcc7204f7b9b0a1cfc34c910c9edb0d3c1164d858d3636127a4c21f1b1936165ad873f1b031a4c91b427b83664d740d58825069e05a413585bf04f519960d986649a6f1a6c91845a58b4a1cfc69b8d79a4621a749464d378b4a1cfc6c047f58fea01fa39fcd3701e61cfc6c24d378b4a35e239fc6990e7e0fdc3e88d3705ca44d27a2c4c31e893cce5ff822710924c346ba49018d2647d239fc3f70e7e000468b473f9e6633c41fb87d110a221ac39f89009e670fdc67491569e4b464c34e91769e37445c34e91349d2b46fc34e91d89cfb41cc34e905a9b5718940d44b9f87ee2e7a2d2c5a50d2a1a5c6d592130b4a36ac34a86971b2e39f20d3c1a707064c522d2c69b0b4a3a5224dc22d054a137c24d4ef386023b26428886b1ba13a566d58e878d32484a2d2c69b0b4939f61fb8df29c1714fc8ab45a5880a36ac705844b1b2e1692720d0af19f2481a705c3f7222a14fc6f9c889000212744638f6d0931375698782da9ba70b948224dab8d261a641fb87d11b55373e8ab81772525373617b8d589b5731648ab8b5b2269240674c8901224d0efe7ce926f077e438a5f9c56317e5023e34c808e990b4c6416c4c0782da209c43548138bde4e3a259c569060a204a13dd38f01ab0a3c261806c811f301c06a808f190a0a0413384b301ea520c579827b122e032c14790c901e603d48ec91931b56492a6dfcd5f0366130c98192f3271e208c13685bf04d20d3c0b64dbba62e35d2603c0d5180e023a6d5c1b30602364e053884d042132161408267096603d4a418af3122e0b146428697000a33e407080b7271e17bc1b483dd070e09740fe4c078502520c133828f069e1a5c13d80f3180e4d8c1808b5b2355301e5ad926e811f023c06a46658ad2045a047c08f04da03cc1fb827b0cca301c1a7826b051e364c108830105aa4bcc8bb4d9399aa2142603c3f7011e09b413d866501e6301c6c98d7d060208248bb8d7519aa21126bec2dd192f33544354c07a1ea335418094028ccb481c64b912684f703d43328c06811f0fdc07a80f3000a2dd413d8267051e0a9404784b304d22bcc04880cb1afa0d3c6c9d363060245dc6c2ccf121e935f68e7918503661f143fb80a681ab35f406a928c9afb35f406a8d81a4621a5c5ad92c89aff0d3c9854d7d81aa35e667891509aef17d49c74d7585ca)))) (q (q (ReplayFast.packedGroup 6 0x4d8ca3b86c5262151de359921894eb512c1418a74a8cb3b5ca2591b6a893174c953541f8c864ebe37f86eca6e3144c11e4c89a5be4c3464450a58a7e0fd44638893122a530c243840e9f2b0a1c1ad82689eeb0b3c0764e7d8ba2231c4588f75092108f673e93c504792c861818b428ff709b43acc7fb04d1138e37f86be847b138c053823d0eb22c847ca44e39cfa138c3ac90a524d143ae3628914a14b0024357cd59053e0bdc357826689c7029c3ac937109c6029c3ac94e926e13bb625a86e29cfb3bb48758107214a39f29b8cf1f2896480a7cad2331f2a512a73ec75926e239f28d5c22725fd43ae3ac823d28ca0fd49d791ab21d54ebe3ac93719d1623f28f6c2e51b852fae8d080f123d91d663ac8bea8df31be498947cd8f9a145a97fd3af26260d3c134826b04da0a3c0f9937125fd4ebe433886525be4c349d792fe9ddb2c847764beb9dda2c845f54eed847a4572460c6c511812fae776947717d64f66a7592069ddb449c5f5cbeb1dd94f462b2830526ba230c4089309022e05949934beb847a2faa776d3d129d608f49ec94af1dda507ca244eed8a7e002477654499df623f29ecd4af111d43e6a2490f8a68f0fd4395888896430c0c5904eed8ba2530c45e9301081a111c9a38442822b04fc08a4ebf8ef21b8a69bd1c901e24602460c689118a23025f5c10717d52e6600480051d7d29d61ec83e114e9230648d85d11dd908f69ec823c8f5f0b9445b423d9182041ca6280f702ba029ca7094eb0f5e2e6417294ed24ba0c0479982d91a6e21949868d75043e089411e9020a9db53843d78f7711f91ebea7080a7001a1ebc36286910e124b423d7d4eb29c253141fa87af246153ae0538235800a08d2a74c283274153863ac94c4a9b70b9416c886d27ed53662509058897f0a2425f4235a8960a0c1f083e7046953568188dff1f3152be00494aea46b48943629234a9a7186436d54cd836605b2021c10d008513261fa84c926ba230c9a7c82326124d3aa62ca8927b2029c00686910e1252d68af86c522912306a6694c519ba130ca5a88c1014e0034348870925a213648a882e5173622c46c792b8a99b531407894b523e153168d294b59182029c00686910e1252d4a628cdd098653342e986b309b24524a68c6c510fd5336004947322bd531685294b4a96f23442b654b591820024a398bfca95f0b9445b93f68d670b9429f86b29ddb15646738444918323040538f8f289648c2460d4af0ea2111c66e84c3014e0034348870909b23bb4a5a83570ba652dc29f94c30d66230416f8823115a4d0c6c7907f066e48a2a5bc0a7222e3a64a2554b5814e3ed4a25923e9ddb03c40538eed296e52d48748edb289552de07880a7180239c4a254eed814e470c776944aa96b14fc2e794d2a8970014141944aa95f03dc8bb80a7000a0a0c134820528820d6c1774c5d8a32317446346b587b219ec1f083690d69305e00480f1182d52861779497850608122f1c4b10bc61262a49c5d124c9522e89586c52241521e4488214a90700349d4547f8a7e22eaa3bc00928e703949fb467f8cfe35d2a37c357264d51968a980f321ed4d1e004934717d5517e0d9944fa8464d728d5c30323552fae00488fd17d63562a24c0f1221151162e98357189306cc624935c916f21b44238009116d50f64a28863052150ae40f8948a84f145c4628ec8a847204408b40d781ae522c10a541f89b2507a06bc0a7000a035a8f4d19d01e247a25dfc369017502f675980bc81af04fc5df80d7020516662cc8948a83f14fca4b540b898633729fbc53f1ec12de69d4923c847b11a411e8b78a7d3175424753d980121364220860b092d08f615d86c0817b50ac9e6823d017a086c10182c1075e52d4179538d89ca52a29aac23f1f6d2b26564820e9f333e6411f8203290e0802023d4b5008d35fe0048d59053e0bdc6bf826a8a8f51241408b74894b3a7414e84a4824f049c2a34e7b86063b2260bcc1702de39ec66e864f27094d1e0948d588f7b111ca08473f84da098a089c30125f5029e04780a70f7a44fa053c0a701e21ef404791e5014e03cc39f82e50f7a023c9a3853f02ee3164443880b29864c742e8811320ed1cfe34d87bd0e7d4d1e04787bd2551029e04780a70f7a465a996c3f5178539ee66e8c17017e05ba602c68b0b121cda447cc0522ed1ef63de888f181e0fd464a8dbfa7a2449a093c009024d223e3de888e822700146a98289069e0b6c435880b11220414089840e94370c2c50d47bd8f7a1d663ac8d5f87ea00023dec0a707ea33a43de4c17862e162460b875099f30d3c16e412789ca0a9444b81270191305e10d937f02691d6629f9346814f1a6c3ac8a670d36029c78588fd240d2c861fa91aa94cf0fd498549338602370a467c30129791e4622884fc8eb3029c39fc08f243d192e14782f72711151e499864a89c73bfc47e4439827e040a17ec45127cd029e053830107ea1f44648875905ca303a170c2e5227d029e39f84e3182e029c0ae810705c2192c85e42e18e7e138c60b80a719f22c8213dc2311ae906362bf83b8822712740c640a787ea1f4400480a705ca31846df92f31abe1d6413684c3060a044c9ec40a787ea1f0498687c50366303c0539149022609b40f9821f14ce449a089c3f526ba20940d9826904ce0d3c147816d00da120c2448790814f) (ReplayFast.packedGroup 6 0x49cca2290bc8993136c44383f5116e132226dc4db117f092496c48bd80522fba45dc5cd1be522de78d902517224522393cb8f0815136e264888707ea3c6c2b1935d1186204493083010e4e136a443cbf30991129601884a482b300a40ac4679a77222fc28d45c7844a219c43292df261a082c33c8e24899313241fa85c727a20fd4961884b978614fc8ae45c787ea4f442e347c98fa221444358e0f1a5a4c9a2e3d36322b910963878424899313242e383ff03f5171e2e387bf87ea2e8c5e1476d87ea230449d932c8993171c1fa8bc3127617441ab84c88b8f171c3b687bf10961a7c6e887c890970fd4425803110e700049fb914890970fd4930830110e6009481294b1119e21141a7884b1c4921ce9878f6110da0b64406c2e522911f261ff93a882073c3414e81031e251efe2e3876d25451ebe18c833b0d851db6349876588024ea22e3c5c7258a4ad426c851302ba125c5c3849d0e3b181421e45c786ae174c26444db87ea233a198c28304d21b7c36e84b101b109be0d98301180d05de01584da81a71d9438e876d0e3a14fc13785c70eca05dc069833123d21efc5f5426f8e3a029c19880d302ee1d942e3853f0eda00245f585610a2e231c1378d370f5e4d54874426f8ac2145c463886d000a09bc97e82e521d11db626390a48b4b002400285a5173105dea7581768ed31bfc35d417781a60cc444781770e3b034c1988bfc8b83092435f45a59f3208fc14683e12681034ea7585a50b8214fc06986b38ac21acc28b40d381a61da4053800d16f117062e0851302ba03dc06993710ed23be48ff8f9329d917061fa85a50a7e17045e180d30eda029c006871d0ed24ea491547698b4a14fc1fa88ba8b83169429f83f517861c742d2853f06624dc47ad8f5724320b945cd88c71126530c28b840f081a17242e084f30b2e220446f88d1114615b497f91ab044a115238ed3630b4b1694a79871d0ac21da400491490ba2246c54488bf117a4b9498087c9101a0a7c135821d069e39da406d12508963bac2428bcc8f9353cc38e85610ed216948a4891b117e4b944888da7224e3f6c72090948b4b1c7418194f30ac21da42d288c712364522137c56104dd1df69c7877d0dd91ece9d491188ed353cc38e856107ea2fc20acce9d053a0564786826706c6091c787471d81a6029c00685a7a75245721f1c26d07c50cc63b287b307ea1d9454487df2292171c3b2856317ee034c3aa85a7112a1f2429c886b1226457418293270e3e1c7416c839b06621d0c1b587688fbf158c3af848911851dae2d2889e8ecb4dc4053876b278a53ca393c165022d171e06980a7290509be2e38517117e231c96f886d0e4e4bf206bc87306b1034e9b880d301ae09bc3b290f907ea000460c90a5234603c48f74765a3ce03c48cd426f84de1d943d9c53f173d1da6a1c83588163112c11380b08ecb035c8af426f81ae4dc413792231ee6029ca25426fa6e2035c137472785be0b5456445c78ac22cfc989455da36e03c48b740d78aba171c06b87270a7e034c053876501e219a453a90e88ecb035c393853f01a6029c33490e91d6a512a2e3c72705ca0fd45cd88c70fbe530c3b481428abb157460c87268abb035c39380d326e2029c3b285c702ee15723b2d371014e173ca6188870ab9171e8ca80f123bd1576a3280f122de3ac4a2542a78b521cda081c313054e087206bc72701ae040c29f8b91291a231c45e9301081a111c0728b9d020e029c004800527b2157405e94d48abb48dca7a8ffe82071c9c29f80d7291a231477940d78e4e034c3b281030eca157429f9371014e00240029257243e035c05e901e8abb4dc40538009000a4abc92b921f1ed63e62081c53f26e20b9440687b3116e318446388930f2a202ca618517081a041408185cf0b8e1574279810d26351ece172853f26e22e6c46387952986173c92847658eca4dc4053876b846a487a3b2c30107ea47b23b1c7b10f661daa393c0d317fa53cc2b187270eca2c8c182876317812c8e00494f7053e504c1358e9f06c22f1a3b2c0091ab20a7ca0983131d322f1a393d12729e62c8c39347638ec622fc463890f10da1c7c3b282dc96470c042b185a5113e231c5d9851b09862c8ca5a4bc187ea35fa3b1c5650a361da43b1945705b924e62b085168edb1584181942681a71db449c80d302ba029c6af8bc1214a29d49164bc181a605740538a75223524e6069936322bd1db6069876d127224ee29f915e92730fd45e1914d11770b945e047ed880e10ac245476d81a61db444988c728fe457a3cac893118e22ea3b6c86d108e533c8af426fa2864dc41728b9b118e224c852947f254d034e069815d29ed0726a2d81c881a751dc06985d302ba029c609826e8d67131c463426f94ea445a069c35728ee174c0ae80a7001a144c1fa86b3224e1a4454486c522923a6c74b826f208a37cca5888c30f8214ec29c884510d624ac6488ec90abe1fbc16d915705f20bec17194e10dfe034c3f6426f9dda354c9e1861901b1034e069876d064e088413781f281a71e3c3ca86dd0db624e449d826d093a239444c80d300f93bb61448eeca9ef0024a09829f04d6531410e54ed853e0024a765477a8ee53ce9b8913ea9db0c445e354e1854a08b49ed8c212a4953161d38368a95f0c142b2945ea8ef174ca61933902ba4dc405383f514ea)) (q (ReplayFast.packedGroup 6 0x216c0f788551c8a364c119404b8136078c02281dd03c2287c0ed81df14fe51b41358d5304d2012c19f833906762a740ee81e115462acc0ef8a7f0cc6197c1e5811f156a239c49a93c10e861a8c3738ab0823f0e3408dc627035d026e0f1804503ba078450f81db03be29fca368aa5156e354c134804b071a0cfc19c833b15662a8c54e811b17d607740f0809a823707840ef81dd14fe0e34552865f078e0f043aa811b156a1e2447394ef125e057406b411b83c2077c0ee8a7f071a199c1e683c70782189c36781ad1562057435186fb0cf20d6204dcab50eb63eca042c5d102d101461658d82809709ac13482c5071a0bca022c33d008a0ec41e1811f0cda076418c81030639011619e81df03ba01142da81570042046c0258eed00a22644007405d8a222f0202dc42b1ec50146310805b035206bc1c1932480973ac40448621280e33ca022c09b03c607740228005002a00440288eb114a6069c026852f295605e4992404583be078c0ee804b14a62ce44dd804500ba0cf4007811b02ae19d433e81a9035e4fbc1e983df071a098c18c829d01d501760ee804b03c6294c0ef8b39067a016e071808317b209a2025c04b0136186c02684030326026c02e804b0c36013415d833d03be078c0ee811b02ae19d4042805b06fa28ec5798bcd27d902160ab86750012054c12882f1010a1c1c33a8af3010609a2383c1df03ba53c459a84071e9502160ef81dd010a021c5938b2d165207bc784461b867a0ff475a405d8096026c19e805d0576013446d93ca8577100c07a8193801e14c41ed80210e160c7a02ec04b03be078c0ee8707009a100c30d8a3b29e2016c02e8b2703264bbc08d82bb16821a9c3608f9a8327078c0ee81df0c3628ec02d804500961c1c19e88ed12a6046c0ab867d01d60b1410c819292a7078c0ee81df14760114201804b0136254c298852f10961c2c9d593e51dde190c59d48ed80b60cf433a867702ae03ac6b183d7058a4ed418d461b81360cf40d486750c36055c08d852e8e0f4f2c21384471b5653c2026cf8d1e9614fc74b404b81361a2c5a285310d1a0cf40ed81e303ba003c0128021009a012c02282bb14a629545268a59148a1a9c75d86950d861c1c528842b1eba3a0429f8f348e0f1ba4383946d11d93aee7b18ebb0ac63e1a5a2c09b067a002408d808f02ae16e42218f689677077c0ee8b3b29e22ce45a08b35168a101c3898f50810b0214a238f950351254e0ef81e303ba3c6c0078991010a254a78dc84b03be0774776850b09821894311899125de20ac5e086dc9ddb078c0ee8953001d236e0f181dd00ba0184026895311b53ad69e5805d00c2013446dc8db02a50e261c481ae9d6307840ef81e303ba29fc0288a3a9d3b112c5564e9b90ba09d258fc339163d39de1fd87d09c834d343db4e2f8e0638ba6ecc90f25be4b942b083031bb23e92154c2a906210bf676c822b281a0bf24e0c127001d267e4cf89c09be7185432183f090b3089442c81f484870a6412182169aff535c28c432385460c8a69bcd370ba2174c9444d37a52217549414d2d98c2470c8dd85cf237131869db85d50ba6489261ad3c90ddd306601681309827006ca424bfd97fa49b48e585d524b92ff65fe85d30b9e47225fed49323a12e6e40b8b9a97f700bc4374679a86221da08bc5650cf2045a5fbd24b17e7449c29f926897df0d0c0984bc786d62f1a5f5c6270f312f361c68264978f0cb443d4bc185a603aa163c3af058e0bca5d9c5b70e951da6349876897471a4c37f87d38dbe1b6c1c787d2973b0e8c9d483b9067e1a543a94b9b8b5229ea5ccc44f11e12e4630a85a90c7e0fc25c3c4a1091d2de632083f0967f4f2c21185a928592b261aa8182864f18d419342358d3608d2461c3f900011ede1fd88c289ef1edc27b4aad87ee23c215cc7b10571286e0178c3493f310049ab40bd804602f2492c021143506e634981b89177005449246578b72195a2e3c2250b8e0b741a7826b04d20a3c1368aad0415221e232880290e706c40c5484b8802003a264c0d507ea132497589f889931efc06a84c907ea3c6c4398b9e8f7f2fcc06a46b189ba4e3a26dc6f5094b51ec3774323852e0bca06ac0d509b61efc45d84a515920fd442586b1069e00c40ae81070a26354c14f8d590432099460f82f7043e0cec136831d07664c1c1d086cf09c21e242fc86750b1e09c422388871aae0c8c250904496474f8c3c34ac990961efc45d83ff27520fd4358834f053e1e8c1328a758d961bba45dc7bf109600c43b648738a7e451a425c7bf00621f261fa88728f7f0fd445d87bf0f924f4493847c987ea1f2442547bf87ea22ec3588357069e0ffc53a8001118e49cc38487bf0d2129d61fa86b1069e09ac460c28f022522ee53392608f7f1c240ae85130f461e343c385bf0c32146c2fc855913591ac62e8880526064d3c9ae44db81aa1efc95140d589b623041fa86b1006200049fb8e9900620352358c6b1117524ee26c844092131144118943291832e8c6f94547853e09ac133834f04da0b7448481f2820700a414e8e9d17f6040a26dc4db14ce0fd49e893632251136e46084db1276151c46044db94ce230420083f502ee4ea426d493b89b2125c468c6c91cd923065339363223d22de26c84448a8f0fd40bb930b09b5005e00b8546910f42bca57923c89b7) (q (ReplayFast.packedGroup 6 0x3dac094818f122e38c2094c2e51e1604a462e85bf0ba21f647c0412987c20f9c177867b0d02154433981eb03ca079c1f581e90a7e03f47a68a1d14fe006c63481210d3a304c119820502522a5c2fc849315b22a440508e60825307a40f381e514fe00bc2e88165124214547c08261152a212c094821c82870f841f382ef0cf61a042a883fb03d607940f383eb03d21d5c29f8f4d1ed622ec6ff875b150e28f459680370072334c5bd845d0466097c634878302ca050a3c1c67303ce19ec5c185f909262e4c3db475b8ce607ac0f281e70cf607a407d818f154638c40b0881d0bf22bb23abc1e503ce2dfc5f6816102be066a35ac6730d691d0e04793a888ef0fd41fc8f3e809f1a04342804f08ed1c1e38493f48df737d409f8e888d871b0c14a8f368d870a547a3844f1bd91a8e2238aac8cf30084032466399c629940508be08cb707ac0f284e52981188e1f383e1000a4d0230dc1b303ca2aac5fa45d983d6079c9b9451183d607943fc8a78890711446ff443f898a352a204c67303ca079c33d818503060d9c2fb43c387f60fe47bb4273805a1a0433981e503d20ffc0068403183204cc18b858a811b023420083fd0705023601683c303d207940998c1905ee09cc3ab86d103d63b9c136849d0ce61a1404684ad07a60bfc2748c1487a70f9c1f083eb07b238ac72d8f7707f2353a1e6c3f707f23d62046c3710d0a19ec7a084c105fe02341fb8f3684e715643ab86d70d22144c1fd81eb03ca3b9c136849d03ce02341e68273030a390c6a78e14811b0dc4136849d095a212c727808d1a9e387a1e6c15d0a2619cc33d85f901760d3ca97932e878703cc1b8826d078612b41e98f771d160fe417287d107990f4e1b881eb03ca3b9c07983c304da0fec24e92f305ca38ec6a784bd1c190f364358845005a22940f843c384da39fc7a082e507f64bca1b8c37104da12741e183cb87ea07ac0f484fd0f82111c9868d8900d50f0e1418f0a871b095c5844371871a0a0c136837109260a2436b86d11bfe0fd424e83cb078652c44228d9103e6087c1e686050d7d0f367168d4f1cb90f0e1fa81eb03ca3b9c97983c305ca39e21e5c3e703d607941f083eb07b2385c6a78e471dce030c01380c71de2230475343c785be25fa1e1c3f50fc50f062b187b6871b10141c1c6850cf64f521b8cdff093a4e3c26c837086fb06d47234371898637f47b543558e12292a195c23104563bc2160c49d09f90aee018893a852b52e46fd844d1ec909d62df834f017509ce33981e503ce19ec2fc85f70f06060a02ac8c5115e002402a42638d8a1022128c02f283908de164825c8467117c22e825c83b716d40aa41d58c3a15420d7c5b71ddd069e2d985308327085c10e802304bd05ee2d785b50a6105e623a847d002a167a0b9c2cf01dd055e34b942482a70ec409b81d2825b07540eb8027026d04963ba87ac823f008409840e389fe130431186dc8137026c8ef9449253d026e04d92ad0baa478204dc5d10b9e479a041c88311ae176202dc69b040101464dd800e809726dc00740498d3a0802022c049076201140ed804b1aa609ac13482c1050e0bcc19f833b00a2016c041817303c2078c5198355035e28ac24c866b03b202fc51684831efd020e02281e103c601241d8804b1aa609ac13482870582076c179833b067e014402d8173004204940968063002a0224297804d145d016e059882b0cee06ba028c2c1076207840ef81e3143a02cc41588010cde016c01081d88097012402281e103be078c02582890106014450e408382e2069a028c0490762012c13e81db050e0bcc19d833f04c201141e683c10cb607840ef8971150a2a64540805106e2026c04e801f016a020c007812503aa0da43288755153650f43cf408383be07845488a950cce198c1e5803500a62a34353842b08aa21e448f405183be078402483b1009609f40ed828705e60cec0228a81067e2a6458f8a8712e20a24141817b00a2014c54686a701061a4c36040839e060b94747405b83be078454c8a81151a1a9c797805d03f22a543618a91087e016a028c00f25de0084415866f03b1012e02483b1008a0f341e583c703c2077c0ed803504ce012c02880b3010625c4541809b02f63e5458f82f3150e0cfc19d8a99150207bc139885b10aa08dc3538a8d00a60caa04dc3b103a2075c01081250cde3cec007408381660ec40b8838317b207440eb833f06760084092866b0cde3c0467981b9293e003a028c0450cbe0f341e583c703c2077c0ed81e3006a2874511817107062f6458f833f0676289c51b8a2103de09cc42d885d10aa24dc11b88e70d4628e451a86270d9a33cc04a81ac809707840ef81e3058a0a5450e817103ae19ac5794049808a07840f181dd143e012c028808303c201140ef81dd14fe0e0c0f18a1f03b62f6458f833f06762a8c5598a9d00922a7c13082831e12026c3538227154e20047868f26813707840ee8ab31546198c32f83cb01362ad44738a6d0e85026e0f081df03ba29fc31381ad07de1e62024c1e103be077453f838303c6287c4ba865f079a0f2c1e3803503de09cc42d885d10aa24dc11b88e70d4e2ad4553862700a601249f781ac8107078402281df03ba29fc1c181e3143e0f341e583c703b60bdc01a806f01c2038c04193f917b22c7c54f828f06762a8c19b8275153a) (ReplayFast.packedGroup 6 0x23b615287a304ce29d49d448d783d60794773808d07ce0f6418c48a59ed607ac0f28ee719aa214443588a511ae239e18083051e59236e261875e91af3db416e48a583d60794773808d1d8a3aa437c81eb03ca3b9c43cc08d1d8a0c0c754485d811a3a942b48ee8906307ac0f2883090b7503c1074855844a07d2400c21126b610c23ecc3f725d208323e3c1eb03ce0044049475b9c72173c71441fd87ce0fac10281fd0d2e0972365ced70d873a0c0c78e2286571b0c1958f228d8708941158f048cf3381c9d2844f1f4d198e0f581e50cc5188e3db8e5a8aaf027c0518c1085ff2d7454180fd16cd04be9a188232605047e172931c811b023417f8f6b07ce1a14340811f011a0bfc09784750aae19e4311802d0d860fdc0f283d903d21b2c2ac813505ee0c6c6b185370fa200044288893081a3c547a38ed91bd91b2e3428681023e023417f812f08ea155c33c86c30ff1188e3428681023e023417f812f08ea155c33c86c301e6188a33cc1eb03d219e2311c1e503d22004099455783d607943e38ee703ca07a404680f3000604c417b85571b66156408f82ff025e0fdc36585f10c461b0c56e462387ee188a365c08d05fe19cc34284e903ca07a407980030262155c6d985290f8e04bc08f875b0d862c2410986cb04cd1d6e3e3808d05fe19cc34284e90aae36cc2948681023e04bc23a867b028201bc260875b0d97100c34886cb18291d6e0f581e714c22e945388071197d04be04680f3025e1f1c0f281e9000604c417b8cd51e49188e009875a825f02340798403001e155c04681e503d204bc09a852908064e92097c02d011a047c34080f307ce0f64097831b0e16242a2abc08d01e60f641f080bb0c460da43868533023e1a0433d85568c470234079884c823f0234079840307ce07941ec81e90c46008408f80150266160c1ed831a8f132a84433474387ee1314a8c467f85ca19fa311c08d0c460bfc340868508fa1e243a185231bdd1d0e05d83e1011a03cc3c4862308221f6473083d9093221341b487431d4121360f281e703091e2604680f303ca079c1f083d90f1202346b1868105fe1a14311847d0d2a03cc0f281e9109a00b409985291bdd2136046840307ce07941ec81e9063604d42948690900315643fcc3f715b91f6604680f307ce07ac0f283d903d2009c09981310b063b9c18d478981760614299870d06d1188e04680f303ca07a43c48623026a04c40138e610e873e042ac8da88c471e243118743011a03cc20186810ce60f9c33d83d90636160c3858535173a17f23c4c6230e861f1c04680f303ca07a43ec8583026a04cc01087888f9f12b42d1478985ee1f3c34e87888f9f0f841f382ef05ee1c2c1fb83eb1bde0974101875b8f9e1d6a3ecc6230e861f1c04683e703ca0f640f4831b026a539428e81988f8f023407983e703ca0f640f480031b662afc0984743811a03cc20181e503d200b460c8133001e0bdc2ac801b0e861e2664b875b85b20b741a780bb0bde1d6c1728ea306ae39c23adc3e707c20fac1ec8f1106ae3b323a1c3f71cde00043e8889f10d60b6435ac37d0d6a0b944888efa8d6b24447444623811a07940f380f3030a17c448282ff0ce60f9c0f5868507b207a431180031b6604c42c18d2106363b9c27483a08c471a6404681e503ce03cc0c2840327961696291869089f30f9c1f0801b0d3a52821c6c0ab109a0832046c08d1f1d0596112881a82531edc3e885bf10d633e405d408d83ca079c0b280f1030a16fc094808d16e63ca41fb81e90fa23b2417b85a502690596046812908521ad4384816509f21d6c1c687430ab2188a3adc68d27490e3634083e70d0a0fac23a847d0d3a00841c6474387ce07ac1f581e90e86008467047439f3a0fdc6ff844f15b9188e34083e70ea60e8a27cc4f9011a1d9435a45a58ab21eda27ccee51f0204a404686b507ee3a641398f4d0a7e2f0a139c3fd275105960f281e904e60c5c3a18c18811b04a421486810ce6079433d81e90b1636cc09a82f709f2023c2a8808d09863e3c0698fad1e9a15849e58447085a226c984933905ba09d43c4408d9f1e04a4214875b011a07a40f286810ce6162c09a84f9011e0bdc06986230b4a125c9c785bf0f12231c43682d9095a0592311c129085207a40f286810ce6162c09a84f90eb619ec07886b5011e09cc2fc86910c4602ea046c129085207a40f286810ce6162c09a82f7011a02ec1a78d7c8c471dfc1d0408d825210a40f481e50d0219cc2c5813509f203c404782f70eb600b46d9867b0b7e17e424b87c7069e09ac134821306e2188c58484ad1dee02346f647c783d6079c1f082dd0f8e21ac40e8b97118a0dc43c48f408f8f0f9c1f083eb07b20b744358827118a1e2476e8e2b26863a2a3c4c51b0ac23eb23c1d3a90d691d6e340867307ce07941ec81e90b160c6c09a475796b20b6a27cc6810ce60f9c0f283d903d2162c18d802d0265059673f82e51ded04a60948e988287117447a41299f1e07940f4812901e2050c1728f0b1ed6248c1ff802f0f8e38c409881331d660bdc2ac8dff02ca145c463886d05ba08ce1a780bb0b7e1eda0b2c1eb03ce07a429f80fd01fe3d3450e801b019a13e4730414381e23e3c0f281e703d23dac017813102660bdc2ac82d910d6231428d85bf030904a67728f8f03d6079c0a182e51e16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x440278f4d06e219ec34284c1122e01bc3408b7501aa4e9423f8f9d0906050206ac6850cf6013c26093f9051e354c7a683e107b20da439888a50e1a39847c78f811dca361406a40118d0a19ec02784c100223d320d2cf4d0582013a048c04f0d0219cc0f581e503ce1a1433d84c10706069400280908aaf15643af44778302354a1e5c109265d013e0278f4c84eb1cc49ae882504e901c60f581e70125013e027807127621cc424c8497114a16fc2f784c30796396c3df8e4287971cc41fa80970002231c1ec83e107ce0fac76f94c31ce1025e9b58c4880e307ac0f38071079611dc04b8e1488ef0f2c02783e703ca079c1f083eb07b20f4c48285d90aad0f4e0f281e7120a10221e5c071009e0f2c2508edb03ca079c48287cb08110f2e02788a5009e01c4772806f03ca079c4778367120a09b40c180d305060f4a038c3f5009e11dc9818823114a23fc25083cb1cc21cc40d980710506208247fc7311d12395c0c782758366059c13a80548797398439883f503ca079c0d98071166a353c0c78ddf079639d2038c1eb03ca079c47f8b3500e2293a47fc1eb03ca079c03b807514750f4e77f83d3079637da1a9c4c306a523062b287b6904307ac0f281e717b62ca40398a468f871134556405583664c82027c73103ca079c410815d00aa013c1a780bb0306248c07a80d304d608f41478a7319aa214414f87c31e3d013e410804f118223b47c048c191fe208402a804f118216fc7c78409092e24d439887b70ac61364741493587ea302247fc82100aa013c46083f50e6203d40c080d304d6233c14f8f1e918307940f38499030a03d43e5c0d31eed155e0698e2a809f013c23bc1eb03ce38c404bc289012d013e02a804f05ee0fd4a5e404f83d60794410805507ea128423b8ee70902248c398867303ce1a14a5e87d110d60b6c0278109149e2cd403880f917b609849c48be509d2155c71d404f83d6079477381e703d22a3c5548a2b00e22b44130938915b6085c10e809f009e008c72888ff160d11de39888cf1e621b143e581e503ce16fc2e7818501ea3c7a02ac8210e62230423b80551e2a248c1a788ce924719cc0f281e70cf602ec697818280ab0a7c02a45118d8a4b7202ac8c11e7e3d54362882108ee023433983e70cf60f64288803127120bdc18e8923081217dc7a080bb0b9e0d3c02a9402924703d42bf884d088a16fc9b6451183d607947738e4f11823cfc7aa86c5104211dc339868509d23cdc26285111e8203d442685bf25c51446339867b0a26173c2fb8510918312642df8497104217c426c87311e82130c49148218e6219cc0f581e507c219ec1ec8369017616fc2fe849704d6130c14788c11daa3d541ab88211c9e3b9ca048f1491830f641f083690ce619ec05d85fd04d60a7c1fa828f092e130c57f88c10e62392c0368ed09183230439849239c6e3cda48fc5191a9614dc739490b8dd21b7a3e3cdb71f490046008890b0f8d245e0038b7492170dc45ba48ed81ea17c44264735888e0482351c4c30d45198e07c8b0a8c37186c14188ec8c373ca40468ec107ce0fac12b808d07b20c64340875307fe186c43c8663011a1a0433981e503ce241439a858e8c370f9c1f58257011a0f6418c83010c360a3c10888510cc64cdc49183c30fa1198e18081e51f3a3c2c772822703662f3a30dc3e7011a0f6418c83ef0cc6186c772466384d60d3c1ff84d90cc61a4434c8477119d198e26c834f0e1a0f0c467461b83d60794180861b0366198c0518a4883fb1d3c3b4403987ce1a0401c89170e9e242c22180030f2609c41f083eb05de247c34586c104aa0a0c0fe491f87fe4e9248bc08d07ce242c13883d906320ee2485c03907fe1a4c43c4731811a3b0201cc3ff007209c443c808d07ce0f64485831d0e620a7c53a826692174c7c01c4879811a1a04339891e831b25f46e34039811a07ac0f4892f00d6245c01c8de31bd237ec6f38f331bbd00e604683e707b20c6448b892f07c20fac1958935121600e47548ebd1d4e21e4648818d1cee3ada485c92f011a0f9c1ec83190656242c794403983d607a401c490b83d60794180890b179e296c0508c52926b0cac452808d07ce07ac1ec81e91c9638fc18c8301007329ac52d80391579245e49789170006016e141805a922f24bc1ff88a5126e003c48b869d12a5245e0f581e7122e07a4497806b126a25d44c889b7137624ec4b88f14937725c46f6493b845624ea4dbc9711c9d26464b88f46927724bc49d497583d6079c48b8e1f12e3029c4a9c283040124ee0f581e503d203344aa8a451ada288249ac1eb03d201ac04683e707c20fac1ec8de31d523af47088e3f126a08ac49d493783d607a4497806b114a02341f383e107d60f6400d89371bc63aa475e8ead12a638fa49bc01b03d6079c48b81e900d624dc7948e6103d607a40358dff1f3a254e0f584510456050449dc0cd14b924de0f581e91bda393c7a38f151c3e39fc066822b027e288249ac08d07ce0f841f583d91bc63af42288eac925f0f9c0f583eb03d2097412b802500260192476c08d1e5223b4760492386ce17d405d48a58cb62292490c3ff011a1a0433986951c02247e9d493590b1d242e04683e703d607941ec81e906020c6455e8bcf14b6042c01c8c57086a29aa47ac3f9192923b61808758914b2294476800b1061) (ReplayFast.packedGroup 6 0x7a400881eb11761cc43e8886b0d8a124424784c3093a069499388cf1c06066c6f441a58e6204fc6e482f7034a1cc418082491c9615fc51841bf80ca248c1a787311d120fe43e888cf10d639e416e80311b9906960f4801103d622ec04683e707d6066c018941b043638cc1de8c6904bd0356032807101ea035432d801107fa1cc4741813f114e37c206ac7310cb60f347378f190602371a038c08d0d0219cc0d2858d0cb6035404686730d0206942c6867b0bee01c431181eb03d228cc0f28aaf002222ec388873107ce0fac0e081bf0142027c5898adf086a2c3437486eb16322c749c5894528622fe4475869f0d422b1c58d825f0e4601b206ac1e9002207ac04686730d0206942c688bb0cf617dc05d834f0e6207940f381fd027e03546fb83cb167907f63db8e8a81ab1cc409f80f901f603520d2c6730cf617dc05d834f0e6202341f381e503ce0f841ec81e9162e306c5dd81091a8e0c640d2813f01f203ec68880d51d660baa0d2d32f1d1501c6398808d0d0219cc1f381e507b207a42c78b171836042418e8d4680cb19cc1f0867b07b201c403285fd177d0196032801103ce07ac40e81fd1dd20a547b783f704ea079477381a483fb0a547b587310ad200443af84c31a3d01c6032829500e207f476b885d0706236c409438380e201940fe82951dae21741fb8bf11db907f6452801103ce07ac038881d052a1cc40f281fd036611dc24183830d86263a1c1c0710022079c0f5881d03fa11dc1c184838e620fdc2b4830528bd11de00881e703d601c440e8065052a3dbc1fb827483fb1cc40388065052a394473283f70ad200043af84c310261f5472d4071802207f400c84bd00e107f614a80650e6211dc7748ed71db615a43af84c503f911de0088295079a0194452847704eb38d47328e9f031e09d223bc4f908ee1cc42b488a5052a0f3404687c525ca019434086730b220f9c0f283e107b207a417a831d0d6a267a23bc295079a22941c1441b8e1a14b21c1c2951dae1b2c13a8e50852b004414a83d9011a01941f3831d0ce60f8433d838306d202ec16085fc8707004400d800303d207ac45d83fd07ce0fac01c89210836097c43c86fd04c608fa14ac01107c20f6414a80bb06d20e0c22e803887070f6414a81e9002207ac45d808d00ca0f9c18e83eb07064eb402d438383d200440f588bb07ce0fac12f83e107b202ec1b488a5011a019418e86fd06e3186c730429587b2023403283e7063a07a400881eb11760ff433981e707c219ec1f582950bfa17e438683710d220bbc34e825f0dfa098c1248b4b157a30f407c8e988493239c398423f847e09221b8cdef00210b0626c8d1e852b136468f8010847f08fc3984263865637ec6f382271bd1092639881e503d221d211fc23f021e04349ce423f8e6207940f48ac502122f4a0fec8a51c8501960328699002106961fb801103ce07ac40e873107c20f644528369017609a413585bf04da0a3c0fe81a502263b420fec7310226386a0d2c3f7011a0f9c1ec83190e6206940898ec2834b0fdc98188230fe61cc40f281e703d205a403f849d092e130c3af810f127d019600883fd0f0600443858064833715fca0d4157800a149421340d5833637da036c0110d3a01961fe8690809f14dca46401180ca00440278f4d01a623b47c740658022013c4768f8f03ca079c02781850b7e3d3449a8e98809f11dc027868107ce0b040fe404f9dca004402784b500ca2b647a683f500da38b472e8275031e3a42036cee51e9a013c24e8791002212d40328ad907ea01b46eb8ddb1d7209d2036c1a5088e3d343988ee500ca0fd40f581e900d624bca1a82710986156406a806d0c96517a06ac01100ca2b6473040658e620354008804f1e9a0dc41fa84b504920a5434d8065040207fc00982df1be23a0c361813f26ba20240804065852a004402784b5049203547a6849d043e01946f887911eca0b0411f82631edd01967a6804f06e20fd434081eb0d0a07a40ab801308ea019400f8e510d8609d214ac24907ce0fac77c838309060b0414a8256890711dc12483831e9a013c24e81eb03d201ac6f8879105823d9223bcf4d0c16013a1c1cf4d009e12740f581e91ede0e0c10f82951e3213f41128e631be10e0e7a68263052b013c7a683712741098e3988f1929620c1c9c9424981aa3d341fa81eb03d2098c0008893052a0e0c1608477088e01ac12481eb03d21cc47a683f50002227c4498477088e01ac10f87c525be120c12d84c3161e4d247258ec304e9120e0278f4d06e21ed479644779e9a504402741578026055a1c1cf4d034a11346ff42c180221a4c20093a50e161e0a14ac011009e12d47184263809e3d341fa849d0002224c77584fd1e9a0fd43e8886b2606208c027849d052a222429b82631bca3e22131c6850d0211d41318011009e3d341b88731011a19cc16085910e1614cc2df8493161e3974a6494cc85831cc429893dd0e163e9ca378fa284c707ac0f480050012019206acf4d009e127476b80d51a723b8206acf4d009e3b5c24e81eb03d2035413182c10492181403542c19e9a0fd439881eb03d23b443fc84471e9201aa131c01108021cc42b1885d1dba050638593a481ab3d3452081a48123036436e40118d0a19ec02784c10022024423b81e703ca060c1b385bf093a3ed41318f808023)) (q (ReplayFast.packedGroup 6 0x2fea1a9c011110d0cae00888fc8633004497642f3802213520dbc011036d0bbe00886aa85d70044437427f802209fa150c011079d0a5600882a084eb0044789426380223c3a124c011286d08fe0088a1a8467004461341fd80220d7a0f5c011100507a6008852683cf004460641e580224ffa0e3c0110d0d070600883f0837f004417941a5802218541f88df30c821cec399843d067e1ab43a9419b8022111432094e30a622a2c3dc418d8b660c843a9830f026d061e0088183092e4e3c2088b910879060e2548496830312b434c80030012347c9e3842282530044256859f000621ba075c6c50b9e308a061c7b1073e336a05dc08729cd023600886150a9e15fca718b79088901c6075882b1b050196099804f867a056a01cc45f171900460f381eb002200e400c84bd012500e639880390302013c2b18233085219cc0328513011a1a042c687310ac60fdc3e8886b03ca079c0f480bb06ce01c45cf812905b6286407f8e890b9e3a8a05dc73103ca02ec60185bf1c81013e027818100721274008869907ee000445887d110d601940c1834f06ce3e3c7c0806501ea21342df873103d607940d2848f09164c9c36284c31f72071c0618e6a830701940f281e70176060c49185bf01ea22947bb8e5b098a122a01cc06503ca079c01c85bf030a03d40c3834f00220ff4398818107861a643e8886b031a3d647af85cf264e3dcc9d48f6e831b01940f281e70b7e061407a83c30fa221ac0c3818d06ce01940f281e70b7e061403280f5078607940f385bf030e0d3c39888cf05ba0bdc03280f503d200440f588bb0012001434083e70cf60fac2a88f81046a050c2e7825f04363cc20c6c06503ca079c0c280f51f1d060602784ad002101b6262848c809f01940ae804f00da00e40c0819b031a29a20cdc06d00720fdc032804f0e6207ac0f281e71c4e066c2048183034a0d3c7048ee7119e386a0cdc04f1c4e01b401c8065001203d441881bf1c1106060368039009e01940f281e7030a03d40c68e2880db013c03281e503ce16fc0c3818509320d9c07a875b1c4d013e0278181007216fc036418183d607940278ee703021cc41fb806d0b7e06349858f1e80db0194036884c831b0f04398404f83021cc40278e5b031a01940f281e70b7e061c24c83671cae173c735404f80ca0604008873103d607940f381e9009e0fe43e887c510d61f9c0df80390b7e061c1a783670382173c7518f731176233c16e8e071e620bdc066813f033507060c08f8e837f01941fc8001113e120420480050022023c2628868809f0194398804f06ce4ec405d8f770b7e06363db85630071013e02780390b7e12647c0404f80ca004439881e503ce0fdc00088c7031a16fc0c28499000a023c7bb804f084d06360c6849709861d7c39885631f1d06363988f770ac601c20c0c06511da06340c08f81034b1cc403280f5109a16fc01c83f700221f4443581e503ce060c1a78905000222c499383fd098a12443628fb90d3206720c6c1eb03ca3b9c398806501ea21342df803907ee079c0c1834f11da000444f818d119e3c720c6c06501ea21342df803907ee0044418801f260622b40f281e7120a1cc41fe818d04b612443628d4b1f721c2c33c418d83ca07ac1a9418180ca03d442685bf007207940f38183069e24144768e571cd63354362886b12560b6c3b7837d0f1e5162036c009106100e601c8f6b0ab21cc4036810b021a06940c681e9002207ac45d808d07ce07940f383e107b20c6459781bf001238041778180837f019439883e703ca0f840f483d3037e0bbc07c899e834b15640d2418d8022394c01881e903d622ec1f5829f29d205f2036c18d0ab201b40d2c8b700ca00440f381eb03d222ec2ac808d07ce07941f583d90006002401881850632069412e823f00b6098a0d2c69508ba10f4249842280db01940f4801103d622ec2ac83fd011a0f9c0f281e707c20f640368003001200c4204818506320bbc0c086950b4a050a0c0c01107ce0fac12e823f1826098a036c06500221564700806d07de0a7c1b8406d80221564700806503d207ac45d808d07ce0fac1ec892303020a7c6ac817d063a136c397806c830301942ac801107fa1cc404683e703ca0fac1ec81e90632097411f82630036003c0c08aaf021e2be20c6c1e9002207ac45d855900ca0f9c0f283eb15b200ac0608e01114a3b9c46b892304ba098411f826301ab1a7468e403980ca00e4476801103ce07ac40e873103d2035445d8ad9031a188c3db81a51c5203340e0813f03f9070639881eb03d2252c6e341a585ee019401c88ed01aa2b6431181e9002207ac45d818d03ce207439887b7060238a478f80cd0dfa087c0d2813f129652ec01f41a58072019447681fc81ab00e403288ed034900e603281e501aa079c48281fd07860f4c004873100220f9c0f583e103d21f140d287e71176248401c818d088e372417793e705ee087c60986fd065506963db8f5e833700fc10f86fc831b1edc6fb40d58ce61a1406a818d079a13a4000892d1eb23dcc36283cd00ca1cc4491834f0ee2233c3cd83a11e31063603880110e6202341f381eb07b207a445d819b07f21bec4c4857f1f0a0c74182818c833701c403281bf12460d3c7c0801100ca03d442681e903d622ec98188ad0e62066c7038dc905ee0c0498f8f308337) (q (ReplayFast.packedGroup 6 0x7841cd836d11090dbe3d88c5718ea17645628c81073e13cc0f086ea865f0dcc15b832f1a52351c57b839b0c5e07843b3432f8f620e7c16a8d711ace2c04317860309e60784442411d823a34cc68082d51ab904763d88635023a33b467b8c3f15ca0e7c1b682b703c23e5a08ec11d18be0b54627411d86e60adc0f7832f023a34c40a48b0a865f34d4586814983c20c9a08ec6350a2a48cc77e87191a460e6c3b3411b92e2046c303879d065e1ae41b781df02922b546198ccf197200f408e41498f6218d44a284f312a623745698c31103200f40a449719966329c16a8cbc8237046c197cca9193e0b5465a411b8f62046c56a8cc91866330c6678ca503c200f430484f30c5e5184197411b823625124a9c4f30f62101c304893b159e32c40f08544927718d43d8839f0e323d449f5411b823601bc49d4945995632dc16a8ca0927718d43d884f3127632b45698ccb073e1c640f0860327d524ee279804d0a421824876479d96be2d945b18b6f0c0e2da45b3839f09e601343d886350e324faa1d2c3a50f3924de2d585ad0ed120861138d68834f100c1d18691034e0ee2260c3fb1b49124666e85890e1623b46b180f310420f242608490899b0fdc3444183899a060a174c44b0321066e345819a834f1a4c34582e9034e3e8249ac5350a6624be2bd892d8a960702049c0931b0e0252495c0a70d16248e22587871b951346268849692431a54221844107b21a541e04491805e5264a4080f3116e08fa216c44d298e10b424885590b7e103429b852e922f03cc2b9814d026d02160ef81dd01090f2e36283ca8b1b13842c6490d8d8a13141e540b78a0a02da482c7ab062650022d2c44b0b4923fe33e93be822f0c1408b48fd8c8a4e12476c005000623ae2bf88e78a6a236e29888d7888a538c320861529320702194c329021a05120cfc161033d234e16183e507ae09d245dc3fb0f890f0632383c0914f1a5400a87931c3a1f84a5485a90c3a191c1ec81c0914b117434a857f0e16110c21e80030012050c2608534854f16cc15347358ba2317221cc01b0d3a30a410082df043e10e49f385370e69222638585330a62176c2b881c0816f02dc486482b90560832024c28300b609a4133820528820b0c024485d86063b622c3c85d280a116c2c381c0910f0c8c1334879895a463a43ac8ef27460fba438c8d312851a1ea59820480c701a4031850f08e906160c28687031121bea438c9090d31bc41db86ec8f0f15649a2840c825704ac0c54089a6de17cc47783670112062236ac6d50f0d2176017844088cf15dc23385548e4f4dd444887271a9520c634585f1106214d2410c5811041066e0cd8534909b21348d08581254921362bf8583232920c634585f1077a14ca415c0a3008120863458535005e066a330c44529c60792162c2c529111976330865d13d1207607d860d19b2067a409c37f29891d9e3d8836b0ece3e5a401c34704a91ee6012845f088116461b483a904cd0ede1db87ac85cf0b948df40bf8a961ee43c186770cd610d434c84bb084e3b1c00180150e1a1c2c24c84e9054a19dc21a866b0cea164427480bf05ce03bc37783d70f5902fe05f80c08f971754a6847c7860636ea3dfd10122ce46dc8f18f33238d1ee6210841f000a1a2c29947838a5a14bc3458eaa8ee31a540a19335273e000c1a48df91c011d76213875d083d098e1d382628edf0e140df475b80e603e47de46bf8d1a1afc35d82c30e630d240df46fb86c606fa31cc63909de2392059c03501651bae3178c8e8d970e3ca0a46c38c8a075a35cc6b5159a03ec65146b581fe03e456946078c0e1ad45d58601175d1ad63018609176d181e30686110c0e366a355c5150c5653fa265c34b0b764e621bbc4cb11420dda343c3ab03b11a1630e8507038102ee28580ba89b716ec1a5874e8213136c0848ac5021e2af2084c1090216315a26dcbd3153a04345e74125875a0492197c32f09b50bb607e84fb065e0bb2340d3a50eee036a024c37f075206fa008c01b0062086437e8c1300920ebc008467b9a3e1a64a7281e70f9d19e62a481c08beb35dc1f785f528a502fe0e681cb017e09ac9ed83688ce74ff498844e38d26138a32dc5b70a020702325c1cb0261188e885822b2229186e17283031fb9182e11390050896401a2fec2271f9d17de7fb88711fe917be8bf91870ac2460a1b7c36f06f20dd464e45d998f6182463a45a5a5ce352a2c6c4d30381153e11287d88a4f14547a1854482a7054c0eb45259b2e48c2288c2e5220d13e6172915689b703f40a443d187a21ff40cf40b5a3d647c42e791fa816703b405980b5016e2f5a059cbdd0166326208ec16302391356a0d94e30c820702260c6410c2a152417981c103ce386202ac18f00a9013e099813b0b6a013a254c027039604ca247c02f1719120e0478690847f00bc5e483c90b0208fc41d8641079e538c2ef81c088ef1da4a518c6c88d71ae43758738881308d442543f18ac2023c002886710d64b9446287c6848b090412281be87d7189c1c893ec87cf3ffc1f0c2e51fb50f6627f846b08450f4e323842309fe0f021e7c531172a14d21e6c4030e1a4e921e5c5cf10fd0f0e2628510808f001c34840118022011a191c01106450f060088b3e858f004416343bd80222e6a1c1c01114f50df60088df286e300445c8435f8022) (ReplayFast.packedGroup 6 0x10044f589ef13da27544cc89f30b3a13cc20380771a6e388483790710b8a016213bc05d07fa100c15c81c10c4e18641ff847508021b3436782ff13b6275c13b89dd132a03fc89791310b9e44e217fc05d0d9e10041fe86cd000e0704313809908060ae402282f5069e1a34102878f03de0bfc50389a700ee417c82b892720a90bfe02e8403000e1a3402286cf040a07bc1fe852485eb1b3c13442b98c3e153215bc20104ee07bc4f7840713d909de4ed840713b108064e88407139d070e1fe83ff13b609dc4e8416392f6272401e89f1001600341fe83ff026e279c10d810d0c163fa208cc40307fa27fc05989cc80a3002c0038069134e27fc4c38a0713de27444b3803d0eb5011602e80070d1a0e2c1a2811906a2058c19087530b5a16dc36686cf008a080417a40458b2619b433a87110eaa100c34783ff08020b440df87a307720e4c1d783a7120a0c541d886f50f1a097447f85f9008a02740ae80510386285c31b89c28387196432a82b90c6a26fa028c00b001a001c15b832505fe28440288a150386261a192c00b001a001c500804b140a070c4c042ff8c120ff4279840705da285c4e1898d02163abc22942ed8f624faa15bca09130a26e450681c382160e942cc81c284ef07bc1174257867e1d32117c1e10bee1144226921c83c33fd4908822b23f906f61fb83f5241506860f78fcd03422e9c07e8a8c834303fc331419f9fb217f47e6417980ea182427982ed0a422b2c45987b10c6a220a07ccc33158a311407c8a5e82c70d143a64149869209749b48256823b47f4902844b23fd03e603a82ec81b3481c805823124dd017602e80d90d8e4ea202ec0d9037a1a2c38587230e421c94365805c81bb101c89a40c3889e44b2059c52509f2089c1188bf7147e0f9a02ec0dd0d9e1b3419081190e221e6406d85ff0cea187c31383990ea60f5419280c300ba05240598a8315aa2b4c56b86b902c502ce0f080f919a22da46528cc9199e32bc3d8839f06ea1ae42d0862f27164fac2788941128625242768a63270e206444c819f106e0acc05940f98b3604746538b5d1936051c35c80f8823b04745b38b6b05fe058e28a9150823b166c1ba86b922a2058c656811d1999058e0b185151961058e2cd810d0652207440a815d127a0da40a38cd702c632f20a4cc2b187230b46198b47157230c435a8595023b051c07cd42b0651017636686cf01b61e642ff86750c3e189c061832507aa19ac388805d01f2312c5a48c45187a310c6698abb0f620de403b86350b2a043411740f981f22d5c5aa8b531502145407e915081f30dcc03b80f901fe068c414882d105e24f440c88b50a42047455e8ac51596051e1cf87a0823b16840a281070212076444b817918d60ca462740f983be31f462a8c7b18fe2b0c317839f021a166c3d880f90cba4faa02ec6cd0d9e036c3cc85ff0c3e189c061832503fe0adc08e87b103420dcc0f7805d03be01dc13b885f11921ff49e781a3073e03fc07c8af480bb07bc1b982b700ba14945c58a9302922ed202ec1ef0cea19ac3ae84bb084e04a437e88970fc2000c002805d028e04dc03a81851a5a290a0d0c71103422e0c5c08b7f150e2ddc31785950a2a0e7c086938b064f21c42b541a18f620c941ea871103be0de403b83270342068c0ae836906de0cbc44c80fb12923434317938a865f2bb40b18ae2864f3a6c417411d823a34646878d13170a2bbc67a85950a2a18ac1bc807701f60434746822f8cba23e208ec2b703de04745e28bb9177a2a6c28a80fd222504761b9807704ee217c3fe81a301fe03e458a40c383fe030c6d08c79176234246638da31b3a07bc19740c3864a07fc08e84990185051e0f783e720b208ac827411d99422d946608cc5185e1ad46618cab03be0dd428a8327222608bc8a740c3823a051c0618b7d175a2a3c5c483730291030e0ef8379072a341c6778d0515ce030c2ca80fb10320ca21cac37903be1ec40f783951a7e36646cf839f01fe31841e8439583be0c9c6a08d3d065f03fc28a9112828f31d46208c5116a20dcc0ef8326823b0f1415b8c751882314463b8c7316a22b0408680ff0b2a145440e91450baa455208dcdd320b503761ef83e501b903663a686c707ba0c941a5834506920cfc36686cf0d2207fc5d9874b0cea164c2d685b30f32036420f87550ee61c343bb811b023a051c1978cff1896340c6848d1919ea343c689836d072a0adc2798603080e18ac28a8f4311090cbe2a2832f1a76350c6a88d4515fa149c6a6454598f2323463f8c6f190e2b2c293c4f3080e03f4293432f83de0b546b78d651af635cc6b58515080e483a0a3c1e115fa2bbc16a8b04823b047419781470a8a176438c8faa8bb3078455e8af515f207bc28a8efc8a8b0dcc31a87b10bb20adc193839b1a5634946938af109e6101c07e854487371ec41cd8931178d17663d885d90f3e251c4a488990562181c31cc6390c06182463e463998ee180463946078f62239431c84f318e21ba461d45d987360e7c62641478c6a1ec41b7879f128e17640a38c471882180c27988e48bb3078432f866715c22b9c57484071275051e15b863506de1e7c4a487b111320db4571803d028d0dbe1cd839f19d5051e31a87b10f3e250c4a488191132051c1b6810d19d50cbe3d8836f056e0cbc6888d0715d633ec317860309e6)))) (q (q (ReplayFast.packedGroup 6 0x13140b8460184d61c9c1a794028bff1a3434593f520b50f6e047868d00260f6a2fec08f27e116ee04785ba8643023c1288321180917be34c90728bb33484a3584448b8b15843ea45bb8afe066a0efc1a70f4639b42b889fd0e0208ca0eec1dd03be05a228ac515091516866c08cbb07ea16844358c0f0b5b0b94a6592f28b4352c465d459b908a21443a043a987521dba064c0270191021e0438f668a170d0c0ad42138676084a074c50b01d1031e3498c6281775484a4884df045a0a946dc82670176031a122c245276916660b48073015102961fb944f07ee131c44f8433014a4bea2b5d173237631248564545a9be126425881c089ab0c0c37c44a988b615bc221449389ba0702241c6c525f1074e10e8c1d02fa0f5c18e4111a7f6116c0aa408f8d32023a053cdc51f52074a047c11107f2029c0478009250a0bac93e41118b3215142b584830926135425480f5014e3ccc74a81b306021f44981935d022621ac4118811051e0444135834f15f6059a2b5c54501e6029c8c945458906151413180a70ad6166c8fe84a907f633a208bc1b3022d166e2a283fb014e12a474384f7844e13da2ccc263014e492a2b5c0a703da3a1a2a2c0a71af2029c047927900120bac94183f904c632549234527901e4c9a290c2e51baa35d21c1c4b1070513de97a8d7483e30b6c42981f089e3087c33f44ed907e35d2249c1270925135605390c88977002417544098d161022254c0a72269128e6bf81048927029c047927c8907029c65d4475918639f2204c5850f462c8ca9443958b2209a2161c5db0381092e127824b037d09562d8837c840319041ca82010c2e124c47b42138586084c12a43c18c2a52642044197806200549fd845f032e0f042204197832e38f2235c4a10f210bb62ca82ec834b1a2c0d240518be6014201ec6350079114e01589c088570fe4402432f865e36d211fc0f3047d102601884d487d7008448b4089800a0222024c69b009102f600980bc87b303c425443c5801a120a1ddc2a108110ebe34a83d8874b1a649984039804a00e2149c2931869030e27280c2873f1c2c476439981ea20c21cac5b10d090e4e30c8a7c8717009499d4379917a0eea1bbc3f90e550dce1fc8adc85df1184177436f85262f2a02fc50f00be3dd21a2c2a1046a003a197c01b0d3a167ca4a86e28653503c106432787f61f32192c009000a017218ac3012399098e00482199ab20a7c9d08219183a098c135431384be096419d938885eb0bc417a430d8c8e192437642ff8b3a0dda17ac25906990bb630086aa857318cc15c42e18bde0b8492c856324d50b862b2856924a5035e06b887a85a70b8490f42c784663a8215cc597085613bc15bd4b7110105fe32283ab02fe075a157c01f019109de31984f6833f431406990d4809b067c026862284af185c31f81c0845f23a45168a1f014a2892087c93f021e043453f42018c2e19049dd403d8e320c9c01e41fd83c2404c113900483df15fc21e41c3926a06862f481c0833b0c8c1354179805e538a0b8c3f511e1058e3a88cdd0b1200bc18b816f08d62fa20a4c313061a06fa0a3c4ad0d321f3c2d884268233002400283c1088503e6385853481df1a6c00b40dd854a099c05d80c4818700ac22040b9894220f2059c30105f90266018821880ef117434a86bb0e8a16cc3b8406387ee2e6202ec45d12410166201819c80a3100c044836707de003c0c580b9076a3caa026c22504624492025d0f5232614fc8d24045846213e201dc609007500f638c8146807713cc20384a2806f0a1c0df400780ba1a3400580450d9e0bd41c2800706920b440a481bf074e29ba003c04500ba003400380590b6e16ec2d985ad0cea0bd4366868d0d9e0814201800b00d200dc1698f0101de02641f58f4f02e212a401d89eb13ae27344ff89811402280c02581ef021614548b9403b806e0b4c02e800b00b216ec2db8f011e1a001c03485b307fa1b3434680450d9e08141ff807705ea016401b82d3008a017400386cf0d9a16ec2db800b00d203bc04c83eb00763c0478685b30b5a1a34102840307fa1d3419f803d0a4a07844e8403d87fa0ffc0b184f907ce0b94061403b8cea0e143a481fd0f3100de02c85bb0b6e017400380450b660bd436686cf012a02cc6d88051006e00ec01e82568077002c00380690d1a081420183fd043600ec4e489cf0a4a0b9406e403d8b6e16cc2dd8007012a36c401b80510166002c03485ad0b2619d41c2868d040a100c1fe868f0e921e6402687750e760b1c1d38219037e00ec15789c9139e00f44e2405985ea0e1402c866b00c61e6201ec95702f203e201dc3fd07fe08bc01d860b202500ee01d803d129902ce00380950016019c346820507fa0ffc6d88051006e080415b84070bee00ec4b1407784020adc1174037800e002c033868d040a27ac4eb89cd12be068401b898080c70bd43bd80590f4a18a402e83fd08060ae41cc83ff08ea1b34003868d008a1b3c102800b0e960c843a9871100c60cfc05989eb13de27b44fb89e7009a1674279860900ed02ce005821b08060ff408c81c3016601342ce89cf0c72274c4e584f300ef0e7c176405983821e5c02e86cf07fa1b3400381c10c4e026420182b9008a18641cc83ff08ea016413b89cd13a2273c4e28201132603fc03b903e80b3001c04c840307fa) (ReplayFast.packedGroup 6 0x702094c03b01a21a643f08129083e117422c84190b020fe403ad149083e2f542138019088e31a41fc807508fe48a41fc8231257911fe1fc902480eb0fe481283f924520fe48cf83f9027e4f9c4c189770fce05cc420894b03e601d483f44198076034417fc3f907f64ae2094c03b0d320bfc211845901a207841fc83fb02520e462bd92b885ff0bfc0018419088200ea17fc699007610d42d1841f05fe19dc0f085510a3e011a1c1c3f907f641f481080cd21a90bfe34c803b086a107c32380d103c204a61fc83fb0382152c95c40d18252060c1b894e480770fdc1fd92a907f20fd41fb835f01a23cd479c83830cee13aca6e84ab23a6134486184970932324c28085030a0a14a4295851d25023df4836839106ae0f049cb82ff12c225444b2895d129e18440dd859d21da00ea17fc3f707ea3ce4066847f134626944c789a103760bfa23fc3f707ea11b21e0c9fb12b601cc4ce438386be07841608383078111b60c7912c87830d7c0f082c1093103460f084ad01a20b0424a8647071302fc0e040d1895a1a64068851d07790346068841e81fb284c07e80fb13ea0e244d84353896e11b400a85a283c316ac2d481e10d32107c256835306bf0fe41fb92a286a70fec0f085ab0b521a6420f84ad07f215bc95c41e187f20fd41fd82fd0ade15dc0f09282863321b499342fd87ee0fd493e42eb850636d2161c70d038208cc2be8534857714c41e0853484af548c2bf83c10a6107f61af81e18086078426c938f092e144c2df849d065607f45f98e6883fb07f453381e083fb078426c80430c7a43d20f0c4d9092e0d4c0f082eb095a0c64150924b09b20c641758025030e010c1fd8d8c830f061c0fe41e189b2125c25682eb0632010c1fd917d06a60a848c88c9522d9061e0f0854d046249220c0ce2f1f1505de3979468808713649c784d9092e127408480430c7e1c72021c4d9063204240c3926906be04240c391a509b2125c02186170212061c2fd825709b2125c1af84bb02ee21ac18082dd069e060212bd4b1021107ae336863f08fe10f20c3c4d9092e12740c3867d0c0a095a0c3c4d9271e179424b8043058207ac28481ef10d1042626c8109030e0aec0c1825708b64e3c160c5e50585095e26c843d0ade4e3c12b8496857713645e49192830f04241af91a4821313640bb93bd06a6042438b84ad218e41c49458187283622dc21e9247004a111c80880cd04560c0442d41878e2e1364255818704ae4e3a0c3c17702121c5c25690c709b24ef48388353251616ac2ba82bb08824a3c9238025060e404476c80cd045621443f5803f027e44c2084c04309b2042422088b70b5615fc2bd81d9092a176c0c381c083b312c40ec410985fa0b0426c8d9506a6041c25d8177006200949c784970bca176c4da84ab111207042b78657063e0a8412c82f1133e042402281e085fb13649bb938f092e205c2f281d9895607020c3c50d10d10606134826b054607645644043897613640bb8d7705d600bc01281b7271e125c2df85e10086060443c93bd095a03a40d49071226240448ea90c7019a063c4a780548303010c17584bb036e00bc8d283f500861364175938f0b7e12ec0db80251aee05dc0c08fc91fda3f5c02a93bd1f81060617584bb008613649c781b7092e12742df8d7702ee4ef41a98187030223443b241878f22453a0c0c66703020bf486f418187ea420c02a91f08087061c98c8187030213646bb938f092e16fc0bb8401277a12b486491d907f601544608043275241d20c3c4d905d64e3c2f085eb005e12ec0db84970b1e07040c3865f0cd637042098663087919ae335818109b235dc25d82eb036e00bc1fd938f0bc217ac24b858f0382195c2df8177136a0094018911d1fa2423487f93bd06a606cc074903f226622ec00080cd04564b7c4638a1f041e043428d466b85d6009426c8497093a0d4c27e93531c1611447ed418185d600bc87a84d905d6125c24e8685030219aa342c53f26a519ae017919285fb436c18382fc8ccf00c4934466389b24e3c25d81b70ab216fc3db91508b1f19f428485071cda163c21e43e18fea102a022c04507c1153611281e0830f13649bb81b7030e205c2a6465f80060baa1a9c4d90d2631b49d786ff0cbe0d4c1db877d015d0d4e26c93af0cbe1a4c200938f092e1a441a987210ed1197e26c8643271d11de23b83230cbb1d1c12981b888ef54943d487ab294611dc0df834909c508e611c823b037d051e256814729ca109c592855083ab4f2c0ea84228cb30b243984655a922548426f8617123a03240e785fa8c93158448846458d5a50ba31cc68b1355015e02b85b908fd0e460d68391050e1b8231bc3fb07f24a0a319c08f0d164f822d8c8170b620702317c053094d18a632687ac8c4f00942dd43c180620f02311c537042918661ae81488c17384c4284431811e1a2c9ba88910f0e10c2300c6c5151117fe0df8323179517be180844b1002372c147889b0fb609aa021c5ef0b4217fc300860b20d20fd400087c1113e1f9430c802d0062008c823907b1f86372c2258231008518661fa87c1261a16842ff86010c1641a417b868d0d164fd410d821f023607d2305c3f5192918062d0860120d217fc346868b27ea046c41046018c020cac83d46018c021682304c4c51559180622588bd20760a7c300907f0c0f)) (q (ReplayFast.packedGroup 6 0x29c93c837b23a60b44a4890c3051e2d6424b84990c82133c2df85db04d64f6c0bf836907ae0e9c0768075248609bc8c580f31ac604d409d8d1b0006024c2c7407587f60fd408483f7014e49e41bd91d32922430c13182a91112462c08c927e807b029c03a8157059a0bf46349491051e0fec1fb841906f60b040f48003000a006424b8499045e06a432084cf0b26222401d8699083e16e423781530266074c18f87bf04d60ad430280fd05fe063c4d4810f007a266a17fc3f720f507a61608421084e1a2c04785330a6217942d581e90382143437842fd814e0fec1fb92a90a9208ba168c0a719250b360ab80750832029c138c271045d0b062ed80bf092909c62a48470845f125c24c84cf0581079e141832e82af0d7c03ac07503c20bfa068c0a7093102861fc83f507f6042495b407581420a3c06880750d16023c20b8531086a1bc203ac0d108b2029c0b080a1051e01d40f38c6882431c2c07c87330012198203ac0a7051e02a4068845908be01d4100816101420484189825907ae0f7c1f282c928364e240ab80bf0f0607040f281db063a1c2c3994157814e058411980db0dc10486053828f015203440b0812101420fe40ab92bc840311640b08bb30ea60e7c385833f084e1cec2a5866106fa08020abc0a708b2117c0b081e702ad080600480f883cf152c0e084e10de1076e079802f009e193c5e44157814e02a403a81610242106c3c1842702ae000c1cf81c300ca0ccc37741c382aa14ac2a6823108fd01d6053816102420fe42bd85810a5201d2068c0a702c2034420f842300063c844978442833300ec138825881a3029c0b0812101420a3c345808f01a2000c210818309a61bc20c1c54b125e0b1c0e183cf087905862a4845b0722107c2108003151504860c1851f0582135c1c440a187ea0fec0848657024202840b0857b1f5105860508f2101a2117c34684a9014e07042a5803b08361e0c2ef819902c203cc03286c302a60f540ad406580ca04ea0b0c5bf02c106661cf85bb084d05861fc84ab23d64b1496183570231034601d844281430a3c05383f9000600bc012803108f6034434c87010b46167c02c845b086e152c37a81db03820c7c32890d7051e0fe411780a10216467a090c28f0152078432b81610006009423d8267059a0fe41fd92b7051e0fcc090834506250586147865707f20fec95b86f7014e3c84068870327f6110c0769021088e048410f831302c2006ca10838282430fe41fd9021051e00444aa93f9070502a6053869508ba108c001866c814f0fe41fd83f705fa18f4053929f00760804054845d1c024e0400181430c3a13840e085b30ed102a601d83f905fa0fec05383f7253e18f49fd80a881d350ec12e40a98c7a12f41fc82fd07f6029c81092b700760fdc94f863d0cbe03a41c18121043e02a437b82d10da2058422382710cce09620b0c6a90fba0102090c2fd07f20fec1fb80a7253e066431e40a98cbe03a401d80a705fa0e0c4b4863d024210444b28595082a104c22383f907f641f481090d507ee4a7c24e83f5043e01043f487f3272201ec30683512836130c0f380a912d618c40b0854286a3087c05382fd07f20fec22390210cbe0e0c02087eb10a2127483e87f104da1ed492e41218cbe03a405382fd070625b41fc83fb256e00ec1fb929f0c7a09c44ae85fb0d4a255412c83490d3a006c090825d06a20b24102420180760bf41fc83fb07ee029c94f84ff0cf106660088954814f18f4053863f033200ec0d04199807618fc05380f50c7a0bf430b819904e210742a484d907e6003c017802502aa080226cc0f50e1607bc27f81c284030fe493083f325860c0c007802f063e13644be419983424b840cc41a181ea185c283841108b60684297411983660c1460340a785fa0fe41fb92a30076029a088c70b09fe548c296808f08220462053c2fd0c7a1a1410080a702221a82053c68f0c7a4fec34282fd0cbe18f410083f90d5610dc05384d907f225cc8cf81b323d51aae34282fd0c7a1a8627f84e1088619ac004861711ed1a16342843c8d1f197c17e868d87f2435a342c63d28360804283841108b6106c34280090889042e086810b13651a1617e83f90c2e14c429788f70e16190c37a828f25860bf41fc919f258a49848f58305184908065e480f30b02155420882010a5d19e6283843c8cdb00ec700466b8c3a19e2333cf8b1b69198e00d8048883708cc20d465f85fa0fdc1fc92a30caf00ec44b46178c2e1874297413f827e25da31fc2fd06bd18f617e81288c4b05fc9c746119b724e3a2ebc135231502864b48a0f014226f22c7c3f507ee44b493f928120da474c0d4818f06ae163ca31899c85fb078425682fc8a87175c46c88cb0a8518161fb913e81fb0fdc89f80fd13150e36066822b071917ee4b6895d0d4225ba2d4c0031c01163e4d489b10e2626ba2bac08f0d21154696f8e0e8a9b0fe426c8976802308c4115922500224972295c3f9245114a62d4892c8a3f060c160849480870fec02184188a3b18940c24509a8e21eb2275c3f921ae409483f84d9019a252a26cd19f204a04fc8a444d180623eda25dc3f50c6e006400a838289570fe48cf441987f60fdc9544391800a023c9e541e187f6010a01dc03b03fa0346068812987ea0fe494240d1807607841fc83fb01a204a425c84b70722) (q (ReplayFast.packedGroup 6 0x7869a38a88835307848e7826f237e47648f28561060606a4883426f850a09bc14291bf23e24d648f291f5044e112c218885126950a161e691f083c307848fc8285239d09be8eb826f23690a168df91f5044e0c0c2888902850300bc2c083c901e6236a137c227060619fc87f4257844e06620f0d1f923b2473c1ff93a5002247ac18182551aa6413425093d309fa087c0f042558dfe1a4c3bf877926c25492100c4a126a507e61448ebf1aa507ae1128303033107a6112819881331a6404c4197853e00ea04cc29f0062065c2ec809905260c4a01dd525007631b20f2c64d09d1078622384e283b704c4a2a813683a3130c5c941cf8ac2369a0d7c4e3035e06e20e1c7a92a4906f642c8843051e4c243ab41ad88ba1d4208ac565060e04549bc934883530b9429f8d54833300445054177850e09920b9c70b1bdd0586141875882ab1c2c12b41538a6e16fc07441218022120a086c0250382163423184408217023c2bf952319fa042c0fe91b882171a7c047868b0a62120408489ad274d04263d183a30b6626aa07ec0111ef61a2207dc62504d103a62c080f30a5d02a6991820e814f112c30440a186060c048d0407380224df2033d4ad0315017e0a98132808714dc39a403d8e1614cc1de80f8807719340bb4017a5f200461fa83f900864a14008804306bd004600880170076116426981ee8077004400b870b0afe029c0b0803b011e548c0d285308077004400b839f0afe22940538161084e108c100805e802f029c0088161014216345e480a700220584050858d0076506c2228017000600240844017814e00440b0803b016e1d2c44b8043002e019c0aa80a107e6111421e800908b2105c16381c10d22148c3e9831f0e060a8417a8073007a1b9c32983b5037e3e540e8403d807a25e44f28f170215028605380430022005c03381610a9631a405080a90056225c2728e330b02055407d40a98142029c008854b18d219dc021801700ce058407480bf0bbe2f7c05486e911fa4e7c04980ed01f7070c08640ed8b0203cc01780648127056c0aa833d012502a60538c690086004400b806702c200f405489c713c6265c02680ff01f6277c285897881d300442a580a700761114001859e8143134400bc0a70022010c01d93fb016e005c0cc82590062506c03a889709c2071c2a580fd084d017e2a580a0802f00440538161007602dc1558c6908b2152c02f93fb00361a7400b81c103b64dfc02183f308a613aa050c70b0e6609540904073808612aa02fc0a700764fec05b801b18d200440b082ab0d3a11642a59421002f00ec167805f02e60bcca0d80e880230fd4021863707f20fec1fb929f014e0fcc00880150bfa1f82008c0ed09860fe41fd804300e643541fa863707ee4a7c01e80a72042004401d80b7014206a492e8259071a1a7400b907c8353010c1fc83fb07ee0cac94f40fd865603f205bc5a91da500461fc804307f640841fb929f07ea18dc05b80110152028205bc04307f20fec1fb929f01da01cc1fa8637007a271c37480b7053e4e7c4aa925d014212ec0d6838281db010c1fc83fb07ee4a7c1fa8637014e06a400180ed08b2168a076c04307f20fec1fb929f014e0fd431b81a900063b4c05087b9204200c492e822b007a03b413386f1138e1b3ca2c825881db00f41fc804307f60fdc94f80a707ea18dc3dc902100e606a40018ed3014200c492e889d10a21fac115829701da06b41c18041088e00ec21e41ad808600f405383f907f60254136828110fa48920d4c3f900860fec1fb929f00761112039c3f5008618dc1fc83fb07ee4a7c1f9802b024e114c27282a501863c8441a862f0189010e03980428337402481482271ff5060e2c4813a80e7078403941578e1622242f28532827f133c249407385a200f405383f7092e01cc12480db05e20b4c37489de80e7029c24c85db06f6125c01e83f507ee04fc1c99459037a055c37086db04da0a1c13e828904c21a4c83681ad13c2265c93d807310fa256492188bd03f1055e0538497289a029c09f837b07ea0fdc8e984990bb600f4143828904c241b40d6846d132d04fe053837b07ea0fdc8e982d1250212642ed849704d609a46a99475050e41b40d68357078104a61ab82da81b71a641d294e501b61b7a08cc50103c9043e36f86db01b70e3c06d410d87f2497c8a3922720464674112813e80cf058400a87e10f72117c01280670d16023c282818308410426213868b0a6103f6001801b1c020962068c0f30afa009c0e7804e80eb023c0cd403d807a01d4094409f8cde07aa03ac03d00e9024e079936480eb029c14283f507f604241fb927905a2029c1bd828f16b201d48e994912186024c921826f231609ac9ed822f06d20e9c1f5409387ea0fdc01193cd276a08740de821f05ee19fc896407580ea00ec1fd83f502120fdc80680a724f20dec8e9949121860a3c5ac8093248603f407983ed005a0c4410f821d05ee0b74433886b0fce209c06885bf0d8605b4099809f027a00fa07ec3f507ee0fec08480a724f20deca48849907ea0fdc86191d3231606cc1fd92790b7e148c4da8119180e26f493f82f7021a1cdc265897281270fd41fd810907ee49e416880a706f60a3c5ac80750076474ca4890c3093209ac9ed822f0b7e05fc1b485b504de0e9c2eb407580760fec1fa810907ee) (ReplayFast.packedGroup 6 0x302c28184e90c8e19041dc87852a520e140a4419789860e8205ac069005208cc8f2851323d647ec05a86c5032d08ce8f2806900620ffc0e880290a264ea43d184091ab20a4c30c41d18052074403491eb23f215846d488bd2155074e1ae824483a30cf48f2419790fe07443db406d8942316a014c02923e1002e38493a500163e4c1b78c37037e052414d4029a3b201b401491eb05fe0504014406d80d200a40cb806d23ae46d420181d302aa474c21191b507f63fac0118cd51171074e04793a880db00a420180692752056404781550f460a7c1d0806d1815065e0a091eb00d2100c9d4808f02aa479459991f480db18cc38284e8805300a48f840378bb21bba014d1eb00520b3c45591ea805300a403491eb23b200dc45e91f523ca029c8554037853e1c342018691011e0aec2bd803115160a049c481d3123230740868233063a1e5c1e7402980d247ac01b833d005247548f986c523c213344578311117a01b2014c33d006e01a48f5802923b6474c8ee86c505564b940cb9165005a0a3414f82a904ea3eda0cbc569122222f48534029867a00dc03491f9080647ac9d291fb0d8a065c011802d005247942669375085e1bfc12d84c3182910be7f09099098a2f42211c2e521fd1086166886a806f00dc1e6842123a901b603690a88843478403491eb02b242a42628311053e4c146fe8fec806f01a401883ff274a1bfc72f829f04aa4c1c60e803704c90f3e581878a867b0cac0344197832e35620d4c30507e902e6166884481170b941da4069a39e022c8f58069237e0b3c0d491f480d302e4034832f8e120d1208cd2df25ca1e8c107820d05ee0a3c1dc8f450de9042e2bf870b2a4614c42a4810b274d04462bf870b0952110ca718445135608cc08880bf023105ce2bf81090a61042e32189aa811705cc05c806923d6042c04591fb0d8a0b9c66a91e484e709b41da408b811647ea06fc2cd01bd05ce05c806902e647c2085c69504e502e68ec810b017247ac19e832f23d50c86244875e817302e48ec41a5834a1a4205cc10b00d247ac05c91f1021601a48f582ff88061c2c348808f013e47ec36291e505560bfc97293011256168205cc321028247cc8f086c529c202e20a0c40302810c8634980af0e1647c204fc57f0e16548c1e7809f0a61095e1668850813f235c9d38025013d042e08591d883d71c2434993a52906011e023825683530aac64482fe8217042c03491bf23d606a48fa822723ca112c0f584a1209a18249fc82a5215506a638483ff03521a42142c5890ea20c841d1830f0c8906a68fa822703520e347dd8320821701a4142810a80230044875441d8022169220dc0110fc5106600885ac882f004427b44138022206a208c01109d90fee0088be687f300442b5412f802204ba1fbc0110ce50156008805487eb00446e140978022025a1f9c01127a50fb60088c4887bf004498541138022044a1e9c0110fbd0f2600889328783004446743bd8022517a1dac01125e50e960088d8c873f00446e4438d80221f121c4c0110f810d7e0089302867f00449ae431f8022245218ac01126210bfe0088da485cf004434442ab80224dea000c011000106ae00881aa850b1c243498047274a034c12bcf9300161c2434980af0f461bfc9d79525054a0a8c14b88ff0d7e11dc9f9410b821647c20f5c44b1dd64ecc44584c311c64b6c736410b80220a14034810b03d6475c27b90fe83d701a4142810b03d61c249ac808f0f46069c2ac85710b06077c26182ab18160a3c12b91e322d20c5466f425784ae19c2155c6c70a0608cc3c241df811e1c240ef425790a24dd4448892b23c907ae03493590e1215fc04781a6835300446c6916a821746d48de84030e121a44047810b236e069c2ac85830bde458a091c5890ea21ab41d1408b8022117436293110cd24ce429b831f0006050a034d1cf00d247e2043c56327bd01a619f81a900d2144c387834480d346fc19f81a904ae00448f582ff23d601a4239808a80d300448fd90eb0fae1a540458015024610bc181820f043e1b0426d874f00d201ac1ea83dd003e021c1b482aa8117022c7f786c503d5022e7f8910906060b9c38a4077a73e022c03b8ece86a315843db433fa3f20cfc1af835123ea00448f28dd90f890d460d48699237e0e0c1a841f98d3207e21c1c015004a4fec22f83d308810d7e0d483450e1a47c219fc33f23f10596008816483f312f40fc433f835246fc19f835f06a2387429b86b323c90df62718ecb0ed10d7e453835180223fbc11292e926950cfe19f91f0868b0ff434c8690867f1a549ac433da2120cce29f81e0865f004436285cf26224ce4a619106863f110c2ac93de86271bfc34982251c4a0834136828f018e038c63642fd89ca0a9463641a9a3f206a48e742d184da138c3de80c684af47ac168801126f6245496f884710da0c0c12b8211051e0bf4172910485a31b148fb82270f8e44220d4c1a905a10bfe8f986c506061a0c88140b980221a2445790a9098a01b405c849d05fd0c4624e84a105ff412c14480c685a347ac16782d1237d0bf616b81f705eb0d3c39f42f3844a4d2a168c011122a4dec96f83031dc6211c133826d0a2207da167c6c523f50b0614782c0859b00443e842c1aa4a06e43cd873d0e350ad613692df05573b8c132426f894234e20d4c1a923f1))))) (q (q (q (ReplayFast.packedGroup 6 0x160c6b1818d074507261c682b507690446088808d804a548c2bf838b011a14c20ddc1b30965066e28184e8810b0c8c67881be8097009423a4007810a43740cd804b03f6021495c8429071a36a496f855903761e8c1dc83a305ee08441478c0b0dea140c00384e90c820d520ddc16d2571066e02581fb010a4ae40b6819b2596105c8a9419b809602140fd838d25be4ae40b6934b044e4b220b6c609088e0406271876911a60d247c981bf06461e9ca924085809607ec08090d7033602141c68119044e438a042c33f104a021473b8851108a131c46385d106a243947338227265219c420981f305f20bec15882e305aa2f8c48d887b02da157c0e4419b808e435c2e8835121cd025616280948203012c263838d113e22c40dd8101098a192430485d10336111c245849d06ee14dc20382b7034604641139292856f4a640d1c699083d04061c681fb0346040408c41a399aa1d540d18c91257d068e1c68dd91ef2068a0ddc1fb0096131c458889f0376131432486090ba2066c223848b093a0ddc29b8407056e011e3848693008d0bce34a841e856f1a4c20f929883770cfc40484c7118e3354435875503761c246f79285261e452440684a283774b0c7bf81a2808f011c9d441a399aa244c43588510ac20d442e481648337174498a404b83f6066c02592b9255206ec709859b2055066e0cd804b034607e613a90e283471a4c0d180af21a1077662c914883770ffc15e419b8096066c0fc8344833707ec025819b05fe0cfc99c88251cee21ac17985d1010a354c13a834f02d605b41f681bb0e6a246c306859526264a4c7cf82b7093e0772179c2752579066e0cd82518d2602bc0d1c2551aa5066e19f88251cee21ac03792a30ba2354c1a783ed02d605b40dd87b705b64c4c39a859505c618342b688d510660b940d14101844e4af2025c10100964aa419782510d320b34428838303364d2c967419b840e08940cd410180961a640fd82cd067e214499c8101065e115424987350a6e39341798227082e4d2c8ae42f3a5a60bcc81844938e6a246c29b85590b52050a22ac32f04a20f261668851257a4b0c189c2272695094634c83fd275204f637f807682030b34428869907fa4a8c08092af2752089c9a592b282030b34428869907fa4ea439a85371c3a03f695982f3203d01969d4934b2549012e07e928d01fa41cc07e90c901fa07ec93e804b0201015618990148097012c89a84172525012e00088b10ba20ffc1c687f7067e4ce4412869327521cd448d855900ca012c02a88c1226d01963c9802f1076501403284c3036216642454101859a21ac8978389100e063c172810107920fd497e813d231a0bdc128928685a3138c32c876883bb174419f800109fa4ce445884470a36134c245416586064d2c98992fd0e3e08841cd40fd859a0e24422930101fa059482182e5082e35d41da908102d3087c168416583f64ae425084fd26a60004458833f104a0b34422845503ba122c2779151031e15040b4863b02c911560fd92b909424d4c27e83890fde0b3442285cb0b8645440c7807b03c613ec0b2c59d1f220b9446f88a302c903f60fd833f2672124c22a84d101fa530c82240fd800222c419f9339059a128427e848b01fa111c269c4c30ab210f2268c33f26724c3c28c445583f60cfc99c8389100e0b3443585d108aa410429f84cd85ca128a22ac5d10712201c9879149101a4c720b2c16519ca1152249c1fb0712201c89f82e5092641dc199907889274c7429f92a888c74ea490a41fb83f6124c23144cb86020ef2231c1b703f7118c0fd92308977007c05d44ab819a113c1158495a91e0e22249c08f13f1120e2b18301014911fe205840f088e14dc2de445788ae228441c447b81a643ea06ec22527ad02ee05d802701b911de0788d5a88e34ec447786d90be9037626f80dd292111be2208fe2852b3e4c0df8295179511b615d923c88c707ec23184c71cee0aec76487d505ee15641dc923c88c707ec0fe921e88bf4ea4910445b889a1c9a221c5bf07f10ca60668328888311345988b8f155910de9d490e4886b0f540eb44318d3212b4a728d1f0b7e130c48f442f86060fd2211c207009a04648ac4419a6ea23141d443cf898e17121e1c70d078a06da1d4c9391bba3e921d3d353267a1d7a1c2d4cf22b10db62b4828c83f707ec19ec1b7062f023c9ac41fb83f60c5c19e82cd10d610648a8433d898e0b343ea87291d910c5e18b82bb259d0c5e26385c522ba0c461668c5883f707f40fd4307829a017a0fdc1fb05ff09d495741fb880207ec15d92b2859f005433d42c3895a007215dc2cd1cf50a6e07981b6851b0c1c1de4275859a324206bc36d01ad097e07982c2805300a48f582cf002d096e1d3825f042d074614f8d59183a3c1c18e4099806202646ac4069853e31b4a9294671bd500a6014832f00d105be227860880d30cf403481d123d622f48fc91f123ca05bc85541d18052101498b935882df15846d4410382de0c5c0168c1719ba060c327939a816b0ea4a2840878e1a0a02014c06923d600a40e880870206477419591d310c245942b188bd0786429a043c029020602d40e8806923d60a7c0b7833f2672096c599808684b70a7ca9287ab1bd6504c1b44087a3ee021c8b442338ac60f0a081c0b508520744034870902061e8c14f83a10526) (ReplayFast.packedGroup 6 0x21ac26a929880cf07ec003802900ce01f4067807f07fa21d434c8436819f01f403380ab800e01fc34a83fd02bd01fe3aa8303059a10bc428886b05c64d2c108931304420e5c1ac829110c621da03ec0cf00ce07ec003802900fe02ac06b81731b52156499b832f00f902ae0678067080a07ec0038029090605d426286091c2636a42cb88510abe0e343fb83ef10ea0a3c055417583f6001c0148067019e01fc24183fd07de23bc43a828f04da46745888477204501fe0fd80070052019c067816d0d2a0ff403f81751b52156499b93a900fb0ff41f7807d051e40b40898d5b234d05d634a83fd03f64ea49ac92ba80ff0c0c03f8e1302e901fe181869518ce0c0c427930905b20b9403f416d8d3e10140b6848302f613143048e131b520e34428855b0abe1fdc63280ab8a9e084405680ab05f6071427d845682f71a541fe93a907fa468403e8477204d05b6166816c82eb214463341739c2605b64288082819f05b4067806703f6001c0148e13108a2144435808310ea0cbc1c2416d80ce033c0b2c69507fa07ec00380291c2621440418165114e01f49d4903682cb1a541fe93a92565033e0fd800700522034067412b8e220f22088c2cd10a21a541fe93a92586020e1818c6680cf020c03390c903f6001c014811100a24372088c5cd03c1020e03381fb000e00a43aa8e551cb2431402890d50106423a033c1fb000e00a419a806681af21d402892b681070b9429f8083108a21ac6ba81f70446088406b408391222314207840d0a2e020c28c40d785b20b6c17d80d680cf019c0fd800700520b9406740838c56180c2cb84f30105033e13988ee811313140f080010c1236a445884070a29019e03381fb000e00a4477826d02360ed203fd359228901f6477826d0835019e0fd914903f6001c014806700020b34458885110d601f42628da90c12156499b83ef10ea135414791331d263a3c8a78113094211240f082ed091501f6166885100fa07241f78875051e456408982110e1243cc17b817480cf07ec0038029059a0e34428886b0fee01fc03e84c506ce0fbc14780ad03624e54033407f8d3e0ffc26a85a10b4d01f61c487ef059a21440008893225a3a0474283ef11de1284147826d00fe01f4207820d04220ed41ba860d019e088c17d83d080cb0ff423b4051880617cc99b808906ce0144095800e80ab023ca41400783f6001c02a806504ea023c00693a91c2621ac42281c907090196047800d27520f2202ac007062e001c0fd80550222019486e808f001a17441a8815fa752439a088c065033e4354047800d211e0b9408893a921b104461f892fc80cb05b4166886b10a22114047800d27521354a67914a80ab001c0fd806500aa0444047800d02be0894166885102ca0c949a593a9219505961668851011e4d2ca4190d282bf04440af83252191057e8678fc702be430a02ac00703f601940888173006a0b34422885102ca0c94128805482cb0e343f3800111620b3442882250222023c002927d02ca174439a85370722109c223849d1056122a0b9c00703f601940888173064a05ec3c9901482f7384c43588510ab2132c215918f0b12135494741739c2649f40b287350a6e387480f416590d62144047800d27521354955415f80863872088c0d3047a4aa2032c009000a044403290c500ba4332032c111011e0034004800502be0894166885102ca01740324165811e00349d4934b250d057e0888755001200141668001071221ac463880702be017494f901b1c3a14dc266913a82bf0b34489886b10a24a0c80792771e7a1e4c2ac87b7099617248c681650b124a1a088c0d3047a4a7a003c111000e07e2082c2ef03dd02362c681ee809f013c298400782be044404680070e1a081c000838d059a227c96f884502e6131415d8911087e15642988537020a0134211820f03ea113c17b83b90c3505ce1c692df0e1a05cc112817b17fe105c89f828121e905ee16688450e1a100c3488d75181d05ce0e4838d25be05cc5ff84171fa63f2c2488fdc82e71c3480e81732065057e088808d000e07ec0bd838d0792057c112811882f70e3416683c925be21140af82251aea44ec8a3849117fe43c20afd023082e3f52088c3cd000d025e29b85bf081a111c21e84c3012d029e3eb886d09a902360888007079a02346d485590576047c0534105859a21141c687f7067e4c2440482e51aea04141fa82db02be0824056411f8e1a069a053c38d25be029c16291591a2a46b2053c70d011a36a42ac85350bce17742988537067e2024201815d0042233402f817b04be047c053841706a644da08fd159023e4212046c38d25be1c340e482b5056e02349578bff082e43ba046c08d0afe4fea15bc38d25be0adc162cbff082e43da15bd2b1235a0094265855911cd0ad60e4818d056a105c0439140856b021c95841c9871a4b7c181934b07ea089c27c4111800e07ec19f838d261204441e683c9031a04641139147233a0b9418082d7069e072211fc2e507e904461c692df0e1a08fc15b82b5058a009408842c5a32a2ffc95042b5871a4b7c15a8bff25790ade11f818d071a4b7c04392a506264a8211fc70d047e0adc8ca82b50c4e02ba15bc4cb0ab21e4c95142b5a1e22c848d0423f867e20242018107047e008489d88cd05ca41dc98e85370a6210bc426418d8042)) (q (ReplayFast.packedGroup 6 0x160401c84a90102017c049843502b500ce2bf87930e16023c03a95230a62185408280330b1a1d14153873307661b943d74105811e548c385857f0a621854082411587be002203bc077028600dc3828114806f01dc3828036821706fc14c8244813f042c04f41a185ba384c4354153860a0ef207bc6c501ed0426250943e80130cac004406d87fe15fc38593a90212023c2984009801201b409cc70d07fe4fd207bc2e71122123c5e48447098610340a9887e801301b409c800924de03dc0d0413980da04e40d0c70d068a492a09cd0bd027201b424081a10ab21604938918500a20c141de802883431c341ff85750002224c298853726a608540cfc4a103070ffc80582bd20d104e6004926e81ef1c2c2bf80011126016404786270a62188c80540d78d8a49ca036c12124e50026004806d00624d52036c0090d2e4d64004818300da000445880f7091e2f2406b845d098647146c7924e81ef45f4150805c80db0cfc9848183001204e40008893116203bc14182a100da03dc8c4906b091e12846b040f781ee063624e80c682730a0c7ca8269069e0d8416d82df049604e202ec01b00b901b68e890490d8a01b20c1c00907fe060c0c2c70b27e9060e19f9309050609a41a7932724e105ee3f7838880130f34004417581e60632091c12305090426384810882e71a4c31c40db895a036a0b1c68b0661051e34c814682bf00bc0c141558a1e18ba08ac549125d03e638588ea81ef1b149f4400783da001a05bc8a500ed00de7009381016e000c270866b028500260048581280a130c01b848101ae00a43e5927281af1604079883b280a163430b85df174603a2004c03724e6120436280f701ae00a42ea870b0afe1b14201887f098607bc222846108ca002407c81a50a61035e2bf80f501f216fc2f480d719ce07ba07bc037240e4614938912701db0c1411f40d788c21194059403781ae16042aa816300620a7c7db8d590d6e00da06bc03104c605540e840c39aa6419a040c02f0b0200e425481a101da193c04040bf8bbe03d428e80be8167070407a85df0a5e18840c24081838e177c05f4053800e48c2015c3ff08a6139406182a500561bc406282670a1a014c04094e680fb0e6c38d40438086001c02ac1fb2451010e047800700aa01f488980d3221a02cc60080430ba2001c047800d06a21eca021c043221d01f602a80b301ae01f407b80d3020f001c90940f7811e0e0a03ec0d701a6023c006800701ee041c1c6807d1bb2118a03ec08f001a001c0fd838d1bb201f407880290e6a14dc1c884470c124ea48584107811e00340038e1310a221ac26a845e81ef035c07b80d3011e0034003838d1bb2118c1af8823000e07ec03e80f10052174439a853702bd03de003855d22de1744047800d000e117c18182a5045a0d3c9898c0710d606c441384f52686038482940d7859a2144435808f001a001c9d484d5246502ce08380d701ed010e0218e4c80fb023c006817a80ab023c006800700aa3f34166885110ba1eca02ac055000e3ffa02ac00700fa01540b9847b0a4a1cd202ac22b000e02cc907811500aa485203ec22b00fa05cc0ba8007111d05ee9d4917882eb023c00285d10e6a10ac1668389000214dc29e859511f61f944588391084e111c24e80410d5209dc2454173811e003400382cd10a221749d4923280fb08ac1d2400784ea01f400384f901f9014607a805082d3077c02c412785ca037a08cce1318b1028611282e5037a35d203fc187023101f603e807f011e00349d4838d059a4b7c43584d526b24b3a03fc07d0142001c0fd807f024e05a42e8873506be14dc411815f8722111c55684c31f05049e03f807d01a6023c00693a90142001c0fd81690ba20d4494c407f80fa023c00680a1000e07ec093832502e601fc01480f111de09b40af417380fa049c192913e824f01f40698007024e49f20b6cc83052105a6a5f8028814301f4047800d03f64ea40b4816d257603cc0508b43229505b6590914882d3023c00693a92586023c002830302d20c9495184191d9105a6069928482cb136c0dc415f9aae0c04181815e80fb01f4a5f800682bf4ea48cc411185ca03f65d083b480fb0f340fd807d059a21ac42884d5008e4b3a055c00111260ed40b4841281070b342cd407d80fa001c6f78255045901fe34a83fd0e6a10ac73b85370ab2214470e807f275203f203fc02b1c0101f60fd802900fa174403f873508560d4404180472531020e26388931162227c2e883e90fda531a03fc1fb000e08b41a783c1054a099c1368513083601fc17e901e80ff08b41b182a527b6099c00f938d232e011c63682d1052a139c129814b294a06bc09b407d83f6001c152822d04ce0d3c1368067901a25fa003c1fb000e00a4033807d00fe03c404182e501560c0416c886507c623ba055c8752145020e43a909280ff01f40fd80070052019c07880f5011e003403f909121420b9418083ef27520a3c86f8c851c1d01fe03380d300fa07ec003802901e2023c00680ab211a427c172830107de0b649d4828f10ce1544865407d83f6001c014806700fa023c00682cd108a2144435808304ea4ea41c2407d83f6001c01480670222019c03f807c82230b3407880f51de6469206bc3ef019f0a3c089407f83f6001c014816d02ca044203ec0d3011e00349d482cd10a2) (q (ReplayFast.packedGroup 6 0x3aa049d4732079023e0048900806f012c01b408185be0baa01bc03701024a1401287c88103002401b92b880db002495c4037806e012e34c8382806f00ac01b83ff011e01b426480930e0e012c36280812361024e01b806d011e024c04f80ef02c20c0c26485d11f563ebc84384a11abe08043db84fd116214ec15c848a813f002411e85d1006a00240c184a117ee39a2036c037012601b41ff8707013e1b1494d409f8096023a036d24b00da4a62047c3ff006e004c004808f012603a438380b305be03dc87086c5013d03de00983ff001202cc16f870701ee2a243628161060246a4040c08119b903de0ae800924da2ff41ab812910d6209c45794cd1b1e502c8c140e9806e002404980e9019e0c0c96740e982c2033e004926881671a6ca4b408f812600dc00492470012431c1ff806d251e1c1c69b92910d8a023a049c093006f00dc05980250eda180400492d0806f00240598d37065600dc01280cf242e1b1423a40cf806e033c1ff804b0d8a493c07492970f2611a49d287230ed103a620b9138819f00dc06786c5253a493c18187b707e615641138793252d033e025803780124a4486392470d8a00dc947808f811e463c6738cdc811f0c0404740b3816603dc07c80cf07fe4ea43d1838b099203a48bb40cf819e03e407b85d101660e2c0ae802500120ffc8fe93a908120d3c3d183ff275205cc0918559169e45b205ec363017903e607c80f701a6033c00380b307160574012800907fe13249d48585021a10243cb835502fe46140af82f729b6449a07cc0cf01ee02cc00390b30ba20574012800907fe4ea4204834f07da048c8be40cf81660574012800907fe4ea4067840881ef02cc1c5815d004a00241ff80f700a6480c08193a90b0a1024086834f0f2e110c1aa40f781660e2c0ae802500120ffc00393a90b0a1e8c204810d069e1e5c1aa85bf019e42e41f6918301d316240b940cf960602f614f81d2816702cc05e80e9019e009406983ff119a416c6cb820081d302f405980e9000e033c2e880d3006a00245f9819f1cd103a605f80b2819f484c00380bf249502f60598009019e014c90189250552042c0048053017a480a067c0b3000e002493480bf924a0aa408580bd853e0d740bb40b3817a02cc26485d122ee034c01283ff000e46146ac829f1f6e233417b8c1d043e411c18e80e309421e9c4578197091502ce00491a5001200949188009000e4b3c18292691c2602ca05ec0b7232617448648117253102de004928c81670a7c7db821f01c5025e12e81fe811b0b344228d90810f508c19f4077a3120e7c89540098056002203ac4f91a91017663683b7275d00e689382e5240d00ce25088a9170d00260fe8009007200cc195805c807300cc004869d26b100de1ab8104801300cc1ff8185006e002401c91a1006602045e4403987be01d201bc2bb00e900ce0fe800921ae07f40198009245100ce0fe80bd006600dc003808d00124b0a01bc0bd000e00cc0468009010e00e405b8077006e1c1400185590ade15ec0e08e33017e00a4146919e810f02f4004812a80eb0024059403383fa0024019922880af108416e40338066025c07a802f01f200240fe92c30066025c00480cf0656021c07b807507fe03d4017800f0b0205e42aa800903fa015ca408133026e526417b80e902fe09a41368d57229103de07a8bc903fa119c2c685df01d218840c4834f022500ce00480cf012e0cac0fe918d001207f48c080f507fe10a407b884d23421c2c34885310c4e00cc29b8fe710de467207bc1fd164243c204bc0cf03fa0024014809706ae0cac07b80f3005e03e49618113a4c20416210931281ef0b3443582db05ca43c204bc0cf0012041407b808783fa021c04b4105801200c46ac8fb705ee087c0fe867f01ee021c87840f783fa4b12071c84510d607cc17a82dc819f002419581fd07be498205ec00903fa02ce1959260814f0b94094409f86ae0b6c9848314812f45c4003918081270f6c05e408d8e160ffc452808d0aea027a046c57f0e160a0407a95230a62177c2f4854901661164046408f83660d5c2ea8c068023029c00840398b0200bc7d4803880bf080c11b82048013017c09c83ff00be061400440818d3651ec14180ef01c651e2004c1150012017c240808f002e1b140408581005e3ea401c806d2539023e00b86c50102123c22384fd094203bc0b083032111020636291b300db0c0c0b0405d85060a8434d82eb070601740c080d480bf017c0438009000e020484d9359040e023c858803300d9023e0038e491c8a044c21783a507820acc1cb836b065a05b2040c00900be001c043870d0102023c1a2916c811f1204028802901264d640478ea10b7e0fb41a780cf04d50206004805f010e001c8bb800900be120402880290102024e2ac84ca810300044499359011e1c3475080970a61017e02f8009090202042c0802f1f5200e4049923f01ee484a049c0170d8a4b5420b915e810300240498081002d024e7098851002e1b1491f8bff25a9017e0a0805f00eb2f2441d80f30b021a4c1ff86ff0b1a185c0638ba30db60e3c34080e880bf017c00491af060601d4040c6c5236101d618f82ab03321f5c487821f0582084202fc0091c26214418083a50422087c14784e30372549463684650e9e13841ea87ac80732f24247802f01e6) (ReplayFast.packedGroup 6 0x15c07a920d0002227c324800b242903d607a8153027a11c48dd413d843204f414f802d1ff609ac8b98b31069e184c1f6415388e2054a0b5c001247a227c0e78ffe82a7086401691bf099245da07ad20f053e0f3ca09826b242a0d8c3d18293029101a69088ff502de483202bc03b0286059c10c813d053e00b4135834f1916335443582dd05b60bdc10b821f0a4a0f9c8bb811b02b62e7c226844f251500ee0b58143085200ec0a9805700321a6425e82bf0b3e15245d187d30e0211f202bc153007601a434c8059068a03d41bc8219030a000c2cf854b0a46015a034c15300761a6402c829f00d20dbca09826b06d20f5412d4153807603b63868344812b48ac8b8852701d900ee04a803a817f400c7fc82331fc500ee0b380bf02a606547fd9057028613142408167085203a4031828f245e0d146369525007619340c6419582861314240816708520e3497286490796417c801924101d2018c91d8345051e31b401d81c3031b08742748003075d054e0a180bf098a12041fe81670852054c7fd905701d2018c147922f2a5631b4a9284b703c9054e0a180bf071a4b94324816702570cbc91e40bf82ce48a410c80030cf502f69ac80231f6e0a7c6ac80bf017a0904095815304c902ae00080aa83133e5414f826b06c20522055c89f015506169d0829f0da209ac3778c1506c218a20c1c701038105260a48b61037d06064848b711b21059e0a18cd502cd05c6242817082fb131426388b10e6a174429b848b175218220bcc4c51b1d05de22382d082e73084135416d805a08620b5c0230431059e422886b0a8d05861f2831d0485057e2dc847c82bb16342c3415b819a12520a9c287029105162b281528287050c195921e82870cac188913e827b0a7c05e826a82733ec4014412b80120d949838a570c66066a094d2c7254e4b0417491a2808b07cc02281f6823312e40d14117889611348114115904e059a089c0010c5903fe1ab85d3000239dc19f88c710d6209407f949a821b00dc91240ff82d603fc094405780ae062a04fc09f2429042e22685f6820f063c25083e0820707341b440f98a0a129a07bc0f50be200f2076c3050cc9025600c84bd057e0a2404a93f8810f33544359327060a15a41a78873010d03ae2e8835081d303343dd838c81c744648e0812f20b9033e0028146816f4ce421840b38a920b1a039c0731aa502ae46383a8813307641174093895a09c2047c8170eb901ce9de84b527f24f0c144839311e500fe0ec84968067113c3fc4031805642ca008c481006600c4003809300221b1481c8e130b3500460398011006e000446388b1011e000c7698143093a14dc01f408f88ba380471985590986023a049c01100e611740188007090200cc18180170d8a171c7ef84f109c501ce0188007002e1b1403992d7082e4582039c6c50606171c0038481006640d411380928063004409e8030807f02ac28b403180e649c40188011090200cc004803f013102ae2ac848d09864e02039cdbf065601cc008813d05ca0fec937403f807e0d12039c481006601cc018802f1fca03b47e7408f8a2e123429b849d05e501ce039848100661abc8054073890200cc1958fce807f0a7c7db817d05920a4c3bf8264802300dc214808f002200bc055807301660894003803f074a46ca039c0370666120401983030b8e001c0908fde8023023c0038037085202ac00880b30666458401fc1e10a720ccc11286c50b9e13040f482e7062a01cc3f2930d05f60c0417c88c51252215471293df05c60b5415883f70ec618d42b688d5103e22640a281e3007d02ce240803306663f72008c3030b8e0c0c01b94db000e120401980111fbd02ae047800701564a7436284810066405c1128411226d02ae04780ab044a024a055c08f090200cc00381212031024e305934a811f0cac01b800901662fcc0f0406d860a4d9a020c23108a23644a1f80410d5206549c1839c806f00dc004923080af0d6ca14403780da015c0478009006e0894166884510a221ac9a580ab035a46941808092815700248a982e503e100de103848100660024090803680db023c02b80070012384c422806d044a02dc0f9826d01260c048d2802f01561b1496840ab831a316a049c85104160a3c071406d840e12040198009006e18048084057801201b402b800702424b32036c057000e002400b84170d8a455202bc0cf090200cc018829f1f6e35640be82f705920994025c34f00ad00de8048007205d009601b804b006648a4019806d004a024ca39914881274a14019c04b0012024c11e802507fe241c05583ff012603a401988ab0d8a03ac19988f522b61bfc9d2879308d21a4c35d872305764582075c6c50666446a055c02507fe0024049823d120e002404980e901d6005c3629235259a455417280aa81d700240748033002e1b1491a841722a903a60048093047a00941ff89070066024c075800901d103ae004823d004a0ffc483800900a503a6003852503c1024e01b809311561b1490b81192271024e0198107006f004c024403381660cac01b802507fe002411e88cd019e03a40078013012600cc89594732411024e049904e81d3033c01283ff001208f4477800f04da004c0048bf300723d8442381f7240d00de1958037239d02ce195924a813f14fc88c40338d8a173c25080331ea6)))) (q (q (ReplayFast.packedGroup 6 0xa94116828705120fbc1a78363237e174499f804720ba09bc250923902ee13f2023c2a507de2cac28987090f46302c02386f50d9e130c273835526a217e42ac8675135505b62b083210f6d05aea288e05018d059e06d87ad2a49058e0b186c5021a0c4491f41638d8a457a0b0c02b0045055e6ec8d8a82a713742f6938e828f00540a34053821a014a0a4c8c7112651fc8ac413d89be0aba00fc2a5045a04f405d84df2a42195400f84ae82872fdc92b803924960b6c4358891081a112c937413da922137ca9082a516561e0436886f28273447c09c912482572db424c4129a4e20f3c92b40e583da00e45fb912718b20394405879520c24c748e241238dfe24dc186858a823f0ab41d584f481eb03d489640b5852e02d207ad03f2266423407a8fd082171c0c12e40d58396032202fc2830d360094004801b02160bac02f80d48093047c0244121868e07fa024c235036e0a0c34d81130132012433a8d951f2a1e64a3d86dc823f1a5c20086910dfe058a04bc4bb0935012634d82830092099c1ca8013052e0f741c38096822f05ec97841138bca1ac2086c38d25be1a6c141810d05be07fc10f87b4821b0a0ca6480de80bf3e2c1f2932b00bd042e34e801b08ba07541848768809f1c2c2c1804e820b346c3b4937f037103e62568248815b0c8c05640a9860202a2064c0c901f213d2056c0ad04cd00f62508d5f074e22c401e40f78396009c09840f58456113c19440db98da1934a92402f805e3c840ae94991b8102de10981ae815b09ac13c8361037d00460f6801080d322f4005405585460a1c2ff4023a15e008c02a8069243607f40864069801601a4903407d8a7e044a034c055243e01a40fd922900fa01a401185250002231c28c85bf03f61cd401483ef051e23bc1b3838d0fee0ffc05f80b701a6062c0d880ad0912005a05fc7090f461b549d440bd82464ea205bc2bb242901f6034832f08d901a691f8121245207f402a921e80bb025402e4055804648c4034805500fa0224909407d804648c400580b7240d015602a807c816f000444f807d00aa1924095409f898a03a203ec0232462008c04f807d24260004292879480fb01f401d809e80fb027c039802320ae002c0119203013e01f4167922f09563fea04fc023246248fc4869228812b137437f86930372138c2db865b03b2534c2a2405da71e507c02e407d8dfe036a011c00b240e008c34c805908d9015e15d922a807b16fc24540238046002490f4023807a0f0c01e802302d2130c38683c50aae047a011c03d0e1a1d542018023242a48349d29211001647f41818ef5059a18246d48105085e0fcc48986a70ace08a403e4023801600f4386805708061c349d280510052027c01180f3012a2ccc8ba402388061c349d2809f098a100c38693a500022ccc3af88b1247215641818ea10ffe16fc011848a813f2ccc902409586da2ccc91c4057a4020254915403d813e1c2c1e2801700ae485c362920d01ee01cc8da803d20a20d5c2df812f2219015e005809f0e160f1405b803d00ae179404c82cd0cfa3b240ab82f7054d02de04f801708061c2c9d28691078a000405b81391ba102de26286c51d3a48ea04fc09f24790296636952509ba142204fc2bb00d1025620193a5244e027c8b880f30129027e18185690149021e37f868b1aa60a2425f809080d3002c903405788064e9404a920480770e3497280b7067d002e0058167215d008ea6c92268017021c0a1816700ae00ec005870b0432008c0a08069021618241319227012b000409c400b810e059c14f837904c6027c0058219272a00b4135834f06c205840df8247042e0bdc0d092288017021c0a18167053e002c014800111620864135834f005a02542628179017d027e0b3808702860a7c02b8403007603d410c8003005a008c135834f013e02f4304810b8852042a05ec1170291027e90a9211017a3fd4227809e81eb021c005803b0286059c0b68001116203d444f812906ae05e404a4129885248ec599812881eb485c0bc920c810f0a7c02b800b04d6504c043836928e2549409e40bfa2f6470c0dd9240810f0dec07b818480af050c0b3826300ae03d400580bf246a4894262841d043221fc917802d0b7e34b48b9808724660dbc0c440bf8286059c02b80f50016054c4308219004602fc0c6816b22e1063622685630e8648a20b5c90d22f5054e0a18167053e015c07a800b043200b4011826b017e0d3c2268607029348ac04f917080af054c0a1816701ea00ec10c829f282600b4011826b069e015c8b98ffb089a027c919814907f216fc30784fc813f15a43c4932680af08640169177053e09ac1a782190046504c2648057013e46fc0a4c36106de052204fd001013e2d320a9c14302ce03d410c802d004605ac0a9846e82d7086401184411ff5054e44a9236827b0f541eb946d032503d60b3803b242502f687d944322d9015e18c85c48017002c1e6803b0016050c0b3805701ea1c341e28001113e22c44498139244e131421680bd1ff904e6449889f124503d60a18167017a01a202bc00b0786050a005c00b0286059c01d805701ea48949078001113e1a4c37f84c50c122f4422385c11ff5002e0a181670076015c07a81390016050c0b38057027a13240a181670076015c07a8861011245c209ec8bf02d5002e0a181670076) (q (ReplayFast.packedGroup 6 0x8c13a800b021a01e402e803d00ca019c0358113013202241cc802080d70b3473d80012596052494a402180ce002c2128067021a01940398079040e044c04c867d00e201d407983eb0ae600840a6946d06360cec2f8806b0b6214ba03ac067001601e402e80748113008403ac2bb07be46b2033c00b021a01e402e803d00ca01d404486e9092e1b24033408980ea0434005807900ba019404484990b42043a044c03d011209a436b806780b204340338022811312c420082610b4202443484075821a1004005807900ba00f4032802304d64f6c133834f04da02241ea83690bc61e64045813f00ea05443a4821f067607cc29088451122024c37785a10d221b6c396849d08fe4a4a049c5e3027e1d241a786e50e7215e405490f28117125c36886f080eb002c13593db01120f541b485e3021a099c136807900ba019409f81510e920d3c086802300ea0f1c1a6407585ee01d2044d3db021a002c03c805d007a019401185ff28da51c4a00870b00cf373c964405d80ba1974043826b27b6019a02ec0a5010e094c02e408785461a4c2ff8287016a09a2042c13f092d01e6086806500460c447ed402181e600842b9830680df0c440114067aa4a0eb42ff825301090196043806f00ca01e403383df22e102160dc874702cd019e043822d165609b4037834f00cd01e60378b2b04da08b41a7808700d2002c9008a29291501be116834f010e01a400586c500864824093948a80cb2cac13682a527b608b4015808700d2002c013808906c236f448e80f103960b2c26181bf00de0324032814b07b2192c2ac8d2105ee5494042808b0d8a010c03c8d572411022e034808b2242355c900408b811648643b584328117355c8a3913b016244ba042c08700d2002c04286c5008641aa042d0411aae4152037c06f01c20212044c2a527b608b4043800b06d20734044808500de0322044c22d00160a949ed8369075a047c0138b2b04da0d3c04380e12a4a0224045804323d60444030c06120a9022e116800b054a4f6c1b483ad2a4a0224043806901161b140889200811708b400582a527b60da41d69525011201a408892088113021c034800b2916010c8a382752221021e00580bb012e08b415284df27b604f41b481cd0c21021600580850d8a4fe47e24085a7f23efa03cd14d2256446c89c914322b612843b04061831e0e240d587ef036201e406580c08017002c03494e9001500e621d8038803f04a4934400b8016009400f40518116448a012c10d03f5007e005802520160cf4369803d08e2007c011804b81ca49a201ec093028d009600583bb0026402a005c03d00160094009824d00b50096012800b021a402a01ec00b007a505c0ce403d80160d7400a8279110d0096005843b004a00e600a827e804b002c11d829f042e09ac17b804a802b0d7437d400b8016001c01182a507de00a4116834f16560a24021911120aa015c0978c0b0b7e1b3c1aa400d9f2617fc1eb80848017002c012806924ae01a400580510052003400a803d007201a490380fd24c249a40be90bc807b03b4006c00d00160094030806900a200a4043826d1656492c386803924ae498485e84c501be2ccc01e834f0185021e034808727f2354c152834f004600e44bf408780d2495c043809d0112036c9309127017e492a06dc11b01f902fe083844b077d022608e91fd2402413c083910a810f008c01c83b480ff02fc134406180d2009401c8061045a09a4139802280c301a41a7814280a30fbc152806900a223bc0308367004a01fc1fe8065017e0b8492b8da921720f4c84e407f87de0a940348051004a021c044807f21710226034805117ee3174012806900a223bc13683ef054a0184011808717ee121c03f8039166e42ca043c06924ad01fe034805124d201a41f782a500a223bc0308367004a01fc1fe8065017e0b846d4407f8112492a030c023004a494466a8c592241002e0348ff3001622f40888fce8017002c805400d80c20034805800d000e010c7fc406182b2002a006c1eb020200941e681eb024601fc03480db004201840928005001a3e4c9d28255010e09a413594a704a60c8a030c14d00c20df2092c021026604dc1d881af04a60c6a030c06102c9036e0118007079a154c5fb82f10046001c1e6802502460b84685926105a636a40da407f8d260f3437f802500d22cac152822d17963e4c13683ef1816549406d836300fe095409281bf02460b4434886db04a6111c006849d037206bc26d812d026a05d40bb800724860b841b9924482ef47f41ef916c82eb05d40038039283105d690383df22ed058e00d80aa81671c34059853082af07f488f41019c3a11cc3b485b306f9038e02188aa808f001c0b0404382c6010c0868007004600ac90f40438086058c0038047065e0434236407f84aa37ba023c10d000e008c1528b2b0512011c03f81010d4631b203fc10d245e484482c820105760f7c29b92391ac645d2023c10d000e1a7c029804705760f7c599921502ea45b2023c69f021a001c10382bb16660e3403f92148087058c0bb8043000e0434011848116560a94116828907de0d3c8df85d1267e011c90a81eb2421011e003810d065e038a021c1630a26001c08680230902010c59582a5045a0a241f7834f237e055c2e8804701c505de0b180d3000e043401184811656) (ReplayFast.packedGroup 6 0x8b45958381003d003e010800d001e01a401e9260801f003c0f3403d8d8a01a4007802124e500e60058035008a449c422818f0229003e29b802101da00e40078069001a00cc014873524d100ee28685012a59003e1fe8699001600d400d800f050651e402d9441018e042a01cc3fd01da1a649d48021001a00e400d800f24ba498c0559251005e187ca2c4039801a00f4010c00b021a008434c83fd0d221c342a585490fa6020c0058035004603440c140218d320ff4348810d001a00cc014853700420434003870900a61cd402b4021821a003401980290a6e0084012c04b246900860868c5d0096318200fc11f06d1003e34d804127ea0a2c343400d801a00cc0058035004202ec01d802528da003c089809903ae15cc00f8003009e378200fc00d003e00940078039001600d401f81410426029201cc025001600d405d867b05ee007c01181fd001a00cc010803904da1d64035924a8073002c01a80b90089003e01d801f001600d4039800d080200cc01c801d0092003a01cc1fd001600d434c84ad1a3e00e409584cf0dfe19d440b847d0231012601282f7001600d405d801f004601243fd809e804b002c01a80bb003e008c025803b004a01260058035017601cc00f8033001a00841c4930d000619ec01181fd009209b40f98d91043e00fc02a9248807f025401f941f271d012600f8033001a0e24986800b006a02ec0398267052e039c1348021000619ec01181fd0b220f74026403b801600d405d8073003e008c0fe800d0066008407980cf0092012c01d838904da4c341338591052e0f74073804d810e11e4937827b0099012e041800a8093033c005826904d609b41478b110077014416680d310d6471488e80a7249d00e624c94d30255009600f800b006a02ec03981fd0066212c012826b0092076c0a78347069606e400e8699095a347c267808f027d0096012827d1096002c01a80bb00e6007c0fe800d0066008401c84cf007612640bf81310276200c2d78371012a11f40d1801c8077002c01a82c28073098404540259096007c005803500e6099c04b801c803f002c01a80bb001a00cc11a869b05420a0c13382690546007c012933301f50096098813b00ce4d7a00fc2830d36002c01a881303fe0cec05a949c801b00cc0058035017600341ea808503ae007c11a869b05420a0c033809128ba04c200fc29b006600e400580350176008c00f94e5004a1b4c025401f801600e401a80bb004a07f40198001118e0a6c934800d07aa02140eb85bf0bc2146c01d8559029e04d4187801e810b17ac35840678686048201cc03300d200b401c823505060c2ca3e8267053a076a020c02d1b5e0aa40df830b00810156005808920c649540c090b480830aa411c821a806701041368067006602e40f9403b83b20212019c0410512024c005806700aa00cc034826d0462089410f800b006a07f40a9803f2176495483380a306f6499c044803b030d028e0058035093a12b46d681870fe61134446840a807f1a4c37f84e30d7a02542db803e813f0374005405580aa002c04180678066019a02ac03300aa019e049802280ab00cc034806700a9024e0208289001600d415280d480cf00cc0349261006601a4020806707fe02f40084067801609b4033828907de0a94046c28f0126023492a4093859a21146c890bb013e419a033c69326b23e541f782a5054607ac168844700ce42d485c816d217d019e30492568083024c01980670082099c04b82a507ca002c01a807301ce07f40118069014611e4188804d806a0964845903d223a013489280cd08a22972051c8ef1f2a028a020c26711de019c04b81fd054a01cc0198023051e3e5400588590b360b94171804101471a4c0b5404180160894106884911c24c3401a804101e9025e34c84ad1216347a020c8910fd6002c22d80412279019e019826700ce1b14152828f012e002c011880d10b1025e1338269069e0a94019806900ce1b1401181272241019e13382a5004601a40058267051e23bc939822500cd024e1338f9506450226220800a806700cc7ca80ac8067022411d83410676093c1a380970126043407882a105060bac09b88ef0ab2522c03a803300f2002404e80a3248a1b1492740a38a7e0c9a04ed26d0d8a497204bc08906820cdc11d833b068e07f407c8093021a03c400582a10506178c098813704ce09a407d8559051e05fc261813f093215cc24e809720c203a48594097801637f47b89252812703c407b409186722fba044c69b050609a40ff834f05be037a03cd25b0d8a494203ad0b70d8a4302019c10d001636a4019925e80430a7ca098173004101be005803500cb02ec011405d889a05c4598403d80d24982009c44d0f86125405187d88017004c021800b00e2035c009c071002600f493040558622522a024c26900aa09aa01ec10d00ca008c00982cd03b90086034829f094a0e82009c071009200840058013201200f492381fd00ba494c5ad9266802701c401080131f9e004c038802100160174037800102ae345c937406f80e2008401e911c8027004c038802103fa401c01d93632009004e0098065002601ba024c04900e353a40344049804201c405d8fcf062201240114071804200f4925802100160174004806b800249bc68b92568027004c1dd406784ae0832010c10d00ca))) (q (ReplayFast.packedGroup 5 0x240008893001e006492190b302de492200cc0710016001c004801524aa0424831400f9aa603bc1a781270045001e038800f000e00649344007801a00cc0868021000e00a40118027165608b4152826d05120d3c0218060803301c4001800d17ee4984038800300661cd40f091c4802700c4921400f80e2000c009800f0d8a00648958333249d006600186c5001a00cc08680290e6a012c88d853f242d004e038800d013a010c006800f021a0092007c003001a00cc8f5800f251203fc897400f8032002c086801b00460894007800d003e14fc89d8013211d007e007800d0066002c0008c5d1126215c04d401b8066002c01a8b2b045a0a9414482870206032200cc0710035003e00c801b001e218438780ae8037000c006803323d64914932807d22410066015802e802b0174005400f8d3601a2001c003097212dc00f803b001e127434c83fd001a00cc01c803d007e006400a80450036448a00ad11f04c60de414f802d00d229dc60f8daf0029006687e802900820d7400c40458ba20d7c07588ad0916131402293a9225101169d488bd212d00fe01e8039000612e425b801f0076003c34c83fd001a448489d9145275201a40b1914a807b198c01c8003097a12740068033005201a4005906907121fbc0c7811700f609b40668b2b217900ee079825f0ae602ca01cc01f000612f424e800d0066043400380290046008407190551742045a010c007021a038c888401f801600d400184bd096e00cc253801f004200be086804b0045008600d8003097a12740068021291600bc006803323d61b148e8402f8016045c0c7838904da1fbc595807b019a01d2010d0650d8a41aa00dc0690d32006c020828b040a0dfc00cc29f183d003e00184b709721a64017815d082a15dc2aa40038d320ff4006800f18d201a401093a90006011c930800580220582001c021001e31a4034800d007a001c001801924c1000e34c83fd00424ea40078427000a000c634800b006a54ac9ac8123020a02dc09b4019801e31a40108699084e01a401e80070032002c01c826904d608b4136808c80730d3c0078c6900d20084006869907fa00f40038427003241a400280330052000c0d1800b006a1a4401d87790eba057c37185ab026609b40d88038807b008434c800f084e00640d1815507fa4ea463480690006111c01182a5018a130c01e8aad23fd00f600680e300ad00860078c6900d200340198699084e00640d18447001600d40aa801f0046012c03a802100f2117483480d902b500860068033001e31a40148699084e00640d18155003e01a4011804b00ea522c166886b088e18240539264803f) (q (ReplayFast.packedGroup 4 0x45fc929924307fa1a649d4925900da447a00ac009000649a400380030666449a007c0070d8a000c03892728013003400386c500060024007807124b5003e0048403001a000c005870d00e24e9492a800f23fe0b34422827b223d003e0048003001a01c4201870d000e4e9492a800122fe002c077828320c611ac19f8389248620243f28439223d0036003801500e2001c36280030002003400783d32311003e00680070006000400783d322f9003e34c83fd000e000c00093a9001e05b48c3400f87a6001a006c0070d8a000c000800b001a4624927926d0d32016493a8569060a01da006c0030002461400580070006003492384030e1a4e9492488c3089e018c44f84c3032205a4926400d800603b49344007800e0034038800324c10036038800d001600d407c8064801b0034001924a801b002c220800302ae000c9b1800d0012495a006c00324d1001e18881ed00d2449c001c04b021a01bc0018021000e043436280032235001e08691110007010c08680030046002c01a80bb2451000e050800a8003003c0178071001a498403880070012003c00186c50002496c00a924e801f001c07984030006002c01a8b2b25ee0a0c144801c8003001c201870d274a01c400180f30012003c88e80010271003e038800708061c349d280030016) (ReplayFast.packedGroup 2 0x2e01c4002800300024612002c00b002a003c004800700060014923832f24d606a40408036800b00540078003000a0cbc9254005801600ac00384810022008c02f8005002a00340018013249a05148e24005801e002c1ff800711de0d9c141807f0009002e00a800f0012003400180010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36725 : (runProg 6 (evenMask 217) (s36725,get4 s36725 0) p36725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h25 h50 h51 h57 h58 h69 h74 h85 h89 h115 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s36725 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3395,Z6804,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R Z932 u81 81),Z4568,Z7493,(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5261,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2349 48),(R (R Z6020 u58 58) u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z285,Z3617,Z7016,Z285⟩,⟨(R u85 Z1127 85),Z4905,Z7740,(R u85 Z1127 85)⟩,⟨Z1871,Z5403,Z1871,Z1871⟩,⟨(R u112 Z2483 112),(R Z6197 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3826,(R Z7193 u74 74),(R (R Z480 u2 2) u9 9)⟩,⟨(R u25 Z1374 25),Z5006,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u112 Z2061 112),Z5611,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6376,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z663,Z4084,Z7324,Z663⟩,⟨(R u96 Z1547 96),Z5121,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2230,Z5749,Z2230,Z2230⟩,⟨Z3147,(R (R Z6618 u58 58) u122 122),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3443,Z6856,(R u65 Z116 65)⟩,⟨Z990,Z4735,Z7537,Z990⟩,⟨Z1760,Z5305,Z1760,Z1760⟩,⟨(R u112 Z2387 112),Z6063,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z309,Z3654,Z7061,Z309⟩,⟨(R u85 Z1188 85),Z4923,Z7770,(R u85 Z1188 85)⟩,⟨Z1931,Z5434,Z1931,Z1931⟩,⟨Z2645,(R Z6228 u74 74),Z2645,Z2645⟩⟩,⟨⟨Z545,Z3864,(R Z7219 u74 74),Z545⟩,⟨Z1411,Z5053,Z1411,Z1411⟩,⟨Z2113,Z5652,Z2113,Z2113⟩,⟨Z3026,Z6424,Z3026,Z3026⟩⟩,⟨⟨Z695,Z4151,Z7375,Z695⟩,⟨(R u32 Z1580 32),Z5146,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2255 48),Z5806,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3236 u55 55),(R (R Z6664 u58 58) u122 122),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3489,(R Z6909 u74 74),(R (R Z164 u2 2) u3 3)⟩,⟨Z1021,Z4758,Z7566,Z1021⟩,⟨(R Z1814 u115 115),Z5343,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u112 Z2429 112),Z6108,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3701,Z7106,(R Z347 u69 69)⟩,⟨(R u96 Z1229 96),Z4943,Z7807,(R u96 Z1229 96)⟩,⟨Z1972,Z5474,Z1972,Z1972⟩,⟨(R Z2678 u115 115),(R (R Z6282 u58 58) u122 122),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z573,Z3882,(R Z7263 u74 74),Z573⟩,⟨(R u96 Z1450 96),Z5070,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2154,Z5675,Z2154,Z2154⟩,⟨Z3077,Z6542,Z3077,Z3077⟩⟩,⟨⟨Z742,Z4235,Z7409,Z742⟩,⟨(R u32 Z1630 32),Z5184,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2302,Z5867,Z2302,Z2302⟩,⟨Z3317,Z6724,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z187,Z3534,Z6961,Z187⟩,⟨(R u85 Z1070 85),Z4803,(R (R Z7609 u58 58) u122 122),(R u85 Z1070 85)⟩,⟨Z1850,Z5368,Z1850,Z1850⟩,⟨(R u48 Z2465 48),(R (R Z6158 u58 58) u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z380,Z3760,Z7157,Z380⟩,⟨(R u25 Z1309 25),Z4979,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u119 Z2020 119),Z5511,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6326,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z622,Z4015,(R Z7292 u74 74),Z622⟩,⟨(R u85 Z1506 85),Z5091,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2203,Z5713,Z2203,Z2203⟩,⟨Z3115,Z6576,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4387,Z7454,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5223,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2329,(R Z5964 u74 74),Z2329,Z2329⟩,⟨Z3339,Z6764,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z6811,(R u65 Z25 65)⟩,⟨Z941,Z4600,Z7500,Z941⟩,⟨(R Z1734 u2 2),Z5265,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2359 48),Z6030,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z290,Z3632,Z7036,Z290⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4909,Z7747,(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1885,Z5409,Z1885,Z1885⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6202 u74 74),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z518,Z3830,(R Z7201 u74 74),Z518⟩,⟨Z1385,Z5013,Z1385,Z1385⟩,⟨(R u112 Z2070 112),Z5624,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),(R (R Z6389 u58 58) u122 122),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z669 u69 69),Z4099,Z7331,(R Z669 u69 69)⟩,⟨(R u96 Z1557 96),Z5129,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2235,Z5775,Z2235,Z2235⟩,⟨(R Z3155 u117 117),Z6630,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,Z6863,(R u65 Z126 65)⟩,⟨Z996,Z4741,(R (R Z7543 u58 58) u122 122),Z996⟩,⟨Z1765,Z5312,Z1765,Z1765⟩,⟨Z2401,Z6074,Z2401,Z2401⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3661,Z7075,(R (R Z322 u3 3) u5 5)⟩,⟨(R u119 Z1192 119),Z4928,(R (R Z7779 u58 58) u122 122),(R u119 Z1192 119)⟩,⟨Z1951,Z5444,Z1951,Z1951⟩,⟨(R (R Z2651 u50 50) u51 51),Z6242,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z554,Z3870,(R Z7225 u74 74),Z554⟩,⟨(R u32 Z1419 32),Z5058,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2121,Z5657,Z2121,Z2121⟩,⟨Z3032,(R (R Z6438 u58 58) u122 122),Z3032,Z3032⟩⟩,⟨⟨(R Z719 u74 74),Z4167,Z7382,(R Z719 u74 74)⟩,⟨(R u96 Z1600 96),Z5152,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2269 112),Z5816,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u119 Z3254 119),Z6672,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z174,Z3498,Z6933,Z174⟩,⟨Z1025,Z4772,Z7591,Z1025⟩,⟨Z1819,Z5350,Z1819,Z1819⟩,⟨(R u112 Z2433 112),Z6115,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3708,(R (R Z7134 u58 58) u122 122),(R Z352 u69 69)⟩,⟨(R u96 Z1238 96),Z4950,(R (R Z7820 u58 58) u122 122),(R u96 Z1238 96)⟩,⟨Z1999,Z5488,Z1999,Z1999⟩,⟨(R u118 Z2772 118),Z6290,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z591,Z3886,(R (R (R Z7269 u58 58) u74 74) u122 122),Z591⟩,⟨(R u96 Z1457 96),Z5075,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2164,Z5694,Z2164,Z2164⟩,⟨Z3088,Z6548,Z3088,Z3088⟩⟩,⟨⟨Z749,Z4264,Z7415,Z749⟩,⟨(R u32 Z1636 32),Z5189,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2308,Z5871,Z2308,Z2308⟩,⟨Z3321,Z6741,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z191,Z3559,(R (R Z6968 u58 58) u122 122),Z191⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4828,(R (R Z7615 u58 58) u122 122),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1854,Z5372,Z1854,Z1854⟩,⟨(R u48 Z2471 48),Z6164,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z401,Z3764,(R (R Z7171 u58 58) u122 122),Z401⟩,⟨(R Z1333 u58 58),Z4984,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2025,Z5583,Z2025,Z2025⟩,⟨(R u119 Z2823 119),Z6342,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4027,Z7301,(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1515 u89 89),Z5096,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2209,Z5720,Z2209,Z2209⟩,⟨Z3125,(R (R Z6589 u58 58) u122 122),Z3125,Z3125⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4431,Z7462,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5235,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2334,Z5978,Z2334,Z2334⟩,⟨Z3353,Z6773,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3427,Z6841,(R u65 Z62 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4652,Z7525,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z5277,Z1749,Z1749⟩,⟨(R u48 Z2363 48),Z6038,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3639,(R Z7046 u74 74),(R Z294 u69 69)⟩,⟨(R (R Z1172 u21 21) u55 55),Z4913,Z7753,(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z1897 u5 5),Z5414,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R Z6210 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3854,(R Z7207 u74 74),(R (R Z533 u3 3) u9 9)⟩,⟨Z1403,Z5030,Z1403,Z1403⟩,⟨(R u112 Z2076 112),Z5638,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,Z6398,Z2999,Z2999⟩⟩,⟨⟨Z677,Z4124,Z7356,Z677⟩,⟨(R u96 Z1561 96),Z5137,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2240,Z5784,Z2240,Z2240⟩,⟨(R Z3181 u58 58),(R (R Z6643 u58 58) u122 122),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,(R (R Z6871 u58 58) u122 122),(R u65 Z130 65)⟩,⟨Z1005,Z4745,(R (R Z7549 u58 58) u122 122),Z1005⟩,⟨(R (R Z1789 u3 3) u51 51),Z5320,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2405 48),(R (R Z6090 u58 58) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z333,Z3670,Z7093,Z333⟩,⟨(R u32 Z1203 32),Z4933,Z7785,(R u32 Z1203 32)⟩,⟨(R u118 Z1958 118),Z5449,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2670,Z6258,Z2670,Z2670⟩⟩,⟨⟨Z559,Z3874,(R Z7250 u74 74),Z559⟩,⟨(R u32 Z1426 32),Z5062,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2133,Z5665,Z2133,Z2133⟩,⟨Z3044,Z6446,Z3044,Z3044⟩⟩,⟨⟨Z724,Z4187,(R (R Z7396 u58 58) u122 122),Z724⟩,⟨(R u96 Z1604 96),Z5164,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2279 112),Z5852,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6704 u58 58) u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z178,Z3505,Z6949,Z178⟩,⟨Z1031,Z4776,Z7597,Z1031⟩,⟨Z1834,Z5354,Z1834,Z1834⟩,⟨(R u112 Z2437 112),Z6134,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z359,Z3716,(R (R Z7142 u58 58) u122 122),Z359⟩,⟨(R u96 Z1245 96),Z4957,(R (R Z7831 u58 58) u122 122),(R u96 Z1245 96)⟩,⟨Z2007,Z5498,Z2007,Z2007⟩,⟨(R u118 Z2776 118),Z6298,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z611,Z3983,(R (R (R Z7275 u58 58) u74 74) u122 122),Z611⟩,⟨(R u25 Z1472 25),Z5079,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R (R Z2185 u74 74) u122 122),Z5701,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3103,Z6561,Z3103,Z3103⟩⟩,⟨⟨Z771,Z4288,Z7422,Z771⟩,⟨(R u32 Z1642 32),Z5197,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2313,(R Z5887 u74 74),Z2313,Z2313⟩,⟨Z3325,(R Z6754 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z261,Z3579,Z6994,Z261⟩,⟨(R Z1116 u21 21),Z4859,(R (R Z7630 u58 58) u122 122),(R Z1116 u21 21)⟩,⟨Z1859,Z5382,Z1859,Z1859⟩,⟨(R u112 Z2475 112),(R Z6174 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3771,(R Z7180 u74 74),(R u65 Z443 65)⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z4991,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2039 48),Z5592,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6350,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z647,Z4052,Z7312,Z647⟩,⟨(R u32 Z1523 32),Z5104,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2218,Z5738,Z2218,Z2218⟩,⟨(R Z3131 u57 57),Z6596,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4448,(R (R Z7471 u58 58) u122 122),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5242,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2339,Z5994,Z2339,Z2339⟩,⟨Z3373,Z6792,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3434,Z6847,(R u65 Z68 65)⟩,⟨(R (R Z985 u81 81) u115 115),Z4720,Z7531,(R (R Z985 u81 81) u115 115)⟩,⟨Z1753,Z5293,Z1753,Z1753⟩,⟨(R u112 Z2377 112),Z6048,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3645,Z7053,(R Z298 u69 69)⟩,⟨(R u119 Z1181 119),Z4918,(R (R Z7766 u58 58) u122 122),(R u119 Z1181 119)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5423,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R (R Z6222 u58 58) u74 74) u122 122),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z539,Z3860,(R Z7213 u74 74),Z539⟩,⟨(R Z1407 u89 89),Z5047,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5646,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3018,Z6414,Z3018,Z3018⟩⟩,⟨⟨Z690,Z4140,Z7368,Z690⟩,⟨(R u32 Z1575 32),Z5141,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2248 48),Z5796,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3207 u122 122),Z6652,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨Z159,Z3463,Z6883,Z159⟩,⟨Z1016,Z4749,Z7555,Z1016⟩,⟨Z1800,Z5326,Z1800,Z1800⟩,⟨(R u48 Z2409 48),Z6098,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z343,Z3680,Z7100,Z343⟩,⟨(R u32 Z1215 32),Z4937,(R (R Z7800 u58 58) u122 122),(R u32 Z1215 32)⟩,⟨(R u118 Z1967 118),Z5458,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2674,Z6268,Z2674,Z2674⟩⟩,⟨⟨Z563,Z3878,(R Z7256 u74 74),Z563⟩,⟨(R u96 Z1440 96),Z5066,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2138,Z5669,Z2138,Z2138⟩,⟨(R Z3050 u115 115),Z6535,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z738,Z4220,Z7403,Z738⟩,⟨(R u96 Z1608 96),Z5177,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2286 112),Z5863,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6710,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z183,Z3528,Z6953,Z183⟩,⟨Z1038,Z4781,Z7603,Z1038⟩,⟨Z1845,Z5359,Z1845,Z1845⟩,⟨(R u48 Z2458 48),Z6139,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z374,Z3737,Z7150,Z374⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4969,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u119 Z2015 119),Z5504,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u118 Z2780 118),Z6316,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z616,Z3995,(R Z7281 u74 74),Z616⟩,⟨(R Z1490 u21 21),Z5086,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2189,Z5706,Z2189,Z2189⟩,⟨Z3108,Z6570,Z3108,Z3108⟩⟩,⟨⟨Z775,Z4336,(R (R Z7450 u58 58) u122 122),Z775⟩,⟨(R u96 Z1646 96),Z5211,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2319,Z5956,Z2319,Z2319⟩,⟨Z3331,(R Z6758 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3613,Z7002,(R (R Z268 u2 2) u5 5)⟩,⟨(R u85 Z1122 85),Z4878,Z7734,(R u85 Z1122 85)⟩,⟨Z1867,Z5389,Z1867,Z1867⟩,⟨(R u112 Z2479 112),(R Z6182 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z471,Z3794,(R Z7187 u74 74),Z471⟩,⟨(R u25 Z1362 25),Z4997,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u48 Z2047 48),Z5601,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6366,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z654,Z4067,Z7318,Z654⟩,⟨(R u32 Z1533 32),Z5116,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2225,Z5745,Z2225,Z2225⟩,⟨Z3138,Z6605,Z3138,Z3138⟩⟩,⟨⟨Z920,Z4512,(R (R Z7486 u58 58) u122 122),Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5255,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2343,Z6004,Z2343,Z2343⟩,⟨Z3385,Z6798,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3397,Z6805,(R u65 Z19 65)⟩,⟨(R Z933 u81 81),Z4572,Z7494,(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2350 48),Z6022,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z287,Z3618,(R (R Z7019 u58 58) u122 122),Z287⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4906,Z7741,(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1873,Z5404,Z1873,Z1873⟩,⟨(R u112 Z2484 112),(R Z6198 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3827,(R Z7195 u74 74),(R (R Z483 u2 2) u9 9)⟩,⟨(R u25 Z1375 25),Z5007,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u112 Z2064 112),Z5616,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6377,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R Z665 u69 69),Z4087,Z7325,(R Z665 u69 69)⟩,⟨(R u96 Z1548 96),Z5122,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2231,Z5750,Z2231,Z2231⟩,⟨Z3150,(R (R Z6620 u58 58) u122 122),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3445,Z6857,(R u65 Z117 65)⟩,⟨Z991,Z4736,Z7538,Z991⟩,⟨Z1761,Z5306,Z1761,Z1761⟩,⟨(R u112 Z2388 112),Z6066,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z310,Z3656,Z7062,Z310⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4924,(R (R Z7773 u58 58) u122 122),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R Z1945 u54 54),Z5436,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2646,(R Z6230 u74 74),Z2646,Z2646⟩⟩,⟨⟨Z548,Z3866,(R Z7220 u74 74),Z548⟩,⟨(R Z1412 u89 89),Z5054,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2115,Z5653,Z2115,Z2115⟩,⟨Z3028,Z6426,Z3028,Z3028⟩⟩,⟨⟨Z697,Z4155,Z7376,Z697⟩,⟨(R u32 Z1581 32),Z5147,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2259 48),Z5810,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u119 Z3248 119),Z6666,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3493,(R Z6910 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨Z1022,Z4763,Z7588,Z1022⟩,⟨(R Z1815 u115 115),Z5345,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u112 Z2430 112),Z6110,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3703,Z7128,(R Z348 u69 69)⟩,⟨(R u96 Z1232 96),Z4945,(R (R Z7815 u58 58) u122 122),(R u96 Z1232 96)⟩,⟨Z1977,Z5475,Z1977,Z1977⟩,⟨(R Z2679 u115 115),(R (R Z6284 u58 58) u122 122),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z586,Z3883,(R Z7264 u74 74),Z586⟩,⟨(R u96 Z1451 96),Z5071,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2157 u58 58),Z5679,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3078 u58 58),Z6543,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z746,Z4252,Z7410,Z746⟩,⟨(R u32 Z1632 32),Z5185,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2304,Z5868,Z2304,Z2304⟩,⟨Z3318,(R (R Z6728 u58 58) u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z188,Z3540,Z6962,Z188⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4807,Z7610,(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1851,Z5369,Z1851,Z1851⟩,⟨(R u48 Z2467 48),(R (R Z6160 u58 58) u122 122),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z391,Z3761,(R (R Z7160 u58 58) u122 122),Z391⟩,⟨(R u25 Z1312 25),Z4980,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2021,Z5524,Z2021,Z2021⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6328,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z628,Z4016,Z7293,Z628⟩,⟨(R u85 Z1507 85),Z5092,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2204,Z5715,Z2204,Z2204⟩,⟨Z3119,Z6577,Z3119,Z3119⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4395,Z7455,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5224,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2330,Z5966,Z2330,Z2330⟩,⟨Z3341,Z6765,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,(R (R Z6815 u58 58) u122 122),(R u65 Z27 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4619,Z7522,(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5266,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2360 48),Z6032,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z291,Z3633,(R Z7040 u74 74),Z291⟩,⟨(R u118 Z1139 118),Z4910,Z7748,(R u118 Z1139 118)⟩,⟨(R Z1893 u5 5),Z5410,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u113 Z2508 113),(R Z6206 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z519,Z3831,(R Z7202 u74 74),Z519⟩,⟨Z1394,Z5014,Z1394,Z1394⟩,⟨(R u112 Z2071 112),Z5632,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),(R (R Z6390 u58 58) u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z670 u69 69),Z4119,Z7353,(R Z670 u69 69)⟩,⟨(R u96 Z1558 96),Z5131,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2236,Z5776,Z2236,Z2236⟩,⟨(R Z3156 u117 117),Z6632,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,(R (R Z6866 u58 58) u122 122),(R u65 Z127 65)⟩,⟨Z999,Z4742,Z7544,Z999⟩,⟨Z1770,Z5314,Z1770,Z1770⟩,⟨(R u48 Z2402 48),Z6076,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3663,(R (R Z7079 u58 58) u122 122),(R (R Z323 u3 3) u5 5)⟩,⟨(R u119 Z1193 119),Z4929,Z7780,(R u119 Z1193 119)⟩,⟨(R u118 Z1953 118),Z5445,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2666,Z6244,Z2666,Z2666⟩⟩,⟨⟨Z556,Z3871,(R Z7226 u74 74),Z556⟩,⟨(R u32 Z1420 32),Z5059,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2122,Z5658,Z2122,Z2122⟩,⟨Z3035,(R (R Z6440 u58 58) u122 122),Z3035,Z3035⟩⟩,⟨⟨(R Z720 u74 74),Z4171,(R (R Z7385 u58 58) u122 122),(R Z720 u74 74)⟩,⟨(R u96 Z1601 96),Z5158,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2273 112),Z5834,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u119 Z3255 119),(R (R Z6701 u58 58) u122 122),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z175,Z3500,Z6939,Z175⟩,⟨Z1028,Z4773,(R (R Z7594 u58 58) u122 122),Z1028⟩,⟨Z1821,Z5351,Z1821,Z1821⟩,⟨(R u112 Z2434 112),Z6118,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z353,Z3710,Z7135,Z353⟩,⟨(R u96 Z1241 96),Z4951,Z7821,(R u96 Z1241 96)⟩,⟨(R Z2002 u55 55),Z5489,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 Z2773 118),Z6292,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z599,Z3975,(R Z7270 u74 74),Z599⟩,⟨(R u96 Z1458 96),Z5076,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2167,Z5695,Z2167,Z2167⟩,⟨(R Z3099 u122 122),(R (R Z6557 u58 58) u122 122),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z761,Z4268,Z7416,Z761⟩,⟨(R u32 Z1637 32),Z5190,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2310,Z5872,Z2310,Z2310⟩,⟨Z3322,(R Z6748 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z192,Z3560,Z6970,Z192⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4839,Z7616,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1856,Z5376,Z1856,Z1856⟩,⟨(R u112 Z2472 112),Z6166,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z403,Z3765,(R Z7174 u74 74),Z403⟩,⟨(R (R Z1354 u74 74) u89 89),Z4985,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2030,Z5587,Z2030,Z2030⟩,⟨(R u119 Z2833 119),Z6344,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4031,(R (R Z7304 u58 58) u122 122),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5097,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2212,Z5724,Z2212,Z2212⟩,⟨(R Z3127 u57 57),(R (R Z6590 u58 58) u122 122),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4432,(R (R Z7465 u58 58) u122 122),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5237,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2335,Z5980,Z2335,Z2335⟩,⟨Z3357,Z6783,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3430,Z6842,(R u65 Z64 65)⟩,⟨Z967,Z4671,(R (R Z7528 u58 58) u122 122),Z967⟩,⟨Z1750,Z5280,Z1750,Z1750⟩,⟨(R u48 Z2364 48),Z6040,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3641,(R Z7047 u74 74),(R Z295 u69 69)⟩,⟨(R u85 Z1175 85),Z4914,(R (R Z7756 u58 58) u122 122),(R u85 Z1175 85)⟩,⟨Z1899,Z5415,Z1899,Z1899⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6211 u74 74),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3856,(R Z7208 u74 74),(R (R Z534 u3 3) u9 9)⟩,⟨Z1404,Z5031,Z1404,Z1404⟩,⟨Z2083,Z5642,Z2083,Z2083⟩,⟨Z3005,Z6400,Z3005,Z3005⟩⟩,⟨⟨Z678,Z4128,(R (R Z7359 u58 58) u122 122),Z678⟩,⟨Z1572,Z5138,Z1572,Z1572⟩,⟨Z2242,Z5785,Z2242,Z2242⟩,⟨(R Z3182 u54 54),(R (R Z6644 u58 58) u122 122),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z139,Z3458,Z6872,Z139⟩,⟨Z1010,Z4746,Z7550,Z1010⟩,⟨(R (R Z1791 u3 3) u51 51),Z5321,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2406 48),(R (R Z6092 u58 58) u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z334,Z3672,Z7097,Z334⟩,⟨(R u32 Z1206 32),Z4934,(R (R Z7794 u58 58) u122 122),(R u32 Z1206 32)⟩,⟨Z1959,Z5453,Z1959,Z1959⟩,⟨Z2671,Z6260,Z2671,Z2671⟩⟩,⟨⟨Z560,Z3875,(R Z7251 u74 74),Z560⟩,⟨(R u32 Z1430 32),Z5063,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2134,Z5666,Z2134,Z2134⟩,⟨(R Z3046 u115 115),Z6448,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z735,Z4207,Z7397,Z735⟩,⟨(R u96 Z1605 96),Z5167,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2280 112),Z5857,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6705 u58 58) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z180,Z3506,Z6950,Z180⟩,⟨Z1035,Z4777,Z7598,Z1035⟩,⟨Z1840,Z5355,Z1840,Z1840⟩,⟨Z2453,Z6136,Z2453,Z2453⟩⟩,⟨⟨Z363,Z3719,Z7143,Z363⟩,⟨(R u96 Z1247 96),Z4959,(R (R Z7840 u58 58) u122 122),(R u96 Z1247 96)⟩,⟨(R u119 Z2009 119),Z5499,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u118 Z2777 118),Z6300,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z612 u74 74),Z3984,(R Z7276 u74 74),(R Z612 u74 74)⟩,⟨Z1476,Z5081,Z1476,Z1476⟩,⟨(R (R Z2186 u74 74) u122 122),Z5702,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R Z3104 u122 122),Z6564,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z772,Z4312,Z7444,Z772⟩,⟨(R u96 Z1643 96),Z5202,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2314,(R (R Z5943 u58 58) u122 122),Z2314,Z2314⟩,⟨Z3326,(R Z6755 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z262,Z3589,(R (R Z6998 u58 58) u122 122),Z262⟩,⟨(R (R Z1117 u21 21) u54 54),Z4861,(R (R Z7631 u58 58) u122 122),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1860,Z5383,Z1860,Z1860⟩,⟨(R u112 Z2476 112),(R Z6176 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R Z7182 u74 74),(R u65 Z447 65)⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z4992,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2041 48),Z5595,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6352,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z648,Z4055,Z7313,Z648⟩,⟨(R u32 Z1530 32),Z5105,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2219,Z5742,Z2219,Z2219⟩,⟨Z3132,Z6598,Z3132,Z3132⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4452,Z7473,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1659,Z5247,Z1659,Z1659⟩,⟨Z2340,Z5996,Z2340,Z2340⟩,⟨Z3375,Z6793,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3436,Z6848,(R u65 Z71 65)⟩,⟨(R (R Z986 u81 81) u115 115),Z4732,Z7532,(R (R Z986 u81 81) u115 115)⟩,⟨Z1754,Z5298,Z1754,Z1754⟩,⟨(R u112 Z2378 112),Z6050,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z299,Z3647,Z7054,Z299⟩,⟨(R u85 Z1185 85),Z4920,(R (R Z7767 u58 58) u122 122),(R u85 Z1185 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5431,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R (R Z6223 u58 58) u74 74) u122 122),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z541,Z3861,(R Z7214 u74 74),Z541⟩,⟨(R Z1408 u89 89),Z5048,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5648,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6416,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z692,Z4143,Z7369,Z692⟩,⟨(R u32 Z1576 32),Z5143,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2249 48),Z5797,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3211,(R (R Z6661 u58 58) u122 122),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z160,Z3465,(R (R Z6898 u58 58) u122 122),Z160⟩,⟨Z1017,Z4751,Z7556,Z1017⟩,⟨Z1809,Z5331,Z1809,Z1809⟩,⟨(R u48 Z2410 48),(R Z6102 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z344,Z3684,Z7101,Z344⟩,⟨(R u32 Z1218 32),Z4939,Z7801,(R u32 Z1218 32)⟩,⟨Z1968,Z5459,Z1968,Z1968⟩,⟨(R Z2675 u115 115),Z6269,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z564,Z3879,(R Z7257 u74 74),Z564⟩,⟨(R u96 Z1444 96),Z5067,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2141,Z5671,Z2141,Z2141⟩,⟨(R Z3051 u115 115),Z6536,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z739,Z4228,Z7404,Z739⟩,⟨(R u32 Z1627 32),Z5178,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2287 112),Z5864,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6712,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3530,(R (R Z6956 u58 58) u122 122),Z184⟩,⟨Z1039,Z4787,Z7604,Z1039⟩,⟨Z1846,Z5360,Z1846,Z1846⟩,⟨(R u48 Z2460 48),Z6142,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z377,Z3756,Z7152,Z377⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4970,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2016,Z5505,Z2016,Z2016⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6318,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R Z617 u74 74),Z4007,(R Z7282 u74 74),(R Z617 u74 74)⟩,⟨(R u85 Z1500 85),Z5087,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2191,Z5707,Z2191,Z2191⟩,⟨Z3109,Z6571,Z3109,Z3109⟩⟩,⟨⟨Z777,Z4344,Z7451,Z777⟩,⟨(R u96 Z1647 96),Z5213,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2326,Z5958,Z2326,Z2326⟩,⟨Z3333,(R (R (R Z6761 u58 58) u74 74) u122 122),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3614,(R (R Z7006 u58 58) u122 122),(R (R Z269 u2 2) u5 5)⟩,⟨(R u85 Z1124 85),Z4900,Z7735,(R u85 Z1124 85)⟩,⟨Z1868,Z5397,Z1868,Z1868⟩,⟨(R u112 Z2480 112),(R Z6183 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z472,Z3799,(R Z7188 u74 74),Z472⟩,⟨(R u25 Z1371 25),Z4999,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u48 Z2048 48),Z5602,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2865 u55 55),Z6370,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z656,Z4072,Z7319,Z656⟩,⟨(R u32 Z1534 32),Z5117,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2226,Z5746,Z2226,Z2226⟩,⟨Z3141,Z6606,Z3141,Z3141⟩⟩,⟨⟨Z922,Z4519,(R (R Z7487 u58 58) u122 122),Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5258,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2344,Z6006,Z2344,Z2344⟩,⟨Z3392,Z6799,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3399,Z6808,(R u65 Z21 65)⟩,⟨(R Z934 u81 81),Z4588,Z7495,(R Z934 u81 81)⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨(R u48 Z2351 48),Z6024,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z288,Z3619,Z7025,Z288⟩,⟨(R u85 Z1129 85),Z4907,(R (R Z7745 u58 58) u122 122),(R u85 Z1129 85)⟩,⟨Z1874,Z5405,Z1874,Z1874⟩,⟨(R u112 Z2485 112),(R Z6199 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3828,(R Z7196 u74 74),(R (R Z484 u2 2) u9 9)⟩,⟨(R u25 Z1376 25),Z5011,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u112 Z2065 112),Z5618,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2872 119),Z6378,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z666 u69 69),Z4088,(R (R Z7329 u58 58) u122 122),(R Z666 u69 69)⟩,⟨(R u96 Z1549 96),Z5126,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2232,Z5751,Z2232,Z2232⟩,⟨(R Z3152 u117 117),Z6622,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3446,(R (R Z6860 u58 58) u122 122),(R u65 Z118 65)⟩,⟨Z992,Z4737,Z7539,Z992⟩,⟨Z1762,Z5309,Z1762,Z1762⟩,⟨(R u112 Z2389 112),Z6068,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z320,Z3658,(R (R Z7065 u58 58) u122 122),Z320⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4926,Z7774,(R u119 (R u85 Z1190 85) 119)⟩,⟨(R Z1948 u54 54),Z5437,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2647,Z6234,Z2647,Z2647⟩⟩,⟨⟨Z550,Z3868,(R Z7221 u74 74),Z550⟩,⟨Z1413,Z5056,Z1413,Z1413⟩,⟨Z2116,Z5654,Z2116,Z2116⟩,⟨Z3029,Z6428,Z3029,Z3029⟩⟩,⟨⟨Z706,Z4163,(R (R Z7380 u58 58) u122 122),Z706⟩,⟨(R u32 Z1582 32),Z5148,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2260 48),Z5813,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u119 Z3251 119),Z6668,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z172,Z3495,(R (R (R Z6914 u58 58) u74 74) u122 122),Z172⟩,⟨Z1023,Z4768,Z7589,Z1023⟩,⟨(R Z1817 u115 115),Z5346,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u112 Z2431 112),Z6113,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3704,Z7129,(R Z349 u69 69)⟩,⟨(R u96 Z1235 96),Z4946,(R (R Z7816 u58 58) u122 122),(R u96 Z1235 96)⟩,⟨Z1990,Z5476,Z1990,Z1990⟩,⟨(R u49 Z2698 49),Z6286,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z588,Z3884,(R Z7265 u74 74),Z588⟩,⟨(R u96 Z1452 96),Z5072,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2158,Z5692,Z2158,Z2158⟩,⟨Z3086,Z6544,Z3086,Z3086⟩⟩,⟨⟨Z747,Z4256,Z7413,Z747⟩,⟨(R u32 Z1633 32),Z5186,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2306,Z5869,Z2306,Z2306⟩,⟨Z3319,Z6730,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z189,Z3553,Z6963,Z189⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4814,Z7611,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1852,Z5370,Z1852,Z1852⟩,⟨(R u48 Z2468 48),Z6162,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z392,Z3762,Z7161,Z392⟩,⟨(R u25 Z1315 25),Z4981,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u119 Z2022 119),Z5537,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2821 119),(R (R Z6338 u58 58) u122 122),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z634,Z4023,Z7297,Z634⟩,⟨Z1508,Z5093,Z1508,Z1508⟩,⟨Z2205,Z5716,Z2205,Z2205⟩,⟨Z3120,Z6578,Z3120,Z3120⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4399,(R (R Z7458 u58 58) u122 122),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5226,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2332,Z5970,Z2332,Z2332⟩,⟨Z3351,Z6766,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3420,Z6839,(R u65 Z32 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4620,Z7523,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5267,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2361 48),(R Z6034 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z292,Z3635,(R Z7043 u74 74),Z292⟩,⟨(R u118 Z1140 118),Z4911,(R (R Z7751 u58 58) u122 122),(R u118 Z1140 118)⟩,⟨(R Z1894 u5 5),Z5411,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u113 Z2509 113),(R Z6207 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z522,Z3832,(R Z7205 u74 74),Z522⟩,⟨Z1395,Z5016,Z1395,Z1395⟩,⟨(R u112 Z2073 112),Z5633,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R (R Z6392 u58 58) u122 122),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z671,Z4120,Z7354,Z671⟩,⟨(R u96 Z1559 96),Z5133,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2237,Z5781,Z2237,Z2237⟩,⟨(R Z3157 u117 117),(R (R Z6641 u58 58) u122 122),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3454,Z6867,(R u65 Z128 65)⟩,⟨Z1001,Z4743,Z7545,Z1001⟩,⟨(R Z1787 u3 3),Z5315,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2403 48),Z6078,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3665,Z7088,(R (R Z326 u3 3) u5 5)⟩,⟨(R u119 Z1194 119),Z4931,Z7781,(R u119 Z1194 119)⟩,⟨(R u118 Z1956 118),Z5447,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2668,Z6254,Z2668,Z2668⟩⟩,⟨⟨Z557,Z3872,(R Z7248 u74 74),Z557⟩,⟨(R u32 Z1424 32),Z5060,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2130,Z5660,Z2130,Z2130⟩,⟨Z3037,Z6442,Z3037,Z3037⟩⟩,⟨⟨Z721,Z4172,Z7386,Z721⟩,⟨(R u96 Z1602 96),Z5159,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2274 112),Z5837,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3260,(R (R Z6702 u58 58) u122 122),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z176,Z3501,(R (R Z6943 u58 58) u122 122),Z176⟩,⟨Z1029,Z4774,Z7595,Z1029⟩,⟨Z1822,Z5352,Z1822,Z1822⟩,⟨(R u112 Z2435 112),Z6120,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z354,Z3713,Z7137,Z354⟩,⟨(R u96 Z1242 96),Z4953,Z7822,(R u96 Z1242 96)⟩,⟨Z2004,Z5493,Z2004,Z2004⟩,⟨(R u118 Z2774 118),Z6294,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z600,Z3976,(R Z7271 u74 74),Z600⟩,⟨Z1463,Z5077,Z1463,Z1463⟩,⟨(R Z2183 u122 122),Z5697,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3100 u122 122),(R (R Z6558 u58 58) u122 122),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z767,Z4276,Z7417,Z767⟩,⟨(R u32 Z1639 32),Z5192,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2311,Z5875,Z2311,Z2311⟩,⟨Z3323,(R Z6750 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z193,Z3561,Z6992,Z193⟩,⟨Z1095,Z4848,Z7617,Z1095⟩,⟨Z1857,Z5379,Z1857,Z1857⟩,⟨(R u112 Z2473 112),(R Z6170 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z404,Z3767,(R Z7175 u74 74),Z404⟩,⟨(R (R Z1355 u89 89) u122 122),Z4986,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u48 Z2032 48),Z5588,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6346,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4035,Z7310,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5100,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2214,Z5727,Z2214,Z2214⟩,⟨(R Z3128 u57 57),(R (R Z6592 u58 58) u122 122),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z883,Z4436,Z7466,Z883⟩,⟨(R u96 Z1656 96),Z5240,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2336,Z5990,Z2336,Z2336⟩,⟨Z3359,Z6786,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3432,(R (R Z6845 u58 58) u122 122),(R u65 Z65 65)⟩,⟨Z968,Z4672,Z7529,Z968⟩,⟨Z1751,Z5286,Z1751,Z1751⟩,⟨(R u112 Z2375 112),Z6042,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3642,(R (R (R Z7050 u58 58) u74 74) u122 122),(R Z296 u69 69)⟩,⟨(R u85 Z1177 85),Z4915,Z7757,(R u85 Z1177 85)⟩,⟨(R Z1919 u69 69),Z5416,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2551 113),(R Z6212 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3858,(R Z7209 u74 74),(R (R Z536 u3 3) u9 9)⟩,⟨Z1405,Z5041,Z1405,Z1405⟩,⟨Z2084,Z5643,Z2084,Z2084⟩,⟨Z3006,Z6410,Z3006,Z3006⟩⟩,⟨⟨Z679,Z4132,Z7362,Z679⟩,⟨(R u32 Z1573 32),Z5139,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2243 48),Z5787,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3184 u54 54) u58 58),Z6646,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z6873,Z141⟩,⟨Z1014,Z4747,Z7551,Z1014⟩,⟨Z1796,Z5322,Z1796,Z1796⟩,⟨(R u48 Z2407 48),Z6094,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z335,Z3675,Z7098,Z335⟩,⟨(R u32 Z1209 32),Z4935,(R (R Z7795 u58 58) u122 122),(R u32 Z1209 32)⟩,⟨(R u118 Z1960 118),Z5454,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2672,Z6262,Z2672,Z2672⟩⟩,⟨⟨Z561,Z3876,(R (R (R Z7254 u58 58) u74 74) u122 122),Z561⟩,⟨(R u32 Z1431 32),Z5064,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2135,Z5667,Z2135,Z2135⟩,⟨(R Z3047 u115 115),Z6533,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z736,Z4212,Z7401,Z736⟩,⟨(R u96 Z1606 96),Z5172,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2281 112),Z5859,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6706 u58 58) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z181,Z3510,Z6951,Z181⟩,⟨Z1036,Z4778,Z7599,Z1036⟩,⟨Z1843,Z5356,Z1843,Z1843⟩,⟨(R u48 Z2456 48),Z6137,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z365,Z3724,Z7145,Z365⟩,⟨(R u25 Z1255 25),Z4960,(R (R Z7841 u58 58) u122 122),(R u25 Z1255 25)⟩,⟨Z2010,Z5500,Z2010,Z2010⟩,⟨(R u118 Z2778 118),Z6310,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z613 u74 74),Z3987,(R Z7277 u74 74),(R Z613 u74 74)⟩,⟨Z1482,Z5082,Z1482,Z1482⟩,⟨(R (R Z2187 u74 74) u122 122),Z5704,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3105,Z6566,Z3105,Z3105⟩⟩,⟨⟨Z773,Z4320,Z7446,Z773⟩,⟨(R u96 Z1644 96),Z5203,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2315,Z5951,Z2315,Z2315⟩,⟨Z3327,(R Z6756 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z263,Z3591,Z6999,Z263⟩,⟨(R (R Z1119 u21 21) u54 54),Z4862,Z7632,(R (R Z1119 u21 21) u54 54)⟩,⟨Z1865,Z5384,Z1865,Z1865⟩,⟨(R u112 Z2477 112),(R Z6178 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3774,(R (R (R Z7185 u58 58) u74 74) u122 122),(R u65 Z450 65)⟩,⟨(R (R Z1359 u74 74) u122 122),Z4995,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u48 Z2044 48),Z5597,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6361,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z650,Z4056,Z7314,Z650⟩,⟨(R u32 Z1531 32),Z5110,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2223,Z5743,Z2223,Z2223⟩,⟨Z3135,Z6600,Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4467,(R (R Z7476 u58 58) u122 122),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5250,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2341,Z5998,Z2341,Z2341⟩,⟨Z3380,Z6796,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3437,Z6850,(R Z87 u74 74)⟩,⟨(R (R Z988 u81 81) u115 115),Z4733,Z7533,(R (R Z988 u81 81) u115 115)⟩,⟨Z1756,Z5303,Z1756,Z1756⟩,⟨(R u112 Z2385 112),Z6052,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z300,Z3649,Z7055,Z300⟩,⟨(R u85 Z1186 85),Z4921,Z7768,(R u85 Z1186 85)⟩,⟨Z1924,Z5432,Z1924,Z1924⟩,⟨(R u113 Z2558 113),(R (R (R Z6224 u58 58) u74 74) u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z542,Z3862,(R Z7217 u74 74),Z542⟩,⟨(R Z1409 u89 89),Z5050,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2110,Z5649,Z2110,Z2110⟩,⟨(R (R Z3023 u51 51) u57 57),Z6418,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z693,Z4147,Z7371,Z693⟩,⟨(R u32 Z1578 32),Z5144,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2253 48),Z5801,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,(R (R Z6662 u58 58) u122 122),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z161,Z3467,(R Z6904 u74 74),Z161⟩,⟨Z1018,Z4755,(R (R Z7564 u58 58) u122 122),Z1018⟩,⟨(R Z1812 u115 115),Z5340,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2411 48),(R Z6104 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z345,Z3697,(R (R Z7104 u58 58) u122 122),Z345⟩,⟨(R u32 Z1219 32),Z4940,(R (R Z7805 u58 58) u122 122),(R u32 Z1219 32)⟩,⟨(R u118 Z1969 118),Z5463,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2676 u115 115),Z6270,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z565,Z3880,(R Z7259 u74 74),Z565⟩,⟨(R u96 Z1445 96),Z5068,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2143,Z5673,Z2143,Z2143⟩,⟨Z3052,Z6537,Z3052,Z3052⟩⟩,⟨⟨Z740,Z4231,Z7405,Z740⟩,⟨(R u32 Z1628 32),Z5182,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2292,Z5865,Z2292,Z2292⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6714 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3531,Z6957,Z185⟩,⟨Z1040,Z4789,Z7605,Z1040⟩,⟨Z1847,Z5362,Z1847,Z1847⟩,⟨(R u48 Z2462 48),Z6146,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z378,Z3758,(R (R Z7155 u58 58) u122 122),Z378⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4971,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u119 Z2017 119),Z5506,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6322,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z618,Z4011,(R (R (R Z7290 u58 58) u74 74) u122 122),Z618⟩,⟨(R u85 Z1501 85),Z5089,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2193,Z5711,Z2193,Z2193⟩,⟨Z3113,Z6573,Z3113,Z3113⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4352,Z7452,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5214,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2327,Z5960,Z2327,Z2327⟩,⟨Z3335,(R Z6762 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3615,Z7009,(R (R Z270 u2 2) u5 5)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4903,(R (R Z7738 u58 58) u122 122),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1869,Z5398,Z1869,Z1869⟩,⟨(R u112 Z2481 112),(R Z6184 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z475,Z3800,(R Z7189 u74 74),Z475⟩,⟨(R u25 Z1372 25),Z5001,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨(R u48 Z2050 48),Z5603,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2866 u54 54),Z6373,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z657,Z4075,Z7322,Z657⟩,⟨(R u32 Z1535 32),Z5118,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2228,Z5747,Z2228,Z2228⟩,⟨Z3143,Z6608,Z3143,Z3143⟩⟩,⟨⟨(R Z930 u81 81),Z4536,Z7491,(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5259,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2345,Z6008,Z2345,Z2345⟩,⟨Z3393,Z6800,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z6809,(R u65 Z23 65)⟩,⟨Z936,Z4596,(R (R Z7498 u58 58) u122 122),Z936⟩,⟨Z1723,Z5264,Z1723,Z1723⟩,⟨(R u48 Z2352 48),Z6026,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z289,Z3620,(R (R Z7034 u58 58) u122 122),Z289⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4908,Z7746,(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1879,Z5407,Z1879,Z1879⟩,⟨(R u112 Z2487 112),(R Z6200 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z512,Z3829,(R (R (R Z7199 u58 58) u74 74) u122 122),Z512⟩,⟨Z1380,Z5012,Z1380,Z1380⟩,⟨(R u112 Z2067 112),Z5619,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2873 119),Z6380,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z668 u69 69),Z4096,Z7330,(R Z668 u69 69)⟩,⟨(R u96 Z1556 96),Z5127,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2233,Z5752,Z2233,Z2233⟩,⟨(R Z3153 u117 117),Z6629,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3447,Z6861,(R u65 Z125 65)⟩,⟨Z993,Z4738,Z7540,Z993⟩,⟨Z1763,Z5310,Z1763,Z1763⟩,⟨(R u112 Z2390 112),Z6070,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3660,Z7072,(R (R Z321 u3 3) u5 5)⟩,⟨Z1191,Z4927,Z7775,Z1191⟩,⟨(R Z1950 u54 54),Z5442,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2648,Z6238,Z2648,Z2648⟩⟩,⟨⟨Z551,Z3869,(R (R (R Z7224 u58 58) u74 74) u122 122),Z551⟩,⟨(R u32 Z1414 32),Z5057,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2119,Z5656,Z2119,Z2119⟩,⟨Z3031,(R (R Z6437 u58 58) u122 122),Z3031,Z3031⟩⟩,⟨⟨(R Z718 u74 74),Z4164,Z7381,(R Z718 u74 74)⟩,⟨(R u96 Z1599 96),Z5150,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2261 48),Z5815,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u119 Z3252 119),Z6670,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z173,Z3496,(R (R Z6929 u58 58) u122 122),Z173⟩,⟨Z1024,Z4769,Z7590,Z1024⟩,⟨Z1818,Z5347,Z1818,Z1818⟩,⟨(R u112 Z2432 112),Z6114,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3706,Z7130,(R Z350 u69 69)⟩,⟨(R u96 Z1236 96),Z4947,Z7817,(R u96 Z1236 96)⟩,⟨Z1992,Z5480,Z1992,Z1992⟩,⟨(R u118 Z2771 118),Z6288,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z590,Z3885,(R Z7266 u74 74),Z590⟩,⟨(R u96 Z1456 96),Z5073,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2159 u58 58),Z5693,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3087,Z6546,Z3087,Z3087⟩⟩,⟨⟨Z748,Z4259,Z7414,Z748⟩,⟨(R u32 Z1634 32),Z5188,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2307,Z5870,Z2307,Z2307⟩,⟨Z3320,Z6739,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z190,Z3555,Z6965,Z190⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4821,Z7612,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1853,Z5371,Z1853,Z1853⟩,⟨(R u48 Z2469 48),Z6163,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z400,Z3763,(R (R Z7170 u58 58) u122 122),Z400⟩,⟨Z1324,Z4982,Z1324,Z1324⟩,⟨(R u119 Z2023 119),Z5561,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2822 119),(R (R Z6340 u58 58) u122 122),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4024,Z7298,(R (R Z639 u5 5) u9 9)⟩,⟨(R u85 Z1512 85),Z5095,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2206,Z5719,Z2206,Z2206⟩,⟨Z3121,Z6580,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4424,Z7460,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5230,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2333,Z5974,Z2333,Z2333⟩,⟨Z3352,Z6771,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3424,Z6840,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4627,Z7524,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5272,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2362 48),(R Z6036 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z293,Z3637,(R Z7045 u74 74),Z293⟩,⟨Z1148,Z4912,Z7752,Z1148⟩,⟨(R Z1896 u5 5),Z5413,(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨(R u113 Z2518 113),(R Z6209 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z531,Z3852,(R Z7206 u74 74),Z531⟩,⟨Z1396,Z5019,Z1396,Z1396⟩,⟨(R u112 Z2074 112),Z5637,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2942 u89 89) u122 122),Z6396,(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨Z676,Z4123,Z7355,Z676⟩,⟨(R u96 Z1560 96),Z5135,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2238,Z5782,Z2238,Z2238⟩,⟨Z3158,(R (R Z6642 u58 58) u122 122),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3455,Z6868,(R u65 Z129 65)⟩,⟨Z1002,Z4744,Z7546,Z1002⟩,⟨(R (R Z1788 u3 3) u51 51),Z5318,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2404 48),Z6080,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z332,Z3668,(R (R Z7092 u58 58) u122 122),Z332⟩,⟨Z1201,Z4932,(R (R Z7784 u58 58) u122 122),Z1201⟩,⟨Z1957,Z5448,Z1957,Z1957⟩,⟨Z2669,Z6255,Z2669,Z2669⟩⟩,⟨⟨Z558,Z3873,(R Z7249 u74 74),Z558⟩,⟨(R u32 Z1425 32),Z5061,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2131,Z5661,Z2131,Z2131⟩,⟨Z3038,Z6444,Z3038,Z3038⟩⟩,⟨⟨(R Z723 u74 74),Z4179,(R (R Z7395 u58 58) u122 122),(R Z723 u74 74)⟩,⟨(R u96 Z1603 96),Z5160,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2275 112),Z5849,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3264,(R (R Z6703 u58 58) u122 122),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z177,Z3503,Z6946,Z177⟩,⟨Z1030,Z4775,Z7596,Z1030⟩,⟨Z1828,Z5353,Z1828,Z1828⟩,⟨(R u112 Z2436 112),Z6130,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z356,Z3715,Z7138,Z356⟩,⟨(R u96 Z1244 96),Z4954,(R (R Z7830 u58 58) u122 122),(R u96 Z1244 96)⟩,⟨(R u119 Z2006 119),Z5494,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u118 Z2775 118),Z6296,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z601,Z3979,(R Z7272 u74 74),Z601⟩,⟨Z1466,Z5078,Z1466,Z1466⟩,⟨(R Z2184 u74 74),Z5700,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3101 u122 122),(R (R Z6560 u58 58) u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z768,Z4280,(R (R Z7420 u58 58) u122 122),Z768⟩,⟨(R u32 Z1640 32),Z5196,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2312,Z5879,Z2312,Z2312⟩,⟨Z3324,(R Z6751 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z247,Z3564,Z6993,Z247⟩,⟨Z1107,Z4854,(R (R Z7620 u58 58) u122 122),Z1107⟩,⟨Z1858,Z5381,Z1858,Z1858⟩,⟨(R u112 Z2474 112),(R Z6172 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z405,Z3769,(R Z7179 u74 74),Z405⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z4990,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2035 48),Z5589,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6348,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z645,Z4039,Z7311,Z645⟩,⟨(R u32 Z1522 32),Z5101,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2217,Z5737,Z2217,Z2217⟩,⟨(R Z3130 u57 57),Z6594,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z894,Z4444,Z7467,Z894⟩,⟨(R u96 Z1657 96),Z5241,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2338,Z5992,Z2338,Z2338⟩,⟨Z3372,(R (R Z6790 u58 58) u122 122),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3433,Z6846,(R u65 Z67 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z4692,Z7530,(R (R Z984 u81 81) u115 115)⟩,⟨Z1752,Z5287,Z1752,Z1752⟩,⟨(R u112 Z2376 112),Z6046,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3644,(R Z7051 u74 74),(R Z297 u69 69)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4916,Z7758,(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5417,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u113 Z2552 113),(R (R (R Z6221 u58 58) u74 74) u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3859,(R (R (R Z7212 u58 58) u74 74) u122 122),(R (R Z538 u3 3) u9 9)⟩,⟨Z1406,Z5042,Z1406,Z1406⟩,⟨(R (R Z2107 u9 9) u57 57),Z5644,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3009,Z6412,Z3009,Z3009⟩⟩,⟨⟨Z680,Z4135,(R (R Z7367 u58 58) u122 122),Z680⟩,⟨(R u32 Z1574 32),Z5140,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2247 48),Z5788,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u118 Z3192 118),Z6648,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨Z158,Z3462,(R (R Z6881 u58 58) u122 122),Z158⟩,⟨Z1015,Z4748,(R (R Z7554 u58 58) u122 122),Z1015⟩,⟨Z1798,Z5325,Z1798,Z1798⟩,⟨(R u48 Z2408 48),Z6096,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z336,Z3677,Z7099,Z336⟩,⟨(R u32 Z1212 32),Z4936,Z7797,(R u32 Z1212 32)⟩,⟨(R u118 Z1962 118),Z5455,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2673,Z6266,Z2673,Z2673⟩⟩,⟨⟨Z562,Z3877,(R Z7255 u74 74),Z562⟩,⟨(R u32 Z1432 32),Z5065,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2136,Z5668,Z2136,Z2136⟩,⟨(R Z3049 u115 115),Z6534,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z737,Z4216,Z7402,Z737⟩,⟨(R u96 Z1607 96),Z5173,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2285 112),Z5862,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6708 u58 58) u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z182,Z3515,Z6952,Z182⟩,⟨Z1037,Z4779,(R (R Z7602 u58 58) u122 122),Z1037⟩,⟨Z1844,Z5357,Z1844,Z1844⟩,⟨(R u48 Z2457 48),Z6138,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z366,Z3735,(R (R Z7149 u58 58) u122 122),Z366⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z4961,Z7842,(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2014,Z5502,Z2014,Z2014⟩,⟨(R u118 Z2779 118),Z6314,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z614 u74 74),Z3988,(R (R (R Z7280 u58 58) u74 74) u122 122),(R Z614 u74 74)⟩,⟨(R u25 Z1485 25),Z5083,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R (R Z2188 u74 74) u122 122),Z5705,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3107,Z6569,Z3107,Z3107⟩⟩,⟨⟨Z774,Z4332,Z7447,Z774⟩,⟨(R u96 Z1645 96),Z5208,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2317,Z5954,Z2317,Z2317⟩,⟨Z3328,(R Z6757 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z267,Z3594,Z7001,Z267⟩,⟨(R Z1121 u54 54),Z4863,Z7733,(R Z1121 u54 54)⟩,⟨Z1866,Z5385,Z1866,Z1866⟩,⟨(R u112 Z2478 112),(R Z6180 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3793,(R Z7186 u74 74),(R (R Z455 u74 74) u89 89)⟩,⟨Z1360,Z4996,Z1360,Z1360⟩,⟨(R u48 Z2045 48),Z5598,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,Z6362,Z2840,Z2840⟩⟩,⟨⟨Z651,Z4059,(R (R Z7317 u58 58) u122 122),Z651⟩,⟨(R u32 Z1532 32),Z5115,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2224,Z5744,Z2224,Z2224⟩,⟨Z3137,Z6602,Z3137,Z3137⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4468,Z7478,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5253,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2342,Z6002,Z2342,Z2342⟩,⟨Z3384,Z6797,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3439,(R (R Z6853 u58 58) u122 122),(R u65 Z115 65)⟩,⟨Z989,Z4734,(R (R Z7536 u58 58) u122 122),Z989⟩,⟨Z1759,Z5304,Z1759,Z1759⟩,⟨(R u112 Z2386 112),Z6062,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z308,Z3651,Z7058,Z308⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4922,Z7769,(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1925,Z5433,Z1925,Z1925⟩,⟨Z2628,(R Z6226 u74 74),Z2628,Z2628⟩⟩,⟨⟨Z544,Z3863,(R Z7218 u74 74),Z544⟩,⟨(R Z1410 u89 89),Z5052,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2112,Z5650,Z2112,Z2112⟩,⟨(R (R Z3025 u51 51) u57 57),Z6422,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z694,Z4148,(R (R Z7374 u58 58) u122 122),Z694⟩,⟨(R u32 Z1579 32),Z5145,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2254 48),Z5802,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3235 u55 55),(R (R Z6663 u58 58) u122 122),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3488,(R Z6907 u74 74),(R (R Z162 u2 2) u3 3)⟩,⟨Z1019,Z4757,(R (R Z7565 u58 58) u122 122),Z1019⟩,⟨Z1813,Z5342,Z1813,Z1813⟩,⟨(R u112 Z2428 112),Z6106,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z346,Z3699,Z7105,Z346⟩,⟨(R u32 Z1221 32),Z4942,Z7806,(R u32 Z1221 32)⟩,⟨(R u118 Z1970 118),Z5464,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2677 u115 115),Z6272,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z567,Z3881,(R (R (R Z7262 u58 58) u74 74) u122 122),Z567⟩,⟨(R u96 Z1446 96),Z5069,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2145,Z5674,Z2145,Z2145⟩,⟨(R Z3075 u58 58),Z6538,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z741,Z4232,(R (R Z7408 u58 58) u122 122),Z741⟩,⟨(R u32 Z1629 32),Z5183,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6723,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3533,Z6958,Z186⟩,⟨Z1041,Z4793,Z7606,Z1041⟩,⟨Z1848,Z5363,Z1848,Z1848⟩,⟨(R u48 Z2464 48),Z6148,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z379,Z3759,Z7156,Z379⟩,⟨Z1307,Z4974,Z1307,Z1307⟩,⟨(R u119 Z2019 119),Z5508,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6324,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z621,Z4012,(R (R (R Z7291 u58 58) u74 74) u122 122),Z621⟩,⟨Z1502,Z5090,Z1502,Z1502⟩,⟨Z2200,Z5712,Z2200,Z2200⟩,⟨Z3114,Z6574,Z3114,Z3114⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4371,Z7453,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5217,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2328,(R Z5962 u74 74),Z2328,Z2328⟩,⟨Z3337,(R Z6763 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3616,(R (R Z7013 u58 58) u122 122),(R (R Z272 u2 2) u5 5)⟩,⟨(R u85 Z1126 85),Z4904,Z7739,(R u85 Z1126 85)⟩,⟨Z1870,Z5402,Z1870,Z1870⟩,⟨(R u112 Z2482 112),(R Z6194 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z478,Z3823,(R Z7192 u74 74),Z478⟩,⟨(R u25 Z1373 25),Z5002,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u112 Z2058 112),Z5607,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z6374,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z660,Z4083,Z7323,Z660⟩,⟨(R u96 Z1546 96),Z5120,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2229,Z5748,Z2229,Z2229⟩,⟨Z3144,(R (R Z6617 u58 58) u122 122),Z3144,Z3144⟩⟩,⟨⟨(R Z931 u81 81),Z4564,Z7492,(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5260,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2348,(R (R Z6018 u58 58) u122 122),Z2348,Z2348⟩,⟨Z3394,(R (R Z6803 u58 58) u122 122),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36725 ok36725)
