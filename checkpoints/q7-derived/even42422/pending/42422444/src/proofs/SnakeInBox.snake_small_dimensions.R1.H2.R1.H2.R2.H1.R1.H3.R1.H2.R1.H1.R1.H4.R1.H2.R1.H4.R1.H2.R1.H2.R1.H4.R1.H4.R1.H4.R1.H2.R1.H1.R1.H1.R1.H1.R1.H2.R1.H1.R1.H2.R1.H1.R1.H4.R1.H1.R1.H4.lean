import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s32726 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 6641530511643681980440) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 9150539935839179931724) (lf 26940786647049) (lf 26940786647049)) (node (lf 122609439662223) (lf 738665108095549448) (lf 122609439662223) (lf 122609439662223)) (node (lf 65978550091828) (lf 7305658340891777351716) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 95117487743109) (lf 8043492070646436053020) (lf 95117487743109) (lf 95117487743109)) (node (lf 475188) (lf 1157559253780561928) (lf 475188) (lf 475188)) (node (lf 65426781003799) (lf 6051225687487578062860) (lf 65426781003799) (lf 65426781003799)) (lf 140204578660539)) (node (node (lf 47832447000599) (lf 8043699237328807100446) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856923) (lf 141301337702420) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956382669815962) (lf 7748371179367729233934) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522847)) (node (node (lf 34636696870935) (lf 9297978767246163886132) (lf 34636696870935) (lf 34636696870935)) (node (lf 5704884297) (lf 945847192018108454) (lf 5704884297) (lf 5704884297)) (node (lf 1876163) (lf 1108000964973576212) (lf 1876163) (lf 1876163)) (lf 1135020368882270286))) (node (node (node (lf 13356032135) (lf 7526983234382605828120) (lf 13356032135) (lf 13356032135)) (node (lf 12416524425) (lf 9150566958536455831630) (lf 12416524425) (lf 12416524425)) (node (lf 14027432137) (lf 7453223270889304653832) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 9076743930354720194596) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 7527082315773431414812) (lf 3154255887) (lf 3154255887)) (node (lf 134153036562613) (lf 909804099200434188) (lf 134153036562613) (lf 134153036562613)) (node (lf 1108007568553951430) (lf 7453232280287582666764) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153060609606779068)) (node (node (lf 972878685320454280) (lf 7896107275837910876200) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091061) (lf 111061479538710) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 9002920913168100835342) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 8191210140627843104910) (lf 9371900851529957670964) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007486173319) (lf 1157559257941311558) (lf 127007486173319) (lf 127007486173319)) (node (lf 16711999657) (lf 945846087204503574) (lf 16711999657) (lf 16711999657)) (lf 9150269686876188377104))) (node (node (node (lf 110512261111943) (lf 6715425574329711493144) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 9298276023513268551766) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 9076707886164538376200) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204310323415) (lf 9224471006431507546150) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 783713206245908614) (lf 9150422815860589019164) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135252682408119) (lf 747686058359308302) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564270233) (lf 9224317869750525509644) (lf 14564270233) (lf 14564270233)) (lf 1056893)) (node (node (lf 120407060603027) (lf 9372026947921477763116) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 909811792090505242) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 137447140933652) (lf 14967038159) (lf 14967038159)) (lf 3490145)) (node (node (lf 3490021413) (lf 9371900852629469298742) (lf 3490021413) (lf 3490021413)) (node (lf 14027399305) (lf 1108000967859552338) (lf 14027399305) (lf 14027399305)) (node (lf 8389533773) (lf 1107996566926999574) (lf 8389533773) (lf 8389533773)) (lf 7895918111459421437968))) (node (node (node (lf 7379454317793767399556) (lf 9371864807339775852568) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288670225) (lf 1157503178686709768) (lf 3288670225) (lf 3288670225)) (node (lf 5973385237) (lf 738667307118788620) (lf 5973385237) (lf 5973385237)) (node (lf 16712130777) (lf 9224480033421971603530) (lf 16712130777) (lf 16712130777))) (node (node (lf 114908697043081) (lf 6715425577628246376478) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622839) (lf 1157562552718147598) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 909805195020648462) (lf 138003542139083) (lf 138003542139083)) (lf 3408145)) (node (node (lf 51129237069837) (lf 9150512897748741242926) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 1157533966891794468) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 891803990382395412) (lf 1827033) (lf 1827033)) (lf 3539325)) (node (node (lf 100617059377319) (lf 9371873833230728282170) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849485) (lf 7453124191697502322696) (lf 121509793849485) (lf 121509793849485)) (node (lf 925745) (lf 9076545766473557393434) (lf 925745) (lf 925745)) (lf 7527172381168909221904)))) (node (node (node (node (lf 1597575) (lf 7600761203478323494936) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 9371927886321861476428) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465229) (lf 1098953083653898248) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 9076545771971115532324) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 112711552868493) (lf 9371657643955939688476) (lf 112711552868493) (lf 112711552868493)) (node (lf 7852204085) (lf 725157614727577612) (lf 7852204085) (lf 7852204085)) (node (lf 119311441748167) (lf 7748326142271943819276) (lf 119311441748167) (lf 119311441748167)) (lf 1144052860663316666)) (node (node (lf 47282624069655) (lf 8855401012569777553438) (lf 47282624069655) (lf 47282624069655)) (node (lf 4094124061) (lf 135250735710228) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 7305658328797149446158) (lf 8389369947) (lf 8389369947)) (lf 3522857)) (node (node (lf 52231030431771) (lf 9150485879449511854132) (lf 52231030431771) (lf 52231030431771)) (node (lf 688200) (lf 1107976778603741222) (lf 688200) (lf 688200)) (node (lf 133056343867586) (lf 1126035154961088532) (lf 133056343867586) (lf 133056343867586)) (lf 1144046259834699888))) (node (node (node (lf 40133852274697) (lf 8043492068447412797464) (lf 40133852274697) (lf 40133852274697)) (node (lf 12483674284) (lf 9372026966613175435342) (lf 12483674284) (lf 12483674284)) (node (lf 14027399313) (lf 9224110701968642834440) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 7748524314949199642662) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3154370575) (lf 6863008536317934354460) (lf 3154370575) (lf 3154370575)) (node (lf 1499191) (lf 1098955282677243916) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 9224119711366920847372) (lf 5973385241) (lf 5973385241)) (lf 8523833407)) (node (node (lf 50029859676187) (lf 9371864816135868874792) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 134151224066070) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 9076743918260092289038) (lf 6376087639) (lf 6376087639)) (lf 3424597)) (node (node (lf 270365) (lf 9372062981116543303732) (lf 270365) (lf 270365)) (node (lf 8486466154191170060422) (lf 945866977925742625) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711983273) (lf 891803990382395414) (lf 16711983273) (lf 16711983273)) (lf 6715317483540607893520))) (node (node (node (lf 92919001325701) (lf 9297969744653746339864) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702695) (lf 9372081016405773746266) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 9224470989938833129480) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372063017957968363702) (lf 9076707920249398837318) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 927837191354310790) (lf 8043681221830785957916) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825655849) (lf 909805195020738574) (lf 3825655849) (lf 3825655849)) (node (lf 67626206978131) (lf 738668406630416398) (lf 67626206978131) (lf 67626206978131)) (lf 2105597)) (node (node (lf 120409073901723) (lf 7600878309163263246382) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 1157540563290570778) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 909811792090447892) (lf 14966972575) (lf 14966972575)) (lf 3375481)) (node (node (lf 99517413499013) (lf 9298140897932261146678) (lf 99517413499013) (lf 99517413499013)) (node (lf 6107537483) (lf 1157562559563251828) (lf 6107537483) (lf 6107537483)) (node (lf 8322416716) (lf 1108019656671526934) (lf 8322416716) (lf 8322416716)) (lf 7527028265980833103888))) (node (node (node (lf 221199) (lf 9298140881439586730008) (lf 221199) (lf 221199)) (node (lf 11879702697) (lf 141296371154952) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206611) (lf 945832893064839180) (lf 134705007206611) (lf 134705007206611)) (lf 16711884985)) (node (node (lf 14161240211) (lf 7379517371482252951582) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 90170758299668) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066907) (lf 1125977980355657742) (lf 122610245066907) (lf 122610245066907)) (lf 3522833)) (node (node (lf 85837127663781805736280076) (lf 9150548926545760272430) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 1157536165915082788) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 1107976775717404692) (lf 1810649) (lf 1810649)) (lf 3539327)) (node (node (lf 127005875298439) (lf 9150566947541339553850) (lf 127005875298439) (lf 127005875298439)) (node (lf 120960038027404) (lf 9224011622776840503304) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662547) (lf 9002902905366661087258) (lf 16443662547) (lf 16443662547)) (lf 9298059812248247402512)))) (node (node (node (node (lf 11074084997) (lf 9297861658262689251352) (lf 11074084997) (lf 11074084997)) (node (lf 12416524455) (lf 9298276018015710412876) (lf 12416524455) (lf 12416524455)) (node (lf 7583965261) (lf 7305604282303086018568) (lf 7583965261) (lf 7583965261)) (node (lf 139104664461525) (lf 9002902910864219226148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 112711552966797) (lf 8043537106642709839900) (lf 112711552966797) (lf 112711552966797)) (node (lf 7852171301) (lf 141296639590412) (lf 7852171301) (lf 7852171301)) (node (lf 135804653068499) (lf 6125057699778824273932) (lf 135804653068499) (lf 135804653068499)) (lf 8389615733)) (node (node (lf 31337759301641) (lf 9372026940224896368670) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 88521021014038) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 9076545759876487626766) (lf 6241820701) (lf 6241820701)) (lf 3506491)) (node (node (lf 86441664369572614550798358) (lf 9298077846437966217268) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5235081287) (lf 909835981346619425) (lf 5235081287) (lf 5235081287)) (node (lf 2023655) (lf 909811792090447894) (lf 2023655) (lf 2023655)) (lf 6346364587667236257808))) (node (node (node (lf 39584029343753) (lf 6420223625954293252120) (lf 39584029343753) (lf 39584029343753)) (node (lf 1417261) (lf 9298140914424935563348) (lf 1417261) (lf 1417261)) (node (lf 49483795300435) (lf 9076545756577952743432) (lf 49483795300435) (lf 49483795300435)) (node (lf 69277219209270) (lf 7748542329347709157414) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 96216999387271) (lf 8043600157037493141532) (lf 96216999387271) (lf 96216999387271)) (node (lf 7986405415) (lf 1125988426924900364) (lf 7986405415) (lf 7986405415)) (node (lf 14564384981) (lf 9076689873965052117004) (lf 14564384981) (lf 14564384981)) (lf 140204310257855)) (node (node (lf 3959676955) (lf 9371765739143089799212) (lf 3959676955) (lf 3959676955)) (node (lf 4228243487) (lf 137447141023766) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 84664140349460) (lf 6376054863) (lf 6376054863)) (lf 3359067)) (node (node (lf 1319069) (lf 7896107283534492270646) (lf 1319069) (lf 1319069)) (node (lf 4899528713) (lf 1157559258209747018) (lf 4899528713) (lf 4899528713)) (node (lf 16174882985) (lf 1107976775717404694) (lf 16174882985) (lf 16174882985)) (lf 6198817656675055681552))) (node (node (node (lf 110511187435657) (lf 9371765728147973521432) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226767) (lf 9372081032898448162936) (lf 12819226767) (lf 12819226767)) (node (lf 1744981) (lf 6051171644292049518604) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 9224317901636362715206) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 82208726765350394861289480) (lf 9150566931048665137180) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639449) (lf 945844441963970574) (lf 3825639449) (lf 3825639449)) (node (lf 50033349713947) (lf 945833992576466958) (lf 50033349713947) (lf 50033349713947)) (lf 3449251)) (node (node (lf 981886983952629915) (lf 9297996778346138517550) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1056831) (lf 1157560354500165658) (lf 1056831) (lf 1056831)) (node (lf 761945) (lf 1125984577425457172) (lf 761945) (lf 761945)) (lf 3473785)) (node (node (lf 1026919682362613892) (lf 9372062982216054931510) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 113263389532354) (lf 6124949611188743929864) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523751471) (lf 7748371185964799000602) (lf 8523751471) (lf 8523751471)) (lf 6715425569931664982032))) (node (node (node (lf 1155085) (lf 6346391615862070296604) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 891801246032773128) (lf 11879686289) (lf 11879686289)) (node (lf 134154915848402) (lf 693631310174011404) (lf 134154915848402) (lf 134154915848402)) (lf 69827377979451)) (node (node (lf 46732801155093) (lf 9371765731446508404766) (lf 46732801155093) (lf 46732801155093)) (node (lf 8254890043) (lf 108856349040660) (lf 8254890043) (lf 8254890043)) (node (lf 120410684874907) (lf 7453178238191565750286) (lf 120410684874907) (lf 120410684874907)) (lf 3522841)) (node (node (lf 121508719730843) (lf 9372026949020989390894) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105529) (lf 1098968479837356068) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 1098987168514752532) (lf 1777873) (lf 1777873)) (lf 981891931620196380)) (node (node (lf 1035927981128999046) (lf 9372080998813587701818) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5302214671) (lf 747672307484491784) (lf 5302214671) (lf 5302214671)) (node (lf 1126035163149394130) (lf 9002920919765170602010) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 9150512881256066826256)))) (node (node (node (node (lf 11208302727) (lf 6641539518842936737816) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 8855401038958056620110) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448525) (lf 9076491713382424199176) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618382004) (lf 9002920925262728740900) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 918828892453732493) (lf 6862972507520915324956) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702591025317) (lf 747686058225090572) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917878962176198) (lf 9002749775282748817420) (lf 999917878962176198) (lf 999917878962176198)) (lf 139105067245757)) (node (node (lf 101165808427144) (lf 7379508369780556333096) (lf 101165808427144) (lf 101165808427144)) (node (lf 12685107357) (lf 91270269943830) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 9002902898769591320590) (lf 16980353243) (lf 16980353243)) (lf 3440961)) (node (node (lf 122606218076303) (lf 7896161325630509187124) (lf 122606218076303) (lf 122606218076303)) (node (lf 113812943986823) (lf 945864778902454305) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 1125984577425457174) (lf 16577781927) (lf 16577781927)) (lf 7526956208386795044880))) (node (node (node (lf 92918464454791) (lf 7895963151853741735960) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992677) (lf 9372081013107238862932) (lf 12684992677) (lf 12684992677)) (node (lf 120410953392339) (lf 9002902895471056437256) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672215) (lf 9002956955159259398182) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113811198713999) (lf 7822257242551085383708) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669479) (lf 88520215674894) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 9076707888363561631756) (lf 14564368585) (lf 14564368585)) (lf 1153061709118423230)) (node (node (lf 87421711769747) (lf 9298077842039919706156) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 747686059164614682) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 111055640641556) (lf 14967070935) (lf 14967070935)) (lf 3375457)) (node (node (lf 29140078370853) (lf 7896134305132256542774) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399367) (lf 1157562556744679498) (lf 14027399367) (lf 14027399367)) (node (lf 1080990369708572840) (lf 1098987168514752534) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 7379409277394614468624))) (node (node (node (lf 7379382255801213173892) (lf 7896107267041817853976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719377) (lf 1157502079175065608) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045651) (lf 9002650696090946486284) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259286072) (lf 9002956974950468698186) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 79724190736521) (lf 9372080982320913285148) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 1107974028549603342) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357895706) (lf 693632409685639182) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3383707)) (node (node (lf 15944730714125) (lf 9150503890549486485550) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788214909369626001440) (lf 1157516374705487908) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 945846087204503572) (lf 1056857) (lf 1056857)) (lf 3391869)) (node (node (lf 29689901285415) (lf 9371864826031473524794) (lf 29689901285415) (lf 29689901285415)) (node (lf 630859) (lf 639585915353808904) (lf 630859) (lf 630859)) (node (lf 7516831790) (lf 7305658335394219212826) (lf 7516831790) (lf 7516831790)) (lf 7600878292670588829712))) (node (node (node (lf 5167620109) (lf 7379409283991684235292) (lf 5167620109) (lf 5167620109)) (node (lf 16174686353) (lf 909801900177178632) (lf 16174686353) (lf 16174686353)) (node (lf 65426915254343) (lf 909804095509020684) (lf 65426915254343) (lf 65426915254343)) (lf 69277555056698)) (node (node (lf 46182978224149) (lf 9371783745845017919518) (lf 46182978224149) (lf 46182978224149)) (node (lf 12685107355) (lf 111059332055060) (lf 12685107355) (lf 12685107355)) (node (lf 8191345281055680184474) (lf 9224065669270903930894) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3473693)) (node (node (lf 8117414157133615939724) (lf 7527091336166825705524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445588753034933305504) (lf 891803996489564198) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 1098989367538040852) (lf 1712289) (lf 1712289)) (lf 963877534855512118)) (node (node (lf 31338833174565) (lf 7822347340931912024140) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858267791) (lf 1098953083653881864) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528305913909) (lf 9076743924857162055706) (lf 66528305913909) (lf 66528305913909)) (lf 9372026932528314974224))))) (node (node (node (node (node (lf 1204357) (lf 6715317487938654404632) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 9298113888429124780108) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 999913480378728646) (lf 747672307484508168) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 68177573347380) (lf 7453232293481722200100) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 112709673787525) (lf 8855148809891132719132) (lf 112709673787525) (lf 112709673787525)) (node (lf 475190) (lf 1107974028146950152) (lf 475190) (lf 475190)) (node (lf 65426780905495) (lf 6125012663782550487052) (lf 65426780905495) (lf 65426780905495)) (lf 138005018534075)) (node (node (lf 47832447049751) (lf 7896134291938117009438) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 134148203487252) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1810525) (lf 9002749776382260445198) (lf 1810525) (lf 1810525)) (lf 3424553)) (node (node (lf 52228882915351) (lf 7822257255745224917044) (lf 52228882915351) (lf 52228882915351)) (node (lf 5637767240) (lf 1157540564095877158) (lf 5637767240) (lf 5637767240)) (node (lf 1990887) (lf 1126015363751493652) (lf 1990887) (lf 1990887)) (lf 1144027568137027662))) (node (node (node (lf 891803995215036551) (lf 7600770210677578252312) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 6789194545579406164104) (lf 9298140911126400680014) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948557) (lf 7748371176069194350600) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 9224317882944665042980) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5301739535) (lf 7822230220953321111580) (lf 5301739535) (lf 5301739535)) (node (lf 134152768102564) (lf 1157536164304470028) (lf 134152768102564) (lf 134152768102564)) (node (lf 5973401673) (lf 7748380185467472363532) (lf 5973401673) (lf 5973401673)) (lf 1153060609204125884)) (node (node (lf 1269787) (lf 8855337967672552390696) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 141300800765974) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 9076707889463073259534) (lf 16980353229) (lf 16980353229)) (lf 3490121)) (node (node (lf 999903581619609742) (lf 9298140896832749518900) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8486466157489772093634) (lf 1107994370789785670) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503794345) (lf 1098968476816801814) (lf 15503794345) (lf 15503794345)) (lf 9297843639466133225488))) (node (node (node (lf 84122371432581) (lf 7379508360984463310872) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719399) (lf 9372081014206750490710) (lf 3288719399) (lf 3288719399)) (node (lf 133605092909203) (lf 9224281838754483224584) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204310323383) (lf 9224480013630762303526) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 927828394321764486) (lf 9297996768450533867548) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135252279746726) (lf 1157516373229092878) (lf 135252279746726) (lf 135252279746726)) (node (lf 16711884953) (lf 9076897039547911536652) (lf 16711884953) (lf 16711884953)) (lf 1056889)) (node (node (lf 120409073885339) (lf 9298276000423524368428) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 909815645750247450) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 738675003700232212) (lf 17114587351) (lf 17114587351)) (lf 3514795)) (node (node (lf 99517413531813) (lf 8855401025763917086774) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270217) (lf 1157560358258262098) (lf 14564270217) (lf 14564270217)) (node (lf 8389533741) (lf 1126010965704917014) (lf 8389533741) (lf 8389533741)) (lf 9150296708473952649232))) (node (node (node (lf 122893) (lf 7896161310237346398232) (lf 122893) (lf 122893)) (node (lf 7583703081) (lf 88519813005320) (lf 7583703081) (lf 7583703081)) (node (lf 7852433429) (lf 747674506507747340) (lf 7852433429) (lf 7852433429)) (lf 16712130745)) (node (node (lf 7674638256168252850316) (lf 7600869293167915466782) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 10804707348) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 945833992576483342) (lf 121510733373595) (lf 121510733373595)) (lf 3440913)) (node (node (lf 51129237020685) (lf 9298086850338686091310) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105535) (lf 909817289648668705) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 909818389160312852) (lf 1827025) (lf 1827025)) (lf 3359103)) (node (node (lf 96218610196615) (lf 8043735281518988918842) (lf 96218610196615) (lf 96218610196615)) (node (lf 120960239378634) (lf 7748272096877392019464) (lf 120960239378634) (lf 120960239378634)) (node (lf 140753663295664) (lf 9224119719063502241818) (lf 140753663295664) (lf 140753663295664)) (lf 7822320286348798918672)))) (node (node (node (node (lf 1597587) (lf 7895909108658213191704) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 9150666036628746534988) (lf 11342766245) (lf 11342766245)) (node (lf 5436465225) (lf 1107960283042856968) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 9224119724561060380708) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 95118293049477) (lf 6862945485923151052828) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074917) (lf 88520081440780) (lf 4094074917) (lf 4094074917)) (node (lf 135804250415315) (lf 9002704739286475030540) (lf 135804250415315) (lf 135804250415315)) (lf 1135045111048782010)) (node (node (lf 47282624118807) (lf 9371909846634584522782) (lf 47282624118807) (lf 47282624118807)) (node (lf 8389107771) (lf 141303753916436) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 7453232281387094294542) (lf 6241869853) (lf 6241869853)) (lf 3391797)) (node (node (lf 34636696838159) (lf 9298059832039456702516) (lf 34636696838159) (lf 34636696838159)) (node (lf 688204) (lf 1157560355305472038) (lf 688204) (lf 688204)) (node (lf 2007269) (lf 738675003700232214) (lf 2007269) (lf 2007269)) (lf 1144052856904466556))) (node (node (node (lf 40134926016521) (lf 9150296712871999160344) (lf 40134926016521) (lf 40134926016521)) (node (lf 1425580) (lf 9298276019115222040654) (lf 1425580) (lf 1425580)) (node (lf 16174948497) (lf 7453232278088559411208) (lf 16174948497) (lf 16174948497)) (node (lf 69277286588502) (lf 9002902911963730853926) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 5301854223) (lf 7379517370382741323804) (lf 5301854223) (lf 5301854223)) (node (lf 3825655847) (lf 1098966829160628236) (lf 3825655847) (lf 3825655847)) (node (lf 8120901705) (lf 7453376395475658784780) (lf 8120901705) (lf 8120901705)) (lf 8523800671)) (node (node (lf 3959660571) (lf 9372026945722454507560) (lf 3959660571) (lf 3959660571)) (node (lf 4228341791) (lf 141303619682326) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 9076897040647423164430) (lf 6376087631) (lf 6376087631)) (lf 3424599)) (node (node (lf 270361) (lf 9372080995515052818484) (lf 270361) (lf 270361)) (node (lf 8486466157489704943750) (lf 945866983227408458) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369576617) (lf 909818389160312854) (lf 15369576617) (lf 15369576617)) (lf 6862891436130552741904))) (node (node (node (lf 110511187370117) (lf 7379517368183718068248) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702671) (lf 9298276037806919712880) (lf 11879702671) (lf 11879702671)) (node (lf 8929188018558074372242) (lf 639588114242846732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372063017957968232630) (lf 9224281872839343685702) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1187857) (lf 8043699236229295472668) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 909815644944941070) (lf 3825655833) (lf 3825655833)) (node (lf 52232909905995) (lf 747675606019375118) (lf 52232909905995) (lf 52232909905995)) (lf 2105593)) (node (node (lf 120409073868947) (lf 7896026214343152943150) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371806279240076607646) (lf 1098966830100152346) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587295) (lf 945840589646282772) (lf 17114587295) (lf 17114587295)) (lf 3408249)) (node (node (lf 810742502202318980) (lf 9150666024534118629430) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6107553867) (lf 1157562559697469558) (lf 6107553867) (lf 6107553867)) (node (lf 8322416684) (lf 6125057707475405668378) (lf 8322416684) (lf 8322416684)) (lf 7822176171160722800656))) (node (node (node (lf 614415) (lf 9372026936926361485336) (lf 614415) (lf 614415)) (node (lf 11879702673) (lf 725164211529007112) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854716114) (lf 1098955282677137420) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9445854497302812229816)) (node (node (lf 14094123155) (lf 7600878300367170224158) (lf 14094123155) (lf 14094123155)) (node (lf 16711622809) (lf 141298250317844) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356811) (lf 6051225688587089690638) (lf 138003676356811) (lf 138003676356811)) (lf 3408153)) (node (node (lf 85837127663781805736230924) (lf 9371909855430677545006) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105533) (lf 945846092506480676) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 1125991174495322132) (lf 1810641) (lf 1810641)) (lf 878287699444989976)) (node (node (lf 819750800968704134) (lf 9298140900131284402234) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120960239378572) (lf 74768267247624) (lf 120960239378572) (lf 120960239378572)) (node (lf 16846348531) (lf 9076689881661633511450) (lf 16846348531) (lf 16846348531)) (lf 9371846788543219826704)))) (node (node (node (node (lf 11074117765) (lf 9371648634557661675544) (lf 11074117765) (lf 11074117765)) (node (lf 11342766217) (lf 9372062994310682837068) (lf 11342766217) (lf 11342766217)) (node (lf 7583965257) (lf 7453178234893030866952) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461493) (lf 9076689887159191650340) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 774704907479523460) (lf 6641602571436743295004) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7852171285) (lf 725164211797442572) (lf 7852171285) (lf 7852171285)) (node (lf 135804116164807) (lf 7305649320498383061004) (lf 135804116164807) (lf 135804116164807)) (lf 8389566525)) (node (node (lf 84628054252200188107210772) (lf 9298275992726942973982) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 141297579147286) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 9224119712466432475150) (lf 8389369885) (lf 8389369885)) (lf 3522875)) (node (node (lf 86441664369572614550798350) (lf 9371864822732938641460) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5771952199) (lf 909835987185123398) (lf 5771952199) (lf 5771952199)) (node (lf 1892551) (lf 945840589646282774) (lf 1892551) (lf 1892551)) (lf 6641512492847125954576))) (node (node (node (lf 39585103085577) (lf 7379454317788934766616) (lf 39585103085577) (lf 39585103085577)) (node (lf 3020201997) (lf 9298239993616737894484) (lf 3020201997) (lf 3020201997)) (node (lf 5772050515) (lf 9224119709167897591816) (lf 5772050515) (lf 5772050515)) (node (lf 140204444672243) (lf 9002920926362240368678) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 113809185431687) (lf 9371765730346996776988) (lf 113809185431687) (lf 113809185431687)) (node (lf 7986405399) (lf 88520215658510) (lf 7986405399) (lf 7986405399)) (node (lf 14564384969) (lf 9224263826554996965388) (lf 14564384969) (lf 14564384969)) (lf 1153061709118619870)) (node (node (lf 6107160603) (lf 8043618180232095678508) (lf 6107160603) (lf 6107160603)) (node (lf 8523341871) (lf 137449758998550) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 90162369576980) (lf 8523604055) (lf 8523604055)) (lf 3391835)) (node (node (lf 1319065) (lf 9371846809433940754486) (lf 1319065) (lf 1319065)) (node (lf 5436416009) (lf 1107996569813041226) (lf 5436416009) (lf 5436416009)) (node (lf 16711753897) (lf 1125991174495322134) (lf 16711753897) (lf 16711753897)) (lf 6346391609265000529936))) (node (node (node (lf 110512261177481) (lf 8043618169236979400728) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015105872015) (lf 10805583894) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385299) (lf 6124958620587021942796) (lf 5973385299) (lf 5973385299)) (node (lf 2039929) (lf 9076897071433748742214) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849072140) (lf 9298140883638609985564) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 1157540562485264398) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694811) (lf 1098956382188765198) (lf 67626072694811) (lf 67626072694811)) (lf 3482023)) (node (node (lf 981886983818403986) (lf 9371783754641110941742) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 499745) (lf 1125988427864424474) (lf 499745) (lf 499745)) (node (lf 761937) (lf 747687700647411732) (lf 761937) (lf 761937)) (lf 3506553)) (node (node (lf 1026919682631049348) (lf 9372080996614564446262) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119860459299010) (lf 7453115184498247565320) (lf 119860459299010) (lf 119860459299010)) (node (lf 7583948847) (lf 9002749782979330211866) (lf 7583948847) (lf 7583948847)) (lf 7822230214356251344912))) (node (node (node (lf 1946296333) (lf 6641539521041959993372) (lf 1946296333) (lf 1946296333)) (node (lf 16174686381) (lf 1157533965012746248) (lf 16174686381) (lf 16174686381)) (node (lf 134155184283858) (lf 738667307118805004) (lf 134155184283858) (lf 134155184283858)) (lf 68727731871803)) (node (node (lf 46732801187861) (lf 8043618172535514284062) (lf 46732801187861) (lf 46732801187861)) (node (lf 8254906427) (lf 108862456250388) (lf 8254906427) (lf 8254906427)) (node (lf 138003407855771) (lf 7748326143371455447054) (lf 138003407855771) (lf 138003407855771)) (lf 3375389)) (node (node (lf 846764701413228684) (lf 9298276001523035996206) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1450145) (lf 1157559255659610148) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 1107994367903711252) (lf 2105561) (lf 2105561)) (lf 954870333990141982)) (node (node (lf 1035927981531652230) (lf 9298077857433082495048) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302181903) (lf 891787497707831304) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 9076707896060143026202) (lf 2007157) (lf 2007157)) (lf 9371873810140984098832)))) (node (node (node (node (lf 13355786375) (lf 6715326495137909162008) (lf 13355786375) (lf 13355786375)) (node (lf 12416524453) (lf 9150548944137946316878) (lf 12416524453) (lf 12416524453)) (node (lf 14027448521) (lf 9224065665972369047560) (lf 14027448521) (lf 14027448521)) (node (lf 9150688575524852891828) (lf 9076707901557701165092) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 918828892453707908) (lf 7379481341585722294300) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702859460773) (lf 891801246301208588) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568621101266) (lf 9076536751577721241612) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1153060609606975708)) (node (node (lf 118757994471560) (lf 7379517376979811090472) (lf 118757994471560) (lf 118757994471560)) (node (lf 16980091067) (lf 141298384551958) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 9076689875064563744782) (lf 14832853149) (lf 14832853149)) (lf 3473729)) (node (node (lf 855771900802187406) (lf 8043735278220454035508) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 118210990497927) (lf 945864784204152902) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 747687700647411734) (lf 15503777959) (lf 15503777959)) (lf 7895891089861657165840))) (node (node (node (lf 110510650499207) (lf 6641602569237720039448) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611185293) (lf 9150666042126304673878) (lf 11611185293) (lf 11611185293)) (node (lf 118211795902611) (lf 9076689871766028861448) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204444672183) (lf 9076743931454231822374) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 96217938911367) (lf 7896044218846057807900) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505322663) (lf 141296773808142) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 9224281840953506480140) (lf 16711885013) (lf 16711885013)) (lf 1153061708849987774)) (node (node (lf 102815008792731) (lf 9371864818334892130348) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 1157516374034399258) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 115454224023572) (lf 14967070927) (lf 14967070927)) (lf 3408225)) (node (node (lf 28590255439909) (lf 8855364996966898057270) (lf 28590255439909) (lf 28590255439909)) (node (lf 14564270279) (lf 1098993765584617505) (lf 14564270279) (lf 14564270279)) (node (lf 1117019166727536808) (lf 1126008766681628694) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 7526983229984559317008))) (node (node (node (lf 7379454313395251101828) (lf 8043681219631762702360) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583703087) (lf 639585916092006408) (lf 7583703087) (lf 7583703087)) (node (lf 7852433491) (lf 9076437672385918910476) (lf 7852433491) (lf 7852433491)) (node (lf 13872528070710125068344) (lf 9076743951245441122378) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 97316511015049) (lf 7379454321087469649950) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639157) (lf 1157560353694859278) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 738668406630432782) (lf 121510733439179) (lf 121510733439179)) (lf 3358987)) (node (node (lf 33537051025429) (lf 9298077843139431333934) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564861) (lf 891802890870751265) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 1098968476816801812) (lf 729121) (lf 729121)) (lf 3416479)) (node (node (lf 3087335463) (lf 7896134307331279798330) (lf 3087335463) (lf 3087335463)) (node (lf 5167996941) (lf 5682236760618164142088) (lf 5167996941) (lf 5167996941)) (node (lf 8456355886) (lf 7453232287984164061210) (lf 8456355886) (lf 8456355886)) (lf 7896026197850478526480))) (node (node (node (lf 24740957921293) (lf 7526983236581629083676) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959873589) (lf 945844441561317384) (lf 3959873589) (lf 3959873589)) (node (lf 65427317907539) (lf 945832893064855564) (lf 65427317907539) (lf 65427317907539)) (lf 68177976049722)) (node (node (lf 46182978256917) (lf 7600959365160463040542) (lf 46182978256917) (lf 46182978256917)) (node (lf 16845873339) (lf 141300800765972) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029675162) (lf 6125057700878335901710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490077)) (node (node (lf 990895282853224588) (lf 7822239241346715402292) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1630403) (lf 1157533967026012198) (lf 1630403) (lf 1630403)) (node (lf 9445732885817342951584) (lf 1107996566926999572) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 981891933365026870)) (node (node (lf 22542605918217) (lf 8855365009061525962828) (lf 22542605918217) (lf 22542605918217)) (node (lf 122609439695047) (lf 1107960283042840584) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727329169461) (lf 9224317877447106904090) (lf 68727329169461) (lf 68727329169461)) (lf 9372080975723843518480))))) (node (node (node (node (node (lf 1597573) (lf 6862891440528599253016) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218129416) (lf 9371900864724097204300) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 999913480378728590) (lf 909801896485765128) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664576213) (lf 7748380198661611896868) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95118293082253) (lf 9150296715071022415900) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 1157560353292206088) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 7305604284502109274124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1144052860663513306)) (node (node (lf 29688827412503) (lf 9150512888952648220702) (lf 29688827412503) (lf 29688827412503)) (node (lf 4094124085) (lf 134151224066068) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 9076536752677232869390) (lf 6241869909) (lf 6241869909)) (lf 3457321)) (node (node (lf 34636696870927) (lf 8043618184630142189620) (lf 34636696870927) (lf 34636696870927)) (node (lf 5637767240) (lf 1098969579348983846) (lf 5637767240) (lf 5637767240)) (node (lf 1892547) (lf 1108019656671526932) (lf 1892547) (lf 1892547)) (lf 1080983770423492698))) (node (node (node (lf 1122313) (lf 7822131139562495524888) (lf 1122313) (lf 1122313)) (node (lf 12550791341) (lf 9371927887421373104206) (lf 12550791341) (lf 12550791341)) (node (lf 14027432081) (lf 9002749773083725561864) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 9224480012531250675748) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 25840603766799) (lf 8043591149838238384156) (lf 25840603766799) (lf 25840603766799)) (node (lf 134153036538020) (lf 945844441829752844) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973401625) (lf 9002758782482003574796) (lf 5973401625) (lf 5973401625)) (lf 2089087)) (node (node (lf 2080612379) (lf 9298059825442386935848) (lf 2080612379) (lf 2080612379)) (node (lf 16980091053) (lf 115459526115350) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 9224281842053018107918) (lf 14832738461) (lf 14832738461)) (lf 3539273)) (node (node (lf 1318945) (lf 9298239976024551850036) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1157560357452955718) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175112393) (lf 1107975676205760534) (lf 16175112393) (lf 16175112393)) (lf 9371630615761105649680))) (node (node (node (lf 92918464454789) (lf 7822230218754297856024) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154436111) (lf 9298239996915272777818) (lf 3154436111) (lf 3154436111)) (node (lf 133605361344659) (lf 9002956938666584981512) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204310192311) (lf 7748542346939895201862) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 927837190414786694) (lf 9371783744745506291740) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1107989974287311014) (lf 891801246435426318) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9150562459341049888920) (lf 78066802130958) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 1056881)) (node (node (lf 102815008776339) (lf 9372080991117006307372) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819226783) (lf 909811795781828634) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 747682203089190932) (lf 14967038111) (lf 14967038111)) (lf 3539297)) (node (node (lf 95119098552453) (lf 9298122883533751631926) (lf 95119098552453) (lf 95119098552453)) (node (lf 972891882211819656) (lf 1157562557281550418) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7583932461) (lf 1098993765584617494) (lf 7583932461) (lf 7583932461)) (lf 9371657637358869921808))) (node (node (node (lf 221197) (lf 9298113859841822457880) (lf 221197) (lf 221197)) (node (lf 7583703057) (lf 141296371138568) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632852) (lf 891789696731086860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712114393)) (node (node (lf 7674638256168252850312) (lf 7822230222052832739358) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 88521021014036) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 1098956382188781582) (lf 122610245066955) (lf 122610245066955)) (lf 3457297)) (node (node (lf 85837127537679366701088780) (lf 9371873826633658515502) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548473) (lf 909817295487451172) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 945847186716147732) (lf 2105567) (lf 2105567)) (lf 3383707)) (node (node (lf 127005875314855) (lf 8043744288718243676218) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362968260748) (lf 9002650693891923230728) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577896691) (lf 7453376403172240179226) (lf 16577896691) (lf 16577896691)) (lf 7896107262643771342864)))) (node (node (node (node (lf 106662426886276) (lf 8043483061248158040088) (lf 106662426886276) (lf 106662426886276)) (node (lf 11879653543) (lf 9298239989218691383372) (lf 11879653543) (lf 11879653543)) (node (lf 5436465169) (lf 6051225685288554807304) (lf 5436465169) (lf 5436465169)) (node (lf 136905641205973) (lf 7453376408669798318116) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 112710479093893) (lf 7379454319987958022172) (lf 112710479093893) (lf 112710479093893)) (node (lf 7852236853) (lf 141296639574028) (lf 7852236853) (lf 7852236853)) (node (lf 135804250415303) (lf 9076491715581447454732) (lf 135804250415303) (lf 135804250415303)) (lf 1144052310303523002)) (node (node (lf 1253401) (lf 9298140884738121613342) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 137449758998548) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 7748380186566983991310) (lf 6241820749) (lf 6241820749)) (lf 3359031)) (node (node (lf 52228882882575) (lf 7822338320538517733428) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630279) (lf 1125991177113255974) (lf 1630279) (lf 1630279)) (node (lf 1876133) (lf 747682203089190934) (lf 1876133) (lf 1876133)) (lf 5756068777307456864272))) (node (node (node (lf 40134926082057) (lf 9297870665461944008728) (lf 40134926082057) (lf 40134926082057)) (node (lf 1523884) (lf 9372062995410194464846) (lf 1523884) (lf 1523884)) (node (lf 1728595) (lf 7748380183268449107976) (lf 1728595) (lf 1728595)) (node (lf 69277286588470) (lf 9076689888258703278118) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 43433863667727) (lf 7527091322972686172188) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228309031) (lf 1157559254048997388) (lf 4228309031) (lf 4228309031)) (node (lf 5973286937) (lf 7748524300655548481548) (lf 5973286937) (lf 5973286937)) (lf 8523800639)) (node (node (lf 6107144219) (lf 9372080988917983051816) (lf 6107144219) (lf 6107144219)) (node (lf 8523341883) (lf 135250735710230) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 9224470993237368012814) (lf 8523604059) (lf 8523604059)) (lf 3490135)) (node (node (lf 270353) (lf 8043618185729653817398) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 945866981079924810) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 945847186716147734) (lf 16712081609) (lf 16712081609)) (lf 7379400270195359711248))) (node (node (node (lf 110512261111941) (lf 7822239225953552613400) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819226791) (lf 9372063014101892137072) (lf 12819226791) (lf 12819226791)) (node (lf 8929206032956583854226) (lf 639588114377064460) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9150697582724241866934) (lf 9002956972751445442630) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9346855575561) (lf 9371864809538799108124) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 909805198712061966) (lf 8120639543) (lf 8120639543)) (node (lf 67626341195859) (lf 891790796242714638) (lf 67626341195859) (lf 67626341195859)) (lf 2105585)) (node (node (lf 837756402579759250) (lf 9150404811357684154414) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516145) (lf 1157559254988521498) (lf 516145) (lf 516145)) (node (lf 778329) (lf 1098962979258581012) (lf 778329) (lf 778329)) (lf 3424633)) (node (node (lf 1026919682631073957) (lf 9298239977124063477814) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 49483258363979) (lf 630578715964833800) (lf 49483258363979) (lf 49483258363979)) (node (lf 8322121772) (lf 7305649328194964455450) (lf 8322121772) (lf 8322121772)) (lf 7379481334988652527632))) (node (node (node (lf 614427) (lf 9372080980121890029592) (lf 614427) (lf 614427)) (node (lf 16174686383) (lf 738678858701897736) (lf 16174686383) (lf 16174686383)) (node (lf 120960776315090) (lf 1107962482066096140) (lf 120960776315090) (lf 120960776315090)) (lf 2056315)) (node (node (lf 29139004497941) (lf 7822239229252087496734) (lf 29139004497941) (lf 29139004497941)) (node (lf 9150418326558640242840) (lf 91270269943828) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122610245001371) (lf 6125012664882062114830) (lf 122610245001371) (lf 122610245001371)) (lf 3424537)) (node (node (lf 103914386186381) (lf 9371927869829187059758) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515697) (lf 1157540563961659428) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 909835981346619412) (lf 2105565) (lf 2105565)) (lf 878288799225069596)) (node (node (lf 1035927981531660455) (lf 9371927876426256826426) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1695823) (lf 693629111150739464) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 9224263834251578359834) (lf 16577880275) (lf 16577880275)) (lf 9298077826646756917264)))) (node (node (node (node (lf 90169349832837) (lf 6198817661073102192664) (lf 90169349832837) (lf 90169349832837)) (node (lf 97318121808009) (lf 9372081008709192351820) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436416017) (lf 7748326140072920563720) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618513108) (lf 9224263839749136498724) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 918820095555379332) (lf 6862963500321660567580) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64324987297813) (lf 738678858970333196) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 7453223273088327909388) (lf 135804653068487) (lf 135804653068487)) (lf 114852675792889672658288700)) (node (node (lf 84628054252200188107210760) (lf 9372080983420424912926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 90170758299670) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 7453376396575170412558) (lf 14832853205) (lf 14832853205)) (lf 3375425)) (node (node (lf 86441664369572614550765582) (lf 7822347327737772490804) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5772001351) (lf 909835985037639750) (lf 5772001351) (lf 5772001351)) (node (lf 1892519) (lf 1098962979258581014) (lf 1892519) (lf 1892519)) (lf 6862873421732043227152))) (node (node (node (lf 39585103151113) (lf 7527028270378879615000) (lf 39585103151113) (lf 39585103151113)) (node (lf 11879686309) (lf 9372026969911710318676) (lf 11879686309) (lf 11879686309)) (node (lf 6040485971) (lf 7453376393276635529224) (lf 6040485971) (lf 6040485971)) (node (lf 136905775538391) (lf 9076707902657212792870) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 96217938927759) (lf 7379535384781250838556) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633159703) (lf 141296773791758) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885015) (lf 7748542315054057996300) (lf 16711885015) (lf 16711885015)) (lf 1153061709118619838)) (node (node (lf 50031738740763) (lf 7600977387255553949740) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 141304022384662) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 91262015422484) (lf 6376054815) (lf 6376054815)) (lf 3490139)) (node (node (lf 1319057) (lf 7896125297933001785398) (lf 1319057) (lf 1319057)) (node (lf 5973286921) (lf 1157560357721391178) (lf 5973286921) (lf 5973286921)) (node (lf 1117024664420122824) (lf 909835981346619414) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 6641539514444890226704))) (node (node (node (lf 110512261243017) (lf 7600959361861928157208) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969049742) (lf 88521021857818) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327403610195) (lf 7453124193896525578252) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440393817) (lf 9224471024023693590598) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 82209907429036952849072136) (lf 9371927859933582409756) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 1098966829294845966) (lf 3825541145) (lf 3825541145)) (node (lf 67626072629275) (lf 1107963581577723918) (lf 67626072629275) (lf 67626072629275)) (lf 3514795)) (node (node (lf 981886983952621714) (lf 7600977388355065577518) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466977) (lf 1157562553523453978) (lf 466977) (lf 466977)) (node (lf 761889) (lf 891802890870751252) (lf 761889) (lf 761889)) (lf 3539321)) (node (node (lf 1368103) (lf 8043681238323460374586) (lf 1368103) (lf 1368103)) (node (lf 119860593516738) (lf 9002641686692668473352) (lf 119860593516738) (lf 119860593516738)) (node (lf 8523472943) (lf 9076536759274302636058) (lf 8523472943) (lf 8523472943)) (lf 7379517363785671557136))) (node (node (node (lf 5167521805) (lf 6715326497336932417564) (lf 5167521805) (lf 5167521805)) (node (lf 11879653521) (lf 909801896485855240) (lf 11879653521) (lf 11879653521)) (node (lf 134155184308437) (lf 747674506507763724) (lf 134155184308437) (lf 134155184308437)) (lf 69827243499579)) (node (node (lf 28589181566997) (lf 9150422816960100646942) (lf 28589181566997) (lf 28589181566997)) (node (lf 8254873627) (lf 111055640731668) (lf 8254873627) (lf 8254873627)) (node (lf 138003407790235) (lf 9002704740385986658318) (lf 138003407790235) (lf 138003407790235)) (lf 3391773)) (node (node (lf 990879889489084556) (lf 9372062977818008420398) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105521) (lf 1157560355171254308) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 1126008766681628692) (lf 1777825) (lf 1777825)) (lf 878301994975412276)) (node (node (lf 1384489) (lf 9372026963314640552008) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 909801896485748744) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 9224281848650087874586) (lf 68727597867093) (lf 68727597867093)) (lf 9371909838938003128336)))) (node (node (node (node (lf 11208351879) (lf 6862900447727854010392) (lf 11208351879) (lf 11208351879)) (node (lf 11342749833) (lf 9298122896727891165262) (lf 11342749833) (lf 11342749833)) (node (lf 16174948559) (lf 6125057697579801018376) (lf 16174948559) (lf 16174948559)) (node (lf 9298262528114529304756) (lf 9224281854147646013476) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1171471) (lf 6715425576528734748700) (lf 1171471) (lf 1171471)) (node (lf 103366442524836) (lf 909804095509110796) (lf 103366442524836) (lf 103366442524836)) (node (lf 1108004270019068102) (lf 9224110704167666089996) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1153060609606975676)) (node (node (lf 118759605141657) (lf 9371765736944066543656) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058221) (lf 108862456250390) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 9224263827654508593166) (lf 14832804045) (lf 14832804045)) (lf 3506497)) (node (node (lf 999887088878043278) (lf 8855392017465150701620) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 127008023109831) (lf 1157540566243360838) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175128777) (lf 891802890870751254) (lf 16175128777) (lf 16175128777)) (lf 8043465042451602014224))) (node (node (node (lf 92919001325703) (lf 7379481339386699038744) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992653) (lf 9298239994716249522262) (lf 12684992653) (lf 12684992653)) (node (lf 120410819158163) (lf 7748542312855034740744) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775308983) (lf 9224317884044176670758) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113811198697607) (lf 8043618171436002656284) (lf 113811198697607) (lf 113811198697607)) (node (lf 104465954168998) (lf 725164211931660302) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564368537) (lf 9002956940865608237068) (lf 14564368537) (lf 14564368537)) (lf 2105473)) (node (node (lf 120407194837147) (lf 9298113870836938735660) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 891801247240732698) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 134148203397140) (lf 17114587355) (lf 17114587355)) (lf 3440993)) (node (node (lf 2953117733) (lf 9150512902146787754038) (lf 2953117733) (lf 2953117733)) (node (lf 119310502125705) (lf 1098993768604794962) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117024664419893416) (lf 945866977925742614) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 7600770206279531741200))) (node (node (node (lf 7379454317793297612932) (lf 9298059816646293913624) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288703017) (lf 725157614459142152) (lf 3288703017) (lf 3288703017)) (node (lf 5704933397) (lf 9224011624975863758860) (lf 5704933397) (lf 5704933397)) (node (lf 16712130805) (lf 9076897073632771997770) (lf 16712130805) (lf 16712130805))) (node (node (lf 114908697059465) (lf 7379481342685233922078) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639145) (lf 1125977980355747854) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 747675606019391502) (lf 138003542139091) (lf 138003542139091)) (lf 3522827)) (node (node (lf 51129237069845) (lf 9371864819434403758126) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 891802896977936420) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 1107975676205760532) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3441021)) (node (node (lf 3624206375) (lf 8043708259921224646714) (lf 3624206375) (lf 3624206375)) (node (lf 630797) (lf 6051171642093026263048) (lf 630797) (lf 630797)) (node (lf 1974385) (lf 7748380193164053757978) (lf 1974385) (lf 1974385)) (lf 9371765723749927010320))) (node (node (node (lf 42333143965709) (lf 7822131141761518780444) (lf 42333143965709) (lf 42333143965709)) (node (lf 3892756532) (lf 1157540562082611208) (lf 3892756532) (lf 3892756532)) (node (lf 65426781003847) (lf 1098955282677153804) (lf 65426781003847) (lf 65426781003847)) (lf 69277487677498)) (node (node (lf 30238650343447) (lf 7896107270340352737310) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325083) (lf 115454224113684) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029609626) (lf 7305649321597894688782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359007)) (node (node (lf 1302559) (lf 7896026217641687826484) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 909818394999078950) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1126010965704917012) (lf 1892581) (lf 1892581)) (lf 981891933633462330)) (node (node (lf 26940786663433) (lf 9150512914241415659596) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813078204559) (lf 1125974681820758024) (lf 113813078204559) (lf 113813078204559)) (node (lf 68177774944340) (lf 9076897047244492931098) (lf 68177774944340) (lf 68177774944340)) (lf 5829873772398985314328))))) (node (node (node (node (node (lf 1204359) (lf 7379400274593406222360) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 8855401037858544992332) (lf 101716168335525) (lf 101716168335525)) (node (lf 999913480378695822) (lf 945830694041600008) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104933028069) (lf 9002758795676143108132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112710479126669) (lf 9297870667660967264284) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639461) (lf 1125988426656464904) (lf 3825639461) (lf 3825639461)) (node (lf 103367511432038939215052822) (lf 7453178237092054122508) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1144052860663513274)) (node (node (lf 47281013456919) (lf 9371873817837565493278) (lf 47281013456919) (lf 47281013456919)) (node (lf 4094124077) (lf 141303619682324) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 9224110705267177717774) (lf 6241869901) (lf 6241869901)) (lf 3506473)) (node (node (lf 52228882915343) (lf 9297996781644673400884) (lf 52228882915343) (lf 52228882915343)) (node (lf 622664) (lf 1157559255793827878) (lf 622664) (lf 622664)) (node (lf 1990851) (lf 1126034055449444372) (lf 1990851) (lf 1990851)) (lf 1144034165206794330))) (node (node (node (lf 22541666230281) (lf 7895918115857467949080) (lf 22541666230281) (lf 22541666230281)) (node (lf 12483674284) (lf 9298239990318203011150) (lf 12483674284) (lf 12483674284)) (node (lf 16174948553) (lf 9076536749378697986056) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 7453376409769309945894) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43432789811215) (lf 9297969746852769595420) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 1157540562351046668) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901717) (lf 9076545758776975998988) (lf 8120901717) (lf 8120901717)) (lf 8523833463)) (node (node (lf 32437673631771) (lf 8855355982071061905448) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 141301337702422) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 9002956941965119864846) (lf 16980353181) (lf 16980353181)) (lf 3391829)) (node (node (lf 270367) (lf 9372026952319524274228) (lf 270367) (lf 270367)) (node (lf 8486430125394151096454) (lf 1157562556476244038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711983305) (lf 1125990074983677974) (lf 16711983305) (lf 16711983305)) (lf 5829873768000938803216))) (node (node (node (lf 110510650499205) (lf 7896017195049270280216) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243471) (lf 9372026973210245202010) (lf 4228243471) (lf 4228243471)) (node (lf 8929206034056162730178) (lf 9076743914961557405704) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9372063017957968363734) (lf 9002920943954426413126) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 927837191354318991) (lf 7527172387765978988572) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135252682399910) (lf 1157533965415399438) (lf 135252682399910) (lf 135252682399910)) (node (lf 1794139) (lf 693632409685622798) (lf 1794139) (lf 1794139)) (lf 2105599)) (node (node (lf 120407194820755) (lf 7822230230848925761582) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325167) (lf 945844442769276954) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 891797393312530452) (lf 17114587343) (lf 17114587343)) (lf 3482023)) (node (node (lf 125905692598437) (lf 9371909859828724056118) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 1157560360539963508) (lf 1663051) (lf 1663051)) (node (lf 8389238829) (lf 1108000964973576214) (lf 8389238829) (lf 8389238829)) (lf 7379454313390888255504))) (node (node (node (lf 614413) (lf 8855401009271242670104) (lf 614413) (lf 614413)) (node (lf 11879702701) (lf 88519813021704) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771155) (lf 909804095509004300) (lf 134704738771155) (lf 134704738771155)) (lf 16712114361)) (node (node (lf 7674638256168252833928) (lf 7896017198347805163550) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 141297579147284) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 1107963581577740302) (lf 138003676356819) (lf 138003676356819)) (lf 3490065)) (node (node (lf 85837127663781805736280084) (lf 9298113871936450363438) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548465) (lf 909817293339967524) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 1098969576328445972) (lf 1826977) (lf 1826977)) (lf 3408255)) (node (node (lf 100617059360903) (lf 8855419042361449857082) (lf 100617059360903) (lf 100617059360903)) (node (lf 990906280989769868) (lf 9076437670186895654920) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846332147) (lf 7748524308352129875994) (lf 16846332147) (lf 16846332147)) (lf 8043681215233716191248)))) (node (node (node (node (lf 9463472261) (lf 8855139800492854706200) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 9372026965513663807564) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436448841) (lf 6125012661583527231496) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 7748524313849688014884) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112711552835717) (lf 7822176177757792567324) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557072917) (lf 88520081457164) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631495) (lf 9224065668171392303116) (lf 122609976631495) (lf 122609976631495)) (lf 2072701)) (node (node (lf 13745439023113) (lf 9371927861033094037534) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 141304022384660) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 9002758783581515202574) (lf 8389369941) (lf 8389369941)) (lf 3391803)) (node (node (lf 52231030431767) (lf 8855355988668131672116) (lf 52231030431767) (lf 52231030431767)) (node (lf 47834058006599) (lf 1157562554328760358) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 891797393312530454) (lf 16443547813) (lf 16443547813)) (lf 5829855753602429288464))) (node (node (node (lf 21991843299337) (lf 9371657641756916432920) (lf 21991843299337) (lf 21991843299337)) (node (lf 1523886) (lf 9372081009808703979598) (lf 1523886) (lf 1523886)) (node (lf 50033618231379) (lf 9002758780282980319240) (lf 50033618231379) (lf 50033618231379)) (node (lf 65978684325942) (lf 9224263840848648126502) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 87420906365063) (lf 7896026204447548293148) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691307031) (lf 1107974028415385612) (lf 3691307031) (lf 3691307031)) (node (lf 8120901657) (lf 9002902897670079692812) (lf 8120901657) (lf 8120901657)) (lf 115457138711704186634616894)) (node (node (lf 50031738724379) (lf 7822230229749414133804) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 141303753916438) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 9224480000436622770190) (lf 6376087583) (lf 6376087583)) (lf 3539287)) (node (node (lf 1319071) (lf 9297996782744185028662) (lf 1319071) (lf 1319071)) (node (lf 5973286983) (lf 1098989370558283850) (lf 5973286983) (lf 5973286983)) (node (lf 16712081577) (lf 1098969576328445974) (lf 16712081577) (lf 16712081577)) (lf 8043483056850111528976))) (node (node (node (lf 92919001391241) (lf 7896026202248525037592) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745419407) (lf 9372081028500401651824) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 5682236762817187397644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9372063017957162926262) (lf 9076743949046417866822) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 26939175837705) (lf 8855419025868775440412) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639465) (lf 1157536164438687758) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694859) (lf 909805195020632078) (lf 67626072694859) (lf 67626072694859)) (lf 3416479)) (node (node (lf 981871590655615122) (lf 8043618181331607306286) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516129) (lf 1107974029354909722) (lf 516129) (lf 516129)) (node (lf 778273) (lf 1107970178647539732) (lf 778273) (lf 778273)) (lf 3449251)) (node (node (lf 1026915284316102788) (lf 9372026953419035902006) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 120410416455883) (lf 5682227753418909384712) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523751503) (lf 7453223280784909303834) (lf 8523751503) (lf 8523751503)) (lf 7822203192758487072784))) (node (node (node (lf 1197998184555724812) (lf 6198817663272125448220) (lf 1197998184555724812) (lf 1197998184555724812)) (node (lf 11879686313) (lf 747686057956655112) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716114) (lf 1125976880844013580) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827377979483)) (node (node (lf 46731190542357) (lf 7896026205547059920926) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 141298384551956) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 7305604285601620901902) (lf 138003407855819) (lf 138003407855819)) (lf 3490073)) (node (node (lf 121506572230797) (lf 9298239972726016966702) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515681) (lf 1098968476816801825) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 945864778902454292) (lf 1810593) (lf 1810593)) (lf 878304192388087836)) (node (node (lf 1035923583082487942) (lf 9372026955618059157562) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302214727) (lf 738665108095533064) (lf 5302214727) (lf 5302214727)) (node (lf 16846315731) (lf 7748542322750639390746) (lf 16846315731) (lf 16846315731)) (lf 9371864802941729341456)))) (node (node (node (node (lf 9597689991) (lf 6346391613663047041048) (lf 9597689991) (lf 9597689991)) (node (lf 11879653541) (lf 8043744299713359953998) (lf 11879653541) (lf 11879653541)) (node (lf 7583965201) (lf 9002704737087451774984) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618513076) (lf 7748542328248197529636) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 918828891648401540) (lf 8043555121041219354652) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593222676) (lf 1157515273583230988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571270) (lf 7748371178268217606156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105067245789)) (node (node (lf 84628054252200188107194376) (lf 7822203205952626606120) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 141298250317846) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 7748524301755060109326) (lf 14832853197) (lf 14832853197)) (lf 3408193)) (node (node (lf 105014032031887) (lf 9298086853637220974644) (lf 105014032031887) (lf 105014032031887)) (node (lf 118211393167559) (lf 1157536168196784198) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 1107970178647539734) (lf 16577781959) (lf 16577781959)) (lf 7379382255796850196496))) (node (node (node (lf 84122371432583) (lf 7822176175558769311768) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879686285) (lf 9298276022413756923988) (lf 11879686285) (lf 11879686285)) (node (lf 6040502355) (lf 7748524298456525225992) (lf 6040502355) (lf 6040502355)) (node (lf 136905775538359) (lf 9224281855247157641254) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 113810124972175) (lf 7527109337371195686940) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 78067540344846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384921) (lf 9002920912068589207564) (lf 14564384921) (lf 14564384921)) (lf 9445881521099733975230)) (node (node (lf 6107389979) (lf 9150503889449974857772) (lf 6107389979) (lf 6107389979)) (node (lf 12819325111) (lf 738678859909857306) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 108856348950548) (lf 8523603999) (lf 8523603999)) (lf 3539291)) (node (node (lf 1351717) (lf 9371864823832450269238) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039095304) (lf 1126010965704917025) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1117024664420122792) (lf 945864778902454294) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 6715326490739862650896))) (node (node (node (lf 6198790635083801870468) (lf 7822320290746845429784) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719405) (lf 725156514947497992) (lf 3288719405) (lf 3288719405)) (node (lf 6241820755) (lf 7748272099076415275020) (lf 6241820755) (lf 6241820755)) (node (lf 113643749955258445950812216) (lf 9224480031222948347974) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849055752) (lf 9372026939125384740892) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 1157559254183215118) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961242) (lf 1125977980355641358) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567)) (node (node (lf 1286173) (lf 8855355985369596788782) (lf 1286173) (lf 1286173)) (node (lf 401441) (lf 747687708901818404) (lf 401441) (lf 401441)) (node (lf 729169) (lf 909817289648668692) (lf 729169) (lf 729169)) (lf 3375485)) (node (node (lf 30239724216359) (lf 8043699252721969889338) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 639585915219591176) (lf 1679437) (lf 1679437)) (node (lf 8456634446) (lf 9224110711864247484442) (lf 8456634446) (lf 8456634446)) (lf 7527091316375616405520))) (node (node (node (lf 3020136461) (lf 6862900449926877265948) (lf 3020136461) (lf 3020136461)) (node (lf 16174686377) (lf 909815644542287880) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 891789696731103244) (lf 1761367) (lf 1761367)) (lf 69277555056730)) (node (node (lf 46181367611413) (lf 9297996769550045495326) (lf 46181367611413) (lf 46181367611413)) (node (lf 11585104751533025091610) (lf 111061479538708) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224371956933029675210) (lf 9076491716680959082510) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440925)) (node (node (lf 990895282853224602) (lf 9372080992216517935150) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105505) (lf 1157562554194542628) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 945866977925742612) (lf 2105553) (lf 2105553)) (lf 954870335466537012)) (node (node (lf 26940786663461) (lf 9372081006510169096264) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858300559) (lf 945830694041583624) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 9002956948562189631514) (lf 68727597867061) (lf 68727597867061)) (lf 9371927853336512643088)))) (node (node (node (node (lf 13355835527) (lf 7379409281792660979736) (lf 13355835527) (lf 13355835527)) (node (lf 11879653513) (lf 9371909873022863589454) (lf 11879653513) (lf 11879653513)) (node (lf 14027448465) (lf 7305649318299359805448) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040562678857908) (lf 9002956954059747770404) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2080514063) (lf 7379508363183486566428) (lf 2080514063) (lf 2080514063)) (node (lf 1098981675520925860) (lf 909815644810723340) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1108007568621101254) (lf 7305658327697637818380) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445872513900345000124)) (node (node (lf 972878685320454280) (lf 8043618178033072422952) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058205) (lf 141300532297750) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 7748542316153569624078) (lf 16980353237) (lf 16980353237)) (lf 3522881)) (node (node (lf 999903581619609754) (lf 9298113875234985246772) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 118211393151111) (lf 1098987171535028294) (lf 118211393151111) (lf 118211393151111)) (node (lf 16711999689) (lf 909817289648668694) (lf 16711999689) (lf 16711999689)) (lf 8855121781696298680336))) (node (node (node (lf 110511187370119) (lf 7822203197156533583896) (lf 110511187370119) (lf 110511187370119)) (node (lf 846773498580074636) (lf 9372026971011221946454) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 133605361377491) (lf 9002920909869565952008) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310421719) (lf 9076897053841562697766) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 113811198828687) (lf 8855274910680699322396) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287311014) (lf 738678859104550926) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885001) (lf 9076743917160580661260) (lf 16711885001) (lf 16711885001)) (lf 1056895)) (node (node (lf 102814874558611) (lf 9371909854331165917228) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 1157533966220705818) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 135247849242644) (lf 14967070879) (lf 14967070879)) (lf 3473761)) (node (node (lf 3489988645) (lf 7896161326730020814902) (lf 3489988645) (lf 3489988645)) (node (lf 13490512009) (lf 1157559258746617938) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664285675688) (lf 1098989367538040854) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 7822131135164449013776))) (node (node (node (lf 7379454317793767399558) (lf 9371846792941266337816) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288702993) (lf 639585922534457352) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158293) (lf 76967290503180) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 9224471026222716846154) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 97316510998665) (lf 7822203200455068467230) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639129) (lf 1125988427059118094) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 891790796242731022) (lf 121510733439131) (lf 121510733439131)) (lf 3375377)) (node (node (lf 33537051025421) (lf 7896134300734210031662) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 891802894830452772) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 1125990074983677972) (lf 1827037) (lf 1827037)) (lf 3506557)) (node (node (lf 3624255527) (lf 9298086856935755857978) (lf 3624255527) (lf 3624255527)) (node (lf 114912724082829) (lf 6124958618387998687240) (lf 114912724082829) (lf 114912724082829)) (node (lf 925777) (lf 9002758790178584969242) (lf 925777) (lf 925777)) (lf 8043618164838932889616))) (node (node (node (lf 42334217805837) (lf 7895918118056491204636) (lf 42334217805837) (lf 42334217805837)) (node (lf 442420) (lf 1098966828892192776) (lf 442420) (lf 442420)) (node (lf 47834326425623) (lf 1107962482066112524) (lf 47834326425623) (lf 47834326425623)) (lf 139105067032763)) (node (node (lf 47830836387863) (lf 8043681222930297585694) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845889723) (lf 115459526115348) (lf 16845889723) (lf 16845889723)) (node (lf 9224362949183415074970) (lf 7453223274187839537166) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490079)) (node (node (lf 17044242358287) (lf 8855256909476329340980) (lf 17044242358287) (lf 17044242358287)) (node (lf 1728707) (lf 1157536166049300518) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1098993765584617492) (lf 1990885) (lf 1990885)) (lf 981897981551394894)) (node (node (lf 31338833174537) (lf 9298086866831360507980) (lf 31338833174537) (lf 31338833174537)) (node (lf 122609439694991) (lf 693629111150755848) (lf 122609439694991) (lf 122609439694991)) (node (lf 68177774944308) (lf 9224470999834437779482) (lf 68177774944308) (lf 68177774944308)) (lf 6420169582758764707864))))))
set_option maxRecDepth 524288 in
private def p32726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19cc50447dd86e20dac15341c986ea0dac00681c90e4f003c11f461f8d9a1b2c5b9821d0b7f16fc2be85bc8c33187c2bf86188e37004c00646e18022398a0c7c6cd0d921b1c4e989cf16261b1c36689cf0d92274c77986c70d962744770885105b206ac48e89b309561b344e784130e4e3b2c0388091011222cc3ee82651dda1b8437186e50d9e1b4436986f50dda1c6c39f818f02293b2e2bb856d07d51c2636b87088e4f1b1c7708851123a26cc01280290e4e1f724e0c21d039d247636386cd139e1b244e9891d1de524c62f48588923b3bc401286c70d9a273c36489d30aee15cc2b685c3123a24c439387dd07d601c404888b31dee27047738ef91d953b9e77880250d8e1b2c4e8857306ee0dc42578ee69d971b2436389d30626144c36689cf082e09940d686cb13a21af41bb8eca9def1b2436389d30626144c36689cf082e09940d686cb13a21af41bb85f5094e3b2e32d874b0e9a1b3c36886f50dc61cf40b480d30aba048c0c3809d1d9623c20c7c6c90d8e274c35e856506ee0d8c28983130aba05a41ac818f0246067c4784ef18d8e1b2c4e886cd139e1b244e985770ae615b41bb83710b86170449889b7123a3bdc1f58071011202443ee88b3035a099428983131dda1b8436786f502d205ac77884af023a214248ec6c70d9627442b9837706e20b6448e8ee69def1b1c36589d11382129c36489d30bea1b344e785c1136e170c49886bd06ea0dac32d874d0da21b8c77b872715021f742c582650c3e18547768583047e070c2db4ef78d8e1b2c4e889c1094e1b244e985f50d7a196c3a686d10dc61b344e785c1136e170c49885770ada3bdc1f58eed80e202243ee81ad1dd9247616b82d9123a01544284ef98be611d277bc26304ca247402987dc9deb120c4e34ef38b8226da778c1230d8e1b2c4e886cd139e1b244e986bd0aee15cc2b6837706d611d40bb85f31166196c0ac874d0b8617043688931136e1b8c1f580890fba3bbe1328eed882e035a775c74b1dd31d6c3ac4ee782422142393c57706ee0dd404480e68a1f17d4253850f0cb61194393874a9dcb17dc76dcedb16e51bc636b86f09dc71174583404d809a003274ace950e953b862b9837706e2047276fc56d06ee0dac0bd4edd86d60d8c4a183029db70a3c5834ed78bde3b5a76cc3ef174d3b5e36486c70d0a13cc4a14ed5855e077a769c0e900193b4614a81c09d9f09bc0e1822287570dec1d54ecd88420f12765c3630aca0682764c13f00193b1e0d881769d8b157435787630e713afe0d8851b1d7d3b0e0d88319066e0de2760c5e70b113afe29d857a9d7b12e42374ebb8aca159c1bc4eb98bd60b02575caeb15d20de275bc71706b1008e32580230c92161c2f6800d0736126275ac5e50c913ace1bd83990019192e32585830c9d3ac61578d689d5f1b5c3a24ead83c20af2755c6d10e993aa62ae86f50eb61cea393c75b0e4d1d0636a87410ab91d8e3b287628e17388c2688e1c852f0a5c1ac870b0eb61c5a54bc42d01d520ae41685f710552a5654b8a9506f13a9e0d98e9b0ae60de2752c5eb0b113a8e0e1831d053d3a862ca8588823306cc08c419b835e066a74fcaed15de0de274ec5230d453a6e0d9811e804716142cc85970046003274bc3131d2d3a661be83d487470dec1d14e978d82144c1ac816b0e2e3a563ad86f49d2708ec0494e918b1e16224aec6cd0d921b1c4bb89710b822572747c00f07d53a362bb837706ea022407149818bda2602745c01701853a2623e839492871b2436389430d121a142f385eb05de3a1c74482b1178d3a261588e6d16153a1e17782829627170c498497986e20dac150494392f2131c36486c71626160c34382ef128639e45df8e87056216445e14e878afa160c36486cb0c2e0a1413e49bb8baa17444dd4e798b0615f436586c9086e10d423b84510c2a0a0c36586c705520ac43258bc6945717dc140494385de250c73c4973854226aa4a1c2ef0ada159427c84c70d9a1b2c36486c705023a147438a4b14a217442e78973145608941e789430b8a2842743c5f908693a162fd84349cf3164473b8bc2962725e458985e70bd61a0c73c8bc305623a02741c6cd0d961b1c4e889cb0b9e26f273cce791d0308bc73fc24103bd39e626382b1178e39ce22d843496271b24363868705de2c4a734c24503bd2c4e0ea8b1292f3075436486c70bde1a1c17789791627260414182b11ce92ab61f78ba493031b2c363837106c60af43244979962625e42f784ef0d921b1c3438e7903aa0bbc7398e6906e20d8c2c882bf0ada15dc1f3836b06ee05e44c08b4d17622ab458383db02b222b24c0c29315f601b4573497f81e22c1a4bcc5ef09de1b2436386871cf215b42bb81d505de39cc73483e706d60dc41b182a116260af436686c912f225fc2e0898096270abc2778b1300da2c8a73ec5730ada11d273cc2ef0afa1b2c36486150c2e10e41428e7904f939ee0ac80fa9cf31b2c36382a905620abc3258b2e9ceb0abc5974e698aee15b41f18e689ce715f47398e750b222f1c73bc2b1050539d67368e6f15d539a62b6837706d6004c11d8e689ce71b2c364837106d639c614e86169cdf0a441404e6d85260a02735c0d9002e0312734c177013525d63148974945b189c5164e67803e0032732c6cb0d8e124c3234e63802e0032589c4f31625) (ReplayFast.packedGroup 6 0x1b2c3668a4d1dc221ac3648a4f0f120dc41b586d5001a004c007892b053a189c4d38a3f0bee25c2514c8d70a2603b40b5891d022525fe38c835892e315cc2b2837706c6068c24f859b03e207cc05f83a70b5621844aecb2b1502043c58346d58d8e1b2c3668a4d0ae615941bb83630daa189c51f849b01d2067a36ac6c70d9a3b8443585730aca25740748b2f09361b524aec56506ee0d8c0cf41398ada0ddc1b5813902ed24ae36686c706e20dac009829d16ea2c2c14789a692530c0c4f7439b85ea27ba020c39b00761b1c3668ee110d61e241b8836b008200344ae8929054210ee36686cb0d921b1c2b9856506e20d8c2c7892b057a18540c78101147e10ec24c8f05093524a636686cb0d921b1c4d389290b1e24ac30b49298d921b1c3668a4f0d9629342fb892892bb1b1c36686c9149e1b2c526895d134e17dc4948ee100821b1c366886b12ba1b2c364892b0b16185a495c6cd0d8e15cc2b2837106c617942f482c509363c8236ac101147d0e6e36386cd1dc221ac3648a4f0d9629342bb85730ada0dd41b8836b0026003c1118ef3078a164c2db858b01a311d415380b3946a25fc4d340418d8e1b2c3668a4d1dc221ac16c84af03561b2452786bd06e20dac0208025022a1bbc36a87530cb602be2f985f70542269a020c36300820dd412a80ae80832c6c059824107360104009858d047603440e7439b80763b8400780d900ae03460fa81da81671b1c3668971015e027436386cb0d9a2934770886b05b212bc0d58071004a036408a87f90dda096436886e301a102be020823b045501065348b1b0d9a1b1c1ba837104462c5c0fd892a80771b1c3668789008200e400f80b1016628a401d8b1f07de2c8c115808907a100ee36386cd00823b844358039015e244400e837106c63ca201cc6cb0d9a15dc1bb837501ca00ec01c85be80831b1c366837506c61fe478f839b004a005c00d8019008227d420a8a7304aa25c2539c6c70d9a15941b18377034624443658a4d1dc221ac16c84af035601c435e8259014a035c55d86e31e461b44310874d0cb10e6e78f86c70d9a1fe4770886b07363cbc4fa80291e62298453986cd0d8e15dc2b2840707e628a2798c6cd0d960dd41b8801d14d2088c791858d0b2216d2797c6c70d9a3b8443587f91e3e0e6c796c5730aee0f12795c37506c63c9e0f182548737001c00086cd0d8e1b2c2b2837706ea0dc41b1801f0042068c11189110b2616341cd85b5147e3acc07f8a29014e2aea78fc6c70d9a1fe400380011dc221ac0d580711256009c1308f271de63cac36886e301ae0344206809d14523acc78f4f2b84c2009c36386cb0d9a293416c84af03561af437687030e9a045479582030cb207543108f229e57001c00086cd0d8e15941bb83631d66007c5148a610346029c4884f278d8e1b343fc892b04c23b8443580270d96293416c84af035601c42b2837706e20d8c00b801b0032068c4888f2701ae1b8c36886ed022a3ca607e82bd031d3c9e36386cd0aee1594206840714513c960d5811701ae1bb43a786e29e471b3436385730aca0dc41b1849f058a3c8651f8101031d0e6e36686c70aee0ddc1ba839f00360e6c51480e513ea1fe401480a714c13c7e36386cd0aee0dd41bb80e50ff215cc20a83c513e91c363b2870c9e3b15cc1bb8371001e0482754c1a9025214bc75481689e370b6432b81171e331d4c78bc7430ddd3c561d88a809e270074006416b862605aa788c2d30cb524a65c3837106c62cac15e89289e1f157406986d30e7d1b96376874f0e791b4e36986e49e1b1d9437e4f0b822e24740b54f0985ea0a0a783c2b3031d3c1636586c70b2e1922781c37506d6025411f4f018b1e074277fc3d917693bf624c86469df71b2c36486c714a2189c5214ef9816202cc4bb85d3145d3bde1ba837106d60d8c00c8ea69de71b3436585be9ceb39d45c54e718d9a1b2c2bb857306ea0dc411183c50b2a16d24c9c5831ce10e0e4c9858b07063bc61b5837114270a744304a0f86e20d8c1604a05860608ba4bfc5f712fd264e36386c9142a0e0c3658a1306e20dac14f8ee5132525761b8836b053924ee36686cb0b2a084c2db4929855e063a466c6d70dd122ce1ba83830d8e1b2450a86cd141e0dac11f893a87071b1c3648a150d9a283c49d823b0705218636586c90ae615b430b86190bd211b23f7c57706ee0dd402980e687070e0c43086c70d96284c3648a150ae615b43f785f508ea28123f7c6cd0d961b1c509892905ae16fc77381b70fdd218677386c7036e1b2c50986cd0be60e0c49485bf05ae1fbe36386c9142a0dac2b6837702f6233418981a90ae60dc443087ef12ba0094459495d8d9a1b1c507841704c61af41ba8363040a1c0c36886e30e3203541ac809d048e09544ae48618d9a1b1c50782630d96284c35e857706ee0dd4073802500a208144308705095e1b4c3a8865a87071b1c1c189930d9228543668a0f038624ee2e1893a9dcf163436686cb0b2a082c2db43838d961b24142858d0d9a3b9c30b85830b6a0eb414286c90d96186422883829dcf1b2c3638a130d9228542fb8ee706e20d8c2ca8591170e2f1c15f8eed8562063a773c6cb0b1a1b34589c5b513b30eb41c349d185de0a024e7c451071526ce2b9856d08d922ce01388b2923b1bd43ad86ea91670484430485193b2)) (q (ReplayFast.packedGroup 6 0x1b1c1b5856d06ee003c0bd88d90352004401285f30d96294401d86bd06ea012c023886d0ff60b642578265082e196c3a6874f0dc6168e06b807b047e25120c8c58b0dd606442c985a30b16218436486c70f1615cc2b2837106d60d8c14e820b057a27d4498849a8b471bac2c986c70d920ddc1b88573024221b436585a28dd73cb437546f58d961b1c2c886468b47168c2f286468b471b24363837106c6168a375c6c90d8e1b2c1bb83710ae60484436858b0d9a15941b185b50b22164c2ca86d9857e274c0b3c49f02cd1b5e1ee83eb14291b56007800c8da3047443645a38582168a367c2310135168e0b389d2894f17942c5843b8b2216221edc5a30b11059e36486c71df6059c521439b8e861bea0e1c4371785064636686cb0b2616da020cee7008105ae2f2858882cf0404597407f80fe23544628135111101fe03f88f9025227b2067c6c90d8e179c34340b386f60ff41ea40af8dae1c0203fc12f024e243a020c37506d608fa01dc6cd0d8e15b41bb836b007601040bd88d6808300ec36386cd0aee0ddc1ba837106d60d8c020807f01ce3a9c3fc886b015e0e0c03e8a59021e2a32057c577007602cc2b683e680ff02cc01d85770ada0e6c0c881a90d921b1c3668a4f0a260c4c01280af146a033c0b581691dc221ac3658a4d095e0b640b380ed134e010401d87890aee0ddc1ba836b00fa01fc3fc894101c6005c11f80110386003421d824f03de0c3c0f541918d921b1c3668a4f0a260c4c01280af146a033c770886b0d96293425782d90322059a1cdc3e7116505ae36486c70d9a293c2898313004a02bc51a80cf1dc221ac3658a4d095e0b640b3816b0be606460768979134d05ae37a86cf0e961b1c3668ee110d61b2c52684af05b21af432d41678352059a067c6cd0d8e15cc2b2837706e20d8c091819f122204a41cd8a46815f02cc36486c70d9a293c18985130d96293435e85730ada15941bb837106c617d425380af0246067c4888129148e13f427c866d085a1a543ae86d10e5205ac23240af8d8e1b2c3668a4d0d92293c18985130ae60ddc1b880ae81671b2436386cd149e0c4c28986cb149a15cc1bb8371019e048c0598025032228d4057c0af094e06a416c80ef02cf045c48e816681671b3436380b3032228d2059c6c70d961b34526837506c60dac1b88ea710d60b6425786c9149e1af42fa80b30d9e1d2c32d41918d8e1b340678191148e13c44d94191898e1b34363878903220f4a187c37106c60af42cc82c0819f010436686c90d8e15941bb837106c6067c48880cf148e04a4770886b01fa063c1878b551d721a12187c6c90d8e1b34527836b06c619b43398928819f1b1c366857306ee0dc405786c70d9a033c1878a3501de2b9a1cdc0af061f1b1c36683630aca01041bb819f12221b2452786cb149a1af42b9856d095e0b6407f8a3f0872126c27d86210cda0c3c2f9846a861f0c4c28986951dd6195a067c6c70d9a0d8c2b2804106ee067c488818103521b2452786cb149a1af42b98371061e28d42fa84a7023a033c435802501fa03bc78d892b031d0c3e36386cd06c615941bb819f122215cc2b68371023a21ac07f8a3f01a310e423640cf8d8e1b2c3668a4d06ee0dc42b9811d10d60b642bb83750076039c3fc86c9149e0c4c0d486bd016603443678a8d14ca1c5c0678358832300ec7654041807615dc2b683eb008105ae07780af823a21aa020c6cd0d8e1b2452786cb149a0dc41b580af00821b3c3ac86f50d921b1c3668a4f0626144c35e869502d619b436486c70d9a293c189851303520dac1b1816902460c0c1cd416b8d8e1b341c1878907b62c8c1e883ed0bad02ce36386cd0aee0dd41bb803b01ce1fe437a86c9149e144c0d4856d01a202cc0b540d18d9a1b1c2b9837706e203bc090886a816701f41f588b280831b1c36681a90d96293435e85730ada1bac3a58ee110d612bc16c811301de28d423a85f30cb500ee36486c70d9a293c3658a4d00e23b8443581ab095e0b6402089a7016628a405980d10d8e1b3436a891100763b8443581ab0f1215b41bb836b02ee048c764830f001a27bc3ab814106561b6452386fd0a5e0642187c6c90d8e1b3452786cb149a01044d385f7061e034401d87890d7a3b2400689ef0282291c28486730d2902ce36486c70d9a293c3658a4d0082269c2fb80d10daa244401d8ee110d60b6425780710f121af41b8836301fa063c16086210cae1d2c36786f514d2235c3a3800d01d202ca534c1ab0a2603b40b547478ada0ddc1b581768e0b1d1c3824a1383563c2a020c04106e20dac773829c93eb1b2c3638eb49257188416046ed8e9e1bb2068c6c70d9a3b84435837106d6004c068858b1425034636486c70d9a293c3658a4d0ae615b41b8836b01a11b561b883630daa0b04020803b0d8e1b34770886b0d92293c3c486cb149a15dc2b9837106d61664495800d0026003c14e89a70bee02cc2f68e65078a27d47798e710b163c545d040b38d961b242b9856d016625c6236861892571b1c36683630aca0ddc0cf81230c421b2c5268ee110d60b6425781ab00e21b2452786bd027203a446b80b30a260c4c2f981691d2a195a36ac0410d8e1b34770886b0d961b542cc86490bca17b4059c6c90d8e1b3452786cb149a15cc2b6837106d60a8423780b28dab063c020803b0d8e) (ReplayFast.packedGroup 6 0x48c4f8891514921bf4195852f0325011e023837106d61b1c36485730ada11d451c86cb14a2072436386c906ee0dc42b9812110da011c4ae4167801e004c0b345539dbe064446c42d78bd61a1a0c8c0470d921b1c2b9856d06e20dac23a8a39032203cc4b941918d921b1c02385730ada11d451c86cb14a20dc41b581c9160d0636127822e823f165c0c640238046047c0c883bf02cf011c36486c706ee15cc2b6837106d60a9c090816708ea26ac4368b0701e228e20c8c19100761b2436389f708261b2c52884ab023e0e341db87230e861d4c01180470d7a0dc41b582a702ce3c444d541918d921b1c4fb83770aee0dd401280e503221fea0b1c5ed0de9033616b8204804706dc08f80470d921b1c1bb857706ea008c3fd80e5077e058c30f4023823e03341df8377019a004406580230ae60dc408e805882c71b2436386cb14a2011c2b9856d08ea28e41b8836b0391033602386c90d8e1b2c52885730ada0dc41b580cd0026058c5838475147207262fc8972831b17b473241638d921b1c0c889f706ee0dc42b9812110da008c023856d02c606320c8c6c70d920ddc1b88573024221b402380291502064453240cd8d8e1b241bb83710ae6048443680470ada0dac0bd80cd031b168c46c411f808e1b2436383770aee15cc2b6837506e20dac08f80e50ff60634090817b10da236406680ed12e503365468a65019a2ad20c6c6c90d8e063446c857706ea0ddc08f80e503921fea208c6e90e421c920e4c6c70d920ddc1b88573024221b402385770ada0f1423a89f7147200a40778a64831b008c36486c70f160634006808d01161b644a2418d8d921b1c0c689f70aee0dd41bb811f01ca1fec02386c90d8e0ddc2b9856d0aca0dc41b5812102ee21b40748141005211bc24c8a4914fa28e42178a42831b047c7964163808e1b24363878b06ee15cc2b6837106d604840bb886d001a03a475e82a1147203c44d5411f831a072420886c70d92058c3fd81ad004a047c3a186e701ae01c436486c70aee15b436b411f8d8e1b240c681c9004a1b2c5288707023e0754109892d05ae080a0b1c18d0392009402386c90d8e1b2c52883770aee0dd4071805300a201c4496886d05ae06ac25781630da228e436c8945010a23640778553022e0c3437789ab0e861f7438381b704091b6636386c9142a171401d46d1808e39f20b1c6c90d8e1b2c52884af00e2011c2b9856d0112021c4a288d90622058c2a9c0ef0a22284a208c025008e1b2436386cb14a200ec1bb85770ae615b41ba85570aa6105c20887fb142a038c02980510112021c038892d10da251446c82d70622284c2d1c0ef02c5072601d86c90d8e098c132892d00a61fea0c8c0470d921b1c2b9856d08c6058a0c6c6cb0d9a16fc109811f8aee15941ba8363023d059e02386c90d8e1b2c52885730ada0dc41b582a708ea26ac2fc8a3882c711d451c40238aca0d8c0118019003615dc1ba811f880e09540b140238d921b1c01189f706ee15dc2b9856506ea0dc41b180e50ff6059c010811f034621b448a802914c2029412a897682cf15dc1ba80230d9a1b2c2b283630b7e101c79381638d921b1c51781910075008e0c686c70d92008c517407d8e861b9a011c00700021b24363803b0d9615cc2b2837506c6174c4bb82551dee079c00c802110da274c0118166808f1b2436386cb14a200ec35e85f3008e3b8443681ab05b212bc32d874d0e9e1b8c03e807102c600e43fd8265082e035c014802713ee24b40c68a2f1e5606420c6c5770aca0e64203416380fa01c436486c70d9629442f980471dc221b416c86bd095e196c3a6874f0dc606ac01d809d015a3be43fd40ad84ca105c069407d8d921b1c3658a510be6011c770886d05b21af4257865b0e9a1d3c37181ab00760ddc2b9856d06d605ec46c80490ff6099420b80ad02c6027400f80d301aa01f40148a151d9a27da0b1c6c70d92011c02487fb1dc221b40c681628323174c4bb418d831a033455a810f15750636546810f1521058e36386c9008e01243fd80ad0076105c1b5856d06ee05ec46c86cb14a217cc770886d05b21af4257865b0ea61d0c377874d0e9e1cf40d5856506c6298452c8a65022a058c2ae81a3031a2452056c03b04ca1af436486c70d9629442f980471dc221b416c84af0cb61d343a784170dc606ac1bb85770aca0dd41b180250036006400b80d50346101c12a8915145e02b44bb404986ee15dc1ba80e7002e038a023c58b0be61b2436386cb14a21b3435e83770ae615b42b2837106d60d8c0c8893b008e01241df81c902f62364770886d05b212bc32d874d0e9e1b8c2d187ef0b6e164436c45a38352009401d86c90d8e0dd41b587fb00ae099420b821d0b45072636486c706ee15cc1b886d100e2064401285f30d921b1c3658a5100761af40d582d9095e196c3a6874f0dc6072477787fa83931b2436386cb14a212bc16c8191004a06ac2f986bd0cb61d4c3a186ef022a01241df858b0d9a0ddc2b9856506c6036402981a30b6e24542c880ff093e290a024c36b06e2064436686cb0b7e08742c586c9132616d2023c191004a162c2f986c90d8e1b2c528878b00761b3435e83770ada0dac001800f10c205ec46c81a9008e27dc2df841309560124022886d0ff60b64132865b0e9a1d3c37180d700f607244a240478d92))) (q (q (ReplayFast.packedGroup 6 0x15cc24b837106c60b043c4864b142e2f0c5da84d116a125962bb856508061b24363857306e20d8c5c58b7f171e0fbc15f864b092e17bc34284f300da2cea325c9650d961b1c3254993976a01ac56d497992820fbc56749778d921b1c50e89db0ce2287a4bac37d0aca15dc17788c5080e0f54263867d0d4e2b6c4b9c3f30729231601c837106c60b044b446fd8f1215dc2b28403118a25042e983ef159e2ed412786a70df925b611f896b811e00324b4c24f003a07ca4a6c37d0b111d1e0c789110e8d25263128942928b0c0411748b3928622ca483c2830dc610da3c1c6a70cf91b7e4a1830105af1b2436382d68db31b6437186de8f031b24363877f0f0219bc3c1490586fe162236fc6c90d8e1b7a327c0390d961b1c2b9856506e20d8c15e84990c9d1fc62b985650afe1fc23fcc3010d111fce2fd8a408fe3127c22746258d921b1c18087250d11168e2f2861483770a440dd404989060e5201cc0390b360dd42cb870106c6012404e8255008b3a1c11740398b2a168c024809d0b0a15dc2b2837506c6101c12a822f007225044a689611db900e6024809d06c615942bb84070b460ddc3fc80e9008a068c01c40458b2201244a281f5120a076c5c5403980920d8c1b88591057e02741ba8255128a1b3436586c706ee15dc4a48039043a0394022403986c60dc42c882bf009202741ba82551292251436686cb0d8e088c01c80458fe61fc431289ba80732514024809d0b0a00e4022800c8ff30d8c024809d06ea09543fc822e91df23bc05387da920b09145c547f3920e02943f947f1920a02943f849658d961b1c4b28a2d031d25963118629137925162ca8049013a0dd41b182550b2625144b28945045e168c024809d0b0a15dc2b28edd080e25842c8806b176925962c88b8a928b164c4a28621009202742bb856506e20d8c4b28407129a0afc4a44965928a188411785a3009202742c285770aca0dc41b182bf1dba101c4a4894112c313c41ea494992921b2c36389650c4a25824a2c0490d9a1b2c2c985bf075a25145bd894d0721257e2bb856d129708ec1f54945848a0122494c6c90d8e13bc34245a38b26168a3fccedd12511c9627a89428dd7131c21b464b8ff2287a2d1c5950c96012404e836306ea09542b28577080e0dc415f8573092e1b2c36486c7045e0bbc4a2874b0dd6252c49683f3048a168c4b2896112c61c945e14945809202741b1837504aa08bc18089451dba2532375c09d06c60dd412a85650aee101c2b984970e960fcc375495d89ea1a12496cba7125a2f2a4a5c94b171525161808edd16f625145c5494d87e62dea4a5cb7b08fa2e0a4a2ce89170525061f883f3172d24d63488ba0925b11f45e240498b2a0122495c08f07d524a617785830afa1b2c36489288093164c02446e58dca1b8c364818f0dca19c44e440498b0615f436586c90d8e012434382ef0602250c494c281050a185c5c3829315dd2476348867a922317440ef48d7818a020411f48c58d921b1c50e8a1f0cde285a459c8b31db22ee2459cbcb1d122f12436c5c1070521ae1d681f50b7d01262c880488ebb0fb474c464b8d961b1c2b985650c951d661428280861f3a1c7404049861e1b342b9856506e20d8c15f874b0092125c3808759031e270c43586a70ba21d72435c36306e20afc5e58b8b1786077c0c786cd0d961b2412085d1045e27344e582ef0e4b19bc392478b86c60dc415f870110d62e2a024c0490eaf09041b18371057e1d5c380878b031d1d5e38087568e970d8c1b882bf174e2e943a58b7a8f171a9c3aec1df171d1d5e0ef8b8a80930d8c1b882bf0b0a160c2bb85730aca0dac115822f060603a424f87010eae113c2018149018e032402480890f1615dc2b28403031e1b3474189bb0c461d723c5c6cd0d9227144e185c113691e263ac878b17491d663c48758861f15dc2b28ac3080e0c3a435c6cd10c10c3e187886a8dd71b3436386eb12bd21ae3668abb055e21860ef89bb031d192e18784990c951fe64dc862514351f7636686cb147618944e1478b973a120458f478988fa120c593475d92922ab45da47018e022c6c1598e748eb32f0c23f8b2e8eaf16142c184f1089d1d361b18371057e2b0c56d874b8d4e3bb23a3cbcb174e1b342b98565093e2cd424182b313851c965158e788e470aa4141471788fa10da383c2b103bd1c061588e748dfb2ed45cb86c70ae61594591849f090625aa37dc6a70bb51bd65d385730aca127c59a8483056626e22d1c6cb0d8e168a377c6a71e0d1bae50f85d11431168e2d186eb0c4a188c4a546eb8d8e1b2c2d1818f0c4e25aa374c6290cf91b9e008800c8dcb1b240c789ad0cde26ba371c6750ce6008a36fc6d9144a19c451146d98d921b1c4ee89e10cde277a2e9c5d50ba600ea36bc03b0ba625b2030c3830d9a1b244fd85cf126a170c4ff405f80c2000402f4611835203bc16a81168c0b181430885888da30c8c0bd461f8a7a1aea2d1c94d12ea25a22a9c37f02aa113c2a281a288430c9c35041c98842145c2bd41918852038a0bdc1b102f505de2f5843a82cf0b7c02341398966150420d857a82430b64257855d0dca044a023c4b70239008e36386c90aa6059c011809d0d921b1c3c5803b06ee15b41b58047004a005c06c800d0ff606440d68265082e035446c86df02ee3b2409c81410eca) (ReplayFast.packedGroup 6 0x1b7636e806e8327069c0c940d5835a03520cac1a703291b4604586d08c3f1b1c30f44218d9210820c8c1b50321011e0d98046815b06b405646e985c63b3a36cc0131d251aee3648e9c8d730b8c75140e7836a039a072c1b501c9038e0da80e282eb06c40ba4173836205ca0bcc1b102f10f461be83d0834706bc0d1419f835e067a2f1c6cd0bc5112e1bf844a88930dfc224444786fe111a1d4c37b07510e961bd83a4874f0dec1d3444d86fe1132227c37f089d046e0d9811a823b06cc08e43d386fa0f4a351c6c90d451ade36386ba8cd71b2c335419d835e06720d0c1af03411ad636386b88d671b1c35b46a18d8e1ad234fc6c70d651a7636486a08d371b2434f464f8d921a72325c6c90d35059e0d981668c4b080c1ac87190b7b1d3c38143d586b21574757871e85af1c541ac41c386b21c8438f41bb803e0eaa0b1c0d9012d033e14186e9086d013601c86c90d8e0ddc2bb856506e20dac1b180cf06fe01342f681bb05ae1a14253858913020c04277858d033e100c14f89b502c62c7c5d08b3f16c22b1c0bf82911282238a0b1c0cf03761b1c02685ed0d921a1427780390aee1594201898106c6058c1bb82d70602067c4da87248377033c02685ed06fe00e436686c90aee15941b8836b07aa2e9c0dd84a70b122e842c6862516c2008c2de8b7b053e070c14884070db116f601180390bda1b2c36386490552077c12085d1045608c42e541bb87aa01340dd8ee716c22e5c5d380cf0bda0dfc01c86c90aee15b41b8836b094e16245d0829f0c4a0a441f183d913210f56365804d00721b1c06785ed0c92058c1bf85770ada15941b583630b7a129c0dd81c3080e25841e883d506060fac220822f045a079c4b541c386fe15cc2b6836b06c6063418180e909e2070a2dec04d03763b9c2bb85650806033c0b1847706fe26bc1b58363003a06344da85bd028a0c0a0ddc0cf009a00e44c0404d819e1b24363804d0bde1a1427984ef03762cfc0368b968b7b0dd41b5824f001a235c11541bb819e013476b86c70d9217bc34284ef0cda259401c85770aca100c2b9837106c6127c16089690ddd013602681bb174e2e9435380230c4a1d1a0ddc37106c60b040268701019e0dfc2b285770c9e101c1e883751dce0dac1b18961060608b411f87470b16023c118822f07aa16f40fa8f2b001a11040dd86f48b7b00e436686cb0aee15cc2de81f100320f120ddc1bb0d4e192c01183f30d222b5a3a3cee700721b34365893a8e030dc41b182c10e011c9623b89ae8e0315942bb864f080e15cc24f86ef92f2264a327c8c5009b01343a546258b1624d2026c0cf06fe15dc2b2837506d60d8c312804d080e09544b08a04809b0d8c31280cf06d6013427883030eae08ba026c625019e0dfc1e980390d9a1b2c2b9836b06c6193c18180e90fe216d42db8ecd002e0132327c36306e20afc38086e50e8e2e3a312c5770aca100c2b9849f06c60dc415f878b0e02192c0c783ef0d4e2ee20e1c4750899033e01c86cb0d8e15cc2b281c3136615dc2b280cf173a18941be864f080e0f542638789086d189631289c9019f15dc2b280cf06fa193c20383d5098e26aa36bc21303e1193e4de8624819f189477385730aca125c0e180390d9a1b2c36486c70aee15b420188c512f2193c27c83010d0e033c117822d0afe08c42db81f503c2192c0ddcbc703762dd2327c625038623144bc85770aca100c36486c70d120c044d346258ae6159424b81c30aee0dc41b182bf0c9e2e945bd82b11286063c31284030c963a0c2e786230fb9193e32781c306c60dc415f85730aca125c36687890e02063c4e186d70e4a2e2c5c185cf1d111b5e36486c71d0e1a22327c1c30cda00e436686cb0d921b1c4b288b306021a1c2bf85b703ea1c040ee41c38d9a1b242bb856506e20dac3778ba70386193c7738b610f021b5c203837d094e2e8414f82910d22008c36cc9a50b9e265a36bc6ef0f022b1c5ce81c3174e1b2c36485770ada15942018b9709ee133c36b89410db2288451182ef1456129c5d047818c9e24b40e1464f8c9e070a36bc6cd0d8e1e043c385cf0f09070e3778ba70d8e0ddc2bb85730aca0d8c5d284970d4e008c01d81c30dae0df44628407158e0f442e18789034624fc50f890b1d1a029c3fa46d783861bbc5d38ba50d4e2e7436385770ada15942018b9709ee26ec2678ac7144a093c36b46ef8dde244477380390d9a1b2c36385730aca1264323857f127716dc49d8e7092eb08fc115492d9dce00e436586c70ae61594127801d03de084c24c86470afe39c2488c64f0ddd1bf623b84368ddf15dc2b2837106c6244420381c30dfa0b0437786f597962b841f986f48ddf15942bb84070ae6125c1b8836305821e244ba897707e62b6c3778aba8dfb1bf45dc806b15c11bf62b6856509ee15cc24b86fc922323140e1c5730aca125c366837106c60afc0e18b8f179624b4158818f1222270a0e1c36306e20afc2b98565092e1b243808789031e2714353866f0385272646289c9158d273617789cb846208b24e4c06b172d26f601c804493772e9c5ce86c70ada15945cb84f71282133c51249b5849e007406449b38bd63bf24d7c9790729241e01c86cb0d8e19241548906935726ac1f98ad30e2e2b6a4d5c789072901164b482a9049e01124c9c64b1325269e2b2856d09f2)) (q (ReplayFast.packedGroup 6 0x2574483886b0d22259a435c90710d608c44ae866d06ee15fc01c86cb0d8e008c57386490552162c5df89710b8a163411682ef165d25c64ae886b12df08c42e483d70cf708b41e982ef098e19ea483c95d10d615fc01c86cb0d8e162c48385c30d2200ec3538bc70c8e11dc4b8490792ba008c353856d0b1615cc1bb846b10d61b343648907178e116c51985c50715241e483895c92c7008c36686c912de258a59ac241045525c63a28b0692cf162c5df486b86ee21ac2c5858d177e2db47688b0090d7257443589078afe00e436386cb0c8e11dc483486b92ba0ddc43583d707a619b44358b2b15ce1a9c01c86cd0d9215cc2b684c712e22f1c348846b08b628cc2e8804d16f62e744b349718d961b242b9856d0b1e2dd40e0828512e12cae01d85c1004521ae36686cb16561a9c01186910b1616345b981bd10d60e1a595c5cd0b161a445e3495d92ba0f4c1eb83770d8e1b242bf8685178a0e2c2c5845b1791257626383770afe1b24363856d0aca257427d868705de01342c5858d00720a0c1548b2b086e10d423b845b1cf200840f885ab07512cae5df8e6f16d9257659584c706ee25745e28bcb086e120459a4b2b898e0ddc2bf80390d961b1c3238477165610dc5e24b2b8d9600e4363857f0c92191c23b84c706ee15cc2b2895d093215941b1819f06ea0dc41b582bd165610dc569806914492cae1fe89b492bb15fc36486c712b925b6240843691f3005c516437792da24a4026811f07fa3ae41bb88f900d22d5247cc96d009a0ff41bb8929023e3ae42b2836303461b1c75e86a70076008c2e086910b160e0c5958b4d079e05fc48786e31d5a23e275ec96d009a0ff41bb8929023e3ae40348b5086ef0ddc2a94eb995c22b6c35380230d22162c56b4eb5803200322a9c4f107a50dde2bb856d0afe25b41e780e907d6113c2c083770aca0d8c0d18553029e0234764839f00993abe33788f89d5b0dac1b1830292db24a42c0836b06c625841818039009a08b411783d112be2e741d5858106ea0dac74c822d07a211044b64ea9801a11041d54ea780ae16ac02c4ea388a20e2274ec02107513a5e11d8013039d3a0e01c8e829d2b0acc3174e938bd6126a748c5770aca093c2024e8d80320044104805c9ceb004473a4e8386f61622740c0391cfb17bc2c4462b8d4e18aa73ccb8712862f2273ac209039d39c600d86d49ccb001c001804d06f615b41b58ec91d8d2e9e1d584770dd71bac74c49298bde24a2597c38b08b62cbc5b6443f875610fc74c4ba5846206f25d0c2c103e12e761ba8363003e008412a4b9787ae0e1a5c7c24503b52dee22d8b7b13c20e225bdc45b08612d8600d800c9693014c0724b3f9dd21bba59dc4cf086d25be2e7896e965f0a4413e4b1f963e3b8c5df4b1f88b6118c5804b17855e0a0a577cb730e962c1a3f7c03907fa03143f783a695cf2f0c3538bc4959f00841114ac787da0f32561c209157700640f74ab588fe1d12556c51509f92a9e10881f0952309b42f14a8d804207ca540c4b909620e8a53ec5ef09e629ce074844c94d30eb42dc4a658b261d5a530c20b142607c40e882db067e0b0252cc6951dd23ada526c451098e1132521c2a903e127d62c6821d077e27d40e783a704e62692520c2b103b928fe228844a94771c943884a3989e603a44d94a3586ce0db41504a2f88c60e2a516c37f1da528ae18e826706f128a65538aa506f128965a48b4706f1288e158827e9443116c6b34a1f897a047250ec2730bc5286e1588a1983ba07d44d581d0942716545094a178d2614241ea49658902259250ac41d074d284e10581ee93ff086c14cc2991e0127de231873893eb163410e83bf0b7127be21989e1875a11dc1d449df8b260e9a4edc021003e34324e9c4510e7127262f7844d0896122427349c58d1a1a1418d86a288f307842df42c785c219aa161c2c706ba0b0a1d7c3af08f20e4a4ddc2b30505139e26e84e70af526ce2f7844e935f08440f749ab850a09fa4d3c4230bc5269620e85e2932f08340f74993829e06c40b7857a932319ac2df49818bce25e62c5858892ef0acc3a14965856a042a4a0c1fb037924fe1f7839492770ad40ef46ff8dfe0d6249ac6ff0e2124b614881c0922307ec0ed490b850a074a471c2a903ea07c246bc2090395231616e82c091670a641038f008feb0a4c13f47f1884a03923eec28503951e2e142861a8f130ec41c9478788fa12046ce478588ba356a3c0c3d90ecb11741c5425b84b625fa3adc1f503dd1d5e4ec83a68e9f0c94351474b851e09fa3a3c45f08651d1622e84328e870a4413f473f88b610ca39ec2ef0e551cee34785dd0b911ce61ec838a8e6b179c748473387b20e1a398c28503811cb626884368e5718c421b86a5098e1a322a9c0e90aa504860d581208a17142c754450f8d82143a394c1a91d2d184625486108e430b74756465b8d86196a32cc6c30cb105a60d4816882cb06a40b246af8d7e1aba32bc6c30cad035e0d680d681a706b406941178356045a089c1ab022504560d581148d2b1b0434a46dd8e421b72389c7210e251c963a187348e3f1d0c39646ff8e861bfa38ec74f0e551c663a787288e2b1d6c399470f8eb61c3a037c76500dd1c0e3b287308abb1d142ae47018e7e157237ac73d0ab91bbe39d855c8db71ce42ae43598e3a0d62037c6db00dd) (ReplayFast.packedGroup 6 0x1b3436485730ada0dc41b589f90c4217942f6804100263c7423582a1163e01845df8edb12b6229a030c6cd0d961b2435e86910046267c5198a3710ca1aa42f082d3035612bc32c8755051a070a020c3710dbe27e42f2836b00823b9c14f85ed12c61b342bb85730ada11ac1f58b1f12b217143488edb00c1171636686c9127a171451949f9809a008442489f9009a047c36f8963007600e436686cb0ae615b42f8843f08ea16d41cb8449098e13c41e783830d4e2f1c5a889fb85ea24724fcc03b1dce3bc24abc28f0381254e0e3890c909321244a9842d0006093c0268021023e00e42b9856d0aca0dc41b1895709f6052c0a0822d09360b041d583a903e20f3c4fc8ee71e0527e62bb83751691255e4248953085a000c127804d0042047c01c85770ae615941ba837106c60f4c4fc82251cca126c16083a903e2255c76549f98dbe254c424842d0be20dd41b5822d13463b9c11f49a3807608ec778484992a61b7c2f2884910d3258c348842d06e20dac1508ee71db621a41eb88a6930f08cc0e048a7885a2c7c1c548698ae615b42378963023e15941c183d30ce213ec0a58b1f1305212636f85e512a610b436485730ada0dc41b589f913f6047458382a108de03c40a086e31dce3b6a371c99f109203bc45340f186e21b7c2f2836b05422c1c4b186c901e21b8c7738edb133e21244c380ef1cca229a078ca31134603c443449fb885a258c364856d0aca0dac1b18303169a13ec26982f513d527e636f85e512a60dc41b582a113e70dd41b8836b06c627cc14982911dce2baa4f9c5730ada10b423786c913e5254e36f89630d9215cc2b6837106d6254c2f285ed177e1a4458082a108de0a4c4f9cb1f133d263e09488c292a71b7c4b186c906e20dac1b18953178617a407482a1178e2c2c1818b510d220a4c17a898692a7258c01d80390d9a1b2c3538b2b1625254607e88e4925715dc2b6892a929f25444a9866f129d25c61f6839092c7013408f803b00721b34365868707ae0f441e983fd0b6a2b841d6806907122d542788bc508ba2c3a4adc99d0b82267a4acc6cb0d92280c5008ee51319255e5a4809292ab14dc19a8ec4920300ec01c85730aca24047498588928721fc07e880a927321d407f8802920300ec74048cb9196240409389d6924f03a4279814e90db036402c486b860208b23f6c3ad07111b96240843280c301844ce416982d202b436986f88dbf013401d8e828d0f00ec36680390d962c4a1c1cb2b0705047e01d86cd00721b2c2da83ad0e66047a2e9c3cd07da104637e83aa876f003c5164377856a39a20c7c2af04fd047e08f8ee716d200ec36680390d9616d41d685b703ea1b240de81bf070e0e2414285c50b8e114430c8a4b0bf22ec208fcb7f023e2ee44a186df128a2ed41208706823f19b45bf856d0aca0dc41b18b23057a0abc08f84f71d0e1b9208fc18f009a047c3538bb4838f27ac09388d280c3170c497403b807616ac01d81f506ee01841db8231038e06f45b443b786ee15dc2b683e306ee018401d81f5076e2a8c2c68b69046606f21dbc04d00760ddc01c85770aca0dd41b8822b173a0e9c2028e910172058c04b80130445058e007816280c316341bb803b03ea00e42bb856506ea0dc4026886b074e101404e80610456093c05c8223004a08ac120858b076e076c5c343b78aee0ddc2b683e307b208ac120804d071a163436485d30bbe1a1c1db81db16b10ede436893913e61fb411984ab015a10441db40618aee0ddc2b2858d007601344358039074e10141ba837104620184493822280c30dac1ba823f0ae60dc406c800f00c1249e2c683770b1607d47488927126f06f45b949278aee0ddc2b683e307b20e0c2e985d1124d174e2bb83770ada0f8c2c6858b06e20dac15385d2924f0f6436586c912b625642fa873890db17d41c546878d961b2450885c3126d174e36686cb0d92283450585f7131d018608e8058807701841ec803b00c217142c6837716d2162c5d88ed115f5018636686cb13b216fa01dc03b0ba601342bf80390d9a1b2c36486c7144e018432383970b7d018636486cd0076174c513804d0d9a1b240308a0d0d921b2c3668a4b00460ddc77f85bf0c460e5c51e406186ee15dc2b683e28077174c026858d06ee15fc01c86cd0d9615dc2b683e315ce162c2df83bf00c200ec34383d91416249c4fd83970732281c3118b75150a07ec4b88b8a8d0f00e436686cb0d8e191c1cb83d913f501861d6857706ee15b41f1857f00721b2c36486c70ae617041c185d110da191c08f839708d6255403089fd13f208942fa868712ae2f22436c5c30b8215dc1bb856d07c60e0c4b1886d17922b3c5bb486d8afe1b24363886c96f70f641e6496386ee1a9c3378eff0799255e2bf80390d961b1c353866f178e191c08f8477086e2efa436c6850eaf131c1e645d386ee1b3436485770ada0f8c3ab83830ba6173c506475787b2258a2e9c57706ee15b41f1886d0ba60fb402680390d9a255c5ce875696db0eb43994b2f9d561bd24b1c5d307da01341bb80390d9a1b24573802312c6173c5ce83a7075a162c5d88ea31466118c57d486d8b9e21b2573c3770b1a2da436686cb0b162ec42df83ad070e171c567c1c10bf60e224b8ce9103dd259e22d838892bb00840f849078b9e0f32435c37506e2006c567437786ee)))) (q (q (q (ReplayFast.packedGroup 6 0x11fc2194b1b88462a42589c209002200642c685951426074473a89a983e20cfc16d802283230064008819105ca0b7c4d481d0961f08ec116419180ae064474649bd8a321a7246bc01911ae0b6c4de4b0b87620e42583c3f307212c0611a8b00949709241128a4a93f308b41178239046a093401d42e78b2a082c2c682e705c227e40e84b0184721654105858d044a284c0f68001066e074416d803a9497082c2c6822b045a27f41c1824d05b6292a513c23b144d2bee2c6817695df2b8435a416b8b1e05aa513c22b045a0dc4513447b8a4611ea573c45b07152b861a3833d045d2b6e19f86c695af0d1c4b74ad38d122b3e34685e70d4511ee23d831b0d392a8e1e88a859d320e9c1d589018a72240252cc37104a9289e009823b1d2e281c51381d294970c5401d4a3d8d22180a51bcb3f0d2928ce2c98011003627d2513c315144d28c61808152945708b41158339144f09a401d4a118a4a05ea507c1d305c6073a506c0110432073a505c01104320742503c23b00263a5c17181d29407001c4d9844d0962127a2cec0210b3928060088209039e0c740e849fd841616540e789f9800207c24f9c02107550c6e18d822c93930c5411649bd9cea08244d4c57d03e10fa620c840487cb0fa42b583e491af004446b49a38db2004c04d81cb084a0824072499387620e1a4b7c5470d6d258e2cd8a8c92bf043c01a41e583ca08ac4a486c904e200ea4adc5951301256627789b2929308bc18b822a927b151c35a493785f20534495c323045910ae1098aba84f310ac13c85e29253191430f49138d4e18c2480c4b30341229e17d822c90d30c640a18ec6902b166c010881490c308ac19b884985ba1b7a40ac1ef05ba08bc19b874d8e9a08ba3fcc3410fe715140d147ef849a089a3aec23d04591d3611586df84de0c5c01d46cd88c60e22365c20b0b2a16ea364c1eb0d8f0cdc11746bd846a08aa35cc01d0c511aa60da81b30032004410480568d0f06d40d78629849e0302313c3d70715172e1d6805e8b8b117421a45ab88fe0e522d2c1af03660e540ee8101020620522cec59b074d15ee2a2819c8aef12c42b9c5410099052619d853f0292067a2b6c0d9001e058c2b2c09506463b1a2acc63d058d15462a885590ab619c41968a5889cf150c1a186450d65130e117822b062e09c411f447b864a1a72237c4c302390f6e2d583da88b316942ce858888ab003c0bd43838b1a07321bcc5850b0216da1bac4ef07a50dc6115833904590dae2b585690abe0004003801d0042127c24c85ed06c60a9428d852108990d8e28b851d08990a9604d809504e20392151c211057207c2011c02314550a3601189928513008c4e441c98046139a0d0c023039104e60118138823f008c75f40f180463b0a026c0230af500ee011837880730a941b282a28047047c011892906ea0dc41b5836312920e0c01c8a25170626f40348ad28073008c01c803b023e0df42c485eb009a0e0c5a88949171626f40348ada809b0e0c01180390076047c1be85890bce19b436686cb009a39e40788683045a08c42db8ee703ea24da078c11f07a60f5c343404d851a0bbc237845908aa1b2401186c70d12131c026811f045e2e74120822d070600e401d837d0b121b2c35e856506ea0d8c21b80f108ee11ec0d08255075615b41f6830505123a142fc85d90bb6244c2ef85e1065a069c1ea456d8046179c01c86cb0d8e09fc15486290c4e07c435c89a888df1b2401186c7051a0bbc34484c708690a3608f802306fa2404146836306e2008c01c803b023e0df42c485eb058211bc341804d1d320fb44a4848116362a3412082830c52176a237c6c900461b1c34484c7009a08bc5ce803908221b2401186c70d12131c117824107da0a0c2ed8629086d0e0e011811f0d921b1c27a87f8851b1b2c3648281086617e43f94061898e1d72020c3d707da0f42011c04100c2008c026837500761b3401c86cb0b6a0efc1b885b7044607d44b1836301e209543a6822b171e257c5c586a7070503c6026811f00720ff400f8ba680471b7c2f2896300461a440208b87009a047c01d80390d9a1b2c1ba83710b6e16d41df81f50446076c120824504562b5c11d801f0fdd008e01d80390d9a1b2c2db81f5051a008c0208963023e2e1c0ed85d101e10a360208963009a047c1ba8363051a08c42e683d707a60f4426383fd123a0954235c2ef045d0a36020804d023e258c1ba8363045a08ac1778255123a0ff42638e9881e325bc2e54061809a00e408f806107fa1b7c00f843f00822e0c14686cd06e20d8c15e886080c30104026811f06fa00ec01c86cd0d960dd41b5836304aa08ac11782ef060603c403089610aa624ac75985b480c30dd41b1804104aa08bc1778060851b0abc59340f181d201865c18b17164d010608f804d0dbe258c1be80390d9215cc2b6837106d60d8c0108041045e07cc1818061001a3b2450780e90bca0a84237811d01e22efc580869105261b8a078c11f0dbe0104117804d004200e40f9837d00c200341b1836b060603a40a58a0f0ae60dc408e856d0bca11bc150886913e603c2030c11f0dbe0104117836306d60134010803903e60c0c154822b03de15cc2b68375125607142a9823f1e3a268c2378b1f0be218841b8836b0542258c0308aee80830134010811f0dbe0df4424800d12c6) (ReplayFast.packedGroup 6 0x15361e780c2818f031c0da81af036215345d58acb00c601a454f8b430db203a45b2814d05de19fc57b454d818e06bc0d8806d00d62af456880e9029a0bbc0358067151206d40d886d9157e076633f8ab2818f07642b381b5035e06c42bc85a50806031c06189b50482000400380950aae06bc0d8806700da2a4c2a6814c8b4b07640da81af003e030434382410b4a019c036869b08c91bce76a8a8e8d370dbc0da81af03620dcc0d986d9013202541128003001e0534535822316722cdc0fd83d90f9220d401483868c530ec405341d9836a06bc0ec80c10d0e18a42d2467f851e0a02314c1b5035e030c1f683d70ead17ee53381fb16291696120855796fa3b5459043db836a06cc007834d80ae0f6c02c41d987ae06d40d884c70002007400b801f069a076411782410aae2d0c5be8a7700ca2a7c36c891116c9155e0368b3d07de0f320ecc36f036a06bc0d8837303b2019c0368b1115262ce45358b3d01261b641128223166e031c0fd83ed0b4907660da81b11686019454f80930db208c40ec454d836a06c41208225012611921cdc5ed0b110d361a6839a88cb2a3c76a8a98873715e42b783e6869b007400381b1035e053400081b501260bbc1eb84c7044a031c1f683cd16fa2c5c59042018d2217320eccb7d14ee25045b24165836a06bc0d880c1018e00041e7809481db117456840d386de0da41b9836108ba28a2068c1af0362053c58840a7814e03440da81b30f2e06c45c587ac81a3029c00180d301a22b8a069c1b5035e1ee40d887ad029e1f9c0948ae481a306c40da80a70f5a034c06887e30a220d840d787b903661e5c07e87d5024a05943798f0d01da24a43f5818b8a6e0cd40c940ed800606c40d780ed036a029c3dc87ad024a2b940a6800f14c60da41b7801306e60d84575800103b208040d98797022215bc0c5872906021a743f441d9836a06bc3dc81b30f2e03f43ea836f06e61f1c11181e101821f340548ab281a706d40d787b903661e5c3f280ff15c5029e000800301da004c00781d9014e034c0d781b107360d340a788ff025a2b921cdc001000603b4009800f03b2029c06981af03620d340a7812515c9034e531802706de06bc0d8837310f2223411180d303c222ac07e8ae281a706c40d78879036a0304069889a869b03b400781d914c6029c013836f00260dcc0018001035e0d3446d8223036a06bc1cd84650c522aca232c1b5035e06c4034806b01462b9457b88fb152a05321cdc1b5035e030446e80a115650d360da81af0362027c0928ab315ca03040a68387036a06c41eb82250131029e0d981b1100e06bc40f8125014d034e0528ab2814f06cc0d88807071214440d781b1000603b40ec8ae5029e029c279801306de0da42b781b301a617cc153869b108617ec42e40d383b206cc0d8880702ca1be436986f70e321bcc78680a7085a06bc40f84650a9a155c1cd8193069a034a1cdc1af0366027c40f40a7800606c40d780ed03b22b940a6814f0366207c40385750ace06d42b78aff08da215c288845b02ca0e6c3af867f09ee217c05280a7107a215454ac225079e026233fc66d0cfe2174189869490bf06bc0d8800303b22b940a784f5029a06cc40f80010ace06d41b08ab30186217c35a8a9483b307640768013071206cc0d8880706de0da45bb485f836606bc40f83610de63c340c9853710be1a0449e4b7f8b2a25e25bbc0f3053a210a0eccb8b03b1227e0da81af048202840608a5c90b7162c32e85ba83b303b4009800f036207641b78369053a0a3c44f41d994da043c58a40ed835e06c45d880ed10f22e2c54540ed800606bc0d880ed05de05340988a9281db2a2c5d881b50362076407687ac83b32ec45ce8bb510b62a645bf8b830552076242dcbb1151606d40d9885b14ae017c5c58b7703c22e0a42dca8b17622e1c076c85b01da09f25dac1b5036607d4013805f14ad2ec60da81af036206cc3cb8807103e2ec45bf4ba786de0d841604a95866a217a42dcb7f000215d42b381b5035e06cc1548a8f10b607d402f81f114ae16642cd8aaf093e2a6c24184a1004e216242dca8f174e2dfc42d820914ae257c545485b836606bc547836f06d20dcc1b08a9515162e2c40f885b02062164068885701e606fa5d8c09f151200043434ba7835e06cc46d80fd10652dfe5bf8a8a973b00040da81af17392dfe0da81b3174e017c52b8a990aea0dbc2b78361002a2ec45dc8b7f0b1a0b142c885bb0cba2ed2068c5750ade034242dc1b3035e207c00181b1029e216c0948a9296ff2e9c0da81b300be2dfa5dcc1b50366246c42580270fa92ed623a8aab08c6215a5d3ca9915162e9c5d8c2af151d2e9e0fa8001036a06bc0d98b8b0f2e207c0ec8b9d848202940608a88971703bc1c44b7f96fe295a5c3c1b5036206cc3d68807004e22345bb824117060aa40f081d915312e0e0d981b1100e06bc43c88ab01fa2a3a5bbc1b1035e21e40da87ad000203045bb889a96ff043c5474b77814a2a2203ac1b5036201d403c87ac96eb0b8c16d81f096e7134c21b4b69829a146c0bd4b59877e006c1d344a18f8203f43cd437984d209b41bc449d8942158424e4b55814a0cc40ca4b5185b2195a5a6c54b03452d262698434967f12e425883a8951b166c010825301820d045464b2b87fa0f42593c5950b712c8e2cc8ea4963f)) (q (ReplayFast.packedGroup 6 0x1d5e1b9836104aa10b42ba836f036a06c42b78099012a08c40008013001e088c236875715d225045314757836a06cc3ab8abf14da091422e8917107e009c3e74757836a1d5c22e87cb0f9e07ec1228a5c8eaf11740d881b30f9207ec44788370eae2e2a3e4c1af14ba227c04f88de8eaf06cc41b89170052227a379c0cf079e01d43798b79085a15d41b781b5036215e42b78373036601c404a8013001e088c5ae8af308da29c41e281fb08ba029c3e58029106d1bce5bc80cf079e01d41b781b5035e06c41b081b3098e2a6c15e86f31639172e2e58a8915720af4379c2af086e24e403c80730fad172e03182450de516962d2806300d22a4a2d2ca8900ca2af224bc3d713250596120846a819f01d426387c9092e033c2c9896d02c915360d781b31386242407e886682cb1f8458e40cf86fa1f243ab8ba70ace01d421684c70362059424b81af0ade260427d80cf12da2c641588e770b4a0bbc55c854d0299033e2b7856700ea10b427d84c70362125c0d785cb0fb2053417782b3019e2cca3ecc5750ace10b424d800707560acc5718b1d0faa1d122e5c075098e16940da81af0d7225b455c4497885a125c56c85750ace0dbc0da81af06c206cc24d82c1165a16943ec85cb01461284080878e8fb306d40d781b3013e040c25045cb835e06cc4118101120516960da81af0b4a1f6404f88ea8b4b06d40d780a301561eda24bc42d0aea159c1b781b5035e15e41b081b30f5a172c0618497078a2e8c541801d0faa0ec41628b2d136223f407e885882cb01d40da81af098e1f8c03a842d0aea159c1b781b5035e0d842d28063155e126c1608a8f09020acc0b245a580ea2a2456c842d0aea159c1b781b503620d8424d8ab90582120415985a48fc71ae43d687e106c20dbc162842d0aea159c24b81b503622a6c5d18b1d16f2120415a85a48fc310dc3eac47d08fe2cb23abc3d107ae1d5a3e6c5e30b7d1f261e883d706fa129c3abc0750eae1d94582475795ce01d237cc2af0e951bde23f8746854f0eb4063c1f50b75029623f843680eb031c052807507a207662bc856f07d501d615380c703b21eb405283ed00ea2a6c5858a5680eb031c1e78065054e031c0ec87ad0aea15e41e286f700e90a9e06381d90f5a172c1e782a683b3031c37c806500c6076237cc0a5018e2a2403486f88b9706d40d78e8a854f1d5c2c887c9014a031c1be836f06d20dcc1b082a700ca28a455584ef0bda1f3455842a78eae16443e480a5018e0df41b48373054e172c27784f10bda2d4c5a587cd8b12163411f86910cf5172e06380a50df2018c0ec81b5035e005c06082410d720f441f681b31702076c0fa85cb07211f263ab80c70f2f0df425342a7854e2e6a03ac1b5036201d43f08073118d1d5e05280c70ace0dbc0da81af06d20dcc1b0875700d201945448a290f5a1ae42778ab10d662a6454d8aaf0aea159c1b783610d4e2a3c162849f056a3bd23abc0a5018e06d40d786f900c607643d686b90f2e13c459c8b3d169e15d42b3836f036a06c41b082c5093e2c4415a87568f2f2e6c5e0836f06c22e0415f82b10f2d1eb60da81af003e0ff40614797978215d42b381b503620e3424b8b250eaf120c2d2c7db00e622ba0eccad109e22af20b2c8ef1371029606385a509de06c40da81650db202940348abf15be0bd40ec40a5818e169427881b1036a0294007809304621b64394cb3703820a3c57245a5836206d4052800f012608c436c8b6b03820a3c57f40a582ca06d40d886d9014a2b445b58a7b0b4a2e04371c1fb171d169605280c7036a06c436c85a502ca2b440348b4716d606bc57f860d079e0254001814d05de19fa306c3d10b3a10fe1eb89d8814b16940b280c7098e13bc27880a500d22b7c1be856706c21ad421f8ac10b36183456c85ed0926162474e85a70c8d18360d781b10d4e1e0c098812b111110fe1b0836906e6075412a8a04814b031c2788165036a06c436c836f06e60d840d98abd166e29ac0528223167207ec12a824515ca20c40878b10814b031c27884ef16a629ac0b28abd0b4a0df426380210b3602941e786e3087e08b42c4858b05de24745a540a59622166c5a981b503620df42ba85670ade0d8404a83d100060fb457286b5021e02945a785ed0926162422586470c1a11d2052c1b5035e06cc35386fb105e02943d246e38b3600841be83cf011e3aa22d2c1650b4a15d406381b5036215e41e280710e5201a452e83b10dc51ca62ba81b5036215e41e280710dee1b8e0538b97012916960638ac5173601a4153c4f11679059606381b503621b641be81af02ca1694120824f0a9a1ca427782a707ae0f3c04780c31cc6007c3ab8b790dc629c23abc5750af20f141b783730446178c1188993150e299c1008a7f0b7e129c3298a83090618aa153c1b5036201c41be85750af202541e88b2b001e0fb41e280a7054e0ec45bc86e392222d72153c3690ade1a742ba836f036206cc5438a6d14c61bec54184a7054e11d453f8691052a1b8a394c1b5036201c42ba85790e520254595800f078a2e6c3148a7a8e5306d42a685a506fa06bc1eb83cf011e030c731801f14f61c664c98b9a8a9b06d40d781b10006001c2a680948df30dbc1b4837306c228a42788a928def1a6c2788b9b076229ea34dcb3d076229aa2d2c1b5035e06c404980990002) (ReplayFast.packedGroup 6 0x18e445488bb01fa0b2c252865d0d462ca450b86d281af06c43b783690ade142428288c31172181435140ad836201f4094876f035e0cd4414807e80fb07842bc837304c206cc0f0885301ae27a425782d9082a1df40d888bd036a1f7c0d788f3034a0da42b78265082e04840e3869d0d46179c056807d061a0c440ad815f130a24cc7928613004a009c48f8ea10dd102b63be81af11e606c419a832b00fd01f60c0841704ca0f541ac815d02c201f478b80ad02fe044a0c0c2650301048613284af05b20c4c09081818312061c0c1835900fa3c5c15b41218626144c20b8265095e0b641ea855d030a060446680ad02b2048206bc41503c206cc42981b1117a06d43ef81af11e603542ba836f034a0da42b7885d01ae0b5416582d1123e26b44c285af0c76279c03f84170a6e1444351866b0b66071c31089d50a2612b44aa45118366214c0d888bd035e23cc0d285f30c1e182c4f181c70a2212a451b441583c215e41b986c504c3178c4f340d783c2219c42e82610366214c0d888bd036a1f7c0d788f301aa06941b4856f06e60d6475b897f00fa3c5c20a8ee90b7a275442f891f004e18444f186090d46071c2d6820513ce06dc20b85c301ae24cc038823e90bf0784433885d04c2217a433c1af11e606c419a832f00fe18ec4d6485d8362078445e81af11e60da42b7830d0626261442e81c690bf06cc42981b1117a06d43ef81a506b210542d989d4882b3c5c03e84ad082918262f98609038e144c34a4261836a1f7c1308265123e16bc4f346398ace0d8431c86b690bb182c351463b8ace0d8431d86b690531ebc2fbc56706c217da3d7c3690ade0cac35145f78d6e207435a44158052105408b815901ad078609581b103c217dc4694771959e1a72319c5e70d1917de0d8856f06d21a7435185e70ee21a34195c56706c2097e25386b683c306bc0d88881065606d43d781e10af20c2c31988d104be12bc16c86c103620dbc0d2836903861d5432d85f30bee0a84452481d8bd61a2a359c57906e6178a12fc25f04ca225c50e88ce8c671a3c0f086330d1203540d881b50f5e06bc44086b3119e17042e188cb112e1c9c5438029004e23242d988908e4f06d42bc856f0366207439385b31d1e015a393c1b506d20dcc0d9805f00b20874393481d802e2b7c0bf8b328d6706c40da87af036616bc2d6889100be009c54346338d1e15d42b3836f06c218cc359866b0bce1a2a319c68f035e06c444081e101aa18cc31d88b101fa1a2c59940d58ace0d8433686b501a91c3637a871d09091c060d781b111ea04a446046d3835e06c442e46c3835e06c40d988050252207215bc0ad02b2044a0f0c1af036206cc41481271019044636182d9095e2cbc32c40d58ade0da4336869d035e06c403f886710be22f44f58513062623cc29b83350366214c0da87df0d7e159c0d2857906e6178c4f385d104ca105c2e7894f13ba07842018405013a0adc38086db07aa1b4c78680d50222065215bc4a5095a27941cb89d483c315bc1b4866d0d3a219c42f857906e6178c4f385cf036a1f7c13285d10d4e06bc47981b1117a27ac1898537066a06cc42986bf034a0d84444888d04aa0754447891f03c226b407e82cb05ae1c3415b488f84ca009c16a8624911b06d43ef857906e6178c4f38265036222f4189877d0366214c0d788f3034a027412786ff03be129c5c448898ade0da4336869d10ce217c4ee81b50fbe15e41b985e313ce09940d788f3036222f44f583130a6e0cd40d988530d7e159c0d28889080e027412786ff0d22077c5c246ff81fa0b2c37f819491130ff43488ad502fe2ca2433c1af036219d4338895290bf06bc0d8866f10bb263c47b485783e216242d4864890ab001c00182130b2a21260f8805d0b760b7c237483f800e13bc1ba84470a3a20f659f804c90770d1c12a85990d6d20de133823e8f0b116c3c24835835206b40d387a700a221e2418c539093120be0d581a708fe041a411c24f03dd05e609e851b02f1201e0488a1081cf09c407347eb87ea3a623f4c3a908360eaa3f3c4b7097a111a3f1c3d308323a623f0c0990a2e0f8a3ecc54b0d651f5e1be89608f9f0944125803a8f97000c09f809a8f93164c1d54757851e1c8e0e089cd05011bce177822c8aef0cdc0e988491e01155e20c85ef06c617bc4d98577089911960078e6281a70d6c17f8ae115a5033e19582f7126a064a03ac56f035e06d42b38075085a033c27c84f701a61bcc35c89450482119403385568de706d40d781b10af215bc180814d07c6172e001809481a701d4216856f0ace033c27b84f9036a06bc0d885790602053400180d307c60252069c0d300c601ac54f40d39596019c54440cf898e01d406780d307da0e5423f85c515c5034e03a85cb0de61c8c263842d0f92034c21a40ed84821bea069c0ed00c6034a394c1b1036620ec07788928e4706d40d786b88de7172c06783cf036a06c404a80010d0e06d40d880cf079e0254009809904621bcc5598957157d1bce2e585790ace033c2038069079e06c40da80950026000c04c8231035e11ac112814d0e5111ae4b1846b0e45172e06783cf06de06d40d8836906e60d843798b2b04aa172c560806315321b641178b5705de19fc74f45cb819e0f3c595836100ea0dbc0da81af036206cc26387570b951f2654580631565))) (q (q (ReplayFast.packedGroup 6 0x19561ca864587da1baa321cce309de33a231fc1fb1282076c1188b348aaf13bc1ba85571d3118ee28a804c8c73006c1df83a884fb08c4379827c87930e2c1e4843488e70a440c7447188e615a4238463586021a32309c2910c230e2c30185c70381183e39c8cfe8c171d5c667460987b22b9a303c4cf08691816157830e8bef05940ef45bd93a208b22d7c60108ee0aa4329864c8b5b118c66445778cc619222acc3b10711154611e88a68a6f0f84026452d8522144e17a82808a23240474c450b88c63342284c4ef06ea0f844e245058c4e0f42280c43509ff0e2c26383d707a51296231829507160f5c07d8ed102ae1b3a237c45b08ba334a210c47f0e7d105e1c58041072910560d586fe83cb06d40f243e78476268a1edc01f14050d662c989f4832308240c843358b1e15da195c24d0d910c4e40a89628623092435e430d801e21b205ec4af0179035e2c880d681ab164406a430b803a208a184c2df02390a8e2c882a2860f16344fe42eb8b1a1b2a174c33f0e41048619e812085ab0c8c40342d18b3627ca15bc59316b109861a487d884bf0d245a641e18b363a720e3c6a91625065625a855883130bac23741878a421b420c2c5270841060e2638477089d0606174811c82ff15c41f5416986f6166c2c44161837e057e148828f19a505761af836d057904d6280855f09fd04be22f84348253120c1c941218d02044629e86b4817b0b6432c40ad8b321622053c68b0d1217ac4b7407f8bda124c227407d8aea15e434d83c5014d01ee4e5807d035e06c40a8807b015a1a2c5a9807f017a044409085cd10a219bc33889d6824301ec056868b0ace0d8435a40d78b1619742da40d58b1619742db40ad835e06c40a8807d017a0444056407f8ade02f42bc83e280f706bc0d8815100fa02f45a181110ace0dbc0da83690af215bc1b983610bc603545a786b715a61a745a986a700f62d2c2f48a25099e23544f68a09148e29243fb830907ce144c038806b02d101ee0d781b102a201f45a786a7017a044403f8a550aea0dbc0da85f30d22080433588d9149e29243fd89f1060e01ec52885df0caa142a06ac57906e6178c2b3836f06d215bc1b085eb0bca17b434e8b530d6a2d2c5128691099e29144838a48817b06bc0d8815100fa0da42b78e99045e08b41f683d3048208c41eb80bd0d462d2c06b81210bd60352090c1af0362054403e856706d215bc1b08b4f0d6e1bec5698b5281af06bc0d8815100fa1a2c06ac20116a502f6117824107da0df42b38579017a2ce412784070b3625e42f385e516a61bec5a740bd8af20dcc1eb822f048208b42b7836103aa09543d680bd01aa252c1be836906e608fc1ed869b070d03562f28707169d01fe06a807f01ae0df43d740d7835e06c40a8807d0222272c06b411187b22d0a06bc07f015b1a3c2e6407f81aa02b42b3836100fd035609080ad80fa06bc0d881510ace0d845a980ad0d6a03543398671121d035675788f2815b06bc0d8815100fa2d4c2b783690d3a159c1b0890d11ee19d435a891480ff207435b407d835e06c403e80ad026a04bc3b6856706c2035c12f80d70be604440d8807d015a04d40da81af025e1e9c359888304ca1b140d987fd01aa06941b4856f00fe2b4c196869d110e142418586950ec216540e18b8d05aa0b2c0ee40d78222035c0d8807d015a04d40da81af025e1e9c3598883082e099436281b30ffa03542ba836f06d215bc3518129110e01fc284830b065a057425785910cd62212088c0d7036201f40568135036a06bc09787a70d66220c20b82650d8a1db40d987fd01aa15d41b783690ade044435188870a120c2c094807f065a057425284ad095e21fc43c88850cd6169c31a858882bb06bc0d981b10ffa15d40d286db07aa1d8c16582d90d5e21d44428621058d04a62b783690d4617da088c0d7036201f40568135036a06bc09787a70d66220c20b82650d8a06cc3fe80d5034a17cc08888870a120c2c34a875f0e8212a425284af10fa21fc442860f0c7221cc03f82d10aa104462b783690d3a035c0d8807d015a04d40d7812f0d66220c56981b1035e15bc1b4869d0bce06d43d384170eda06cc3fe8567034a0d8435b86210b121814303887d110a141408840d780fa02b409a81b1035e04bc3b6856706d215bc1b085290a5a21fc03f86b70d6a191431f864110ea162434586a30c2609ec43940ad80fa06bc0d880ad025a21da056c0d70ade0da43b881b5036201f409487ab0d6622fc20b8265035e035c03f86bf015a14bc36180d5034a1b4c34485090b86170444a88b702ba1c0416c84af07aa1d0434987530cb505760da81b10f561c9c5438029004e22d42d9888a82430da42b78ad281af06c403e81290af20dcc06b85e3117d035e03e81290362057c44c80ad036a1eac29786c30ace0da42b783610d6e1ad409086210bd61c04257815d0a12230c35185f301ae2d4432086430e9222ec4548f0d02062d520afc0ad00fa14bc09486c30ace06c41b4856f06e60d8435b86b50c4217ac0908701095e057428488c30d4617cc06b8b510c8220ec3218749117602744548f0d020606520aec07d0d8612bc16c81b5036204a43d584170d8a14bc0d283690ade1d043a986570be6056e351868a8243159c1b086b7036a06c409487ab082e0994362852f0d8606941b4856f0c76) (ReplayFast.packedGroup 6 0x347a2b2c41907c5146619f822e8a1f3a641e885390a2e13ea259cd0f08b634321dbc3fb07bd0dae04987f101350c760d881b501250b66106803a82430c744e440f78d222192023c03901ee048402341579a32116c68b41218242055c339815f00420dac2de414386be0db41068ba082430b640ab815f0242050a176c00f042603841e0805a828711442bf850b0a32112c226867309660edc3b18539045a050c17644b38a1611442bf844d089614e42598569093d12ce29c84fd0aa23b1c25980010032127c2b883e3054912ce29c8581001a003c1b582ed85da15c424f436b8afa143c414827e85db08ac3f0824901c904860af850b08a215fc28c844d0896048426e836b10290486228857f0a161464225815f089a142c24586730afe15f425983b7023615943ef82ed045a08ac1b882f9024209242bb803a85db1f7c11e823705020bbc11781e3049a00ec33182ec8acb0a8c287822d04560dc417c8740896714e433984fd0aca00043b184b28acb15f415187610a1e0dc228cc50b0ce611442bf800301d2057c28c85650abe15a424f84470a36145c3b1809a8acb001c00184b3046e143c1ae883a8a33057c33985188a6f0d1c3244519800e0a8c28785bc896708b425986bd07c6026a287c57d047a08dc13f803b055209340f944b3845a1af404d8425012511e619b803a85b3142c33982d900421df423c83df07a60f4426d83f500990f7e1ef853688f30fec24787c885b3055c0af86d30a1611442bf844d09de146426d84f1089614e4237867308f2195c2b28019093e201c25984b5096e0ec4421898913160b642fa850f021e33922b2c50b08a215fc22584770b0200340078789100d11e6245804d07be15941e8800108361074390875f032a11e2369c15f0a1619cc228881d01d2001c001857f0afa1c84124824d0da61c1c22384db0aca20ec11683030d7a0d9404982c10dae039241dc0070afa08f413f803b10530aa4553456587be0f4420f85648e0f110474c87e30e0d20762bf8823088e13bc40e48238882122c1e983e10ae5207600388158fbe1d7a403cbd708c62f923adc3370eb51dbe2bf857d100d1d6e19c89628d7b0c64763416184821d6c0df40478d7a011c07b876f02c2340c6648cdb0ff63412403c489167e112a3fdc2930f570acc13f416182be0e2c1eb8161038207d43d545739d321f8c2b940478d7a011c07b47af820203e2107c03b0572083a374c55f0ac211d2338c01903e1083e10781f08c9725f447080ff1081190e29f819c8af733c41f78cee876f00641db441789ce239c07e8846808f011c3fd815f0dd2192c1c583d707a2154c1e9853b080e136c0ce857108ea239420b81031331139e08181011031105e0af827e824f112c3d7844e808f15fc23b80470ad215c42b0848b096212dc20b815f108a101c2bd844d0c96049c273897a8af7057c2208e990c95139e21684ef09e214642bd899f11ca03f467286910c85049e2bf844d02be1fe447284ef09e2139c28c89a1133e2b6c160836506063b1c4c188a30ce2049c67c4047808e1fec0af849f0abe158c2a1854108ea26844ca85cf0baa267454889468ff7340c66482930c061a4439c8d070da633fa325c7390c223482023c477082e057c3fd804708ea1474290856b0ade192c1b5c01906d5192e2c0857f0afa0a8c0f881f310ae083410983470c95011e24888070dd225ec02388e5003203f408d8844900f15fc2be81a304be0d1432485a903d91ba63088ce4808f25ec151875f008e1b4c53e88450dd215ec4a847fb82be1f7e154827e882f33f449f841719fd1f661a281a284db0e5c13687d88f5708c40af80210afa07bc3be876f0afe1eac16886390fd21f7c04c87f784d603923efc11f088e148423a47ab84621df42be802103e20b1c0f7833f05820db43ec859d056e0ee43d580e501321484293899f0b8e26323ecc397134a16fa3d7c51508e91eae247804d15b22b544bb8ab88efb12241dd81e08ee30c5c04c476f804215fc2be849303c20b443f485a70776193432382bb0a8e24f4202837507c213bc23a84468ec708c40e047618aa200ec12489968ebf15fc2be81f103e616a4326864909220d1c35a426d84da16fa325c0e5007608f404c45198a32192a3a0c24900751c9e20f84068e4315f4117822b03de07cc1088adb0dbd1c1e2a084068e03046408788448dff11dc1c486f3875a0782375c2910da11ba639c8ce08da306fc0fa8a4304fd1b263c08cc88c1f18e41df82b704260fd455d81f1152206542df412f89fe04ba07bc0f702ae183c3648d0e8c1f118c3078cca8d9f340c22d8d008d93334c37c8ce48c1f118c2398cc48b5b07ec01a41578b5a340a07bc0f70d9e183a07bc6bd0d921b442be838b07ae0e241e983d1075a136c27283f50c262b5402684890752000400d82a517ca33940ab8cd3021e03da369c57f0a1213bc74c87e30a8e101a368c38b07ae0e241e983d10aa6136c2728407083e184c68c83b117ca003c2b2c565012d1b2635e8d0307160f5c1e9855306ea131c67589fb1a0d1af635e86c90d9f1ce43098d208d9711f421946c99a020f2467f46c389c20f4a35ec6bd0a02349c308829519a11af62808d008d671404686469b8a2a14741e94695823e0a92339cad508c62aca285c50b08de349a285c45b0a15195e68c84631999)) (q (ReplayFast.packedGroup 6 0x23560338c6891a72c3c44fc2ef1cd91f2e11d87cb161d226e4e88b0e90ef090443b480781c2201c44d8dcf0b16374c4fb8d429137201c07080e91136227c23187391c2e1bdc6cf489f81c2355c3048d58913703a440380e1118e227c39c888b8b163862403c88b10fe226a2b2c565100d226e3ab888f8b163532445c88b052217cc0748613113601ac39c8463111d226e070889b1aed23462c58e589117222c18782af0eae162c69e488b81c203a4445806b119b162c3ab85a69117162c6df8d79156a39622d4c58b1be112962c58d7881c3163407085a9094a03a443a88cd05262344032851311163272468c0e10b5212940748875119a118c4418c80919b16a407088cd00ca162c64c48cd894a03a42d488c98b16374a43acd4300ca31823f8c7f10189129646680630b1a23242f985a9094a34043908874919f38143908d00919b16a425280e10b1a325a465c0691911232625285a9118f162c2c68e1e8b5321fc46480e9118e16a4032858b1b2923263ab85a9094a34ea463c8c7052216a4070889b18bd231e07085a90b1631f2461c549033d23062c58df6917f162c6bf488b8afe0dd427783d71d320e2c1f6845111160e52447c88f117b33443908d648b5321fc2d448bb9a4e1c8471c4895998e1c846a245a98b1616a444a875700ca353244ac4a501d222522d4c4a501c2162c65e80e9191631ac1478069031e16a245cc06319d522de192868a916b1d7c58f489f8b161e12252c58b094a16343c28b1f113d22c60ac88a2915705cc454c3191255227e699812f1b45225e6e5872119d522366a987211991220e1ee838a904731443908c908ebf117422d8c6a8e4f0a3c63545a9994a1c8462c45a799a61c846b344a58eae162c44143e78566042a070c58d01c10f0e22884c711150386070858b0e4e0f5c2d38a2f0b4e1c9c1eb80e9071a0f9c25283c30b521d063028d328b531d0c157899317d51296074860509490f9e1f3875f0e4221fc6a943e787ce21fc3a08d428b4f1c9c1eb8039071a223444b889f0786169c4c98c248b4f15fc2be828f0e960aa415782b11652372460488230c9a0ec40fd85a70b52246244fc0e90eae01a46e94897911a03a43ab8dd30e82381a446c0e91a9a34f43a086051acd1d06390888c894b01a469843e780d23512070c58d01c1052e36c826b0476000c12a836b07ce235c09082a081c3038444b87411ba2225c2c587411c3e0e3403484a507860f5c44f40e18006038411d8b0f063a08ac1b8814b05f204fc74c87e30db202e413580e504aa235c01d40e1912e162c3a0838d1c3e21d46ac872108c6189c07048a59122352a44fc38b1326118c5fb489b88c6184244bc58b112d226627a85510602056a44bc741112b1d5c449c87f1afd224623182950c21223e6bf84731a751d4e27a8e988e3f1c7c3a94727871a0f4c1e884a50ada139404e87268fcf0a3c0df40e187a60f440a087e709da0384203465f8afe15f432f8646911b01a43af488b88ee111a444c467088d21de00187dd83b607d43ee82808c8b19142d5409381b2024a3a0c58d071a21dc04e874107ae1d942c588891a6611fc2c588890e7e356a444c3d70eca220e3b08882910f2b6c15e48838c2634f2165c2b903e5045e083810b0596045a43bc58b10ed220634388618afa093c4b4830b10c2063243bc877094a0f5c1e188831d32131c4408387071e10da441c3d707da22065858613071611745fc461388b6184a43bc58b094a0f5c1e18993184a116c0978bee894b162c43b875f0786129243fc2910e45129643f888107a215b405c84a5188a2fe40748375051e305c2898c48894b000c44184a517d5220e1488007000615f4252827f05520abc0f98bf090ff0f4c263887f11030ec44b883d090ff309461180e906ea30344fd8c2890ef162c43b4879849e08aa43bc3c307a6131c1e883ed1ce6140422e8b0b17f1219e4ec805889ff117427f85c4826304c4085475f8b16011a0a0c00307a60f442b6841f01ca0a941b381410ebd207614785128e830f441e9853b0e4e15b600187e7012e025419187408787001c001856d01d2011c06c87e707ae20a408681b3103a3a641ff83df0786016c109886710ee383c6b788451c9921de40a838a90cf219c43a88771afe371437c8e3890ef211469d84731ac921d66ac8da11c3e3814436c293031d219e57387651a7a359c23f82af0211207600383cf028e030a3f3c00307a6050404a456d808e15fc06c856d01d620a40d9881d1d320ffc3f383de903b0f3c40e48658d22267a414c00700063a9a2b6c0d900060f4c414856c90bf0ec44b3485d8762215e22e8388900f201c2af856310a70f8c2b6418181b2001c001818090a30ec43664181861a060402d4565908e15942b648478abe15ac2014845852a118c07c483b8982015a40ec007103920a628d80948d771aec345481d81b2201c29f80c2900f001c403481588b611746b84721800e1a1c0038720900f036473587f181860d140cf450588ba1412390c24f0e411f7e23f83928ec311fc32a47419d8e02443a0475f9d8e021c3a0c51b07a5130608c811d0982016a383c55f0ad2126236bc093012e149476346d3846e08b2339c03b1d7615d424c46578a762ab22fac47705a109b601082b704262aec0f8819504d916f61ef804d07ea0f422bbcd2108b6) (q (ReplayFast.packedGroup 6 0x34e2096c12d0d9a184425b8463052639ec4c28069129e169a308c6cd036e184423182931cf604b44a788d319691b3609680690eae253c3664611823e239a096c58d096e047c308898500d204b466d4611896e0a4c231811f0c22367a25bc11f096e06dc2c788e7130a01a467244b780d212dc4c2875719b512de3ab8d9e827f01a46e6411f827e181408f84b70b1a03a4035806d112d1a5611d8960827f181409f4173863205ca08fc58d023d183e0348dde823f047c09f80e9096e03847008e031b9626140348cfa823f16343e9813f01d212dc41f888d0be6118c08f88970e420a4c73d8822823f22342f9877d01d212dc08f8063013a15f4003800300d2228459b8c81154624e430783f5076e1a52446c0e9096e162c445891f119120fe09f80e9096e350c034888c8fa704fc3e9883f0b1e03a408f80e1117e118c14988c7117639b409580fa918f0384034806311a6321245fcde9117b2e7c03488611a3122ee0708b3d10c222fa41fc13f01d2038441f883d80d2351a3e9c0e9096e03845ae8dcd10c201a467e46cd9c2e2614680413f896e047c09f806b00ce22f445d88cf0d9a1c842d3c8d318ad04fe2d384b7023e1f4c7028e310b1e2614686806300d2328c09f8ddc8fa7169c25b811f118e1f4c2c688ce8fa7163403485f30e4215f40038b6b1c2e00e441e8dd115460c4c012856507f60fd4126824901ca11c4231829303461f4c04f88e49177047c25b858d1c0920f62be80071c2e183c61146cd919e163c45d45a7823e0384714811f01c212dc707858f1736218468b806900c6379c09f8cac825b01942f981b70072048c148857d000e261402385a70b4a1b342318aa3075a03ec1fd83f5075204b441e8441133512de43f84b6919b043c07c48bf9a2e03a467744b78c0a12da44cc04d039211a422344b7896e01a4466412182422dd414e489589260eaa41fc0e11ac21c84666451188020fe402644b78a2220fc157874b111d060625b8180907f1444157874b01d2047c45f45a9800e15f41d587e90afe0fec41f4511823e16a4288889911b201ac44a48998a2203a4035811f11b222f2288c11f0a2216a63ab88f28a23047c070858b0b5226544608b4b1bd21df4288893319ea0fd41fd804d09b622624cac11f01d2236445f498f87ae262a46cc28f11b1208e0238822931b011c62c498b89ea0f4a107c249041d18d656b84f50c691a3627a868c9313019462a420f849a083a4c2c57d000e25ba1c2c477098e0ea41e983ad07ae0e124c1c853030125f649c84eb09c216f2136c26d0c71169e0238c4a823f047c3c0811f0c1201ac2c586050b4d25ee2c58d7092c339fc115495388b6254a49cce99076e0f4a380c48d077a0ea209fc23b161e0dc409f822a823f163408f8939025e03843ab896082971c0460f412f88b604ba08fc58d023d04fe09f814a92f30aa44d549718f5a14424b7c3fd0f5a2a8a4aace9900ea2a8a08fc0e1023e13fc4aa8961929e38324aac757023d254e2be800712a327bc1c4494f88ba15f44a3c00713de215a49cc45b01c215f4003873f08ee14041c483ad075235b208fc42d11ea047a49ac2af1cd124ce74c890107a124ae3478618826704cc21b49298b16391a48fc57d000e2dc455183fd00d2340a48cc58b1c21243632986a50c8d20f62be800710791bf632682a5868624f208fc0e10afa001c252858b0dfa2d2c6f4811f121a33d208fc6fd0b16001c0708de9169615f4001809d00c6322c55183f51232131c1e7843708ee18e41d482a50776047a48cc58b000e03846f48b4b0afe15f41e983b70776243c1d48dfd08ee0acc4dd863112260bbc352868d1bfd24061e7859d12020b4244ccb4b1d320f4c1fd83df00c6322a37ec58b01c215f40038d71160a140437e890d08dd1bf62c580e11ae215f404e806318d622641e98141098e1bf431c48998afa001c2c58b0501c235c4551857f076e0f841dd890f11320ea46c28d8708ee245e1598912922b2c1474c83d3076e018c635490f877612341d4483d8d3620f2486cb2b07fa2a12484c69b167e11b2288cb2b07fa167428882d08cbf123432f490785aa0542429c5690ae2214a481c3f319fd0f2e23f83ca91ff162c71948fb9b4203a46c548f785fe08ba1e5c5ab079610da46cc57d000e236413f48f5824603aa396c47f0e5923ce6b280e91a8923ae0918a9691cf367c2c78dbe91a316342c58da29193163446448a19c2e03a46e7488b8b1a222a403cdbd01d2364208ac1a9035603d205ec0bd1e3204522d4c5a901d223422d6cd7701d235222b2c0e91ab1056669880e91a750386403806d0b1a16b42f98807024603842b283e511ce0a4c01c88ab112232541ee81591141239e473872111d523be0328c9491d7201c07088df80d2333a2b2c5ad0be6201c09180e111be239c4488069008e15944288c2091cf03846ab85ad01c2358c3a182af1a71237e2f9872110ef01a402345ad900e16b42c780e110ee019465b487781c2163c46f8e3304762c3c11582ef10ed237e2c788de8b5b201c09180e10b5a0f942c5888b196e0f7401c8d791156056414788a091c7019463345ad900e048c070858b111636fc6bc88df1c6601a469085650b5a30fa46fc0e10e4223760348d2091b3238c3f345ad8762043c2d6456581c20e342b248d792e239aa403c58d100d) (ReplayFast.packedGroup 6 0x1e2a07bc5d302e218dc07b81811aa505c607b818101ee0a6c31b8171023e25344d98d5d070a357c26988ce9367047c0058ea50bca357c6ad84d31ce505c607b81810536047c4a6863701ee34cc4d98d5f02e235744dcc481122d05c66a1800712de2ba41898aa3049209341fa83fb03460a8c487803b009a0be40b884e302a126ce699811f00163a946ae85e70f0a1b92450cac1144e314a31bc0f70536174c31b471f8d1e187231bc1810c6e001c4b7811f15da332c513806318c518de08f8007000625344d48a1304160d842bc836f152207c42db86370581196638f86588e6b2c645138c74853703dc2e9829b114206044cc83d90e69251e0338c828e6b002c00383c908b6359c39a89471ad5228645089998006001c08f894e92a71aa44a948a18302358a367c06b00ce314a14dc6cf053634ca367c5d301ee001c14d8d571aa60f644d088a1023e10b40058ea50b1235742f38481086601ac36748a1928e357a3a0c5e512f1174e07b87410ba62284003896f0302047c6628ae3144e018c62f49798cba186a2e9c8a101ee1d040c08d3907b2075408f897908b634f44cc80070006174c26789d49333002c39a4979914203dc0c083c91a71251e26785d2914327243a0488d8476074a1c2c11f0016001c2c485e71ab6116c219838508691d0614d8740900f1974323456d800e0abc13f8283060a24d42e984cf0996033c085842f07910a6e07b818188ba251a07bc5931142047c003800301ee15b414d8181111a23ca0c0c29b030215b407b88a11aca047c003800313521eb40348ad08537060407b88a1000e0a6c40341818ada03dc450811f000e000c0c0806d100e253c479488d95fe26a22b6c0f71142047c001856d02b2266c403456d8ada03dc450888d03aa2662446c007136634ca2b6c56d01ee228440389c902b1201e2b28dd08adb03dc2b689c912f115b6450806d1c2d06062b68e1681ef26e40c080f71142047c0038003100e22324dcc11f114203dc0c0888d000e25bc671824503b6018c0fa8e9718f5223600388fb053725bc4ca4181853603dc450811f000e000c0c08807929e36b214dc0f71142060408f800700060a6c1ec806d00d6019c6718739070e118c1d68dc5075227a44038b25137231ea403c4771bf622346fc83598562244a14dcbab100e01945138cb4830303dc47d811980da367a07bc8a1030204640038003023e253c5c080f712de270a08cc9c9030103de08f8007000627242b6800700060d6408f80eb129e2e04616810f00d6019c6868ca31d2e08ec503821703a621ac08c8e3d0ff60a6c19084711c72118c07b49eb8c36185c34b846c93c70ee42f149b99d2e08ec503821703a60a6c3fdc03b0f9e0bf4113456d975626a471841819142047c00580070006278c0c08e1713d626e470287fb1c462dac003896f06262a8c680824104920fb41fa83fb00c61bec0728c971c4215b448783de8ff716244c085eb1c3e1fec71049b983aa26e24f5c2b710920ff470289351a01060645081811c0a01ac4d08d0093c30be411e82268303228400382af00d6019c6808c970302308c087810913c21cca4f4c00b130106060038639077e06024f1c8a111e921261df8213109122862c988a0929f082c4a748a1887e22824a9ca011586082473a81f103a2099c19f8b750075228645080e9023e001c00189531a862b944d488f3114203a40ac8d431393047c001899a92a722844a9897980da34e24a9c06d023e228400380031aae2bdc4d489c89143164c450491f88ee244a450c43f1141231e1498a3c9143164c4a9811f000e000c45088c712f22984074811f0006247c074811f0006266c6f082b304fe0a1403381d30476320a4bcc3d912f1231e4a988a107b203a447d8979107e0acc3fa8dd30bd2231a4bcc007092625e2450c0e9023e001c00188a1100e2d0c4cd89a91bb5254e4f1859300da047c4a989e89353284c10581d11352073a4f4cb2100ca289c63c4953823e001c0018953133629844f3c06516fa289c65049e586860af2152c64d0c8e0a941d549e38b2601b46cf806919fe278c78482a9055e25a470149e39c3a17bc4634999823e001c6b2894d12de26624eec06d11bd275e19e86b693ab35ac4cd8d409393266c6b149c58a460faa4e1cd0d144e018c65149b9800e23ec70289b3926a25bc68049ad944e08ec18e49a38c0a38124d0c007133b1a1c127831293370abc50c418183020c324ccc11f000601a450d8ad11a52289c2f2899798ae142c441499580d234024c2c69b088d25e64ec83a892a7047c005839a929f07444bc81f0923f365c50d8d8c923318146e548e785ea39da472c2f5162d23666cb82af1bc110fe08f8007129a110c22283a9087e0f4a467c2f50f05231e08f800b0b1122fe1eb84ef1d320e7445dc9cf088d225e0348d2e911b124c075483f9c4203a46ea46cd9c3a386c2cb8ea4825b116c280411f81c2047c0968d3701c2047c09686cd0fa613fc411c7811b691f4e6c780e91b6d1c862c689188d9b04b408f80e10d9a1d5c6ce46cd825a047c070858f1b72118c1498e7b113631da25bc23110d504b6096811f096e162c43f8d3c825b047c09684b702b234cc2c789531a7912de3ab84b68c230d1c49e44b7929e04b408f858d11f504b603684b7025a047c4c285a780d2331225bc12d023e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129c42f8d868317018405689c91abd02b603088eb0c0a35ac129811f00161ebc22d84531b0e02b46c482b308fe09fc74a82870cb616ac08586310e9202ac786818a8f9718bc1d686530b751ebe58f82528c8b254c54389a884a7018406386451c2a35d422e811f0016000c219899b04a6120471782931cae02b472a4645818e018451d425388661ebc13f406184a61f2c322806108ba047c39c8d9f1642289c4418c788f971d5c030425389fe01820f9c2bb04a607ca360c1a703560412322c061156a01843228757018e1b044dc80c7023e2e8c513876507ba32c2360c9b91c251916030814b8eae181400584a7085a03ac22e80c7023e001c00184710c8a0a4c3b287f505521b042cc81f10416052a360c3d71c021f2c355c3dd193d19162c88644829700e41518213029519167158e11173e26a2211c423148d185e35f86c10cf10186521811f000e000c03086451a661aac69f847d0c2e1e2450d8beb1a6a1aa41048a01062222cc37ec32b00751aae322800b094e185e69e812d0c2d191652186fd00c2047c0058645015a1664521847f023e001c0018433129e1e12322ca4308fe002c30284a7144210ca030ca4300c21aac39182850c8a34fc23e89130d4e18ac219827b0cf2194c228892a8c8b002c25340618c8a290c03086fd88fe0f2c2d5843707da131c74c89171af50186521811f001602b42cc847f07961bf42d5843700c235e2322ca4308fe18141e586451ac5293e69b89bb1ae529262dd8a4784ee178a521c0c71a6e290c6aa80c7148e358452489998b322662524c0c7148b291469b4a47818e272469b4a43818e18146b080c7148629164dc8d729487031c08f800b0b3202b437e8d7082630abc098828294771d5c6ba4a37824601a468e8a03031a166417789bb1cad28be2f2894c944b16544d44a198bca197430a4a17944e32c248ac595122928260fa81ea940b01a468d40ad8bca02b2501c24f1292280a462c96906162b6c4624a03831a25a419b830293fb0fbc74449fb8b2a084c185461f95c2187a4facdeb13e701b472449f180ca01a462d46358c6a25124f7c6a70ced27b624089dc84eb09d407249e98a861a7a152c5e50cba0a924eec2b512252756158874a9163118c458492f83ea29a2394c729125d04ce24081328bef0ac42fb8e76939717742ec40cf89020acc06749c387fa14124d9c4c70b8926861588e6892cb043c0844915800e000c530443f8bca10fa484c06d00d2347a480c06918b123d66f8806b19e9239e033806b18952366157884983f60772356c45b12a10a962cb82a48d571aac69c8d3d099e39ca355c12d1a79185e69c86091a7917c62688e368bc30a4c28945df8a861ad22d6cba5044d15b615988d88a5f0abc1598e3a887f19744bc86170a3e11b2208c30b01ef07d43f340c781ee1d5c2c9811f0016162406384110bde17b4036852f087e35ec6be88e71ac514be0638411134210fc4ee441191ea031e08f800b0b12104406380f70a5e03a42f685e9085e25dc6a6452f8822031c003852f0b5a25bc668856d126a23ca2b6c0c701ee14bc2d68411000e047c2b6862105660a0c177822f045a09241268231037a07d40f882c106de0b8455189a50b6d15b606380f7023e002c2c4842f0bca132c31b452f8822031c0358cd11342181447944cb852235fa217cd8101d2353a208c593018e056400384111a7225bc2d34411818e01b40ac4133826625920c0c481056605061418137086d04864e581bc818f23ac2c980c6819f060437240c7824203dc0a080c709020ac473b827f0516259449d84370c6214bc0548675019d060613f8e9508a205c2063c12102820ac400380c71a7225bc7348cc4818f047c1ec84110e7210bc1c3862f075a077432980c682830484310842d01ee047c0058589028217c433681810566120439f8d6713421b9413f828308ae11bc14584370c621aac356806b09b228ec17b4181828234d44d98d3c8283047c00585890242179c0c082b3090205043728e9504fe11443298285086e244c30c84c71afa11ec1e941418242060424080f708222754265806b0281060609080f71a6a26842b68d390a0218dc145828703022b8c499831301db0fb40764181961a24cc18983ed0482176c2ec86bf0d561ab42ef85e1166206022b6c9d500d633a20a0c2b3137609fc085828b019d04862c98915024201b40038d7b12de01a466a41218b26245469f8007024205046bd893512de33520a0c121122a34fc1ec856c824324542168d69138635ec09089b31b0904860038909023e002c2c485e701ee25c466a81b7000e000c5848121109227a4480814100c631b24f4cb0907a611ec031861918da199449c49c39ad226840358cd4922b03dc08f800b0b2e16242f2891500da184c0038d7912de01a46694915823e002c2cb85890bca17ac07b89151386184c0038d7912de334c49a8d3c938703dc4ea86131b0d245608f800b0b2e16242f285eb138627544f4812d0a02165c08f800b0b121794003896f08de35345828aa307f60fd4487804d09c624524f4cd63136635e24eac4cf0821270e6c389b31ad510461ec8410936703dc37ec2910c6f001c3684411958e001c20845d38dfa191a1eac65d01ae16ec13b89a4870b2ecc5138cb885372e245138ca681ef164c07b418188ae114c1ea41718ca6) (ReplayFast.packedGroup 6 0x2b40988385185e0ec43ef404180820e1a098c47f02610e16056838508421cb423f81311c650e16056806106fa19c47318065084202b42c886fd00d2340c1c28c588dfb04b40db837d08fe1b7c752806913191b7e0348b731a5919c600780651169033e06783138b16055a0c0c58d144902b60c080ac84db057c39141578b2a09b2067c595056e18e41df82130a8216ec25a849a815b02b4067859502ae0dec36d83130b163b04010837b00c200340348d2f00ca316c0098d05103a3352189c0ad019e055c36d831300d219c236dc021133919c60368d228627055c06780ad00d216542958d2b15b2191418989f11a0a292c58744b386fa256a0c5c595042619c20abc0cf015a048c0ab848100d22dcc0c584b300da392c68a86a9803a052e2ca814a896716541be89810965062e240873f031512ce5018d1c82af033c2ca80ad02ae394c2c589f302460df47608a031409055e0568123025a27d2067c157015a033c2c9837b0b163b04259848116e601a40998d130a5601b471b44b38b2612cc0348d110a561aa2259c58b06f6164c760806109661b6c1bd806500da01a465c8e1b1a46004c73346db8db620740368d7a8db701b473044b3855e162c1bd85931d8214ac14182f5112d102e5b98896819f055c205848116e604cc2c580cf1c5d05960b281de8817055c2c580ad1c5a2e8c4f9840b0966384a205c0ad00c20df40328cb100d2236468d846518750e162c689ac82af102c0ab845b015a1b9436d86df00da386c2c6806507091b7e2c980690a56341456c858d144e27c236dc45b0a0211cc354c06d1c69102e05681570816116c37280ad1746384c2c684b380ca285a205c45b00da25dc2808e4882af02b40ab840b096601b40328e19196e2ebc4458a268967164c29580691a062b542c68a270965102e2c9837b00c2102c35482b300da1b6c4248e328db701a40368065196e34842328c3e8d5301b472e440b8a56102c03481331a1d184e49d816582ca26ea205c0691a55055e0568e53026638aa057c2f5137502b603680ad015e055c30986a9081616345b2806910c233fa354c613081616344458e03055e1fd46ab4661843a00440e846138b22184c322840b0b162ebc43088dc8c8f164415b83bf07a9191601086ea8c27102c2c5887f11fe0abc13f84e1851e35e2205c37b02ed055e05680af02ae163449486131c19055e05680af02ae38342c88ea5000a01942054157815a02bc5c985911d4a00240ab82a308ae01a468a44578616093c0f9874c82af02b40578e27055e17ac0ab8e470db611444d5897882af11cc71340af82ae02bc2c8858b0bd6115c01082a3121e140422e845b160a24cc18983fb07ea0924126804d0076138445382fb116d115e2f5859108ae15c424683bb0cc219340ae8adb057a178c16e85be88af1644295858b0a02117422d8b0508ad14b60318ca488af25f4032890082af0df42c88981015e055c280845b117906ee0348d1882af0df4030842d0a02116c3908e2b11b201a40328c3902ae119465740af86fa05da056c1bb015a162c2c680af1cbe184c70e40af8b1616342c884570b2202bc32241bb815a06ec2c58b490823117422d8d788377162c2c68591037610444b886471691104640a8b4883770bd458b81bb0a560bd458b842d08222d220ddce010a5a38aa056c0ad08b606ec3548e4b1cbe1b361bd84a68d5316443548591129a14ac2f280691a591aa65178e54837702b422d845d08a20bd40dd8d790bca1d644bc41bb83761644091894d14061794323c06908dd12ce0328c5883770bd458b84510b222dcc23b81bb0bca19744bc864d0c8e0b6c4f241bb88b610b471581bb082301a425940ad8d522d240568e4b06f61b3471b806908223492366c2af0fea129c72f40ad815a02be2c88123140601a451b87571a0e2b7c0108313054602ba056c591015906ee1fe81ba815b253403485e50a0a1d5c36682af00ca1fd4056852b1a591b3668983fd1c5d10461bd801f0b221884127841114261b32354c6a90b222d24322c12314061912354c6a9169238dc15786db886a04dc14146a9969216446ba852b0c8b01a466b445788ae14ac3228e0b126a341a322c72300d20a44696452b803e25ba22bce2f1c2a11cc72a40af949627e2030c52b08ba1d2422b8061015e1e043658dc08a571d2422b8061015e34e44fe8d3e86a3272c1a84457818e02bc69b882300c313fc0578061023e002c0968d3d1d82115c2ca8d3488af115c2fb8d3e88af047c322440b935a32aa1a8c391125e076a129c2a9141206f20a5c687049e0634185822b05fe084436f411794021aa41048e75046a1bf2057c14b08fe1d140a5847f11d6018433683cb0866115c229882f086e16ac3ef852b08160ec426c87370e061bc405786db022e0d4405581928297052c39e845d04a6031c219848107160f64724414b82961cf6063873d0e93047c32280608e7b35cc24082b300c2031c39f8d710bce35cc39e8a4e84a7094c03080c7023e140422d8d710bce19146b9848105661cf44dd4645801605da129c061085a1174075898f0715029605281371375033e2f380ce8317394c4dd806905de063468c40ad9c222e7c5138cae80c301840568d4108ba14041e48dc2815b094c55a8061015a357c129818b1ad6018408f800b000e000c2ca89150c8a)) (q (ReplayFast.packedGroup 6 0x1e943ca86750c460bdc35787130ed1012e2ea881280870d040cd403f835600dc0d481a70ffa00fc18c80430a4e06141808ec6808706ac01b81a9034e1ff401f8319105a010c0258a111041012e01b803f034e06ac416804303521ff418c81ad0f1e0694025881704e2230c078847900220b84415833507ba2aa2025c037034e06ac2e3882c808706ac0d481a70ffa06b43c78087010a20842e38816807f00dc0d381ab03521ff456d81ad0f1e0694116803f0646230c16d858d141500fe117822d04d60c8c01d403785be00dc1a083090ac2068c01ec2bd05960b0201bc2df143e06b40d380370096010c3dc81ad034e1efc337803d1152115201ec1ad034e14941c087ba806f06a40d681a7007a1efc43e8773006e00fc16f811d0ad215c40ba817b1d920d6c1b38323044e0af412780e2807f069c01e81ad0f7e06a443e82df01be0214078822c807b00f40b3805b06fe025c0b38051007a00fc02d815d05be06a40d681a7023a15a402a804f05d21e9c35e82291d8d015608e85710ad2062400384c11d2e00e402a80890ad21af40dcc085045902260d481a7106a0e0443d40558352069c02a8089110a21bc43988710bf206e45b74051807a059c028805b02bb0dfc074809788963ad42f682c280a300fc01e81a9035a069c02d837f012e1e9c027805102ba398c0c488550b761644161415d835a069c0d480970f4e013c01b82df023a15c4071826b02ba07940f7409785be025c0ba405b80b62bf42318bba80b7116c22e8b02807f059c2bf811f0896160473182df035a069c006801b007e00dc08e87bf0f821ee42b88561080e1ef41c78b9908ba2bc201ec58b05be06a40d681a7007a0d6c10187a70eda00dc006818900b60c842d182c0840722a401ec2df034a080c01e835702f6025e2b4811c807b069410181a9035a069c1aa82df007a025c0788204812f08dc06f8096840b08140d2820305be14642c385e5045e3ad419f82be8a33062430d4357835206b40d383558f4e1db4408431f8476089a10ac235042a073a102c2df053a045c443420385be062402d829d022e057415e84790a31016e30d85e90bca03ac16182c1049a0bf4117403d8be60b7c2ad835706aa06a40d38025023a06242b48571007a013c02a886f110a196c3a88705040608140ea81b700b60a7430d85e50585016e1ad82bc80ab021c1f5403d8be6015401e81a9035a069c3d3805b05aa0ba4115403d85be156c1ab8355035206b40d38025007a00dc0c487b10f4e1f0c16a81cf0f66196c3a88705040a06e43da831f0539015616f805100aa00fc2604933864600ec137827100ad24be2cd8880905706ac0d3882b1031204601b800c88d311a446e466f835606a40d681a70ffa010c3d34331835606a440688110cde204a0c9c331032511e616d8478922b164c2c4464b882e192a385c1fb037d134e2698dd71ba2133c6e744d38e1613542698e16921f0f7465045f18be238f46ee84d51c6117c62f884d3099e376a2f8c5f11bc512c634d84b089fb107454844fb8a2e0f3c27e413589f604d2480c00f1d6923fe3488dd291bf237c5108d6491bf118c22e8e3889f713ec28b83d0918709c4042823e85af030446180c4859f0c1416741eb803a07aa114c32304510b3e16782d6833b152405b819c91bb17a422648bd8b060f4c226844f0a3a12c62588572916f133c33b48b5877228542da46358c6a1d4a459c59702d522663f184158a4a0faa1eac59107a9083e2cc820e865f17bc44c41e9865e10520f2c1e903c9191e2c58646822f006408b45a98b5225620a1c59502850f6e2f783da914f0df473e489786fa3a92440c01912a514262f7850883230db40c848618b162862417c37f1cf91c062cb87009047164c48742ed80320bb2186c017061918e62c986388fbf003c06c801700b50a5e1be8e6683ff07fc0fe82968b7b16f427689388f5f0eec0d045bd9272138c2de474986fa0032396c01d001a1bfe2c280448dfb0dec73346df8dfe10ca343ce030aef1d5c6b14457851e35ca205ccc900222f5a1c2c75719990b2e2cc801d049e1a1c16584568537004c4d6414b877e16ea056c427143902960a580ad0e5a029414d83850816310442e8d7a88171654109830b00d2348a1c2c14b015a029414d859508fe048c1c284b31406102a1c2c14b015a029414d8577070a01a43548be710be34aa2bbc37d029602b4052829b0b2a018410980190616003400789f082971b7c056872d053615dc37e858b0bca052c1d8885d0712114450c8979064207cc46f42d980d233fa0f9c5950616007434381f304220b620a5c58b0e5a165423f8b7318863a94004814b00d22f8237ec0ad084215dc36f86fd015915de36f80ad0e5a0a6c2ca847f0426006455d830b00d22dcc5658d25041e15dc2c5865d01aa16ec2138a1d114d15de396842d0aee2c7a36fc37d05361654056847f094e1d240e3820b15f60c2c36f885f00d22dcc5f4474986fa0a6c253838516461cf4096806900ca263239ec01d11010e1614d8595015a11fc0918a0300d22dcc0968d2c85370e140568131014a1cf4704858d00ca0a6a39ec385015a04c405287038eae35a21c2c0ad02620e1439687028e6f30ac42e8d628e0717942c58591129a2c7c338c45d1ac50e1605683850ce2108437ec72d187e21746bc4671825a) (ReplayFast.packedGroup 6 0xae0da8027002e06cc1bd86390f5a0efc519859300b2017c4c0800303ea00ac24980b5010a0bbc0398b4b165202945de40739cda2ba414881be80570dec2c989810aea15bc0d98027036a005c1df805908ea000c31c856701be126a013c1b5035e1ae408e802706f6007c3d680c1048200ac03981db0bf6077c57d814480e73b54015cb7d036a06c40158b570db2019c54c402b86de0d8415e837b0b2626045c28b19035e0da40d981b705220a7c05b841709ce0acc5c481770926047c5c088df010a023c2184029855e2582013c1b5035e1ae409e8b1914a6051c014802b0276047404e836f06d215e42b78373036601cc57d84a70bf6088c59486a307621f1c41988db1236249434981250bc6009c491853504ca07a209ec13b023a0ec409e414786fa002402d4027836a06cc3f28859004e248209ec02b00e6027c092c477072604ea039c1b5035e1ae41b78361057900ae2ba8579078900a609d85750ace127c0da81af0d72047409e8147072a0e4c1f680c3000e05141b781b5035e06c41b981b30942250c014802b104e20e411186d900ea01cc09280e31525051e0a28483055e2e220a2cb2d05622c6209ec1b5035e1ae41b78361058a04f40da81b30fb6213c0148392827b06d40d786b906de0d8416285670362051c4938145027a0e441f680c300ea0f6a0a3c7d5012e2c920a2cb1109062d3a09ec1af036206cc09e8803024a206a09ec1b5035e06c401487a9024a1eda09dc1b5035e1ae458e807500f60bbc1808b3d027626ec5d1413b96f201b45c9837d163a2bec2538b5d08e62e7a02dc567036a06bc2bc805a823b299c0da81af0d7229bc03a807b05de2c5a07ec1b50362003c04a40f18aea15e41c683c50c51038e0d781b1029d037e0d781b106d20d8403a807b029e11342f78302818b01c400a40b7836a06cc42087d1004e06fa05ac0030ace06bc0d8856f00f6053427c409f835e06cc04f884b103e040c42c409f813e26c407f88e8813f040407e88fc812f11fc2418bc0811f2df45c084d11671021e0da81b10b9502162b381af036215bc0a7814d060213da02ac3d70af215bc4a58089010e08c402a857506de15e41b98361013e088c15e808514da2c540478b57055e1eb41e28b5d07622ee2042c08514ce250458c408580c20dbc1b4829d016a298c57f838701d2025c1d88084816b0dbc1b082bd00c206bc0d880b514f629bc074828f055e29ac4708125113902d61b78361057a0df42ba8567035e06cc0878845016a03a44a08b85012e0a3c25387ad093e192a05ac061018e1c6204fc1b5035e1ae4030808f013e2ae459280e900d22c4204fc1b5035e1ae4030857506de0da42bc81b3012e03a457f829d14f6031c5cd810f051e0f141d88842812f0dbc0d781b106d206cc04b8a5d157a0a74559810f051e20640928800812f0dbc0da81af06d206cc14e806914d62b94087828f0f26027c40c408f80c22dac55f80e900d22cda02ac00700060152043c08906fa06bc0d8808700ea01ec74c814f044a06d40d7808f0002003c06085a4811f159c2bc800d1cc6006c2034087811201d404340898af215bc1f14087835e06c40a785790ade252c1188087011e022404b8a5d00d229aa04bc1af0362053c0448e9900f60da42bc837306c2025c2f1830306e60dbc1be800d0042088c1cf83a10732256405a80b716322ce40528b80816f0df4006802107ae0dbc1b082bd06fa129c06280b711b22cda062cae30eca2c9205bc36f06d20a7c0d781b30c9601a40af8abe816b0dbc2ba89811321025e2b38579080d022674c83ed00f606d40d787ad0d72022404b8b0b16f1025e4a08b0b16b902262bc83730bc615d41e282ef14da022406b8e6f14fd02265388a6f14ce15d42b3836f06c20b1424f86b715060ad424181df0a9a17444e340878af215bc4a5836906e608fa042c7ad15e5016e20180c280ab06d40d9886680a31634330404f8c9e26f4234869c809716344e040438dde1c5426c403f8e121d5201bc037035606a40d6803f00861e34028804b01b2013a025c051009600dc021803f0682068c0d581a90abe14fc2a5854902a6202474c830105f21a741988add07e22eda028c04b0246010c01f8341006e15541a9834f0a9e06ac0d48145028e201440680510ff2068c12f880b0a92204c404867505ee1c4438787250ece136426b86af09020fc455b4051835606a40d6878d016a02dc06d80dd0332251440485e30d6a203c2e78812809706a40d581ad006e010c3c6803f068206740cd819f101202d42a5804b0ffd013e0d481ab035a1e343b580b50dc2130a021c055009e00fc021817300a1010e01f8055009e03640214055809e00fc09d81b900a30d04117826b016a038c2b181a2809f00fc027805100aa003c4554055806e06ac0d6803f0682013c02d80550f22069402b82dd033e158c2a480c50f9e092c19385e30f46170c3cf4055807e0d04027805480b7005c02ac19b00a304ec116404f807e0d0401b81ab034a06b41918051001e08dc02a803b002e0b840cd87a1027a013c3ce4051864600fc1a08037034a05e402880550032005c0d581ad0f3a0d0402787a105c20af202ac05705ba24ca028c1ab035a0c8c0088455047e0b5429382730f321e8c2e0879e809f0d041a9834f0a9e06ac0d687f90336097c3cd81230276))) (q (q (ReplayFast.packedGroup 6 0x15c424c40c9800214ec29f80c8863b1a3c18e40558afe015218ec7310c390c6e2be85830c3505ce2cb8172862b152405f87d8861313c422440cd8a3a013205cc41f017100fe25581a7007e0332058c23b135a08ac2c0811f001a21ac2a886d7016209ac1b580e50ad63b1a17fc00300020bde2cb849305d3113c22583ab0fd214ec28a8b3f0099049e2f68493024d03f618a80fc85ab164c2dd89e30b6d01ee134836d06be01ea169c65d0b1617942c885d3072e0f52162c37b12290afe2c888068543031c37e429f8bda113422584db09160132146c155029e0c64508428987ba264a05cc0b90fed09ce2cd895c84e31604116822b03a6283c13481988347053c0d1815284cb08c4100425b88ee28fc1c4422394fa13cc4358301030e054a101c22d04560bf417c8202808301041c8420f89ea28c2102ce0f052239320f2c57f09e207942274203849200ea02ac055089d07a66e084931b6907962bf84f1004e11320d0c3490341034600c80d083b315c425a81e1080d072e29d840483930c0c19c822a82eb059c0ba8d34834b069432741b9851e0a4c6e941b580da238a0d9c57f089906c61bf837d035f14f427b41ab862e06a617f803a834f0b4c32d41a5864a0c6a0d1c33b034506862a5819e833b0c643b8419b8d8a096a0ccc315067200ea03bc23500ee072a053c75309ea0c040534181856a120c084417b80ca22e20bcc4bf083601320bac2b31d6105ce24a83aa82d736941488dc882cf0abc1588d3e82bf36a46d8847d1b5905763c28e1f08c635620a3c28f1a99051629d87c8827b166c16887e90a760132070c0e10b1104ee09d8c2505262fba09dc291051e2fe209cc44b0cae113a013c027096104960138572823b009c45e40fd804e11e2078c0270f5d03be01385bc81c7009c0c040df804e1fea068c027041d030e013832e816f009c28840b5804e25f204fc0270b51025e0138556812b009c1ef4089804e0eda043c02713f1021601387ce80fb009c580407b804e1d3203bc0271455008e013802280eb009c1444073804e072202fc0270341016e0138138809b009c026403b804e00ea02ac0270afa0eac29d87e908961dbc31d402b8afa1a442fe890d0ced00a62f78446804f009c2c18073005602d4091837d005215d42b3836f0af20d8402f8003000e018406381250932164406f82c1078a29ec1d8809e804f017c2b38073005602d42ba805b0932048c014836f036215bc1b081b300c2049457f846d004e0b0404b8bc1056622bc42780ef137d009e039802b00c202d400180c3154a15bc2ba846d15fe0df4013805506de06c41b484a7016e0a845de872908c601dc451405b80e600ac01381af0362031c0a783cf00b5017e0d781b1005601d40a7405b80e601d474c404b8022012a015c0270af215bc1f5802b00ea01ec039802700aa00a4038805b063a017c5728a6b00fa2cdc0878845169608ac071836906c212cc181402b80ea01cc1be802700aa00a40328069010a021c02d831d00be04740158a5d1d3208ac08780f107da09044228ac50b262b544c084a701f900ae03a807b06d20d8401540878ade15e41f58026810b01a40328073004e01545458ab300b60c743d68a6301e22bca039c089004f009c03a83d2804f01cc09d80851686009c0358abc810b0344039836f035e06c41b4837306c202144938087012902160d781b1124e0212068c13b00ea019c0688b42827701cc013806900da2b2a092cb9b016a2cf208ecabf14da1eb40788b5c81fb2b7c37d8ad881c70dcc1b087ad04a902de149828f177a05ac5b5407380e602dc03a80d1835e06c41e9814f01d201845d540b780e60dbc0d781b106d20dcc1b0807500ce053c04380e9012b0184514408f8d4e271a039c36106d20c0c03a807a805300a41eb85750ace06d40d781b10af201d40398071012a021c14680b716222c74034806d011e2ae2039c07500520f5c547806707a62c82014c13b165206d40d781b100522c841be80d1151e01d4031806515722c4435c814f1632001c0608241094e01ca068c029164201c406180b7163a000c3d68ab900ea01a406840c3836a06c4092405b801e047407e4029878e00a40da81af004e2ccc09e805b003e2b1c061405b878e016c03a800701c601b4588413d898e13542678b11164a03a4071413b827604f41ee8a8e827b04ec1eb81b503620264571805f04623b4458a413b8716118c5714125812a047602a831c816f2a3c00780f114cd02d607484f101c5023e3d68b2080bf06c40da86d88057009c1814029957201ac59040278052009c00b802b00b6051c2ba85670bde02dc06f85910006127c4ac402986de06d40d786b9004e005c0158147018209042ba8369036600a42be85830b22037c008829d016a017c2d0808e816b009c00b802b028e00a42c180df06de0da4008829d0b2215f40da81af0182090435c85750b3e023e4f5808f0169037e0da81b3069902de01380170056016c0a381b503660dd441781d910521192014c02b004e005c02d80b701d600a205bc30109ea01ea014c02b028e26040da81af0d7200a405acb1916f2237c58f8b80805300ac014408f8c0a01ca014c1b5035e009c00b80c1028e1194370837306de0d841b486730d720af402d82410af215bc1f5823f07a608b434086830ca200a4039c14503bd) (ReplayFast.packedGroup 6 0x191222ccdf3074e352422e845886a70d4c139824105521bec48983ed0be907fe6ed83a703fe156c2d08d490aea37942d18df10dee36422d1c3a708ba163c10e85910cba1fb42dd45a19b9e352437c8d908ab737cc1d381ff0ab615d46f285790d9515d600883a700c20dec5b045578ca60a9a0ffc1ff0aae15d46f883a71826168442f8de48b4316442c6829b190e167c00f806319e1167e35683a68aeb155c0ff8c130ae615d42ac8de48aeb163c2f282c48aaf373c6ed8557182515ce2bc83a683ff0e9c6f981ff1be2116c2ba41ff9bb6304c2b985571b9e17cc1d38b41168a179c6fa854d190e0ac4441827f0506117418282f303fe29022b9c5730a9637922bcc45d1a9115d61d38459886612046c843a79bde0dfc1d38459087717b421d44599be636441d3845900a20a143d544599be6304c22c8de50ae70ec40948d908877163421d43a79a9237bc1d384411be222446e7456f889611442ac456b83f61f9a2b3c5e906fe2dfa2adcdf31b9e156c6ed439384ea0a741ed42a787260a9c0ee455b93aa35222a7c58b0bd2241210fc37f043d0e9e6f98dcf1b220acc3a58d48816f02dc1d344598a9e373c2c685931bde0dfc2ad8ddb0416008420d8a1301c60aa419f82ff0582352417082eb0b6e11642f487f51be1156e6f78d910ace17a46f882af0ab5159e2a785551b9d156e3fa8d488a9f37bc2ad82c50bd2153a2adc58b0a9d05860b086fa8aaf07ec3f38d488aab1634162454f9be222446a4454d8b1e0a6a265c5ed0995152e2c582c48a8b0dec0638b608a8707bc54880d4897b17cc46444b980d633aa04fc067190100ae02a801f19d600ac0358dce8057232408f857f0926112c228807f098e027c0158dd688330f4c3f189c480b312f425c8058819b1064066453f85620abc6e0453d83f6302a293cb6902a902de24480b68a47151c34f4519851e34d2288c5ed089a009c1b743f786ce095206ec3f701b901ce0398028874b007c1d244fb80360e9227cc53f0fb113ce6ba82f51a8d139e22784490bd21ba20adc35b067a056a26dc11f0b1109de13b85b1134a277a26cc22d05de39da08ec0e90239110e4d289a707a105a608f844302d1135e6df86911b85125608f800c87031a2c1c08684876f12541db44d58b26260221fc3d107a60fd421f44d19656145c059425f84be0c8a09ec59b089604f422744c18b261fa426083a88997166403f8493027a112a08ec4f1023913162c6829a887f139421f44c38a3a0faa260c3bb009911e639883da84971a6c25c804c8047092c128802308f112fe0348c52897701b40358c4e81b700ec042801701b60b5a09ec0210279096e12d8392895b047c2c080111d69015608f805488830dfc253443d803e28b202ac49300a90dde0078748864b12b408942b5864a20da130c2e51d35087e2c789308217042c05481de835f0fcc024410d87de0122084c261029a055428d81ae81bb0ffc026405d8b06031c030810911f616442ca883f00ba383c7028dd1093a120c15a82c30c6a388c02486a707da271c30f8e9880bb03a46e680e900c223ec2c8883f0b2a372c1bb8ceb0906001c001804902521e240c083ed075a30340868e9900ba0164220843d09b613942d080dd098a0132084c0c70b2216540848e13043e019464d421f8b2201847108da50b2a38240348d05055e164478480411c4a0eb41d884ef06ea154461383e10fbe034c110821f0075042608485f71b35042615986131c0201a467d848300ca04a43c4810919220eb460e84b1821a0c32245c4670916111a255c14907da012222fc57f0afa0a4c22f87f50b5e1d1a250c2af0566382224dcced093301b4685448d9b2a03a46e243e789020f9a23cc1990459039635e856b01c9108e2dd84230b69052674c89b50292063223aca490b6911560e4822c887f136c026443187b21ce41c38451075a035a1a1ca41056207d431686530b7d044632e82bf0c9a0d0c088442b8a3621a2214c22f0aa2021209ec515167e04f220dc20b12b9105e2c5843e872f15b41cb40bb89e602ea0ecc4bf03b102c600980b080ef0db403b413d804204f215fc5e5057d100e2ca89ae87e3004449740e1801603821f1c53b09f50856008821487bf004444043db8b161d0217fc5ed05fd079607481e487ab165421543cf80361c020ffc1fb03fd0c862f389ea84eb19742f2858b0c2a0c843a040538852014c13a43238ca2192438383230a8a12d4026426b84d629621dbc48d009902f615782b101790e861578c7e82bf057c1d08e2d08fe38ea1d0c481090638a21ccc2b11b8d0e5e6c682b11b2d0e062a189d6857713ac74c4103909a218c081882481af218439d80d685730aec15c803a86e7003c37e4327803e165c44a429f864e0a4c1488c6082f3165c1be85ed0926162404f85d302f2136c4c2417989260fec1fa8597009a05e425d83a9000e0a7a1b7c5ed089d0da61b4801718ea018c66e43698476012a1b0c11f05350d5e00b80d905ad0d561bd8021018e0032101c365047a080a1a9c0210b3607ba1a7c22d0d12148c3a742238cea176a05dc37f04460c044a2800d02aa02ec1a6c3450fe50d261498e1e8203040469e845d1b89040622d84631a7503fe07f810111d90cee6c08d3f014a353a199c6bf066625fa19aca3503990cbe2658d58864f1c9c64c43238ac6)) (q (ReplayFast.packedGroup 6 0x6ce23b836e834f0a3c36840f781ee11340d980f303fe069c6f582bf04fb093c1ea83ef161630620d3c1ff034e07c41ec899300d607fc13e810d17fd09f610983d5061609042bd86fa83e307c400e854e83e309f436841a79bda0f644c9806b183627ec67c40f7889a03cc0ff80f71bf237ec1ec838700d60eb467981e1066625a207bc0f3036607fc0d3806b19ee0c2c07b8d4e8297084c0a541a781e611340d981ff0ab6069c15483d9070e0eb40f08477122612e20d3c55b03fe1df401081f1042219ac0d3857f07b222d44ec8474834f15e4063813d08ee244c6cc81a71aa115e61548969018e04f4035847719f2245c66c41a780ce25940d3455b8bd2152a25ccdff12ee3662226c0f303fe113413bc4b904ed153e0358cee84ef03cc13b81fe897303cc0ff85a5089b1aa4213c06b19e50de635482bf80d633da13bc6a9105e019c0358426836703cc0ff8dd51ba20afc6eb8379036637341f786fb161609041ea8c0c836707fc15f8dd701e6031c1ec88ff0efa00846ea83530e66084413b83ad071627bc33585b508a2131c0d9433388ee0cca1bcc54f1ba10cce1548912864f01341dc80b6857f03cc0ff86a9097103ce01581ff0af200ac0ff80f31bba11046ef85af0e71099624985ed0666001c15241b996763542015c02b037203cc0ff82bf04ca07fc26785c5064d0afe22686071676114423b8861057e1a3c35288b6864f39cc6a642658c1237fa0dcc1ff01e606e46e884310b6106e601580f303720c9c0ff83d90ab6264c1c3806b08620eb4132806706f2167c448847302b1167e67a898319150de65ff8473182d09960ff837f00ce099423983790b95156e2188de908e6363a1bccc8b08ca23d2193c4930bda031c2ad41b983fe04e404f88fb055e350c13f8431037104e62f681ff0926031c0358139064e33aa199c493022201fa015c0f300560ccc0ff83790b7a07fa1bcc9810b1619741bc4427808e12ea199c1ff0c1210c46e9402b884e00ac2d88dd08057109c07981ff0056167c41781ff0666047c1bf887f03fe019c47a8c8b07de11945858c168667047c6f4829100ce1c2c199459f81e617ac249882f023e156e22584510e7207fa015c82f023e00ac04f442781e607fc32e858b0b4a3744752837988f208c4115824106f2076c0fa80d50b76109c2f1447993a611e2257c28f1a8902f625780bc84fb0a3c6a340f383fe03cc13e859e88b3133c1ec8b7b070e0e3c59d427d8ab603cc216827d0be217146a2427d8ab603cc0ff827d089a133c2e289fd1a8d09f613e855b08b203ca2e0cb6d0a8b15141d4445988b207fc26785c50b4618fc5f645a38c72151623b8b3a88b307fc226c7811aa109f62ad80f3085a134c2e28d4281e707fc0798dd51bf209f46f58dd507b237e44c9806b183233dc1d783e3885e0e5c3a543af86fe019c2328c8c84fb37840ff827d018e0f6439c8451089a01ac263830519ed09f62f48dfd08e6365a079c0f31bba07fc6e583d904fa37644c9806b181e33b41cb83af0e9623ca1d7c37f0b4509f62ad8dcb1bc60e5c0ff83d90e7211441d785e91bbe0a4413e8200875f031c48f844a81e70b0c079433386fe01ac2e04305958e171a0d3cc1b07c6323a04fc06b013d03ce2ad80f3034e07e6158874b1a95069e079854503fe07e403581a683f30ac41bf811f0b1217a42e141a788b20dfc03382b10b8209941d781df03ba120c23989bb03f207dc3188e950d8209fc18283331d56069a2e7c3b10e65172e60b889117d9170e73f822b045e08c417781c11cde051a2a2c1ff00d60ac442480c70b86019c2a2837f00ce172c31c846508ee245c64745cb84fe0a3c5f645c386fe031c03382648a8b313c5ed83e3801e1512132ccd918e211945ff40f383fe37446eb80f307b201ac15881df04820f8c2f4822b04ca374a1f1cdcd1ba2038404fc37f0b86027a079c1ff056212e406383d9003e350c3fa8739070e374c13f8451075a237407980b713be0f8c28d88ac8b8f007c53245c39b9a33ac1ec8465132630322e0ccef1822119464245bd8e721e0422d8d4c8b6322946fb40b7803e02dc1d4455b83fe156c2cf8df91baa16946fe88911a9d16962c5882e8ab7156c0ff85f70b4a37622d7c4631a8916962d285a993fa37722d2c37f0bde0f644c9806b181e038467685a388ca251a2d0c7811a8d167e3c08d4e8af31e046a244bd897a3b022b9c2b10e85156e0ff855b0ae615e43048dfc8af315cc2ad81ff0b3e1ce422d85791bbd167e6e9845b0dca362a2bcc147144515ce2ad85731baa16846fe45738ab607fc2b9873908a2167c2bc8ddf0b430e5c3a1459f87b2031c15b83ed00ce0f342a284c7001e32242f7844c8af31ce422885791bee3054148870a8af30f641c383ad018e17bc22684c700d62dec31f8bdb07da007c4ef45739b96184c6c5455b86f6260222cc1fb14810e9e010800c83ff11641d3855b1be207fc6f284211b2107fe0ff80210b32167a2adc55b08b215e46f281ff0b32163c1ef8c13076215cc1c4457983fe11642cc83a7004215e44a8457588ba220a2adcdcf08b215d46f88d910ab6379421083a68aeb1b346f285a303fe15d42d042b98b320ae401d853712c5168e0fa85a183fe16641d3865d0b1616ec1d68579071115d61098c1307620e2422881bf050a0f6a2adc1ff0b32) (q (ReplayFast.packedGroup 6 0x34c0928e0f019a0df41d78133184504960ad80d381ba016c0ea808301a6042e4ca8dd08107016c06e80a71ba2019464b405b80b6033402d810b09de020c04b80dd01663a641f6811f06fa07540bb83970e96351c6988049085d042e04180dd06fa352c4ea8df902ee224446040cd89ea262c3a98151014d016e08580cd012e047c453837507c20f5c27785ef00b6049445d40c3812e047c45385ef088e030c14e410b819a020c06e81d50216034c679410b81ba020c06681d501a60df409b8de71b260abc08584831bf205dc3a188c0826f0df406383e3182a1c2c14884d51bed0336053808301ba04dc0a08097019a06ec0318cf713aa331a0ddc1bb191904de04180dd028213bc2f780971d320f4c3f1811f026e0cf445341419912018c67940dd828203744c5875309ea0a5c0a8c301128a21ac05f809102a10a5e0ea80d393160f8427a8301128a034c3698254841f262c107809110d5050605380dd81ba0df40a0817709fe04b4447414189fe17dc6a740a789ea0c044a2886b056a029c1a38688826f32140318cee81bb119c2488083024604dc0a080dd052e0df402083b117de05dc253845f18490a5e613885d1ab9037621680dc826f020c233837d093e188424585eb1aaa117421a8137052e39b4390449f8bee384c4e18d5c89231244098808300ca31ca248c4670106056c0328c928917165c29543bd877a017a233c083089b02940348cda888f165c44b43ff80ca01a46284297858a05dc709417f88fa19520adc5930a55025602e80e08107020c0bf8447012a0a5c2f7809701c2016e2778e990bde15c42b4805b07fe056c284429782fe111c14b8083024604cc1be80dd17ee275443f82ba80b3036402c43ff89de3a642b085710ad2164402d86b70a1103761be83ae812b03741e88e9909d6025206ec3ff01ba025436144478106111c039c4ef06ea3a641eb87e3071a101c2b08541139e01ca223c29702fe0df40348cd113aa34a40bb84a7008d109e6e284a71b8d0aee62284a7188d0a5e041817f052e0aea1d7c0eb08c90a5e1be8061026604b427f814108ca0a5a15dc083026213fc2d3429797f6129c5fc417f810601940bf81bb06fa0a5c0bb84a7023e025c43f8cbc852f31b41d0874a83770ac40dd84ef1d320fb4024874b18bd06ee3a58c6882ff0194041837d028205fc2538757025a31aa0a0c47d056205020bfc75718d904ce1d88040819b13bc2f5838d01c20dd43f18e99089a0f0c203408382460334099817f016a020c099859306fa26040dd80cc84d709ac115417f82660aec0bf80cd00c20a5a15dc0cd00d201940528c4c82ff04cc15d812300360ebc59583fd09a205fc213804c82ff2cac268817e875f04cc066837d0b26260431c847700d210b42858432837701a4216850b0a01020e1fe8b2b003e158403086fd01061fc2099c133019a111c09681bb06fa260431f83af187106ee096837d130206ea223c37d026626040668447102a220a223c12d195d04ce09980650eae3192099c0cd0b2204cc1d7863f18760ac413f828f17e50ebe1be806108c904ce0348cdf0266346a066c3af0b26033214bc015052d036e06d808511ed0aee1fd82ba884f10943f840cd875e03342c885f71c9d03361d780cd06ea160c45f433d873a111c18dc69b07d50a7627780b50a120f4c2b0833c8187160c277829d1d321f8c1ce83fb01850a762448888819b13bc066842707a60f841eb87e31d32160c02d848b0129016e2c1857d08ce199422386150636016c34c829d06da0b8c3e6448b8a8222ea213c4ef084e0dd2226c58309160fac2af86970186190434244278fc6160c2c8841907d61a2c342855f13ad0f0e24886e9088d033627785830b22033428483d31d32151c19ec6b706b60cf435d40cd8b2213bc1e183d31d321f8c1ff80cd0ad20faa066c0cd093e01ca1e1c4ef1d321f8c20385610dd2150403943af86fa26041bc83af112e0f0c72685731c9d0f0e295837d112e26041e143e380360dda1e1c0691a4e15cc69443af86f20df408f83af00d2345c1e18cad08ca18fc61b43c386f20ebc1be8981046608140e043af86fa2604295887706fa260429580691a4e315c148898686f3229c08f80968667160c395427d8092362a13bc7571a8d07e6159874a8273027c0ff85950b22164c13b81391bc216a46ec413983fe027c2c8859304ee04e42c881f90eae353a0fcc5910b2609f40ff893f08fa07e213ec27d1bd50afe4e9844a84ef027c2ca81ff04ee0afc3ab8d44857f07fc04f82770bee07fc2c985911bd60fbc216859507c62c2c60c83af057d09f64ea8d4684ef16442c98dcd1baa04346c54139827237520f8c9af0d8e0b0209ccdcd13fa374207bc481167503ce3758dfc813f07fc079809f02720b2c07b41b988a209d209cc09f027207fc0f880f3037209f415f81fe837311f4365845d037107c607981ff13fa0de209cc09f027216840ff41578f060bbc2d6414784260f540ab83bf056e162c27e85b88273027c07981ff0db603de0358781198d027e07b809f01e607fc1658426813f09dc07b80f303fe027c09c8637052210c40a341398bda07fc09c83d91b9a0fbc1e6893f07861ce204fc0f3099607fc2f6809f03e20f6419981ff07b201ac2bd83cd149a1ce2199c24f06160f540fa87e713262fb204fc4cb013d) (ReplayFast.packedGroup 6 0x164c10581ef067e16340a182c105c20b521b4c0990b1a019c03588a0813302641a8c3c7069b02dc27541118b220442132c59104c90cce03088fa865f164c45a42f780320da20ecc56103b101de1b38076828b14e40a24117895a045a166c5ed05ed051e2ca8146858f019c25d42718b2a106a002c00504e100d60db8034817b0b3405e42b5856609fc1478d6a839702641e384eb0b26007c07481cb00eb17a415a82e9091201d20e5c43d05fe072c6cd8e091c0e0acc139c7f51aa5072e0e5887f1b5d072e21e82ff01d20dfc0e582c7091201d426f827308ca25dc193c067194d09ce00a816f04e50b1e0748593003e0eac1d487e908020eec02684df08921484139c3af02a5072e21e82ff1c7e0acc13f828f1acd026604c83c709d6164c1e380e9039609662f682c6839701ac66e8cfb037f3444159827f051e332a04cc3c7013213aa0a5c5930295061e3f4859304ca072c1e1840481331df4010859306fe03a4265800d0286061409e8477091e051c12c83270ca602640358d070c56341204cc099030b03a4265877d0042164c0c2409981d2132c01083c702860dfc006877d0b2604f4247814704b20ee4193859d04e610741f4841f0b16199c2dc818703ea10e404c41858afe17a413988b502960dfc074800d04b2123c27484e6813306fc0de8285046218740c280990029061e010837f01d2003446e81a3002a061c0b6803b0eb61fba12cc04d04b20052193c3b90b3a107423585bf049a0d34108893700750b1e132812684e719ac163821104e50ad607484df08d10966074855f02de137c0d142218bee38820c0c067192d05de1588da48177141c05bc0e9017501e62328bf2806b00d405b805b00f205dc0368139096e05620bbc0b700b604c6157806d027239fc4a240fb818e35ba05bc035023e002c02d80b702ee03ec29f874b1af503ee15889d50e8635e205bc035023e002c00182b500b601e40bb80b71cb603a409c8d7b051e1f9c0fd8c4100ca32e42a880d90ec61b5a05bc05b056202dc3a58130816f00d405b82b100b601e415a80fb01d204e43a58d3900ca04a40c08c67075a12c207dc74b1aed02de02d80350016047c26a845f05621d2c6b6407980c200d2021c2b1074100d603c8035128a090405d805b01f6010c05b891110fe311205bc94504821d5c1e4891108b62fe2021c0bb00b602dc4a282410246016c3368411122229e453a804281f721ac11880bb0bce152c1104079806a21ac11882b5060202ec4a2805b0106096401c807901f6255c19781c081f702ec3ab80fb07920f2c08040fb8c1235c203cc0bb04b211c443582310cda01e46bb88911cb101e60918327051e10443b2877708ca045407d849f00f22a82193c92d1af109661808945010621ac11880bb04430964110431d87de0d4212cc58b0bce0f6439c85cd08a20c72110c86b0462048c336822104b2255c6bb4321867a02b406a42598eae162c2f3886b0462048c3368af915ea0964021865d08a21e2c0e042598b160ccc6bd42219c8a35b45ca8b91093d06d621482210fbd020e15b8373017e119a03ac593091e0c9a02cc00f002e105c02c83da806b00d403a805b02720ad403685ef01b6020c5fa837f13aa3104253842e81b7111c3c4408386fe119403281b513aa32e42538891196d00d602d8139056a020c03a8507013a2eb45d480db187a07ec1d8878900ca2c2c01a80330ab20e1c20685310952143478782591221036e00b8065196a119406c8551001e16046bb88531b7a036c4ea82af0442396c3a180570cc63964172832080eb016c09c806d00ea016c04182b509c20dec00f800d06f6135405b82ff0a7e142205bc63f187901d615a808300b604e4294837b0b260adc1df863906e613541fc8039115601d465a8e5908e235dc14888b080eb17bc05b849300ea137428f83808a5335b4722837f0e960ac422f8891125114264b082310e8606f40fd8c3e8107020c283c05b09d701b409c41318c7e2fd2041c05b0272020c09887571a71020e02d82b50106138400f8593028210444a844e18c7e30d2041c2b5002e016c09c80a509c201940418cab08b6164c4a844e186e636d2041c08319550ad6275805b056a04e420780e9023e002c2708ce3128a05dc120893b1a5113ae02d82b50272103c27080e9023e002c0358d7702ee275472d44e180c2103a199c47d056239dc31782ef0666155a25ccccd03762f5a207c4b9081e016c15a813909c221ac05d823119a23b444ea8d2708f234a2270c05b056a04e41e4878108de21ac11884790bee335225cc40f00b60ad409c866d15922b3405d8d1f093e333a207c06b00b60ad409c840f096f0a3c248449f88ba010a207c05b056a04e420780bb1aed103e02d82b5027221ac3b18291050a19b457c8af509c2010c22883db134235ea021c38b071210cc21a85290a0e128c2078042892312dc0e04467926e149a05dc0bb1471117e0bb8e48888f11dc2b7442f912230fa093c49300fe049c225857103962a02216cc4b037633321d7c2ef1cdd0cf62c8885a856b01a402d806d0c150a7611b803a852f0fcc122835083770dec7384151875a00ca0a0c37b09a904de3c08cac824b01b4034898881070dec26a8cb680b7020c04b805b023e017445340dd91723202069c541073a101a066c5ef0129020e02d80dd0106))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc04c85f71a1502660a1805280ff058409080f30132164c015838d02ca07a40b485ed030e099403f844b09ae36fc26384511cd2247413d860282d300ac6e04165934203ca0b0c121013200ac6e14121926a03ce02981430b1a00ac14d80631941034e009823b121502ae1bd8c051ce231e204cc0b7005601a40ff406f87ea0ee42ce405380de014c04c8cdb0c0a33ec2cd82ff1a0a000c0158cff012e341c00089bb05de0bd4675846b12aa13c418a81548133014c0378099015603cc17f8ce70562034c0b2891281e73374000836881a7000c04b8ce8815700ac67040998c0a0264029806f05fe02ac688859b05fe000420240ab856602ac489827f050611dc14882f501a6166c08e8cec81a7000c00083a907560ba43f483fb0bd2092c1848cf48157000c04b80011a26166c4aa83f507f60d8c2f482e08133014c03782ff0056348c159827f051e333a029c06f0132014c05580d305fe0e7a069c0d305fe3692069c0d31b3600040b440d38006025c6d340ab80a600ac6cf40538c0a000c05582ff0002034c0298e090b3625541fa83fb00d20d8c0c28dd480a70dec1598069122626ec23b82ef00c6014c6e58c91045a25ac2a940538d4e025c2cd835303c20b443f4805307da0fec29186fb049602a405084490f8a13c432140d3812e382c2cd895507ea0fec0348363030a375a055c02b01a600ac17f8e1b0566000c0b08e1d00d2244c09c8477030a04f204cc06f05fe02ac079809905fe39a415880030002105c1bb806318fd0266015809881e724d4055c06f015603cc09082ff1b6205ac0bc82410df60fb43eb8e991b1a131c4674179845608c428c81c082d7000c04b8db2824301bc00180f301560bfc000859b024205a44aa83f507f60d8c2f4816b0b36000436841698b3603b623580ed12a9048603780f30b36000c055800108d6255418a83f5083a000c04b840c81e702ac0158dab0056166c037800102d102ae03782ff0006000401580f305860484055806300d2329c6f080ef09e204742448b3f089102ae15981790d4e0a0c177822d045e090413386fb04aa02ac1a2834711e106fe0348de282f3000c04b82b482430f0c71a40f380de000c000859b02f206fc20d812108d6255418a83f501e610762788553083a053a079c0030002166c4aa83f507f60d8c2f4806905fe03ca20dc59b00060004034895507ea0fec1b185e9083613c42a981a3083b149404683ea883700043758dfe86c704f4244843f06c601320dfc06f02f2166c17f802b037e048400081a71af504864dd835305de07d409041bf8b3600ac00081a71af905e6001809702c301a405b813880bf165c2f684db00bd01be0b0806f02f206fc139ccfb0c0a336a0dfc1bf04e624d4034833284e7091449a8272873f26846d2427383be0ac402f8da4837f031c6cd805f1c120acc0348dcb023a07944a685e904e6381a0bcc0c702c201bc0bc8749003606fc02f863f0bee2f9a0dfccdd00be06fa0bcc16100de05e41cf8748882f091473481db056214f21cfc55307ae13c474c839f139e11220bcc749003605e420b80691b19105e12281db03f601a45ff4179926a105c02fc597092617b403f8179089613941e883a31502017a20bc0690ada12bc13f440f823a07944a643698b360da2206c0691b3110160d38cd482c301bc0638160857f01a46eb416180421d22037c02b02c201bc0748139057e01a467042bf80d2342c67f86f9199d034e49a8e0280df00ac03782bf00561014670840502c2034a202c02b00de05841bd84051a160abc4248b6117c110160158063126a3282037c161005601bc1f4ccff059b380c0fbc9351b3d01be0b0802b00de3384069c02b01a60b3400d8dab0dc63012069c02b1b56026629f8e6880df01c40b080d3005602646858acd15923494157827f0506077417a82f300de07dc16740998056034c0b08099078624d471a43c3856639a413f831b851e358a15fcc9500c633fa0b4c1a71a71058615f8021145a04e4069802b05b2047c010859b00560dec0b482d107da01a46928ccf0b120a3c2f681611a45034e1e183e909de101408f8e990fd60dd445380d3063600a2202c09707d30f0c05b812502710f0e06183c307d200ac074813900d21006685803519fd0fe66cf80351b550fa61e1811f0b3620ba1e1c02b01860afc1f480b707850fa6685840f19fd0f0e06183bf80d204e21d3cd9f081e36aa15fc37b074d09661498e06824f354c1488d668177125414d40998b2e0962015c02b092617b4036806b0176336407482be8057019c05d806b005602646738c4d0476136205dc605013100ae04c80bb00560994093402b8b2601ac09385e9013200ac6828d070562031c4898477057d0e86158891e805702640158ce919ce1a9c158863102cb21240b2402b813207541e3837b055e01b4424827f00ce00ac14780e917ae006c36a8c4a824f164c09341878bda124c00381870755059623b863917b1049e093809902ca01ac6738ce505621fd4662416582ca049e04c81d5078e01b4015812701d20b32093c5ed000e049a14fc27f00ce0a7a0b2c099055e02640b28e69074105960b28098875f25244ba43a19a5611cc6824369834e331202ac5ed00aa1622170c6eb1a5909c623b86f30e6507be05b849a813302641b481438042038c17f802104e2) (ReplayFast.packedGroup 6 0x240a132ce21021a385a12bc2c3049611fc08483cb1c390426159838d093a1a9c4dd89c705de0422125c3cb1c35083e7108e051ba212ac4ca40a7841e029a110cda11b4a27f46cf41f182fe37520f4c0631935070e0bf8da4835b03a4066813882fb016c5918e0482df336c0248d04804f009c227413d99361194682411399f6119464841079b3e336c639801706ed03de48c8d8a81bf0ec458340cb9a6639b46d14083819600d4040838d0bee020c3c08d890792114c3c081fb099e21240ed82ad055e0aac385894116760a2c13d82570cfa185c29984870e5e1bc40e18113035a00ba041c3c701061e045fd40cb8196164c040802b06f6037c00f83c911be162c760806b1a26344407b8cdc81bf032c06f85930102254422e8d691ad62cec2408d3481bf032c0a08127078e01b424881388197032c04080cf0042072c2c983c700da1b4409c8951050a114403580df027a00842c9806718b631640838c5c81bf164c0b7830b049e07d4108820d13c206f411880de82df00842c985c119ad041e3538353099e151433b85b31255032e067802103960504354806b19a5020604080310056356421889f71c3d02060158031044200ac01883c71c0a13ac2cd806b1a02093c4b486a90552388c0408e2103e627840c0408184e2244a018c0310c7e00c41e3808300562fdc147827f055e301a018c3c70056020406384eb00d6276c0f4824b03e236b40338ca31aca043c2c983c70056211471c858b0cba0a9423c832f08ea11dc11883b7075a041c0b7803102fa053c06587e084b327dc6b2424b80563594147805f04fd07c6015886b028208c44968e3881030f1c041808109d507a61e38083005630b4010859b078e020c01581a717ed075e1478d64810301ac0408187802a0d52040c3550042166c0d380210b3600ac668830b049e26bc4f0820d0076037c0408a8c829728cc02a40998dca36aa02ac0550106006c04c814b1aae061c70d85970175061e0418d5708ba1b946cf414b8106015404c814b030e18e423b8647082210ca0c3c7571af5052e01a82b10c721d2c23b89131af902660158e171aee1be46de40558132020c02a86870036166c0a5801b0396061c6bd40558d0e188402a41c9839635ea05dc45d12a10266041802b028e38c2041c099010602ea0c2c7811abd02ee00d837b018e1b543c080670b4631ba04cc01b06f6031c373801b06f6031c36a8083013200ac0c0802b00ce31a466082b7051e1f9c1f6828104fe075c2ed867516f502ae1ac8e208107031c00d837b0dce026405580bb018e01ac01a89450602006c1bd86d5010605ce0338c508177031c00d837b0272004405d86e1058d0346042822e8133031c04c801b06f61b54006801100ce06146484099813202ac0b981c90b360fc404f80c70db603420f0c45d1ab907260e4801b06f60fc406386d500ce1e0463041cb8b36069a0e4c0c700d6019c2cd801b071a069c462842c830f18e40c5863d00e905ce015809907e2006c1bd80c70daa060400d837b0056031c36a859b034e23520b8c06718c5034600d80d0813305c40b9873d030e02643c08d52830f05cc39e811f06e6019c0c2c75718c505ce08f801b06f605cc36a86ce82e7006c1bd811f02e21b54012800d02e61e04035840a82e715f40d388e681a311ac06889370fb20c540b9417182e2047c1b9802b0e7a019c65141718056006c1bd811f0daa05a6035806718ad05963388882819f166c32240ab819e0294063806d004a0194055414b92a211746ab4121834e35da067c06d0056031c00d837b0daa019465a409986f6031c370405f8a5e0e646d64055819e00ae015801f06f6017c2cb805480ff0d8438d405f80fe026402f86050056052c6e0801f06f6031c38d806718fd017e04c807f0b2604843028da51b8201b46cb805f1b92224469f409980fe00ac04c86db00560dec00f814b1c6a031c38d8326829700ac00f8164813301fc015813d0e06382203fc5f700fe00ac09080990db636ac00f837b018e1c6c0338c748133048403f802b0b26052c15489691b560d340e5407f8bee00ac09081690db60b0c015801f0b261634417807f0b26163441782b304fe0a140bc83e502e2026448789b682e30acc036806702e2318c3fa8ca482f3004c44641718b2600ac02f8c8302d7004c15041698566052e13f816902d604840a5416b8b2600ac00f824f03e225a20a5c1cb029505a601586a90ab6049a0b2c52b07fa2cac05984d109ca15f408e87f1053610941f541618eae34d20a5c31b1c05050e159827f02e23a5209ec59b1189049e093828f04b104860ad802a81331a9c71b407f93d2148c1d540758626052a02fc0e90056007c03a405388c6220a015c02b00be014c090813d19b202643028cec80a7048404c805305ea01fc6738e7719b901fe17a89bb0c0a3442029c1210132014c03f8d131a5e0ac434a806518b904860158069027a026402f81211b2e24d46f0412180d204f404c812113423632090c069027a01fc04c8053126a048209ec02b00a613c42a980e903ca1f5c3f1829b07f610540d14121818608ec079c0631905017e1bd805e818708ac116833907ee072203fc02b018613bc04b83751d321fac08f88a707d60e7428e8028805701fc01580f31a4617b467082ff0926014c063813d1a1616344cd40f38056)) (q (ReplayFast.packedGroup 6 0x366c3728e0881e33a6426380c3086a17dc0ae817b03c1030e2828d52809b056c02681c31a01013609e815b056e03c41fd83f5056a2bbc06180c702de131c271804d02e605ee2cb865f145d05be1e98a11034503c60ad83d11d32131c276816f0186165c21b847701e20e8a0b9c15d086905be2e28d5e827b061c306846b0492093436d811b81de080c0ec803b09fa041e1dd8103842216fa07fce05126a3682061c0c303d23412061c0c313720bfa066c06318c1030e4dc8cda812314ec27b408d807a35547078e0d018602344d9803d1c02383c0308d5507a63a643f184070abe15842a4846d029e0554146809105de0bf4115896104aa0ac4736836d1c260e4c708408d807a355470789b3007a3554707845d00c20f4c74c87e3080e157c2b085410a9211b40a7828d01220234115874903ce10cc6ce811b01fe040a061c03d018638043028d9c8187383c70a82cb1c2636743c38916812b11746a9408f8a3613da02ec45d0dbd01661c68130807b016401e8351007a016402e85ef01c2023c0668e030bee164470d408f811e033416c81ac811f047c1bf8b23031a0bbc0668d9f1376386a02ec059007a025c02e8e03011e07dc67f408f80b2025c1bf80b70bde030c23280db1841017605b809702721aa416c403d80b200f4074805d078e13aa02ec059007a0174074808f077e33fa047c08f01d202542f6816f00d20602047c3ed020e09c202ec059007a047c022808f022604f408383ed00ba02542f4844507a6010458583ad041e0c340c48422827b016407481391b3e2394701411382fa0c3c705408f81d221d406180950bd2111404783d308c6189a083ce99088a0252061c8ef027100f6061803d00b201ac1f780c9098e24fc0d9816e818700f4089813d02f6030c03883e900b20e34098810700d2362c49a8dca820f33ec67588e5020d030e02c838d01860b340b9417b807a05ea061c131056e030a09ec03d00b20dfc09e890102f707c40f9817b19fd07ce02c838d02622c2c5ee8069181907c61f683f304e20f4424b8bdc827b00f409e417b81be308209ec059071a04f406e8131192904f602c838d02f6018c0988cfe822700f402c838d1c3a341c09882be807b00f4089809d00b20dfc0f8846500ce24fc6398c9109060abc14f8441027907c61f78059161624fc5f78c01090627dc6138441184900f602c837f003a003408983c703e211940368139049e00f41d741f1849e0fbc1e3801500da2c2c49f81391802120c4f081f3184d044e02c837f008a07c40898d571c32380c4368d9e8227027402083b1041e044c18782af020e368c0298d32841f30941898bef10da30720f8c0450be60dfc0f8830f0bee0abc2538da483e3382c1848d9b02123822089c1131c0e014c6a9403f8d4e0ac4520827f03be18b4121803e830309f46ea403d831a0bf4127822b06da09bc01e81ea82fb382c1578da6829303a42788510826303a427887d70fc6101c2a084e6811f32640328dd2808b16540224059811e04c40a480611c2e0fbc1258d011b4205f470282af09d60fbc03085650fea387c585827f0302308c142805882fb093c1ea82568293023c03081311c2e099403683328263023c03081310292268c0478061023e0b2c68083f303862c2c1c88c23075a0f5410982ed15222c9a0a4c061023e002c0be8e23066634cc0a485e5012905261a485128263018471081310292388a098c06100b63684107875309ea262c180894515ae08fa047c08f026234040f8824b80d6385a0f8cd0107e62c2c61181c306ee368400c82e88387018c64b4131811e04c40e182710b56092c66d8b1f08ba33220e1c0a706fa070c05280f7163e116c6e984bd0b3207c20e1c0a7058104c6047813104e216ac0e1824b80d6367a0e1ccff08b2341a0b9c17319fd04c604781c30262092c2d54131826216aa0e1c08f03860a9c1be8cdb1b360a4418783f3048a11dc15485db0d4a164414b857f0ca10a9e04782a68583336c0348d8a81bb0ffc06e42a799b60c4c00c837705fd092e1be83ed07e63a642638e73094e340a098c3ed07e63a6468284c70e2d023e047824b05820a9c70b8265059604c470242c180b61aa4702424b811e092a153c08f1b41095e5858c228497388c6d0814905c238820a4cda10213120c48b40c987de2dea047c08f0292029409c80c9079625141208301031a3b5470140c9811e0524052813908fe1cfc08483cb08fe386444585910cba03247018229855e0a9a064c24f0e5a07cc11482750192145427b410988fe095c125801d049e16ac1f683ef136a38740cb810908060b020a4c08f02920b441658d9f1b3601b409c89450b22090418e860911a108de11b822a85a3023c0a48d9f1b4e0fbc2678e73072a368c23b85910bca197408885d30efe129a110c5df0c910526110808f863611fc1be8605011e0b2c39f8308811f0c6c052838d093a023c05380f709563752047c08f05a2052218dc4ff1a650c4e0998c0085231cfc1484309894e381a128c48313b908fe319834e811f0b0c250847f05060bbc117824104a2077c3508e09011e382a061c0c3106e08fc117835f06050bfe0318c7285d324d470242e18596268a114c24f03e60be4114815285a30fb42d542b786b60d9c12a8948856b341c0318c9c855b24744e682008523129c6d1427187de) (ReplayFast.packedGroup 6 0x11dc227844b072213c422880bf051e045433f87e7038209fc07c832905e20974164802d14f21892051c0b70142037c62140a18bd2103a03ac06b002a01d405080df1879028606f83f30b563012044c2210c9901d602a801502660df42f9807507e60aec0248c0680eb0df4253875702fe2fea02ac07500aa0054044887f0b9e2f92044cd211122333a03ac06b10fe015403a8c3e80b30ec45e940558042005402c887f002a04cc02a407581be005202acc4509fe2fe201cc007012d00ce0528ce0805f0ec46214021802a1d5c0108cc701be2fb2010c06900da2f5c0998cce802b011400a838500d60054059802f0ace0082013c5e9004e2372010c075002a00bc01087571ade0df42538a4480430084728402f802a00bc034813104ed00be03a8015005e005403a81a50066393410286911c9a35bc01c847108c6267a019c015025a13fc6b8402f90fe3952010c4ff1ae9005603a8015005e00842cd80330b16015415185e50cba0b4c197859d0a860eb4106838903720ae202ac0210396020c6674033819e00840e58cd2805f00842cd837b0396033c01780ed0066129c66940338042072c66a402f8042072c66b401580d601d400a803300aa0224067802103960dec01784a71af100be01081cb15ea00bc0e4408980d600840e58d7c80ab01540358021014d00ce010859b0056048200ac075028e00cc06381470042166c235895504921d2412680b9014203b400a80cd0146208c151808901ba00ea051c02b00d237e2050c02b00c6330406680691bf500ce03a80c4805f00842cd86a706a61b440fa8287051600bc1f680a302a21672017c5db0bae02a4050824703360f9c01780330dda0c92062c0210b3603140768021018e1d2406781cb06f6005406680ef094e35340528d3c81df00ac19d40c5818a00840e58c6f019a01a46a840c58042031c062874881bb08f40ce822c819b11ac124824d0b36008408d895481970c641b540b5834e3342053c1cb17e9022e27a898b1132054a03ac04500ea047c0058b23011602d405380b7019502d6045800b023e1c8c05a85951d81032e391828f107902d60308204814f346c66681f919bd022e001835480eb0114053808b00ea11ac124824d00421d242cd8955002a154405a803b03b2269408340c380c6232a045c0a70116030c067814119a5030e01081ca8117029c02a802106f601a4235800d0272005443583010116053427c8152814f030c04b80a7019613fc68b80691bcd032e053883d1999030e3ab8d6d00d6333205fc0db17e902ce3ab8d6c81570074022824f045e08ac177823104a60a0a048c847012102760cf89b4812b13cc3c1408181b2003c02b406f89061f2c094405d84260cf41e08542808b00f402e802b008a01bc67e802b016e04fa037c05d005600f402280b71b9a1aa4700805b01650176022806f00ba052c02d8081018e0f8c05380dc80eb01d431c84b3032a062a040c3fd12e2030c702406f80ba01140378081028205741e4406f812a0174022806f013a05040558d571c0638640638293031e0e9a055c05b018e01a40538dca80df05040ae806f1842355c0a08e19052623346cf406f80de11ac306824d0492061c05a85510776076401d8a9102050276200805b19f5025602e80450282164c36d809502ba007c4a84095812a016c702404d817e0a32022c04d008a027401e802b19fa00f4015813e813b00f4026802b1c2a01146e682f5013a0334700409d807a00ac70a82f505060aa44b485991c260acc6ce4045807a013401580ef009a03a404e803d005635541bf84651926011470080ab005607940a4811d1c26253415885e9019502ae0338e0c813b00f4026802b013a02aa077ccfd011a01ac70640b380da383204ec03d009a00ac70a80b31c0202746e682f5019b2c5c6ce409d813a00ac01e8c1f1aaa2d7c5ad81231b3a0abc0878b1703ba09fc17981fd020a25940ef82cf0a6a3c340c940cb8fea3842059c03d009a00ac02280ab99fa01ac706813f011b00ac098404d809a02342268994809b0174055804d1a8602cc06381bb01b902ce6e8814b07fa143c1d283ad10ad02ae046804d015604e4034806d19fd02ae046804d02160234226804d00ba03dc6a180210c1a0d541fd801513660f4c1f0874508ee1302046c05d009a02342698139012a01b42e28d56812b020470b408d803e0ff4059814502690136026805d011a02ac04a8d01018e06ec0e14095809a017404680ab0296051c06580ef079e0252065c4ff019a3322055c14b07fa2cac4b880b30916131c27683bd09f611dc21b80ab1c090236026805d1c46357c063845d0376220c64e405d807a383c6aa805d0f02383202ec03d1c1e13fc6aa404d809a017404080cb01e2133c04680810d9a05ca046c08d0f0234cc4f68d5c81e3061404040cb81021b6c03586c8811b366c4dc8e0880bb013401e8d550f02383a026c123007a02340268e1716ce2d8c6ab8e1d1842031c22e805d1c06032c0388433086a0e2426484cd07660ed42ae86f50dba1c7449a89a1090d032e64a801500c61bf467f405d9aae017470b404d827a056c02680ff1a01013602680ef027a056c2b482b70d3a1584577811301e202541f6817b02ba00e4238816f086a09cc12289350446032a0b7ce07024e219204ac095061e0abc0bb4095812a))) (q (q (ReplayFast.packedGroup 6 0x204017802b00f632e42ba8e5a810300a42a6802f0b260dec014858f1d821e040338593005605a4660801f07b21ccc1c583ad08a2035c1d483a1197d01ee017837b116600a202cc33f0a6d00fe2c78321039d00be066802f007e32ac02c837f00f62bec2fb8e4880f7392c01485e919560f744418451070e0eb406b8e4905623c2448981ff08ee03a4225403f807e00bc040403f80f600bc05b8067007d01ee017807b0103019c09b407b805e00a403385e919661ce40368451190a10c40748cb10742112a02cc5751c8900fe0368c84805f00a42c7807b005e016401f801100a6012c01180630bee348a01fc06503fe02dc01f4059805217dc0408cb910ae012c02c4081996a028c65c402f80f600bc0ff806519760bd458b8c78805f00a403d858f005e00440258a1b0c0a3702017c07b0246020c017803f8512220c22e8c3c805f00a42f981b70bd203a4051825b01b6020401f802e81072a745508bd30762264c06f878916160e24204850d0dba14c4230855c810332e41448c4080f71e04033807b005217dc2188cbe80f700a42c785e900f6173c0368bcf002210c450d8c8c80f70f6407483ef079a01de0c1893e8047008c11a807b039d008e01182390105008e01181d280a7086414c402983aa00a40298081002608ec14d8371045615f403b4081811600a402980811106018c0ad846e81031d7c280405380a60204067c6051a7102060408029002600ac150873900d6142a045c053005200ac3028d3a8103014c040808b019e35e2045c0670c1231aa040c0290056014c0404029819a163402980290c0a34da014c02900a6181469e4029811604b404580d101ba08c4070837d00a62bec01480ef8bee3602070c05301de0f5c1e883d307da131c07083dd18dd03be02982011b06028c076c5f71b11037610a8011045608b4506819903a50346045805301ba0f5c1e883d307da131c07080d106ea0f7463440e18d22247430282ef07220e5411784a30cee090429981df05620aac13d84850cb217fa06ec08b01ba014c014813317ed037602981a501a21a4410082ad0c0a08c4263822b045a19ec74c87e30b92090417783eb07da184436281df03b619e428185690a4a0e441ca82b103ea14cc2518413039a1c34130833081a304cc5fe408b8116014c63580a780ce35e2045c08b014e047c2c086e100a603446338063199d034602988e6814f029c0298609019f116c4418c66814f022c0088053019e35dc633806500c6029a067c01100a6266c0338c5e8187266c69c40bf8b9e2f32045c053017e022c633828917e9022e2e7808a817f35b4054c06718c9022e0338bcc810323546bb40778a56095451a807680a7033402980810056022c0ad80a90aea018c69340a989fe32f2045c053025e020401580530526056c0458063132d022e0158c57018e118c51e80c301163302040c08109fe014a040c0a90102393465e805306fa04cc3028c4500c6019424686e11a4d020602980a30b1a02040678443017e01942fb8dfc819f17dc66140bf8b1a0df407484f1023a023402687e30dc2252403a821b0b6e16e433483c4809b02342788553009a1f5a054c463015202e405f40a988c6014c01480b9052602a2014c0a30bde13bc1ba87e30832130c1c08028817f220c65640ab8bde13bc05540a9910602a2055c3750fc61064261802906f21a14320838080a7033405580bf00a639642ba8cb680a7014c05f886d18f102fe4fb80ab00ce1e0465e40ab815602fc0678695055e36fa067c8d3015702fc0678cb70056391c059828900c630fc0558d20819f02fc3fa82af00a631e205fc0cf017e18140368d94819f0a4c44d80cf017e019c0368c8a819f0a4c13f82af0172019c0158c76817f02fc066c23b00261a5444d827b166a1f7205fc02b017e27dc0338cae817f02e405f40c58eb2073205fc0e906fe01ac0338c590dc2173c5ea40bd8afe0a6a05cc29308c61fd43008851017a03e205ac26904a902ce032806703fd02ae00888f8815328f465940a783fe23e4667404b843a0c8402540a580c21f4a039c5e900e6113a051c37f0875028609282c703fd023e1a58155029a1ac4047407580ea08aa045c3010115020e0d580d0810308d410b83348047008c1154075845e08d417e803a80e717940884017802e020202ec1b7010500c60db803080ab064400a4037804a3812016c1b700290096055801480430be43ae40199b4200ac6ce4015802a00f40128021003200b42cc805d04d900b600a8025005a008400c8595034e335c66a8109198900b601680b70b2a005401b8139004200b42f7837f0032038436a8124806f0054039802d804a008400a802d006e00642ca80b4806f006402a8599034e00da02ac757199e27f466a402d805a13fc3b08cc4806f333c1e58cc4804b008400a8019004a07541f9859503160f54154803704821b4414185d9050e0a2c17786c50bb608b41968231037a098c312402d8eae3342010c055005a008400a80750b9e02dc5f48a5b14be07545eb828f0cfe1f9c13f81c105e60bc412e82c90c4901d62e78be30f022f5a02ac05500ea17a401080e9005a005405080db17c101d6016801500ea2f8468f885d199d01d63ab813317ad00b6035805500ea008400a802d0145013e32e85e90c2a09d4027402d87e607542f480e912e6) (ReplayFast.packedGroup 6 0xbc718804702ca3282017c02f006638ca023c02f0a9a38ca019c0471c6e00ac7138033009638d40848daa808f131465080b700ca07fa017c0471c6216346b1802f1c6e02dc02c40479ac6018402b8e270e6e10842ba82f7008d015e2c682c500ae00ac7188061037630ac05e8e031ac601a47198295005602fc7184069805638c46b1845d0bca026471a40578b0600ac7188ca100c6005400f80bb1ac500ce01987371c6100ce0168c2b1c0600cc02b8e371c6617a42c780db01d207fc059851301a63282019ce03185602c4019405993ce07fa02bcc2b10a2358a023c00f1941010e034801480670a24650402f8056389c0178285052a380c4288051185500be2318a3c8053118c463400980121192007c00f001a00262c0829b0012011c1bd8021805a005e01e8e008013008400b866300520d742c385850112005c010800f0cc6002416f82dd00ae16042c282790b6d005e2fb808506fe011c161837b093a0084017808f1c260abc3bc8059002e115c3ba402f86fe0dec1be8e4f1cb60abc017806b1a5100861bf804706f6008424e82c301a200cc2fb80850086393c157802e80870dfc1bd837d011e395c72482af099e1dec02180911cd5023e23f82af0ef102161bf837d1b8e37043c08d3e80670dfc010804705860dec24e80330ef20dec1be8059010a023c23e8db500d6337a047c37f1342338a042c37f06f60df424184811c8a01ac68b405986fe0df402c80851a5201ac72d408586f60df423f8d1b00d6392202cc37d19ce01ac6e0403386fa0ac429f82af00d6339a010c045006600841bf80470012161c1bd8585006a016406c8e6b0182065c15e893d0645016601080ff006a00cc010837f0b0e0dec2c2800f04be01640428237007502161bf800b0b0e0df42c2816d029a053c18b809b0a2e13dc0d885390ca101661bf858706f6161412f803500660084005837d05fa023a019c02100660dfc004858706f6161406c8357018203e40d083228043011c004800f008600cc0108059045a09ac05a883a80b30dfc005858706f61614133822500760cfc1a2834700b1010e0078085047a010c116403386fa161404f837f06fa01a403680331211016602c865102aa12d441840ff845e252411583370539005e17282e3002d03e6004833f06820302023c5810b0a0f7c0124015808e005414d80450eae332a023c0150b161634023401598a600540338d0a812f02a403a4015802a3434665845d002a1aca037c22d060e03f40e6401580de025c68880151a2633b417a89bb19b901be046806e80ef21fc022406f80ee15fc2c1802b1a12025c68880f91a1e01bc5ef8851199501be66e89770566011410e806e81f317a403bc49919da03a4685802b1a1201dc685802b0192342204bc02d0146011200ac097002a16542c6882e812f00a40158d09012e047c66e80f909de3a641f6804901be344207cc09701d200a424d40978052025c0f740b5867202d2072c01304762c3c1b580e50dad038601c80e080ab082425681170022074402a82db049e07aa07bc083008903ce0168e0a80ff0c44078403986fa00e403f80aa81c3038402240f1810e0bec0d440e1806a00b206fc37f0b220e6a06bc0011b56082c2ca81c7180a0ec41858b0719c1034601a8044819b377c1008de2818700b402240a9931613d43a98301128a21ac18a890680bb36a469a802b1b5a1e046d58593010614ac6cd8cdd00c6163439a402d80ba020c165802c8107020c02e81b70152030c39c8576818700ac22888df07b60e4c32e858b05c60db416a40bf88ba23346d54083810615dc054c37d00ba129c39181b7024d022e3c08d608107017404183d901161d946b0408b9c521104715873908c63582041c1b7078e01b409c83d90e7203241c38451098e0eb404180d711bd020e2f68a7280f309040ab405d810606dc012807900ba15da03cc1b7004a1c0c0db8025010601e42bb810d02c1020e0db802501061c0c0158081036e1d5c39182850116049a049cd1100c6329a045cd350dca12044b689bb05663a5422884c705de18c432983d30d4a186411f847a810706dc0128703036e00943918285051e049c6b0813317e205fc6b285e90106318c0ba8d35050606bc094810905de332c1d681b51ad5020e44183dd046611442e6858b0e3d02060eb872280f7328c0318d0c80f31d5c6b0407580ea03cc676407580ca12fa029c0791999010e18c8092805f07740fa81df0fbe09041d688d6805300d4022800180521534021802f005200041be88b302b617dc636806319a900be021802f00a617dc0404053808600bc03d80290b1e037411c801100a601d40b38e7e810331b40328d4e80f7010c017807b0bee35ca03dc0010bee04cc5fd404380f6010c01781d5061e220c22e805e80f7010c01780010052087c08e81d5061e01941cb4043805e010c187402f80021e5c014400180521534017807b010600a42c9837b0b1e319c1ee8ec11afa0204441800108a20e1c1d683a901ae11dc1ac8d7a810700a42a6802f00f635b46338289010600445fa408380f600bc014858f05122fd450d804b1af5020601780290b1e030a03dc0cd00f600bc03385930052163c1bd8ec1005631a4637873300d60eb4625801f0a8901ee01780a9005e019c014858f017e004450d804b18d900be2fb80290a9a)) (q (ReplayFast.packedGroup 6 0xb6003802f00260a840234029804238a4003808b005d0086016802b004200e400b8007005e358439c802908a200cc39085e9009e01647168477028636a201cc007005e008401580b700ad009600383d9005d00860158025004100de0038042804b0dfc003802f004a17b40238007005e0fbc02d8b0b186224fc2418c02804b001c017800f927e032423b84c700a1001e012800f00560084003800f06fa016c0468025000e163414d837d00b601d2003c03f004a003c0158007006e009400780e1002e00e4019855307ae0804118804d045500e60038025001e00ac2f4802709e2376402f8c0e800f009401c8033000e009400780e10bc2005a01cc00f005600942f48065193e017c5e840379bb204cc607400f807200946b2804b194600b401b854d161e227c01940038006003a029c00300a50136001804c80db000c2934069800601ca013c003004d013e001804e80c7000c78940618006096a02fc00301b5017600184b880b7000c37040098006002202cc00308950146001844e801b000c006404b800600e4012802d006e01c41be804b00b604cc61686e100f5012e031815b002900e601280388093007443c81c504720cac01d403d840e165402c402580de009201cc03d0072030c0db800b010500f6061858d05360f5c0db800b07a20fb43558e8900920df41ee8bd1194e0ec42538967006500e601c803c8093030c262800306fa030c370801500c631d423f874518c500f601e8797009100fe26280c2807b030c262817f012500e6001837d01861b842c6829b0ec231d41448c02802f00e40158e2f002e00bc01f8ca9007a011a01fc017008500e671e8d6b002e1e0401740178072005c01f8ca8802f000c00b8e2f00a2012c6194051802e04cc717404b9b66002400a81af1c86000c00480151b660fcc2d58e3d12e611dc1b784f1037d00fe1ee8387076230cc001837d00c6005437080f2807b000c00485cf186500e600b8e2e8033021c0124017805638f4016800b801601140ad802f0e721174034400b808a002c11d80150072005403184ff18c5002e0228015007208ac11680b505de012c2c780c4800701840018605002d000e042802d000623cc6a98361000f01946314003801600b400c8045000e000c08f803d053601945e8403d80060144142821d007e028c01e8065194d00fe08f8e96800703a46078003023e087474b400381d2320c02180e91906005c08f800301ba02ac1188de307ba04240668de1043a00fa00cc00b005a001c074801900ba0a24641405d80da04cc0174019800e01141d88017023e3a5c0fa895e800f03a40158017000e35846a38d55133235cc05787ab1aea0a1400c400780ba0a14003800300be038c022405f81d200ac08f8e011bb205e402f405d81d200ac08f805d1c02376414d805f80ca327a02ec04500ba2664074802b002e09fc1598281187637ac087812b01e9002e042800b00be02140408017055e1d2c00580fa80bf031c02dce0f000238a2005c05b0016005c075811f055e034402f85651b061d0c6bf82511b0216442f2894d1aee0c740ee8b17048207d41778321044d017e00b805b055e1d2c005804480b7002c01b8085010100f63d580168017005c1c680eb010a00046b2800b0a5e38ec0af87f5006600f40008085122638f201ec085002e179c4dd893f0c620bbc01786a50d19002e04280011aca047c0058afb0b2200f401480330bca10c44a6802e807b001c00180e31c79006608f800303a60744137820701e1005e00c805b007a005c03680d680bb047c044805480b7005c0638db500da029201ec017007a016c0638db480b701b401e80c7014900f602d8025002e018401e8dbd07f2370c69c80e9051e144c09c403d80da0184012803d02b202e4246805b051e019c03580170ad609fc0e0823102721f9c14080e903ea0bbc6038ce318f6017c06a81631636089a02dc01702320cca00bc01700330184003800300320ccc00080e3007b36340748dac803301843ab8158802f005c042806100ba031c000805b1a6e006440e8dba802f00f41c6811f00ca021400b8c748113082474b4085800e000c0718024802f00b414d8016807b23ac000805b007a369c3ab8d40807b000401e82f51cee047c005881d1cde34fc06f842680df0c442c6820b088601bc2ca820b0b6e01f41738086810735840418575193d020e0098d610eca0f5c11d83d3161e10ac04d40698056011c1bd80011aca018400f871b02e1016617385b680af01b46ec404b825a00ca024cae7006500e6035802e806700e40178033008f01ac00a40338066011c6524033806600e4017804900da377a024c0491c5600e40178013009638e447c85cf185d012e1e58dae809300b4703804702d63292023c0390087019c01740398096381c0218e2b0072329405e85548073010c71580391c72359c4e180630029010e01c80471c7100e60258e070072047c074829b1bbe01946524039805638ac0258e0706fa00e471f81490bda377c06d8c2f0dc2010a01cc02b1c5600e47208daf009202bc1f687d71bbd00e60258e0700ae00e471c405780ae011c715848b002a02a43074047808e04cc61740579c7e015c0bf8e2a80af012c703858d02b60a6c04b404b8eae359a023c033008e0054262852c808f0df403086e08067020c703402f8d0e) (q (ReplayFast.packedGroup 5 0x224a003c00b01de0012001c00b000a00040228035001a00246c18d81000635bc1f780170721000e0038bf70036000c46a4009800a00340008045000a00d40048d8913fa35d40038bfd0036000c0338c6e801300140358067001e335463680090c7e2fea007c4cf00ce01ac4fe800f002231942d18bcc802301740048bf307b20c12007c00503f601e40ed400d801e003422c800b001e0fbc585806717ee31a4004806b19a1003e007800b000a000402280311add003e002806b00020114033800f199a3194004863f17e5003e006800500d6002c2d184cf0002011401a8607086e11dc0088101001e3312008c45100020114157827f10920a141ed813a801f007c152400d801600140008045006a360c0068d750c121b346c3400d800a000402280350016360c1e58d408017003400a8013005600140008045006a002c6b8897b1ae635b44e9804e8017001400680150026002c008800f17f601ac0338cd5001231b2007c0050026005400680110bda003a008c001008a00d42528d791af601a42c8865d08ee08a469c400d801a0054009800b000a00ac1bf8021002231944d08052802300140098015001a008400885e90039004600680150026002c01580051ae231ac1288010804300842f480a6804300ac0338d6d003b005c030400d802a002c0028001008a00d46be8067001900560028001008a00d4009837f002a361c25380ec802b00140008045006a004c00a8041000a18140008045006a004c00a837f002e00642538d3c803300143028d3e802f0eb435382b10686244c2ee838f0bad0056015837f1aea35c401384a7098e13c404a8d7280270014000807680232fac69c800900d63312006cbfd1afa31bc035800919ad002e0028001008a001e31f80058186002c00383110022005c002873d095a005400c80a10476004c0658454800b002c00e823b00263a5c0bc8005050a00340f189d1063d0076005801d00220c4400380a10dfe0124031401d802e0044005800706ba0d945038303031a028200bc0110016001c03f835d040e005474b80550142007443c824f05ae039c2b1841f01390056005836500220c44003873d095a0394050401180160c442ca820b0b1a3a5c008823900fa005401d824d03da0d0403640158b1a00f417380ad05d50046005820b06220e0c18380fd0459002e07b8007005e019c0058015002600440144015800e00bc0358015004a163c010800b13fe008c22c80168053173c5e840218042001c017806700d6328c00a8009185a002c00385cf005d00960108025000e00bc12c8032804b00cc0128ae68017030c01481b70016008401680371945) (ReplayFast.packedGroup 1 0x5000201143ab80050006033c004800700160014302837d094e04042804009803217dc00240078006002c0028001008a35dc1be8007094e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32726 : (runProg 6 (evenMask 217) (s32726,get4 s32726 0) p32726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h98 h116 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u52 := (R u116 Z2628 116)
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u5 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s32726 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4908,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,Z5799,Z1001,Z1001⟩,⟨Z2021,(R Z6765 u75 75),Z2021,Z2021⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7492,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z285,Z5068,Z285,Z285⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),Z6020,(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2205,Z6932,Z2205,Z2205⟩,Z3147⟩,⟨⟨Z522,Z5280,Z522,Z522⟩,⟨(R u85 Z1512 85),(R Z6208 u74 74),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2347,Z7088,Z2347,Z2347⟩,Z3467⟩,⟨⟨Z736,Z5596,Z736,Z736⟩,⟨(R u34 Z1723 34),Z6422,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2509 113),(R Z7276 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4928,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1035 116),Z5829,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u112 Z2067 112),Z6798,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,Z7550,Z2999,Z2999⟩⟩,⟨⟨(R u5 Z303 5),Z5118,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6071,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2241 u75 75),Z6963,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z617 u74 74),Z5376,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1558 96),(R Z6262 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),Z7149,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3620⟩,⟨⟨Z774,Z5637,Z774,Z774⟩,⟨Z1810,Z6592,Z1810,Z1810⟩,⟨(R u116 Z2663 116),(R Z7313 u75 75),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z4748⟩⟩,⟨⟨⟨Z177,Z4979,Z177,Z177⟩,⟨Z1148,Z5860,Z1148,Z1148⟩,⟨Z2122,Z6861,Z2122,Z2122⟩,⟨Z3042,Z7631,Z3042,Z3042⟩⟩,⟨⟨(R Z347 u69 69),Z5145,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z6118,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2286 112),Z7021,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z651,Z5505,Z651,Z651⟩,⟨(R u96 Z1604 96),Z6317,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),(R (R Z7187 u74 74) u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3762⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5692,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u116 Z1863 116),Z6646,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u54 Z2748 54),(R Z7375 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4778⟩⟩,⟨⟨⟨Z193,Z5028,Z193,Z193⟩,⟨(R u32 Z1218 32),Z5960,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u34 Z2151 34),(R Z6903 u74 74),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u116 Z3086 116),Z7817,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z392,Z5235,Z392,Z392⟩,⟨(R u96 Z1446 96),Z6168,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2329,(R Z7060 u75 75),Z2329,Z2329⟩,Z3393⟩,⟨⟨Z680,Z5563,Z680,Z680⟩,⟨(R u96 Z1646 96),Z6368,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),(R Z7218 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3879⟩,⟨⟨Z967,Z5731,Z967,Z967⟩,⟨Z1959,Z6740,Z1959,Z1959⟩,⟨(R u55 (R u54 Z2844 54) 55),Z7421,(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4913,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,Z5810,Z1018,Z1018⟩,⟨(R u48 Z2032 48),(R Z6776 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2984,Z7499,Z2984,Z2984⟩⟩,⟨⟨Z289,Z5072,Z289,Z289⟩,⟨(R u25 Z1311 25),Z6030,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨Z2217,Z6939,Z2217,Z2217⟩,(R Z3155 u117 117)⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5299,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1522 32),(R Z6226 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z7098,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3515⟩,⟨⟨Z740,Z5614,Z740,Z740⟩,⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),Z6442,(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z7292 u74 74),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z4720⟩⟩,⟨⟨⟨Z159,Z4932,Z159,Z159⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5834,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u112 Z2074 112),Z6805,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,Z7598,Z3018,Z3018⟩⟩,⟨⟨(R u5 Z314 5),Z5127,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1360,Z6089,Z1360,Z1360⟩,⟨(R u48 Z2255 48),Z6970,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u55 Z3226 55)⟩,⟨⟨Z622,Z5389,Z622,Z622⟩,⟨(R u32 Z1573 32),(R Z6282 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),Z7156,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3710⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5651,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1815,Z6601,Z1815,Z1815⟩,⟨(R u116 Z2669 116),(R Z7323 u75 75),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z4756⟩⟩,⟨⟨⟨Z181,Z4989,Z181,Z181⟩,⟨(R u85 Z1175 85),Z5868,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2131,Z6882,Z2131,Z2131⟩,⟨Z3047,Z7774,Z3047,Z3047⟩⟩,⟨⟨(R Z352 u69 69),Z5152,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1418 32),Z6137,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2301,(R Z7039 u74 74),Z2301,Z2301⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z660,Z5524,Z660,Z660⟩,⟨(R u96 Z1608 96),Z6324,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),(R Z7194 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3858⟩,⟨⟨Z926,Z5700,Z926,Z926⟩,⟨(R u5 Z1880 5),Z6708,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7395 u75 75),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4790⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5049,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1232 96),(R Z5968 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2168,(R Z6910 u74 74),Z2168,Z2168⟩,(R u116 Z3098 116)⟩,⟨⟨(R u65 Z450 65),Z5248,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1456 96),(R Z6178 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2334,(R Z7067 u75 75),Z2334,Z2334⟩,Z3399⟩,⟨⟨Z695,Z5574,Z695,Z695⟩,⟨(R u96 Z1650 96),Z6372,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),(R Z7225 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3886⟩,⟨⟨Z982,Z5744,Z982,Z982⟩,⟨(R (R Z1975 u98 98) u118 118),Z6747,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2927 113),Z7458,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4919,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1024 116),Z5814,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2044 48),Z6784,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2989,Z7536,Z2989,Z2989⟩⟩,⟨⟨Z293,Z5083,Z293,Z293⟩,⟨(R u25 Z1316 25),(R Z6040 u75 75),(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2227,Z6946,Z2227,Z2227⟩,(R u54 Z3163 54)⟩,⟨⟨Z573,Z5309,Z573,Z573⟩,⟨(R u32 Z1533 32),(R Z6234 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),Z7105,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3595⟩,⟨⟨Z747,Z5623,Z747,Z747⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6569,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7299 u75 75),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z4736⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4938,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1095,Z5845,Z1095,Z1095⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6816,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7605,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z332,Z5133,Z332,Z332⟩,⟨(R u25 Z1375 25),Z6098,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u112 Z2269 112),Z7007,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3256⟩,⟨⟨(R u5 Z632 5),Z5453,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1580 32),(R Z6289 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2406 48),(R (R Z7173 u74 74) u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3733⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5666,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1822 34),Z6620,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 Z2673 116),(R Z7330 u75 75),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4768⟩⟩,⟨⟨⟨Z185,Z5001,Z185,Z185⟩,⟨(R u85 Z1188 85),Z5872,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2136,Z6887,Z2136,Z2136⟩,⟨Z3051,Z7781,Z3051,Z3051⟩⟩,⟨⟨Z374,Z5184,Z374,Z374⟩,⟨(R u32 Z1425 32),Z6142,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2313,(R Z7046 u74 74),Z2313,Z2313⟩,Z3333⟩,⟨⟨(R Z668 u69 69),Z5540,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1631 32),Z6344,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2461 48),(R Z7201 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3862⟩,⟨⟨(R Z933 u81 81),Z5706,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6718,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u55 Z2796 55),Z7404,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4826⟩⟩,⟨⟨⟨Z247,Z5058,Z247,Z247⟩,⟨(R u96 Z1241 96),Z5994,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6917 u75 75),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,Z3109⟩,⟨⟨Z475,Z5257,Z475,Z475⟩,⟨(R u25 Z1473 25),(R Z6197 u74 74),(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2339,Z7074,Z2339,Z2339⟩,Z3439⟩,⟨⟨Z707,Z5583,Z707,Z707⟩,⟨(R u96 Z1654 96),Z6390,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),(R Z7262 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4172⟩,⟨⟨(R Z986 u81 81),Z5752,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u55 Z1993 55),(R Z6751 u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R Z2942 u89 89),Z7465,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4924,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,Z5824,Z1029,Z1029⟩,⟨(R u112 Z2058 112),Z6791,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2995,Z7543,Z2995,Z2995⟩⟩,⟨⟨(R Z297 u69 69),Z5104,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1348,Z6050,Z1348,Z1348⟩,⟨(R Z2237 u75 75),Z6956,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3191⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5342,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1548 96),(R Z6242 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),Z7142,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3616⟩,⟨⟨Z765,Z5632,Z765,Z765⟩,⟨Z1798,Z6573,Z1798,Z1798⟩,⟨(R u113 Z2616 113),(R Z7306 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4742⟩⟩,⟨⟨⟨Z173,Z4946,Z173,Z173⟩,⟨(R u85 Z1126 85),Z5852,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2110,Z6853,Z2110,Z2110⟩,⟨Z3031,Z7615,Z3031,Z3031⟩⟩,⟨⟨Z336,Z5141,Z336,Z336⟩,⟨Z1395,(R Z6106 u75 75),Z1395,Z1395⟩,⟨(R u112 Z2279 112),Z7014,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3261 u119 119)⟩,⟨⟨Z645,Z5479,Z645,Z645⟩,⟨(R u96 Z1600 96),Z6298,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),(R (R Z7180 u74 74) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3758⟩,⟨⟨Z894,Z5681,Z894,Z894⟩,⟨(R u116 Z1850 116),Z6628,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2677 116),(R Z7367 u75 75),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z4774⟩⟩,⟨⟨⟨Z189,Z5015,Z189,Z189⟩,⟨(R u32 Z1209 32),Z5956,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2142,Z6898,Z2142,Z2142⟩,⟨(R Z3077 u52 52),Z7800,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z380,Z5192,Z380,Z380⟩,⟨(R u32 Z1432 32),Z6162,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2319,(R Z7053 u75 75),Z2319,Z2319⟩,Z3341⟩,⟨⟨Z676,Z5556,Z676,Z676⟩,⟨(R u32 Z1642 32),Z6352,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),(R Z7208 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3874⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5724,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u54 (R u34 Z1930 34) 54),(R Z6732 u75 75),(R u54 (R u34 Z1930 34) 54),(R u54 (R u34 Z1930 34) 54)⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z7414,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,Z4841⟩⟩,⟨⟨⟨(R u5 Z256 5),Z5063,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u96 Z1247 96),Z5999,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2197,(R Z6924 u75 75),Z2197,Z2197⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5267,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u85 Z1500 85),(R Z6203 u74 74),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2343,Z7081,Z2343,Z2343⟩,Z3455⟩,⟨⟨Z721,Z5589,Z721,Z721⟩,⟨(R u96 Z1658 96),Z6414,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),(R Z7269 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4492⟩,⟨⟨Z991,Z5789,Z991,Z991⟩,⟨Z2010,(R Z6761 u74 74),Z2010,Z2010⟩,⟨Z2962,Z7472,Z2962,Z2962⟩,Z4900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4909,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u52 52),Z5800,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z2024 u119 119),(R Z6766 u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7493,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z286,Z5069,Z286,Z286⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),Z6022,(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2209,Z6933,Z2209,Z2209⟩,Z3150⟩,⟨⟨Z531,Z5286,Z531,Z531⟩,⟨(R Z1515 u89 89),(R Z6221 u74 74),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2348,Z7092,Z2348,Z2348⟩,Z3510⟩,⟨⟨Z737,Z5601,Z737,Z737⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z6424,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨(R u113 Z2512 113),(R Z7277 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4648⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4929,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1036,Z5830,Z1036,Z1036⟩,⟨(R u112 Z2070 112),Z6799,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,Z7551,Z3005,Z3005⟩⟩,⟨⟨(R u5 Z304 5),Z5120,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R (R Z1357 u74 74) u89 89),Z6072,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2247 48),Z6964,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3210 u118 118)⟩,⟨⟨Z618,Z5378,Z618,Z618⟩,⟨(R u96 Z1559 96),(R Z6264 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),Z7150,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3658⟩,⟨⟨(R Z775 u75 75),Z5645,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1812,Z6594,Z1812,Z1812⟩,⟨(R u116 Z2664 116),(R Z7317 u75 75),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z4749⟩⟩,⟨⟨⟨Z178,Z4981,Z178,Z178⟩,⟨(R u55 Z1155 55),Z5862,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2125,Z6862,Z2125,Z2125⟩,⟨Z3043,Z7632,Z3043,Z3043⟩⟩,⟨⟨(R Z348 u69 69),Z5146,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),Z6120,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2287 112),Z7034,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z654,Z5506,Z654,Z654⟩,⟨(R u96 Z1605 96),Z6318,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),(R Z7188 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3763⟩,⟨⟨Z920,Z5694,Z920,Z920⟩,⟨(R u116 Z1864 116),Z6648,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u54 Z2749 54),(R Z7376 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4781⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5036,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1219 32),(R Z5962 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u34 Z2156 34),(R Z6904 u74 74),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u116 Z3087 116)⟩,⟨⟨Z403,Z5239,Z403,Z403⟩,⟨(R u96 Z1450 96),(R (R Z6170 u74 74) u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2330,(R Z7061 u75 75),Z2330,Z2330⟩,Z3394⟩,⟨⟨Z689,Z5564,Z689,Z689⟩,⟨(R u96 Z1647 96),Z6369,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),(R Z7219 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3880⟩,⟨⟨Z968,Z5733,Z968,Z968⟩,⟨(R (R Z1971 u98 98) u118 118),Z6741,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7422,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4915,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1019 116),Z5811,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2035 48),(R Z6777 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,Z7500,Z2985,Z2985⟩⟩,⟨⟨Z290,Z5077,Z290,Z290⟩,⟨(R u25 Z1312 25),(R Z6034 u74 74),(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2218,Z6943,Z2218,Z2218⟩,(R Z3156 u117 117)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5302,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1523 32),(R Z6228 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),Z7099,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3564⟩,⟨⟨Z741,Z5615,Z741,Z741⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),Z6444,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7293 u75 75),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z4732⟩⟩,⟨⟨⟨Z160,Z4934,Z160,Z160⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5835,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2076 112),Z6810,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7602,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u5 Z315 5),Z5128,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u25 Z1362 25),Z6090,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u48 Z2259 48),Z7001,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u55 Z3228 55)⟩,⟨⟨(R u5 Z626 5),Z5414,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u32 Z1575 32),(R Z6284 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),Z7170,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3719⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5652,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1817,Z6602,Z1817,Z1817⟩,⟨(R u116 Z2670 116),(R Z7324 u75 75),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z4757⟩⟩,⟨⟨⟨Z182,Z4992,Z182,Z182⟩,⟨(R u85 Z1177 85),Z5869,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2133,(R Z6884 u74 74),Z2133,Z2133⟩,⟨Z3048,Z7775,Z3048,Z3048⟩⟩,⟨⟨Z353,Z5160,Z353,Z353⟩,⟨(R u32 Z1419 32),Z6138,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2306,(R Z7040 u74 74),Z2306,Z2306⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z663,Z5526,Z663,Z663⟩,⟨Z1624,Z6338,Z1624,Z1624⟩,⟨(R u112 Z2437 112),(R Z7195 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3859⟩,⟨⟨(R Z930 u81 81),Z5702,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u5 Z1886 5),Z6712,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7398,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4792⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5053,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1235 96),Z5970,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2183 u98 98),(R Z6914 u74 74),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3101⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z5250,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u96 Z1458 96),(R Z6180 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2335,Z7068,Z2335,Z2335⟩,Z3433⟩,⟨⟨Z697,Z5576,Z697,Z697⟩,⟨(R u96 Z1651 96),Z6374,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),(R Z7226 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4052⟩,⟨⟨(R Z983 u81 81),Z5745,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z6748 u74 74) u75 75),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2930 113),Z7459,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4920,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1025 116),Z5815,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2047 48),Z6785,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2990,Z7537,Z2990,Z2990⟩⟩,⟨⟨(R Z294 u69 69),Z5089,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u25 Z1317 25),Z6042,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2229,Z6950,Z2229,Z2229⟩,(R u54 Z3176 54)⟩,⟨⟨Z588,Z5310,Z588,Z588⟩,⟨(R u32 Z1535 32),(R Z6236 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),Z7106,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3596⟩,⟨⟨Z748,Z5624,Z748,Z748⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6570,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7300 u75 75),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z4738⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4942,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u54 Z1114 54),Z5848,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6817,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3026,Z7609,Z3026,Z3026⟩⟩,⟨⟨Z333,Z5137,Z333,Z333⟩,⟨(R u25 Z1376 25),(R Z6102 u74 74),(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u112 Z2273 112),Z7008,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3258 u119 119)⟩,⟨⟨(R u5 Z633 5),Z5459,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1581 32),(R Z6290 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2407 48),(R (R Z7174 u74 74) u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3735⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5671,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u34 Z1831 34),Z6622,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u116 Z2674 116),(R Z7331 u75 75),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4769⟩⟩,⟨⟨⟨Z186,Z5007,Z186,Z186⟩,⟨Z1191,(R Z5891 u75 75),Z1191,Z1191⟩,⟨(R u34 Z2138 34),Z6888,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3052,Z7794,Z3052,Z3052⟩⟩,⟨⟨Z377,Z5185,Z377,Z377⟩,⟨(R u32 Z1426 32),Z6144,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2314,(R Z7050 u74 74),Z2314,Z2314⟩,Z3335⟩,⟨⟨(R Z669 u69 69),Z5541,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1634 32),Z6346,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2462 48),(R Z7202 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3863⟩,⟨⟨(R Z934 u81 81),Z5707,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6723,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u55 Z2797 55),Z7408,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z4831⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5060,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1242 96),Z5996,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6918 u75 75),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3115⟩,⟨⟨Z478,Z5263,Z478,Z478⟩,⟨(R u25 Z1479 25),(R Z6198 u74 74),(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨Z2340,Z7075,Z2340,Z2340⟩,Z3451⟩,⟨⟨(R Z718 u74 74),Z5584,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1655 96),Z6392,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),(R Z7263 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4228⟩,⟨⟨(R Z988 u81 81),Z5759,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u55 Z1996 55),(R Z6755 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2946,Z7466,Z2946,Z2946⟩,Z4882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4925,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1030 116),Z5825,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u112 Z2061 112),Z6792,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2996,Z7544,Z2996,Z2996⟩⟩,⟨⟨(R Z298 u69 69),Z5105,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1351,Z6066,Z1351,Z1351⟩,⟨(R Z2238 u75 75),Z6957,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R Z3205 u118 118)⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5353,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1549 96),(R Z6244 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),Z7143,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3617⟩,⟨⟨(R Z771 u75 75),Z5633,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1800,Z6574,Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R Z7307 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4745⟩⟩,⟨⟨⟨Z174,Z4953,Z174,Z174⟩,⟨(R u85 Z1127 85),Z5857,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2113,Z6854,Z2113,Z2113⟩,⟨Z3032,Z7616,Z3032,Z3032⟩⟩,⟨⟨Z343,Z5142,Z343,Z343⟩,⟨Z1404,(R Z6108 u75 75),Z1404,Z1404⟩,⟨(R u112 Z2280 112),Z7015,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3262 u119 119)⟩,⟨⟨Z647,Z5480,Z647,Z647⟩,⟨(R u96 Z1601 96),Z6300,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),(R (R Z7181 u74 74) u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3759⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5683,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u116 Z1852 116),Z6641,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2678 116),(R Z7369 u75 75),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z4775⟩⟩,⟨⟨⟨Z190,Z5016,Z190,Z190⟩,⟨(R u32 Z1210 32),Z5957,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u34 Z2144 34),Z6899,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z3078 u52 52),Z7801,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z385,Z5198,Z385,Z385⟩,⟨(R u96 Z1440 96),Z6164,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2326,(R Z7054 u75 75),Z2326,Z2326⟩,Z3361⟩,⟨⟨Z677,Z5557,Z677,Z677⟩,⟨(R u96 Z1643 96),Z6365,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),(R Z7212 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3875⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5726,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u54 Z1934 54),Z6733,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z7415,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,Z4843⟩⟩,⟨⟨⟨Z261,Z5064,Z261,Z261⟩,⟨(R u25 Z1255 25),Z6002,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2201,(R Z6925 u75 75),Z2201,Z2201⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5269,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u85 Z1501 85),(R Z6204 u74 74),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2344,Z7082,Z2344,Z2344⟩,Z3456⟩,⟨⟨(R Z723 u74 74),Z5591,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2487 112),(R Z7270 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4496⟩,⟨⟨Z992,Z5792,Z992,Z992⟩,⟨Z2014,(R Z6762 u74 74),Z2014,Z2014⟩,⟨Z2965,Z7473,Z2965,Z2965⟩,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4910,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1015 u52 52),Z5801,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z2027 u119 119),(R Z6771 u75 75),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2978,Z7494,Z2978,Z2978⟩⟩,⟨⟨Z287,Z5070,Z287,Z287⟩,⟨Z1307,Z6024,Z1307,Z1307⟩,⟨Z2212,Z6937,Z2212,Z2212⟩,(R Z3152 u117 117)⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5289,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1520 32),(R Z6222 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),Z7093,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3512⟩,⟨⟨Z738,Z5603,Z738,Z738⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),Z6438,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162)⟩,⟨(R u113 Z2513 113),(R Z7290 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4696⟩⟩,⟨⟨⟨Z141,Z4930,Z141,Z141⟩,⟨(R u85 Z1070 85),Z5831,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2071 112),Z6803,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,Z7566,Z3006,Z3006⟩⟩,⟨⟨Z308,Z5122,Z308,Z308⟩,⟨(R (R Z1358 u74 74) u89 89),Z6074,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2249 48),Z6968,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3211⟩,⟨⟨(R u5 Z620 5),Z5380,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1560 96),(R Z6266 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),Z7151,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3660⟩,⟨⟨Z777,Z5648,Z777,Z777⟩,⟨Z1813,Z6596,Z1813,Z1813⟩,⟨(R u116 Z2666 116),(R Z7318 u75 75),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z4750⟩⟩,⟨⟨⟨Z179,Z4984,Z179,Z179⟩,⟨(R u55 Z1167 55),Z5864,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2128,Z6866,Z2128,Z2128⟩,⟨Z3044,Z7769,Z3044,Z3044⟩⟩,⟨⟨(R Z349 u69 69),Z5147,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1411 u75 75),Z6134,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2292,(R (R Z7037 u74 74) u75 75),Z2292,Z2292⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z656,Z5508,Z656,Z656⟩,⟨(R u96 Z1606 96),Z6319,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),(R Z7189 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3764⟩,⟨⟨Z921,Z5696,Z921,Z921⟩,⟨(R Z1866 u98 98),Z6652,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u54 Z2750 54),(R Z7380 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4783⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5040,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1221 32),(R Z5964 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2159,(R Z6908 u74 74),Z2159,Z2159⟩,(R u116 Z3092 116)⟩,⟨⟨Z404,Z5240,Z404,Z404⟩,⟨(R u96 Z1451 96),(R Z6174 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2332,(R Z7065 u75 75),Z2332,Z2332⟩,Z3395⟩,⟨⟨Z693,Z5565,Z693,Z693⟩,⟨(R u96 Z1648 96),Z6370,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),(R Z7220 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3881⟩,⟨⟨Z971,Z5738,Z971,Z971⟩,⟨(R (R Z1973 u98 98) u118 118),Z6745,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u113 Z2921 113),Z7453,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4862⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4916,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u116 Z1022 116),Z5812,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2039 48),Z6779,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2986,Z7531,Z2986,Z2986⟩⟩,⟨⟨Z291,Z5078,Z291,Z291⟩,⟨(R u25 Z1314 25),(R Z6036 u74 74),(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨Z2223,Z6944,Z2223,Z2223⟩,(R Z3157 u117 117)⟩,⟨⟨Z565,Z5305,Z565,Z565⟩,⟨(R u32 Z1531 32),(R Z6230 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2359 48),Z7100,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3572⟩,⟨⟨Z742,Z5618,Z742,Z742⟩,⟨Z1765,Z6446,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7294 u75 75),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z4733⟩⟩,⟨⟨⟨Z161,Z4935,Z161,Z161⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5836,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2083,Z6811,Z2083,Z2083⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7603,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z320,Z5129,Z320,Z320⟩,⟨(R u25 Z1371 25),Z6092,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u48 Z2260 48),Z7002,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u55 Z3229 55)⟩,⟨⟨(R u5 Z627 5),Z5417,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1576 32),(R Z6286 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),Z7171,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3722⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5658,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,Z6603,Z1818,Z1818⟩,⟨(R u116 Z2671 116),(R Z7325 u75 75),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4758⟩⟩,⟨⟨⟨Z183,Z4995,Z183,Z183⟩,⟨(R u85 Z1185 85),Z5870,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2134,(R Z6885 u75 75),Z2134,Z2134⟩,⟨Z3049,Z7779,Z3049,Z3049⟩⟩,⟨⟨Z354,Z5164,Z354,Z354⟩,⟨(R u32 Z1420 32),Z6139,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2307,(R Z7044 u74 74),Z2307,Z2307⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z665 u69 69),Z5529,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1629 32),Z6340,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R Z7199 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3860⟩,⟨⟨(R Z931 u81 81),Z5703,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6714 u74 74),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7402,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4816⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5056,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1236 96),Z5974,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6915 u74 74),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3105⟩,⟨⟨Z471,Z5251,Z471,Z471⟩,⟨Z1463,(R Z6182 u74 74),Z1463,Z1463⟩,⟨Z2336,Z7069,Z2336,Z2336⟩,Z3434⟩,⟨⟨Z705,Z5580,Z705,Z705⟩,⟨(R u96 Z1652 96),Z6376,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),(R Z7257 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4124⟩,⟨⟨(R Z984 u81 81),Z5746,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1977,(R Z6749 u74 74),Z1977,Z1977⟩,⟨(R u113 Z2933 113),Z7460,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4874⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4921,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1027,Z5816,Z1027,Z1027⟩,⟨(R u48 Z2048 48),Z6786,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2993,Z7538,Z2993,Z2993⟩⟩,⟨⟨(R Z295 u69 69),Z5091,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1327,Z6046,Z1327,Z1327⟩,⟨Z2232,Z6951,Z2232,Z2232⟩,Z3181⟩,⟨⟨Z590,Z5312,Z590,Z590⟩,⟨(R u96 Z1546 96),(R Z6238 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),Z7137,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3614⟩,⟨⟨Z749,Z5625,Z749,Z749⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6571,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7304 u75 75),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z4740⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4943,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u85 Z1122 85),Z5849,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6848,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3028,Z7610,Z3028,Z3028⟩⟩,⟨⟨Z334,Z5138,Z334,Z334⟩,⟨Z1380,(R Z6104 u74 74),Z1380,Z1380⟩,⟨(R u112 Z2274 112),Z7009,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3259 u119 119)⟩,⟨⟨Z634,Z5473,Z634,Z634⟩,⟨(R u32 Z1582 32),(R Z6292 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2408 48),(R (R Z7175 u74 74) u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3739⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5674,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u34 Z1833 34),Z6624,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u116 Z2675 116),(R Z7362 u75 75),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z4771⟩⟩,⟨⟨⟨Z187,Z5013,Z187,Z187⟩,⟨(R Z1199 u119 119),Z5895,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2139,Z6893,Z2139,Z2139⟩,⟨Z3055,Z7795,Z3055,Z3055⟩⟩,⟨⟨Z378,Z5186,Z378,Z378⟩,⟨(R u32 Z1430 32),Z6158,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2315,(R Z7051 u74 74),Z2315,Z2315⟩,Z3337⟩,⟨⟨(R Z670 u69 69),Z5551,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1637 32),Z6348,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2464 48),(R Z7206 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3864⟩,⟨⟨Z936,Z5712,Z936,Z936⟩,⟨(R (R Z1923 u69 69) u117 117),Z6728,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u55 Z2807 55),Z7409,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4839⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5061,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u96 Z1244 96),Z5997,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6919 u75 75),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3121⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5265,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u25 Z1485 25),(R Z6201 u74 74),(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2341,Z7079,Z2341,Z2341⟩,Z3452⟩,⟨⟨(R Z719 u74 74),Z5585,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1656 96),Z6396,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),(R Z7264 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4424⟩,⟨⟨Z989,Z5785,Z989,Z989⟩,⟨Z2004,(R Z6756 u74 74),Z2004,Z2004⟩,⟨Z2958,Z7467,Z2958,Z2958⟩,Z4893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4926,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1031 116),Z5826,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u112 Z2064 112),Z6793,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2997,Z7545,Z2997,Z2997⟩⟩,⟨⟨Z300,Z5115,Z300,Z300⟩,⟨(R (R Z1354 u74 74) u89 89),Z6069,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2239 u75 75),Z6958,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R Z3206 u118 118)⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5362,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1556 96),(R Z6258 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),Z7144,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3618⟩,⟨⟨(R Z772 u75 75),Z5634,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1808,Z6576,Z1808,Z1808⟩,⟨(R u116 Z2660 116),(R Z7311 u75 75),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z4746⟩⟩,⟨⟨⟨Z175,Z4969,Z175,Z175⟩,⟨(R u85 Z1129 85),Z5858,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2116,Z6856,Z2116,Z2116⟩,⟨Z3035,Z7617,Z3035,Z3035⟩⟩,⟨⟨Z345,Z5143,Z345,Z345⟩,⟨(R (R Z1407 u75 75) u89 89),Z6110,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2281 112),Z7019,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3264⟩,⟨⟨Z648,Z5492,Z648,Z648⟩,⟨(R u96 Z1602 96),Z6314,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),(R (R Z7185 u74 74) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3760⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5684,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1853,Z6642,Z1853,Z1853⟩,⟨(R u116 Z2679 116),(R Z7370 u75 75),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z4776⟩⟩,⟨⟨⟨Z191,Z5019,Z191,Z191⟩,⟨(R u32 Z1212 32),Z5958,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u34 Z2145 34),Z6900,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u116 Z3080 116),Z7815,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z386,Z5225,Z386,Z386⟩,⟨(R u96 Z1444 96),Z6165,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2327,(R Z7055 u75 75),Z2327,Z2327⟩,Z3370⟩,⟨⟨Z678,Z5558,Z678,Z678⟩,⟨(R u96 Z1644 96),Z6366,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),(R Z7213 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3876⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5727,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u54 (R u34 Z1943 34) 54),Z6734,(R u54 (R u34 Z1943 34) 54),(R u54 (R u34 Z1943 34) 54)⟩,⟨Z2840,Z7416,Z2840,Z2840⟩,Z4848⟩⟩,⟨⟨⟨Z262,Z5066,Z262,Z262⟩,⟨(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),Z6004,(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153)⟩,⟨Z2203,(R Z6929 u75 75),Z2203,Z2203⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z518,Z5271,Z518,Z518⟩,⟨(R u85 Z1506 85),(R Z6205 u74 74),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2345,Z7086,Z2345,Z2345⟩,Z3460⟩,⟨⟨Z724,Z5592,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6418,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7271 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4536⟩,⟨⟨Z995,Z5793,Z995,Z995⟩,⟨Z2016,(R Z6763 u74 74),Z2016,Z2016⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7486,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4911,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,Z5803,Z1017,Z1017⟩,⟨(R Z2028 u119 119),(R Z6772 u75 75),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2983,Z7498,Z2983,Z2983⟩⟩,⟨⟨Z288,Z5071,Z288,Z288⟩,⟨(R u25 Z1309 25),Z6026,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2214,Z6938,Z2214,Z2214⟩,(R Z3153 u117 117)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5291,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1521 32),(R Z6224 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),Z7094,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3514⟩,⟨⟨Z739,Z5606,Z739,Z739⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),Z6440,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u113 Z2518 113),(R Z7291 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4708⟩⟩,⟨⟨⟨Z158,Z4931,Z158,Z158⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5833,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2073 112),Z6804,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,Z7597,Z3009,Z3009⟩⟩,⟨⟨Z309,Z5125,Z309,Z309⟩,⟨(R Z1359 u74 74),Z6076,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2254 48),Z6969,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u55 Z3222 55)⟩,⟨⟨Z621,Z5386,Z621,Z621⟩,⟨(R u96 Z1561 96),(R Z6268 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),Z7155,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3708⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5649,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1814,Z6600,Z1814,Z1814⟩,⟨(R u116 Z2668 116),(R Z7319 u75 75),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z4751⟩⟩,⟨⟨⟨Z180,Z4985,Z180,Z180⟩,⟨(R u55 Z1168 55),Z5865,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2130,Z6867,Z2130,Z2130⟩,⟨Z3046,Z7773,Z3046,Z3046⟩⟩,⟨⟨(R Z350 u69 69),Z5148,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1412 u75 75) u89 89),Z6136,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2295,(R Z7038 u74 74),Z2295,Z2295⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z657,Z5514,Z657,Z657⟩,⟨(R u96 Z1607 96),Z6322,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),(R Z7193 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3830⟩,⟨⟨Z922,Z5697,Z922,Z922⟩,⟨Z1871,Z6704,Z1871,Z1871⟩,⟨(R u54 Z2754 54),(R Z7381 u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4789⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5043,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1229 96),(R Z5966 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2165,(R Z6909 u74 74),Z2165,Z2165⟩,(R u116 Z3093 116)⟩,⟨⟨Z405,Z5241,Z405,Z405⟩,⟨(R u96 Z1452 96),(R Z6176 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,(R Z7066 u75 75),Z2333,Z2333⟩,Z3397⟩,⟨⟨Z694,Z5570,Z694,Z694⟩,⟨(R u96 Z1649 96),Z6371,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),(R Z7224 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3882⟩,⟨⟨Z979,Z5743,Z979,Z979⟩,⟨(R Z1974 u118 118),Z6746,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2924 113),Z7454,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4917,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5813,Z1023,Z1023⟩,⟨(R u48 Z2041 48),Z6780,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,Z7532,Z2988,Z2988⟩⟩,⟨⟨Z292,Z5081,Z292,Z292⟩,⟨(R u25 Z1315 25),(R Z6038 u75 75),(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2226,Z6945,Z2226,Z2226⟩,Z3158⟩,⟨⟨Z567,Z5306,Z567,Z567⟩,⟨(R u32 Z1532 32),(R Z6232 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),Z7104,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3591⟩,⟨⟨Z743,Z5621,Z743,Z743⟩,⟨Z1770,Z6448,Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R Z7298 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4734⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4936,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5837,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2084,Z6815,Z2084,Z2084⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7604,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z331,Z5132,Z331,Z331⟩,⟨(R u25 Z1374 25),Z6094,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u48 Z2261 48),Z7006,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3234⟩,⟨⟨Z628,Z5436,Z628,Z628⟩,⟨(R u32 Z1578 32),(R Z6288 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),Z7172,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3724⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5661,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u34 Z1820 34),Z6618,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u116 Z2672 116),(R Z7329 u75 75),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4763⟩⟩,⟨⟨⟨Z184,Z4996,Z184,Z184⟩,⟨(R u85 Z1186 85),Z5871,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2135,Z6886,Z2135,Z2135⟩,⟨Z3050,Z7780,Z3050,Z3050⟩⟩,⟨⟨Z365,Z5183,Z365,Z365⟩,⟨(R u32 Z1424 32),Z6140,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2312,(R Z7045 u74 74),Z2312,Z2312⟩,Z3331⟩,⟨⟨(R Z666 u69 69),Z5537,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1630 32),Z6342,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2460 48),(R Z7200 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3861⟩,⟨⟨(R Z932 u81 81),Z5704,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1899,Z6716,Z1899,Z1899⟩,⟨(R u55 Z2795 55),Z7403,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4819⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z5057,(R (R u5 Z218 5) u21 21),(R (R u5 Z218 5) u21 21)⟩,⟨(R u96 Z1238 96),Z5978,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2185 u74 74),(R Z6916 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3108⟩,⟨⟨Z472,Z5252,Z472,Z472⟩,⟨Z1466,(R Z6184 u74 74),Z1466,Z1466⟩,⟨Z2338,Z7073,Z2338,Z2338⟩,Z3437⟩,⟨⟨Z706,Z5582,Z706,Z706⟩,⟨(R u96 Z1653 96),Z6389,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),(R Z7258 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4148⟩,⟨⟨(R Z985 u81 81),Z5749,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u55 Z1989 55),(R Z6750 u74 74),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2936 113),Z7461,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4922,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1028 116),Z5823,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2050 48),Z6790,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2994,Z7539,Z2994,Z2994⟩⟩,⟨⟨(R Z296 u69 69),Z5097,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1333,Z6048,Z1333,Z1333⟩,⟨Z2236,Z6952,Z2236,Z2236⟩,Z3190⟩,⟨⟨Z591,Z5333,Z591,Z591⟩,⟨(R u96 Z1547 96),(R Z6240 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),Z7138,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3615⟩,⟨⟨Z764,Z5630,Z764,Z764⟩,⟨Z1796,Z6572,Z1796,Z1796⟩,⟨(R u113 Z2615 113),(R Z7305 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4741⟩⟩,⟨⟨⟨Z172,Z4945,Z172,Z172⟩,⟨(R u85 Z1124 85),Z5850,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6849,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3029,Z7611,Z3029,Z3029⟩⟩,⟨⟨Z335,Z5139,Z335,Z335⟩,⟨Z1385,(R Z6105 u75 75),Z1385,Z1385⟩,⟨(R u112 Z2275 112),Z7013,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3260⟩,⟨⟨(R u5 Z638 5),Z5478,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1599 96),Z6294,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),(R (R Z7179 u74 74) u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3741⟩,⟨⟨Z883,Z5679,Z883,Z883⟩,⟨(R Z1843 u52 52),Z6625,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2676 116),(R Z7363 u75 75),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z4772⟩⟩,⟨⟨⟨Z188,Z5014,Z188,Z188⟩,⟨(R u32 Z1203 32),Z5954,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u34 Z2141 34),Z6894,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3075,Z7796,Z3075,Z3075⟩⟩,⟨⟨Z379,Z5189,Z379,Z379⟩,⟨(R u32 Z1431 32),Z6160,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2318,(R Z7052 u74 74),Z2318,Z2318⟩,Z3339⟩,⟨⟨Z671,Z5555,Z671,Z671⟩,⟨(R u32 Z1639 32),Z6350,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2465 48),(R Z7207 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3873⟩,⟨⟨Z941,Z5720,Z941,Z941⟩,⟨Z1924,(R Z6731 u74 74),Z1924,Z1924⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z7410,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,Z4840⟩⟩,⟨⟨⟨(R u5 Z255 5),Z5062,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u96 Z1245 96),Z5998,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2189,(R Z6923 u75 75),Z2189,Z2189⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5266,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R Z1490 u21 21),(R Z6202 u74 74),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2342,Z7080,Z2342,Z2342⟩,Z3454⟩,⟨⟨(R Z720 u74 74),Z5586,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1657 96),Z6400,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),(R Z7265 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4444⟩,⟨⟨Z990,Z5788,Z990,Z990⟩,⟨Z2007,(R Z6757 u74 74),Z2007,Z2007⟩,⟨Z2959,Z7471,Z2959,Z2959⟩,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4927,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1034 116),Z5827,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u112 Z2065 112),Z6797,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2998,Z7549,Z2998,Z2998⟩⟩,⟨⟨(R u5 Z302 5),Z5117,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R Z1355 u89 89),Z6070,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2240 u75 75),Z6962,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3207⟩,⟨⟨(R Z616 u75 75),Z5368,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1557 96),(R Z6260 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),Z7145,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3619⟩,⟨⟨(R Z773 u75 75),Z5636,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1809,Z6590,Z1809,Z1809⟩,⟨(R u116 Z2662 116),(R Z7312 u75 75),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z4747⟩⟩,⟨⟨⟨Z176,Z4972,Z176,Z176⟩,⟨(R Z1147 u118 118),Z5859,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2121,Z6860,Z2121,Z2121⟩,⟨Z3037,Z7630,Z3037,Z3037⟩⟩,⟨⟨Z346,Z5144,Z346,Z346⟩,⟨(R Z1408 u89 89),Z6114,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2285 112),Z7020,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z650,Z5498,Z650,Z650⟩,⟨(R u96 Z1603 96),Z6316,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2431 112),(R (R Z7186 u74 74) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3761⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5687,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u116 Z1854 116),Z6644,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2680 116),(R Z7374 u75 75),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z4777⟩⟩,⟨⟨⟨Z192,Z5020,Z192,Z192⟩,⟨(R u32 Z1215 32),Z5959,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2146,(R (R Z6901 u74 74) u75 75),Z2146,Z2146⟩,⟨Z3081,Z7816,Z3081,Z3081⟩⟩,⟨⟨Z391,Z5228,Z391,Z391⟩,⟨(R u96 Z1445 96),Z6166,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2328,(R Z7059 u75 75),Z2328,Z2328⟩,Z3392⟩,⟨⟨Z679,Z5560,Z679,Z679⟩,⟨(R u96 Z1645 96),Z6367,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),(R Z7214 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3878⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5730,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1954,Z6735,Z1954,Z1954⟩,⟨(R u55 (R u54 Z2843 54) 55),Z7420,(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩,Z4854⟩⟩,⟨⟨⟨Z267,Z5067,Z267,Z267⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),Z6018,(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2204,(R Z6930 u75 75),Z2204,Z2204⟩,Z3141⟩,⟨⟨Z519,Z5272,Z519,Z519⟩,⟨(R u85 Z1507 85),(R Z6206 u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2346,Z7087,Z2346,Z2346⟩,Z3465⟩,⟨⟨Z735,Z5594,Z735,Z735⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6420,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7275 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4632⟩,⟨⟨Z997,Z5794,Z997,Z997⟩,⟨Z2018,(R Z6764 u75 75),Z2018,Z2018⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7487,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z4907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32726 ok32726)
