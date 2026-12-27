import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38716 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 129749620129818) (lf 90117)) (node (lf 59926403915789) (lf 1135002774548742190) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439662223) (lf 9297996775047603634216) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107241) (lf 9076428662987640897544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43432789811215) (lf 3441021) (lf 13153894436) (lf 43432789811215)) (node (lf 31339772796967) (lf 1080977171206242382) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 8855419042361449857082) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554777) (lf 9076842994153359736840) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1252030385236410391) (lf 810737553325326360) (lf 945863679390810162) (lf 1252030385236410391)) (node (lf 12685107357) (lf 6420178585559972954128) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 9529729038) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 8781713105571002810380) (lf 3195139) (lf 3195139))) (node (node (lf 855771900802154638) (lf 981891931754414110) (lf 135255500439656) (lf 855771900802154638)) (node (lf 11953868503918561476612) (lf 6862999529118679597084) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1712289) (lf 141303753916454) (lf 1712289) (lf 1712289)) (node (lf 3260709) (lf 9003083042754686468110) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3162467) (lf 115454224252954) (lf 1122313)) (node (lf 61026049777679) (lf 98966986276916) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712335) (lf 8855364991469339918380) (lf 1712335) (lf 1712335)) (node (lf 2007157) (lf 9002686722688942260232) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764490) (lf 113260637044803) (lf 16509747236) (lf 927828394321764490)) (node (lf 3825655849) (lf 1135023667417153620) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068499) (lf 1080980467258097748) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702428837122097210) (lf 891789696731136012) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1253401) (lf 711654507528044572) (lf 16778215474) (lf 1253401)) (node (lf 4228243487) (lf 6420169582758764707864) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 17248206870) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 945833992576516110) (lf 3178761) (lf 3178761))) (node (node (lf 29139809902597) (lf 918826688061136936) (lf 9224435013918372233320) (lf 29139809902597)) (node (lf 14564253833) (lf 8043735265026314502172) (lf 14564253833) (lf 14564253833)) (node (lf 136905372803241) (lf 13154394180) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326251) (lf 10066624534) (lf 3326251) (lf 3326251)))) (node (node (node (lf 221195) (lf 3285391) (lf 15972810778) (lf 221195)) (node (lf 3288702993) (lf 918836589504331834) (lf 3288702993) (lf 3288702993)) (node (lf 133605092909203) (lf 927837189206294574) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863572) (lf 945830694041731080) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 79724190736521) (lf 819744752043212816) (lf 129749620244518) (lf 79724190736521)) (node (lf 12416524441) (lf 1135026963804553306) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 141303082745889) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419804) (lf 891789696731234316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50029725442059) (lf 963859940924637212) (lf 115461874925636) (lf 50029725442059)) (node (lf 466993) (lf 7896026202248525037592) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 1318938) (lf 14967070927) (lf 14967070927)) (node (lf 3457297) (lf 1062927584633077774) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241189) (lf 810742501865848876) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 6715398556030482104350) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 17248878696) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408193) (lf 10066739222) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112709673787531) (lf 3309943) (lf 107756703236132) (lf 112709673787531)) (node (lf 1378133375436881971) (lf 927853686511222860) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14564368595) (lf 918834387998048310) (lf 14564368595) (lf 14564368595)) (node (lf 135805995245751) (lf 8707754990291166740488) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295474323) (lf 1116982327450206224) (lf 15972810790) (lf 14295474323)) (node (lf 137451705696443) (lf 136347898544195) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 76968230133772) (lf 1794139) (lf 1794139)) (node (lf 69827243728991) (lf 108861046964236) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 12684861581) (lf 878296495940796446) (lf 134153707094086) (lf 12684861581)) (node (lf 2105529) (lf 7895918118056491204636) (lf 2105529) (lf 2105529)) (node (lf 1056849) (lf 141301337702436) (lf 1056849) (lf 1056849)) (node (lf 3277083) (lf 8707754993589701623822) (lf 3277083) (lf 3277083))) (node (node (lf 1044936280432255112) (lf 810743601377476654) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 990906280989720716) (lf 9150422816960100646942) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438094895) (lf 1157559260491448428) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342663) (lf 135249997512726) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 3355754522) (lf 1204363)) (node (lf 129754989985965) (lf 819754099167117364) (lf 129754989985965) (lf 129754989985965)) (node (lf 999913480378695822) (lf 9298140890235679752232) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 132507057660081) (lf 639585917232857096) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9961593097067841052682) (lf 3359103) (lf 13288128548) (lf 9961593097067841052682)) (node (lf 65424633159703) (lf 1135020366734786638) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 9298239979323086733370) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238713) (lf 9224479997138087886856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100615582834835) (lf 927831143637172248) (lf 13288128562) (lf 100615582834835)) (node (lf 16980091061) (lf 7822131135164449013776) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1157554856136638478) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 9076870017950147264524) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843072142) (lf 1116979577060089886) (lf 135255768875116) (lf 8191210140627843072142)) (node (lf 179225630400578) (lf 819740902544556060) (lf 179225630400578) (lf 179225630400578)) (node (lf 1925315) (lf 1056818) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 82466727739414) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188972293469052932) (lf 3309923) (lf 137447141163034) (lf 1188972293469052932)) (node (lf 104465417232526) (lf 927841589735833654) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948557) (lf 1080958477025542188) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 74769341120520) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 10939777091) (lf 1108000964973576228) (lf 1187857)) (node (lf 3825639449) (lf 981902379597906006) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 9298239996915272777818) (lf 135804116164759) (lf 135804116164759)) (node (lf 138005018534075) (lf 1071933684510310412) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 84628054252200188107210760) (lf 783715955829489692) (lf 1062977062656868402) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 9297861658262689251352) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 1157559254720086038) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 78067876003854) (lf 3293449) (lf 3293449))) (node (node (lf 1315075283132653572) (lf 963862690173468712) (lf 9224471044914414518380) (lf 1315075283132653572)) (node (lf 15638143173) (lf 981870489130188828) (lf 15638143173) (lf 15638143173)) (node (lf 16040960235) (lf 1157554859760517188) (lf 16040960235) (lf 16040960235)) (node (lf 3195187) (lf 1098960780235407382) (lf 3195187) (lf 3195187)))) (node (node (node (lf 24740152582155) (lf 3441009) (lf 1071972167417741338) (lf 24740152582155)) (node (lf 7583703057) (lf 963872580610580538) (lf 7583703057) (lf 7583703057)) (node (lf 8929206032956583854226) (lf 1116988373556199470) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982617780) (lf 1107960283042988040) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 6493974569610265067656) (lf 918813493921603600) (lf 13153894438) (lf 6493974569610265067656)) (node (lf 4094124059) (lf 1117024659922944112) (lf 4094124059) (lf 4094124059)) (node (lf 5973385241) (lf 1157502079175065608) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 891789696731332620) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738740763) (lf 981891931620196380) (lf 134153572876356) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 7896134288639582126104) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 141302814277658) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 891790796242960398) (lf 3211543) (lf 3211543))) (node (node (lf 57727112224777) (lf 927836092177694764) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285802504260) (lf 7896017198347805163550) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104396091565) (lf 17248977012) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 1125982378402398230) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95118293082253) (lf 3449251) (lf 130849265991716) (lf 95118293082253)) (node (lf 1482805) (lf 1080976071694614604) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 9298140897932261146678) (lf 134704470319301) (lf 134704470319301)) (node (lf 136356019486902) (lf 127552476479496) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 14295670937) (lf 1135014318145765392) (lf 1071972167417741350) (lf 14295670937)) (node (lf 4094124085) (lf 5756068777307456864272) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185298) (lf 1157540562351046668) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 115457138711704186097745982) (lf 9076689873965052117004) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302559) (lf 819741998096760862) (lf 9076843028238220197958) (lf 1302559)) (node (lf 9445588753034933305504) (lf 9297870667660967264284) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 134151224066084) (lf 1827033) (lf 1827033)) (node (lf 3440925) (lf 129751902421006) (lf 3440925) (lf 3440925))) (node (node (lf 3959808011) (lf 837765192699297838) (lf 3959808011) (lf 3959808011)) (node (lf 8707854109071898083468) (lf 8043708244528061857822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957436268750) (lf 1157559260625666158) (lf 131957436268750) (lf 131957436268750)) (node (lf 3490125) (lf 8781596017478249103382) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 129749620146202) (lf 1597587)) (node (lf 1062952877965025420) (lf 954862087988478004) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1071978770998018190) (lf 7600842279266732589100) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9445818463007429755056) (lf 8559928836122088685576) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 96216999387275) (lf 3473791) (lf 1071965570347876388) (lf 96216999387275)) (node (lf 104465954168982) (lf 113258154016835) (lf 104465954168982) (lf 104465954168982)) (node (lf 103367511432038939215151126) (lf 1135009369135480890) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 8707502790911056789516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118209782161559) (lf 981874339165716504) (lf 1107994367903711282) (lf 118209782161559)) (node (lf 1564735) (lf 774698309201002512) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1157559254183215118) (lf 8389369885) (lf 8389369885)) (node (lf 3326211) (lf 7231799294908138962958) (lf 3326211) (lf 3326211))) (node (node (lf 270361) (lf 774711505823563816) (lf 135256305746036) (lf 270361)) (node (lf 117661570228418) (lf 8043618171436002656284) (lf 117661570228418) (lf 117661570228418)) (node (lf 1597603) (lf 141303216980018) (lf 1597603) (lf 1597603)) (node (lf 3326247) (lf 1062931982679490582) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11342651529) (lf 3228009) (lf 1062957271447273498) (lf 11342651529)) (node (lf 1071961176731410574) (lf 963877534855512118) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948497) (lf 7600878309163263246382) (lf 16174948497) (lf 16174948497)) (node (lf 1675407238955171892) (lf 945830694041714696) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 26939175854089) (lf 734172510832263184) (lf 1108015258624950308) (lf 26939175854089)) (node (lf 8120639513) (lf 1135024766928781398) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 1135026961321525338) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135045111048782010) (lf 882782497342259212) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 101715094462601) (lf 878301993364799516) (lf 1108019656671526962) (lf 101715094462601)) (node (lf 12819226783) (lf 6420178589958019465240) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 1125988427595989014) (lf 6376087583) (lf 6376087583)) (node (lf 3293453) (lf 1062927584633061390) (lf 3293453) (lf 3293453))) (node (node (lf 1324087980348211239) (lf 981891932425502760) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 15638143113) (lf 6346436652957855711262) (lf 15638143113) (lf 15638143113)) (node (lf 1941613) (lf 1157562556342026308) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 882787994900414486) (lf 3326259) (lf 3326259)))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 1099008059235991578) (lf 42333143965709)) (node (lf 16174686383) (lf 1080966176089964602) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 8043618184630142189620) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440148023) (lf 1044909887320375304) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252833928) (lf 963859940119330832) (lf 13288128550) (lf 7674638256168252833928)) (node (lf 8254906427) (lf 1135039060579942512) (lf 8254906427) (lf 8254906427)) (node (lf 16711885015) (lf 17248092168) (lf 16711885015) (lf 16711885015)) (node (lf 139105067180221) (lf 1125976880844259340) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10404369013426501148682) (lf 1116982328255512604) (lf 9224416979728653418564) (lf 10404369013426501148682)) (node (lf 1564833) (lf 6346391615862070296604) (lf 1564833) (lf 1564833)) (node (lf 778321) (lf 141304022384666) (lf 778321) (lf 778321)) (node (lf 3326231) (lf 1125977980355887118) (lf 3326231) (lf 3326231))) (node (node (lf 89464347826477860678565896) (lf 981879287706239020) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130306155323589) (lf 8043600158137004769310) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399415980) (lf 1157554860700041298) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260741) (lf 9224254824853300346902) (lf 3260741) (lf 3260741)))) (node (node (node (lf 774704907479523466) (lf 3187075) (lf 409636) (lf 774704907479523466)) (node (lf 64325524299827) (lf 112161125810252) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564368581) (lf 1135007170112225334) (lf 14564368581) (lf 14564368581)) (node (lf 66528440295513) (lf 135249057988616) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 116560313385106) (lf 878287699444989976) (lf 1108015258624950310) (lf 116560313385106)) (node (lf 4094074925) (lf 6862873421732043227152) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 1157559254048997388) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056893) (lf 130851279847436) (lf 1056893) (lf 1056893))) (node (node (lf 52228882915343) (lf 918823944785068062) (lf 129756465823826) (lf 52228882915343)) (node (lf 680003) (lf 756690507761254428) (lf 680003) (lf 680003)) (node (lf 1810649) (lf 311329) (lf 1810649) (lf 1810649)) (node (lf 3408159) (lf 137448483930126) (lf 3408159) (lf 3408159))) (node (node (lf 163831125213194) (lf 963865988708352046) (lf 163831125213194) (lf 163831125213194)) (node (lf 61029271330831) (lf 9150566932148176764958) (lf 61029271330831) (lf 61029271330831)) (node (lf 131407344681134) (lf 1157562559563251828) (lf 131407344681134) (lf 131407344681134)) (node (lf 3490127) (lf 9076870023447705403414) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 4630585349) (lf 3473761) (lf 137447141064730) (lf 4630585349)) (node (lf 4228243495) (lf 1080962877555081268) (lf 4228243495) (lf 4228243495)) (node (lf 7583965261) (lf 7527109346167288709164) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 675614713446580232) (lf 16846348531) (lf 16846348531))) (node (node (lf 96217938911371) (lf 95668450910254) (lf 15570108452) (lf 96217938911371)) (node (lf 1107989974287310998) (lf 1080980469741125716) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415303) (lf 1080976069211586636) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979483) (lf 82472767504396) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 963857191877664914) (lf 1134996726496591896) (lf 15838576690) (lf 963857191877664914)) (node (lf 8523341883) (lf 1080943083862753296) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 141297310810134) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 78067741704206) (lf 3482023) (lf 3482023))) (node (node (lf 1319065) (lf 810740302842593320) (lf 9224416987425234813010) (lf 1319065)) (node (lf 13356277897) (lf 837755301054070812) (lf 13356277897) (lf 13356277897)) (node (lf 197920146980969) (lf 137447141163041) (lf 197920146980969) (lf 197920146980969)) (node (lf 3195179) (lf 1125982378402201622) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1812045835) (lf 3178861) (lf 1126008766681628698) (lf 1812045835)) (node (lf 3288719401) (lf 1135007172595253302) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157712302146) (lf 9297996778346138517550) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028053) (lf 74770146443272) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907356971112272592904) (lf 756683906732064784) (lf 108856349179942) (lf 82209907356971112272592904)) (node (lf 16711622839) (lf 1080983770423492698) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 88520082333708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 1062926485121433612) (lf 2072701) (lf 2072701))) (node (node (lf 17044376608779) (lf 918823944650850332) (lf 8560181070686570725444) (lf 17044376608779)) (node (lf 516129) (lf 8043492068447412797464) (lf 516129) (lf 516129)) (node (lf 8523604047) (lf 8657453082) (lf 8523604047) (lf 8523604047)) (node (lf 3293455) (lf 882783596853903374) (lf 3293455) (lf 3293455))) (node (node (lf 1384489) (lf 1134999476013858856) (lf 1384489) (lf 1384489)) (node (lf 1044953874094915720) (lf 6641602572536254922782) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 68726792233005) (lf 1157554859894734918) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506487) (lf 1071939182068547606) (lf 3506487) (lf 3506487)))) (node (node (node (lf 81000833945388945089052676) (lf 3162487) (lf 1126030756914511898) (lf 81000833945388945089052676)) (node (lf 11879653521) (lf 1135009369000796218) (lf 11879653521) (lf 11879653521)) (node (lf 12544308436063486623812) (lf 8043618185729653817398) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1684415537855774774) (lf 8781532959386884407304) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10537345171) (lf 981863889644314640) (lf 1126008766681628710) (lf 10537345171)) (node (lf 8254873627) (lf 1135043456478969976) (lf 8254873627) (lf 8254873627)) (node (lf 14564368537) (lf 1157559253780561928) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345000124) (lf 8781532961585907662860) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478020867438799962124) (lf 89620667678748) (lf 115462009143366) (lf 10478020867438799962124)) (node (lf 1548449) (lf 6862900449926877265948) (lf 1548449) (lf 1548449)) (node (lf 761889) (lf 17247387684) (lf 761889) (lf 761889)) (node (lf 3473689) (lf 8781532962685419290638) (lf 3473689) (lf 3473689))) (node (node (lf 127555698294953) (lf 1116987273641484332) (lf 127555698294953) (lf 127555698294953)) (node (lf 121509793800333) (lf 7822257243650597011486) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1157554862176436328) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 127553416003606) (lf 3211591) (lf 3211591)))) (node (node (node (lf 918828892453732493) (lf 3342715) (lf 130849266090020) (lf 918828892453732493)) (node (lf 16443187381) (lf 963883580894396494) (lf 16443187381) (lf 16443187381)) (node (lf 16443482325) (lf 8855364999165921312826) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445950812216) (lf 9002956938666584981512) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30238650343447) (lf 774708756306296856) (lf 1126030756914511910) (lf 30238650343447)) (node (lf 8389107757) (lf 8043483056850111528976) (lf 8389107757) (lf 8389107757)) (node (lf 137453853442267) (lf 141296773922830) (lf 137453853442267) (lf 137453853442267)) (node (lf 2105593) (lf 8560235083095773691916) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614550765582) (lf 963859941058854942) (lf 137453047332946) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 774704906270769180) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 141303082745894) (lf 1777873) (lf 1777873)) (node (lf 3522847) (lf 8781695092272004923406) (lf 3522847) (lf 3522847))) (node (node (lf 4094009381) (lf 1080959579020197934) (lf 4094009381) (lf 4094009381)) (node (lf 131405666967751) (lf 1134993975972691998) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991999184944) (lf 7231754255613330292744) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3277139) (lf 2550431770) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 134148203511834) (lf 548869)) (node (lf 130304007577741) (lf 1135002771931029550) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532684431) (lf 837761898123837480) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107185) (lf 5534662808028219293704) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 43433863553039) (lf 3473789) (lf 1062957271447273508) (lf 43433863553039)) (node (lf 30239992635415) (lf 1080977173353726030) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 9150566947541339553850) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775456441) (lf 9224434961141814099976) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1252047979033067543) (lf 819744752580083736) (lf 1044942872669356082) (lf 1252047979033067543)) (node (lf 16980091067) (lf 6641539514444890226704) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 17248141326) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 9003074034455920082956) (lf 3219847) (lf 3219847))) (node (node (lf 999887088878010510) (lf 1080953531370700830) (lf 137454523727976) (lf 999887088878010510)) (node (lf 14295867589) (lf 8043591149838238384156) (lf 14295867589) (lf 14295867589)) (node (lf 9445732885817342951584) (lf 141304022384678) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309861) (lf 9076870019049658892302) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13745036271621) (lf 3195235) (lf 129749620244506) (lf 13745036271621)) (node (lf 91277957943850287122137102) (lf 837769597188259894) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948559) (lf 927836089694666796) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 9076473698983914684424) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837190414786698) (lf 117658683621443) (lf 16778215460) (lf 927837190414786698)) (node (lf 3825655833) (lf 116559172321364) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 1135023662786642004) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702429936633724986) (lf 9395453964) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 48929945346057) (lf 878288799225069596) (lf 1044950569250865202) (lf 48929945346057)) (node (lf 8523341871) (lf 6862891440528599253016) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1157552657650221078) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 1044913185855062030) (lf 3211529) (lf 3211529))) (node (node (lf 29140078338053) (lf 927833893154439208) (lf 9003083092232709718120) (lf 29140078338053)) (node (lf 15637995657) (lf 8855419025868775440412) (lf 15637995657) (lf 15637995657)) (node (lf 16175145129) (lf 17248583748) (lf 16175145129) (lf 16175145129)) (node (lf 3359023) (lf 945838390623109142) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597722763) (lf 3342703) (lf 16375513114) (lf 9597722763)) (node (lf 7583703085) (lf 927843788759089210) (lf 7583703085) (lf 7583703085)) (node (lf 8929206034056162730178) (lf 981880384734838830) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863540) (lf 1044909887320277000) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 97316511015049) (lf 819734301515366416) (lf 130849266090022) (lf 97316511015049)) (node (lf 16711622825) (lf 1135026961187029059) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 141303619682337) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 9395552268) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738724379) (lf 963877533110681628) (lf 127556503011396) (lf 50031738724379)) (node (lf 466977) (lf 819738703521300504) (lf 466977) (lf 466977)) (node (lf 14967070879) (lf 1056794) (lf 14967070879) (lf 14967070879)) (node (lf 3490065) (lf 1071934784022036494) (lf 3490065) (lf 3490065))) (node (node (lf 26940786663433) (lf 819749701120606252) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 6862972508620426952734) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 15839010924) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440961) (lf 945838390623223830) (lf 3440961) (lf 3440961)))) (node (node (node (lf 95118293049483) (lf 3342711) (lf 108856349081636) (lf 95118293049483)) (node (lf 168228903354419) (lf 954875282128011340) (lf 168228903354419) (lf 168228903354419)) (node (lf 121510330785989) (lf 927841587252805686) (lf 121510330785989) (lf 121510330785989)) (node (lf 136356019716310) (lf 9076689871766028861448) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 14295670931) (lf 1116971880478695440) (lf 16375513126) (lf 14295670931)) (node (lf 16778756283) (lf 138549404876924) (lf 16778756283) (lf 16778756283)) (node (lf 51133398278171) (lf 88520081571852) (lf 51133398278171) (lf 51133398278171)) (node (lf 69826975227999) (lf 8560181039900245147660) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14832345229) (lf 783715955963707422) (lf 135253218738246) (lf 14832345229)) (node (lf 1450145) (lf 8043492070646436053020) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 141302814277668) (lf 663585) (lf 663585)) (node (lf 3293467) (lf 9224263827654508593166) (lf 3293467) (lf 3293467))) (node (node (lf 3959808045) (lf 819750800632234030) (lf 3959808045) (lf 3959808045)) (node (lf 1062963875027648652) (lf 9297996769550045495326) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1648379043718479918) (lf 1157560360003092588) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3375437) (lf 137449020801046) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335435) (lf 3440987) (lf 108856349081626) (lf 1335435)) (node (lf 129754184654988) (lf 837768497676632116) (lf 129754184654988) (lf 129754184654988)) (node (lf 1071971074416623758) (lf 981877086199955496) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818464107210014928) (lf 7231763262812585050120) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9961593105863934074890) (lf 3383707) (lf 945864778902454308) (lf 9961593105863934074890)) (node (lf 93696104730989123407757334) (lf 1135020364117164099) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 1080966173606936634) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641107641) (lf 639588115450806284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118207768879251) (lf 927848735823216664) (lf 945864778902454322) (lf 118207768879251)) (node (lf 12684992669) (lf 8043492064049366286352) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1071934784021995534) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 9224470992137856385036) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 1134996726899245086) (lf 137454792163436) (lf 1318945)) (node (lf 179226167271490) (lf 7527109337371195686940) (lf 179226167271490) (lf 179226167271490)) (node (lf 1925283) (lf 2105394) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 10066542614) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001391241) (lf 3342691) (lf 891820483057057818) (lf 92919001391241)) (node (lf 130854635831471) (lf 927841584031490102) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027432081) (lf 9298276000423524368428) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768852) (lf 74770146426888) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 9346855575561) (lf 734170311808974864) (lf 1126015363751493668) (lf 9346855575561)) (node (lf 8120639541) (lf 1080981569252753494) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 1080983765792981082) (lf 135804653068487) (lf 135804653068487)) (node (lf 138004481663163) (lf 1125976880844062732) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10330573028833030774792) (lf 878297595318222876) (lf 1071984262045827122) (lf 10330573028833030774792)) (node (lf 12819325087) (lf 702645113209454616) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 1107967979624341526) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 882783596853886990) (lf 3326217) (lf 3326217))) (node (node (lf 1315079681179164676) (lf 963862685005930536) (lf 9076897093423981297774) (lf 1315079681179164676)) (node (lf 14564237449) (lf 1080949680932519964) (lf 14564237449) (lf 14564237449)) (node (lf 16846266603) (lf 1157559257807093828) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 1107967979624366102) (lf 3227955) (lf 3227955)))) (node (node (node (lf 15944059559941) (lf 3457393) (lf 1126015363751493658) (lf 15944059559941)) (node (lf 11879702701) (lf 981886984287633466) (lf 11879702701) (lf 11879702701)) (node (lf 8929206034056095482002) (lf 1135002772065714222) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 891787497708077064) (lf 2023543) (lf 2023543))) (node (node (lf 7674566190327676371080) (lf 927831143100301328) (lf 1062957271447273510) (lf 7674566190327676371080)) (node (lf 67624059232283) (lf 1117024657037197379) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 74769206878216) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245805) (lf 9395650572) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 50031738707979) (lf 1080953531236483100) (lf 135253084520516) (lf 50031738707979)) (node (lf 1564861) (lf 1080947481909264408) (lf 1564861) (lf 1564861)) (node (lf 1004422578034032798) (lf 141303082745882) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227927) (lf 9529868302) (lf 3227927) (lf 3227927))) (node (node (lf 57727649128457) (lf 927848737165393964) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124497688531337228) (lf 8043591150937750011934) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507057627309) (lf 17248993398) (lf 132507057627309) (lf 132507057627309)) (node (lf 3547567) (lf 107762206408726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479126669) (lf 3473785) (lf 134148203528228) (lf 112710479126669)) (node (lf 31339638579237) (lf 1117004865827602499) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916741) (lf 981884782781349942) (lf 14295916741) (lf 14295916741)) (node (lf 135805928128694) (lf 129751499767816) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14295670941) (lf 89619862372368) (lf 1108000964973576230) (lf 14295670941)) (node (lf 4094124077) (lf 5829855753602429288464) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955625000986) (lf 1062926485121409036) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 115457138711701987074490430) (lf 9224263826554996965388) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 17044242358287) (lf 837759151492251678) (lf 9224416980828165046342) (lf 17044242358287)) (node (lf 1597507) (lf 711654511487467548) (lf 1597507) (lf 1597507)) (node (lf 1827025) (lf 141303619682340) (lf 1827025) (lf 1827025)) (node (lf 3473693) (lf 130851414065166) (lf 3473693) (lf 3473693))) (node (node (lf 1342104577880981514) (lf 918829992434565166) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1695823) (lf 8043735266125826129950) (lf 1695823) (lf 1695823)) (node (lf 131957436268718) (lf 1157560360137310318) (lf 131957436268718) (lf 131957436268718)) (node (lf 3359055) (lf 9076743922658138800150) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 106663500726410) (lf 3375457) (lf 130849265991706) (lf 106663500726410)) (node (lf 1433647) (lf 963869287243235380) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 8855220876281263800364) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 9076437670186895654920) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938927759) (lf 3506559) (lf 1107994367903711268) (lf 96217938927759)) (node (lf 135252682408119) (lf 963886879429279828) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311441748167) (lf 927853681880711244) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302006923448) (lf 8781289767206029213708) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100615985488019) (lf 981891931351760920) (lf 1126008766681628722) (lf 100615985488019)) (node (lf 4228341815) (lf 819734305474789392) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 1157560353694859278) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 82472901722126) (lf 3350935) (lf 3350935))) (node (node (lf 270353) (lf 774711499381112872) (lf 137455329034356) (lf 270353)) (node (lf 14027382981) (lf 8855274910680699322396) (lf 14027382981) (lf 14027382981)) (node (lf 133056612024482) (lf 141303619682354) (lf 133056612024482) (lf 133056612024482)) (node (lf 3424553) (lf 1071939182068449302) (lf 3424553) (lf 3424553)))) (node (node (node (lf 92369178460297) (lf 3260777) (lf 1126007667169984538) (lf 92369178460297)) (node (lf 130854635823246) (lf 981884785264377910) (lf 130854635823246) (lf 130854635823246)) (node (lf 1728595) (lf 7600896323561772761134) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 1044909887320260616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361898505) (lf 734173610343907344) (lf 1126029657402867748) (lf 44531361898505)) (node (lf 12416639157) (lf 117658683949142) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 1117024657439916144) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135045110511911098) (lf 891789696731217932) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 12416393353) (lf 837759151358033948) (lf 1126034055449444402) (lf 12416393353)) (node (lf 516157) (lf 6641539518842936737816) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 1157562553255018518) (lf 6376054863) (lf 6376054863)) (node (lf 3162383) (lf 1071934784022020110) (lf 3162383) (lf 3162383))) (node (node (lf 161631296618535) (lf 1080956280485314600) (lf 161631296618535) (lf 161631296618535)) (node (lf 1044953874766020804) (lf 6420223629252828135454) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 68727060930637) (lf 17248600134) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391797) (lf 891795194289373206) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42334217707533) (lf 3178869) (lf 1126029657402867738) (lf 42334217707533)) (node (lf 11879686313) (lf 1116994973108994106) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632900) (lf 918833288486420532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975031351) (lf 1071931485487251464) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237139) (lf 963849490866397200) (lf 945864778902454310) (lf 1237139)) (node (lf 3959840795) (lf 131952335110256) (lf 3959840795) (lf 3959840795)) (node (lf 14564384921) (lf 1157540562082611208) (lf 14564384921) (lf 14564384921)) (node (lf 139104664527069) (lf 107761535320076) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 9224434994127162933316) (lf 1286173)) (node (lf 2105535) (lf 6420178592157042720796) (lf 2105535) (lf 2105535)) (node (lf 778273) (lf 2550431777) (lf 778273) (lf 778273)) (node (lf 3375385) (lf 7305793436785970806798) (lf 3375385) (lf 3375385))) (node (node (lf 128104984289417) (lf 981891932693938220) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724033677) (lf 819742002056183838) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218401956012) (lf 1108000964973576225) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3293509) (lf 108861718052886) (lf 3293509) (lf 3293509)))) (node (node (node (lf 918820095555379338) (lf 3219847) (lf 115454224252964) (lf 918820095555379338)) (node (lf 64324987412517) (lf 112158642372675) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449557) (lf 8043699252721969889338) (lf 16443449557) (lf 16443449557)) (node (lf 66528306077785) (lf 137448081276936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 116560313417874) (lf 734173610880778264) (lf 1126029657402867750) (lf 116560313417874)) (node (lf 4094074909) (lf 7895891089861657165840) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967399051474) (lf 78073982828558) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056889) (lf 134149814779916) (lf 1056889) (lf 1056889))) (node (node (lf 52231030431771) (lf 927831144039825438) (lf 130855977467986) (lf 52231030431771)) (node (lf 1614019) (lf 6862963500321660567580) (lf 1614019) (lf 1614019)) (node (lf 1810641) (lf 1318950) (lf 1810641) (lf 1810641)) (node (lf 3440927) (lf 8781596013080202592270) (lf 3440927) (lf 3440927))) (node (node (lf 163831125229578) (lf 963865983540813870) (lf 163831125229578) (lf 163831125229578)) (node (lf 12322920488879407095878) (lf 9298140884738121613342) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1974385) (lf 1126035157578367094) (lf 1974385) (lf 1974385)) (node (lf 3162451) (lf 9224443976037650251798) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 2483134469) (lf 3490145) (lf 107756703334426) (lf 2483134469)) (node (lf 3154436111) (lf 1116991674574110772) (lf 3154436111) (lf 3154436111)) (node (lf 5436448785) (lf 8043618180232095678508) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 675614714251886600) (lf 16577880275) (lf 16577880275))) (node (node (lf 113810124955787) (lf 98966985793588) (lf 15838576676) (lf 113810124955787)) (node (lf 135252682399894) (lf 1117009263874179139) (lf 135252682399894) (lf 135252682399894)) (node (lf 119311441649815) (lf 1117004866230616140) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827377979451) (lf 8707538819708075819020) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 963870386017198226) (lf 1135014318682636312) (lf 15972810802) (lf 963870386017198226)) (node (lf 4228309039) (lf 1134986279391297552) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 141297310908438) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 78067875921934) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 819747502097350696) (lf 9076861049233799479378) (lf 1319057)) (node (lf 15638077639) (lf 8043699236229295472668) (lf 15638077639) (lf 15638077639)) (node (lf 197919610052648) (lf 141304022384690) (lf 197919610052648) (lf 197919610052648)) (node (lf 3244331) (lf 82465922514966) (lf 3244331) (lf 3244331)))) (node (node (node (lf 106507) (lf 3244397) (lf 14093533210) (lf 106507)) (node (lf 3288719377) (lf 100066497904694) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846519874) (lf 837765196658720814) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139104933028021) (lf 882780298319020040) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849072140) (lf 774708755769425936) (lf 409638) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 1117012565295038554) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 141296773898254) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 1071933684510392332) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 32437673631771) (lf 927831143905607708) (lf 9002902928456405270596) (lf 32437673631771)) (node (lf 499769) (lf 7895981166252251250712) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 17247387674) (lf 6375989279) (lf 6375989279)) (node (lf 3375377) (lf 9529769998) (lf 3375377) (lf 3375377))) (node (node (lf 26940786663461) (lf 1134999473396146216) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874766020744) (lf 6862963501421172195358) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1639371844329504812) (lf 14093533217) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3522871) (lf 1098960780235423766) (lf 3522871) (lf 3522871)))) (node (node (node (lf 81000834017446539126980612) (lf 3211639) (lf 1126034055449444378) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 102265521160250) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262509879364) (lf 9150422830154240180278) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775538391) (lf 9076680864566774104072) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12147957907) (lf 981891930814890000) (lf 14093533222) (lf 12147957907)) (node (lf 12752224443) (lf 1135043453861691459) (lf 12752224443) (lf 12752224443)) (node (lf 2040025) (lf 1125988426656464904) (lf 2040025) (lf 2040025)) (node (lf 9445872513899808129212) (lf 9002893890470824935436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164998020239958042) (lf 756694358199435294) (lf 127556637229126) (lf 10478164998020239958042)) (node (lf 2105533) (lf 7526983236581629083676) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 294945) (lf 729169) (lf 729169)) (node (lf 3490073) (lf 9076680867865308987406) (lf 3490073) (lf 3490073))) (node (node (lf 127555161366664) (lf 1135001675037114412) (lf 127555161366664) (lf 127555161366664)) (node (lf 130305886822541) (lf 7896044219945569435678) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 1157559260223012968) (lf 69826572574799) (lf 69826572574799)) (node (lf 3227975) (lf 129752439291926) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1171471) (lf 3375485) (lf 135247849472036) (lf 1171471)) (node (lf 16443220149) (lf 963883583041880142) (lf 16443220149) (lf 16443220149)) (node (lf 16443416773) (lf 927843786276061242) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955258445145505848) (lf 9224317867551502254088) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47830836387863) (lf 878296495538143256) (lf 1108019656671526950) (lf 47830836387863)) (node (lf 8389107741) (lf 702640715162943504) (lf 8389107741) (lf 8389107741)) (node (lf 137453719216338) (lf 78073982926862) (lf 137453719216338) (lf 137453719216338)) (node (lf 2105585) (lf 8707809035685718540300) (lf 2105585) (lf 2105585))) (node (node (lf 105014031999119) (lf 963877533244899358) (lf 129757942218856) (lf 105014031999119)) (node (lf 1459212463857246274) (lf 6862972507520915324956) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 2105561) (lf 130849265991713) (lf 2105561) (lf 2105561)) (node (lf 3178789) (lf 9224416950041839468558) (lf 3178789) (lf 3178789))) (node (node (lf 3020201997) (lf 1080959575597277230) (lf 3020201997) (lf 3020201997)) (node (lf 114912858267791) (lf 783718702595293224) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991998988336) (lf 76974940848136) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3293523) (lf 3355738138) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 548875) (lf 3539285) (lf 135247849357338) (lf 548875)) (node (lf 130304812884109) (lf 95668451393582) (lf 130304812884109) (lf 130304812884109)) (node (lf 131406606491791) (lf 918826691416653864) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192074449) (lf 639585916293333000) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 43433863667727) (lf 3506557) (lf 1071964470836232228) (lf 43433863667727)) (node (lf 65424633258023) (lf 1117005968225271886) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907539) (lf 9298140900131284402234) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775325369) (lf 9003083039456151584776) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1252047979033116695) (lf 837759151089598488) (lf 1107993268392067122) (lf 1252047979033116695)) (node (lf 12685058221) (lf 6862900443329807499280) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 1157540562485264398) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 9076861010750892507148) (lf 3227907) (lf 3227907))) (node (node (lf 999903581619609750) (lf 1080950779504255006) (lf 130857722298476) (lf 999903581619609750)) (node (lf 116561924366530) (lf 6863008536317934354460) (lf 116561924366530) (lf 116561924366530)) (node (lf 2900034) (lf 141300398063666) (lf 2900034) (lf 2900034)) (node (lf 3326245) (lf 82465788215318) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541666230281) (lf 3228003) (lf 134148203626522) (lf 22541666230281)) (node (lf 131403519221903) (lf 837769590745808950) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 954857687458938924) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 74770146344968) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837191354318991) (lf 131952334995523) (lf 1062964968028782628) (lf 927837191354318991)) (node (lf 8120639543) (lf 116556688949315) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 1080981566769725526) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067163867) (lf 945832893064888332) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10330428900450345598984) (lf 756694358065217564) (lf 1062964968028782642) (lf 10330428900450345598984)) (node (lf 8523341855) (lf 7600761203478323494936) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 1157554856673509398) (lf 16980353181) (lf 16980353181)) (node (lf 3227913) (lf 1071934784021938190) (lf 3227913) (lf 3227913))) (node (node (lf 10773132750418941878276) (lf 927833887450095656) (lf 9076870068527682142312) (lf 10773132750418941878276)) (node (lf 15638077637) (lf 9150566931048665137180) (lf 15638077637) (lf 15638077637)) (node (lf 16712016041) (lf 945863684692525124) (lf 16712016041) (lf 16712016041)) (node (lf 3522863) (lf 1062931982679572502) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9530605707) (lf 3375473) (lf 16509747226) (lf 9530605707)) (node (lf 3288670225) (lf 954865386523361338) (lf 3288670225) (lf 3288670225)) (node (lf 8043744303020015894674) (lf 9298239972726016966702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004367540) (lf 1071931485487153160) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 97316510998665) (lf 837759150552727568) (lf 135247849472038) (lf 97316510998665)) (node (lf 16711622809) (lf 119857707204698) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 134151224172660) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 1062926485121449996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 32437673615371) (lf 981874339434151964) (lf 129755526299716) (lf 32437673615371)) (node (lf 1056825) (lf 8043618169236979400728) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 2105370) (lf 14967038159) (lf 14967038159)) (node (lf 3522833) (lf 1098956382188912654) (lf 3522833) (lf 3522833))) (node (node (lf 31338833174537) (lf 837764099630121004) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 6715425577628246376478) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 17248911468) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473729) (lf 1071939182068645910) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112710479093899) (lf 3408249) (lf 311332) (lf 112710479093899)) (node (lf 168229171789875) (lf 981896879892283468) (lf 168229171789875) (lf 168229171789875)) (node (lf 134705007206611) (lf 954863185017077814) (lf 134705007206611) (lf 134705007206611)) (node (lf 136356019716278) (lf 9224263824355973709832) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 12147990681) (lf 1134996725959720976) (lf 16509747238) (lf 12147990681)) (node (lf 16778772667) (lf 138546921832515) (lf 16778772667) (lf 16778772667)) (node (lf 67626206978075) (lf 10805673996) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186634747966) (lf 8707754992490189996044) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14832607389) (lf 810737553727979550) (lf 137452242026566) (lf 14832607389)) (node (lf 2105521) (lf 8855148809891132719132) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 129749620129825) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 115458251046926) (lf 3375389) (lf 3375389))) (node (node (lf 3154485259) (lf 819750794189783086) (lf 3154485259) (lf 3154485259)) (node (lf 1062970472298815628) (lf 837756400565698590) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1648386740299874350) (lf 1126029660020228204) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3391821) (lf 8560235088593331830806) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597579) (lf 3473755) (lf 311322) (lf 1597579)) (node (lf 1062952877965025420) (lf 918833290969448500) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1071978771065200782) (lf 1080956278002286632) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 9445818464107209818288) (lf 7305550239107557474312) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9961593105864873598986) (lf 3408255) (lf 1044943972181000228) (lf 9961593105864873598986)) (node (lf 135802102669463) (lf 1135020368882270286) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427317907479) (lf 9298276008120105762874) (lf 65427317907479) (lf 65427317907479)) (node (lf 136904835801273) (lf 639588116256112652) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 100615985504407) (lf 963859940656201752) (lf 1062958370958917682) (lf 100615985504407)) (node (lf 16980091053) (lf 9297870661063897497616) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1071934785297694734) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 675618011981463566) (lf 3293443) (lf 3293443))) (node (node (lf 270367) (lf 1134993975838007326) (lf 134156391448686) (lf 270367)) (node (lf 1468220762757849154) (lf 7600896313666168111132) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1990851) (lf 141302814277682) (lf 1990851) (lf 1990851)) (node (lf 3260711) (lf 945838390623027222) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10268844169) (lf 3178857) (lf 13153894426) (lf 10268844169)) (node (lf 130853696299150) (lf 954863187500105782) (lf 130853696299150) (lf 130853696299150)) (node (lf 1974481) (lf 1116987274044571692) (lf 1974481) (lf 1974481)) (node (lf 1675407239156768820) (lf 882780298319003656) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 26939175854093) (lf 684626312694005776) (lf 1071984262045827108) (lf 26939175854093)) (node (lf 3825541145) (lf 1117010366271782998) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 9298276025712291807322) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135045111048913114) (lf 76968364376076) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 10268893321) (lf 810737553593761820) (lf 1126029657402867762) (lf 10268893321)) (node (lf 12819292335) (lf 6198817661073102192664) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 1107967980363235350) (lf 6376087631) (lf 6376087631)) (node (lf 3195149) (lf 9529753614) (lf 3195149) (lf 3195149))) (node (node (lf 1315079681447600132) (lf 981877088682983464) (lf 9224480053213180903534) (lf 1315079681447600132)) (node (lf 15637979273) (lf 1116978477951549468) (lf 15637979273) (lf 15637979273)) (node (lf 16846282987) (lf 1157560357318737988) (lf 16846282987) (lf 16846282987)) (node (lf 3277107) (lf 1125982378402283542) (lf 3277107) (lf 3277107)))) (node (node (node (lf 24740152582149) (lf 3482023) (lf 1126027458379579418) (lf 24740152582149)) (node (lf 11879702697) (lf 981886979388497978) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 7896026217641687826484) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 9127215112) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252850316) (lf 927820693310562320) (lf 1071964470836232230) (lf 7674638256168252850316)) (node (lf 4228341811) (lf 1135039058432458864) (lf 4228341811) (lf 4228341811)) (node (lf 14564384981) (lf 74769341095944) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245789) (lf 1062926485121548300) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10404224882845128286218) (lf 1080949679992627228) (lf 137452107808836) (lf 10404224882845128286218)) (node (lf 1564857) (lf 1134990677437808664) (lf 1564857) (lf 1564857)) (node (lf 778333) (lf 141303619682330) (lf 778333) (lf 778333)) (node (lf 3277079) (lf 1062927584633176078) (lf 3277079) (lf 3277079))) (node (node (lf 89464347826477860678582308) (lf 954857689941966892) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12249124504285802504204) (lf 6863008537417445982238) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127393965) (lf 17249026170) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178821) (lf 8781532967083465801750) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112711552868493) (lf 3506553) (lf 135247849373732) (lf 112711552868493)) (node (lf 64325255864371) (lf 1135019267223158860) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443416787) (lf 1080963974583681078) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 130851011411976) (lf 2039929) (lf 2039929))) (node (node (lf 98966516727954) (lf 79173293465616) (lf 1126015363751493670) (lf 98966516727954)) (node (lf 4094124061) (lf 6346364587667236257808) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844770185242) (lf 1157554856002420748) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2105473) (lf 115458116829196) (lf 2105473) (lf 2105473))) (node (node (lf 34636696870935) (lf 837756396606275614) (lf 9224434995226674561094) (lf 34636696870935)) (node (lf 565315) (lf 6862945485923151052828) (lf 565315) (lf 565315)) (node (lf 2105567) (lf 135247849357345) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 134149948997646) (lf 3490077) (lf 3490077))) (node (node (lf 163831125229612) (lf 927837191689322542) (lf 163831125229612) (lf 163831125229612)) (node (lf 61028331806735) (lf 8043744273325080887326) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913600174) (lf 1126030756914511905) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3408207) (lf 9076861016248450646038) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 872488965) (lf 3408225) (lf 134148203528218) (lf 872488965)) (node (lf 3288719399) (lf 981883685752750132) (lf 3288719399) (lf 3288719399)) (node (lf 7583965263) (lf 783720901618548780) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 9224011622776840503304) (lf 16846332147) (lf 16846332147))) (node (node (lf 113810124972175) (lf 3539327) (lf 1126008766681628708) (lf 113810124972175)) (node (lf 1107989974287310998) (lf 981901277938794580) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415315) (lf 954875279644983372) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854496202495295672) (lf 9076437672385918910476) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 118209782210711) (lf 1080953530968047640) (lf 14093533234) (lf 118209782210711)) (node (lf 4228341807) (lf 8043618164838932889616) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 1157562552718147598) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 8781325797102559870990) (lf 3416479) (lf 3416479))) (node (node (lf 1319071) (lf 783718705078321192) (lf 137455463252086) (lf 1319071)) (node (lf 14564253893) (lf 9150422815860589019164) (lf 14564253893) (lf 14564253893)) (node (lf 1908841) (lf 135247849472033) (lf 1908841) (lf 1908841)) (node (lf 3522857) (lf 1098960780235325462) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1138699) (lf 3309929) (lf 13288128538) (lf 1138699)) (node (lf 1450033) (lf 1080963977066709046) (lf 1450033) (lf 1450033)) (node (lf 50033618231379) (lf 8043618181331607306286) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576181) (lf 1071931485487136776) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44531361882121) (lf 878288798419763216) (lf 1108016358136594468) (lf 44531361882121)) (node (lf 12416639145) (lf 117660831432790) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 1135039055949430896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 9395535884) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563877001) (lf 837755297094647836) (lf 1126035154961088562) (lf 14563877001)) (node (lf 516153) (lf 6862900447727854010392) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 2416189466) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 1107963581577854990) (lf 3211535) (lf 3211535))) (node (node (lf 161631833489447) (lf 1080956277062393896) (lf 161631833489447) (lf 161631833489447)) (node (lf 972891882010476680) (lf 6862945487022662680606) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 68727060930605) (lf 1157552660871446598) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424565) (lf 10066640918) (lf 3424565) (lf 3424565)))) (node (node (node (lf 42333143932933) (lf 3277173) (lf 1099009158747635738) (lf 42333143932933)) (node (lf 11879686289) (lf 1116994970222878778) (lf 11879686289) (lf 11879686289)) (node (lf 12544200349672429731908) (lf 1080962875072053300) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1684415537923153974) (lf 1107960283043086344) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1728659) (lf 963877532305375248) (lf 1071965570347876390) (lf 1728659)) (node (lf 8254873651) (lf 131949851967555) (lf 8254873651) (lf 8254873651)) (node (lf 1777877) (lf 1044909887320236040) (lf 1777877) (lf 1777877)) (node (lf 9445872513900345131228) (lf 8560172032700990390284) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33537051025421) (lf 1134996726765027356) (lf 9076870048736472842308) (lf 33537051025421)) (node (lf 1548473) (lf 6641539521041959993372) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 17247289380) (lf 761945) (lf 761945)) (node (lf 3408153) (lf 107761669537806) (lf 3408153) (lf 3408153))) (node (node (lf 128105521160329) (lf 1080958479508570156) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323533) (lf 7527109338470707314718) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 1157560358258262098) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3342661) (lf 7748524306153106620438) (lf 3342661) (lf 3342661)))) (node (node (node (lf 918828891648401546) (lf 3244411) (lf 127550328553508) (lf 918828891648401546)) (node (lf 11363716799950966136882) (lf 112163273293900) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705007206597) (lf 918836587021303866) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 8560235080896750436360) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116560313417880) (lf 878288798956634136) (lf 1099009158747635750) (lf 116560313417880)) (node (lf 8389107765) (lf 5829873768000938803216) (lf 8389107765) (lf 8389107765)) (node (lf 122060556427474) (lf 78067741761550) (lf 122060556427474) (lf 122060556427474)) (node (lf 1056881) (lf 135249326424076) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798358) (lf 954852741804097566) (lf 134154512400466) (lf 86441664369572614550798358)) (node (lf 1630403) (lf 8043555121041219354652) (lf 1630403) (lf 1630403)) (node (lf 2105565) (lf 2105382) (lf 2105565) (lf 2105565)) (node (lf 3473695) (lf 9076743918260092289038) (lf 3473695) (lf 3473695))) (node (node (lf 1417261) (lf 963877534318641198) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720590862) (lf 981871588641816606) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 62129856946281) (lf 5239505895649074839560) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195219) (lf 9076897045045469675542) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 4630618117) (lf 3514795) (lf 108856349179930) (lf 4630618117)) (node (lf 7449468967) (lf 1135006073083625524) (lf 7449468967) (lf 7449468967)) (node (lf 7583965201) (lf 837764097147093036) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 82472499068936) (lf 16846315731) (lf 16846315731))) (node (node (lf 113811198828687) (lf 100066497421366) (lf 15972810788) (lf 113811198828687)) (node (lf 1515577) (lf 1135023665269669972) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1135019264740130892) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727731871803) (lf 76969169600524) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386419859607) (lf 89620399243288) (lf 16375513138) (lf 963870386419859607)) (node (lf 4228309023) (lf 5829873772398985314328) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1157532866440626198) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 78068681228302) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 837761900606865448) (lf 9224435001823744327762) (lf 29140078370853)) (node (lf 14027382921) (lf 918820094346887196) (lf 14027382921) (lf 14027382921)) (node (lf 197920146923560) (lf 13153894433) (lf 197920146923560) (lf 197920146923560)) (node (lf 3260715) (lf 82466727821334) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1812062219) (lf 3211631) (lf 15570108442) (lf 1812062219)) (node (lf 7583703087) (lf 100064014393398) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 918829989951537198) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 891787497707978760) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849072136) (lf 783715955024183312) (lf 115454224252966) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 1117012562409111619) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 141301337702433) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 1107962482066227212) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50029859676187) (lf 927848736091652124) (lf 9076689904751377694788) (lf 50029859676187)) (node (lf 499761) (lf 6715425574329711493144) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 141300398063642) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 945833992576614414) (lf 3408145) (lf 3408145))) (node (node (lf 31338833174565) (lf 92369916510248) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874766004360) (lf 8043555122140730982430) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1639378441399271468) (lf 14093918290) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3350935) (lf 1107967979624382486) (lf 3350935) (lf 3350935)))) (node (node (node (lf 86321394720907) (lf 3252619) (lf 1126035154961088538) (lf 86321394720907)) (node (lf 16174686353) (lf 102263037648954) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230532) (lf 9297996782744185028662) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775538359) (lf 108860778528776) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14295441555) (lf 1080953530431176720) (lf 15570108454) (lf 14295441555)) (node (lf 137451705696443) (lf 1135043458626453624) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777817) (lf 1157503178955145228) (lf 1777817) (lf 1777817)) (node (lf 9445872510601273245884) (lf 9076680866765797359628) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280076) (lf 774708756708950046) (lf 129755660517446) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 7600770212876601507868) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 1318948) (lf 1056857) (lf 1056857)) (node (lf 3522841) (lf 9224254820455253835790) (lf 3522841) (lf 3522841))) (node (node (lf 127555698237576) (lf 1135001672419401772) (lf 127555698237576) (lf 127555698237576)) (node (lf 130306960629901) (lf 8043618172535514284062) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574767) (lf 1126027460996972648) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260743) (lf 130851950936086) (lf 3260743) (lf 3260743)))) (node (node (node (lf 17043571204107) (lf 3391869) (lf 137447141163044) (lf 17043571204107)) (node (lf 134153036562613) (lf 981897979403911246) (lf 134153036562613) (lf 134153036562613)) (node (lf 9003002018649834406084) (lf 8043735281518988918842) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955257345633878072) (lf 8781695088973470040072) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47832447000599) (lf 783715955561054232) (lf 891820483057057842) (lf 47832447000599)) (node (lf 12685107381) (lf 6198817656675055681552) (lf 12685107381) (lf 12685107381)) (node (lf 137453853434066) (lf 141296773939214) (lf 137453853434066) (lf 137453853434066)) (node (lf 3162371) (lf 8707908114877520871436) (lf 3162371) (lf 3162371))) (node (node (lf 122606218043535) (lf 981874339568369694) (lf 130857453863016) (lf 122606218043535)) (node (lf 1459208065340948484) (lf 8043564128240474112028) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1777825) (lf 141303216980006) (lf 1777825) (lf 1777825)) (node (lf 3195173) (lf 8781713106670514438158) (lf 3195173) (lf 3195173))) (node (node (lf 7315234853) (lf 1116988376039227438) (lf 7315234853) (lf 7315234853)) (node (lf 131405666967695) (lf 819747499614322728) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991730552880) (lf 7748263089678137262088) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342675) (lf 294938) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 141841429250052) (lf 3424599) (lf 137447141048346) (lf 141841429250052)) (node (lf 103365905588364) (lf 95665967882286) (lf 103365905588364) (lf 103365905588364)) (node (lf 1071978771065200838) (lf 927833890671411240) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507057856689) (lf 639585916427550728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9961448981879765196810) (lf 3539325) (lf 1126007667169984548) (lf 9961448981879765196810)) (node (lf 65424633258007) (lf 1117005965339246659) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 981886981804605498) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238745) (lf 9076897037348888281096) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 87421443301523) (lf 878304192119652376) (lf 1126007667169984562) (lf 87421443301523)) (node (lf 12685058205) (lf 7526983229984559317008) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 1157552657113350158) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 9224434963340837355532) (lf 3252619) (lf 3252619))) (node (node (lf 999903581619609742) (lf 1116982328389730334) (lf 134156257230956) (lf 999903581619609742)) (node (lf 1630279) (lf 8043600157037493141532) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 409633) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 82465922433046) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188972292932182020) (lf 3260771) (lf 135247849472026) (lf 1188972292932182020)) (node (lf 131404458745999) (lf 918834390481076278) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712333) (lf 981879285223211052) (lf 1712333) (lf 1712333)) (node (lf 66528305913909) (lf 9127018504) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354310794) (lf 138549404860483) (lf 1098993765584617508) (lf 927837191354310794)) (node (lf 3825639465) (lf 981902377450422358) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 1135024762298269782) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067032763) (lf 1062926485121351692) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10330573028833030774806) (lf 774708756574732316) (lf 1108000964973576242) (lf 10330573028833030774806)) (node (lf 12819325111) (lf 8043483061248158040088) (lf 12819325111) (lf 12819325111)) (node (lf 9298154428528259072156) (lf 1157555956185153558) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3260681) (lf 1125977980355690510) (lf 3260681) (lf 3260681))) (node (node (lf 1315079681447624741) (lf 954855490918711336) (lf 9224444021117626990696) (lf 1315079681447624741)) (node (lf 14027366537) (lf 9298140883638609985564) (lf 14027366537) (lf 14027366537)) (node (lf 136355549880488) (lf 1157540566109143108) (lf 136355549880488) (lf 136355549880488)) (node (lf 3162419) (lf 1071939182068531222) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1155085) (lf 3408241) (lf 16778215450) (lf 1155085)) (node (lf 7583703081) (lf 963872585778118714) (lf 7583703081) (lf 7583703081)) (node (lf 8929188018558074372242) (lf 1080959576537169966) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513849524) (lf 1098953083654029320) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 114908697043081) (lf 918823943845543952) (lf 891820483057057830) (lf 114908697043081)) (node (lf 1531963) (lf 119855223881795) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 137449759055994) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 882782497342373900) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50029859659787) (lf 981870486714081308) (lf 130855037943876) (lf 50029859659787)) (node (lf 401441) (lf 918817895323631640) (lf 401441) (lf 401441)) (node (lf 14967038111) (lf 141301337702426) (lf 14967038111) (lf 14967038111)) (node (lf 3162391) (lf 1125977980355788814) (lf 3162391) (lf 3162391))) (node (node (lf 57727112241161) (lf 918828892922937388) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468941) (lf 6862999530218191224862) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091597) (lf 17248927854) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506497) (lf 1107967979624480790) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112711552835723) (lf 3424633) (lf 115454224154660) (lf 112711552835723)) (node (lf 168229171806259) (lf 981896882039767116) (lf 168229171806259) (lf 168229171806259)) (node (lf 14832804051) (lf 963870384271835190) (lf 14832804051) (lf 14832804051)) (node (lf 1117028513516011702) (lf 115457848393736) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14295474329) (lf 1134986279256612880) (lf 16778215462) (lf 14295474329)) (node (lf 1548349) (lf 138551552360572) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 17248124940) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634616894) (lf 9002902897670079692812) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990895282853224588) (lf 819744752982736926) (lf 8781596043866528170054) (lf 990895282853224588)) (node (lf 2105505) (lf 9150296715071022415900) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 141303082745892) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 127552879132686) (lf 3391773) (lf 3391773))) (node (node (lf 3959791627) (lf 837765199141748782) (lf 3959791627) (lf 3959791627)) (node (lf 1062970472097415308) (lf 8043699237328807100446) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507191861423) (lf 1157562559026380908) (lf 132507191861423) (lf 132507191861423)) (node (lf 3457357) (lf 8707809041183276679190) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335443) (lf 3539291) (lf 115454224154650) (lf 1335443)) (node (lf 129754989961356) (lf 927840490224205876) (lf 129754989961356) (lf 129754989961356)) (node (lf 8781650092566125265038) (lf 1134999473530830888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464106941382832) (lf 78074452492296) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 87420906365067) (lf 3441023) (lf 1062958370958917668) (lf 87420906365067)) (node (lf 135802505322647) (lf 113260637438030) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 1116994970625966138) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812360920) (lf 78074720927756) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 118208171548823) (lf 963877532842246168) (lf 1071965570347876402) (lf 118208171548823)) (node (lf 16980091037) (lf 6862963493724590800912) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 1157555955648282638) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 675618012786769934) (lf 3318163) (lf 3318163))) (node (node (lf 270365) (lf 89620801896478) (lf 135255903092846) (lf 270365)) (node (lf 14430101703) (lf 7822257242551085383708) (lf 14430101703) (lf 14430101703)) (node (lf 1990819) (lf 141303082745906) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 1044917583901573142) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11342585993) (lf 3211625) (lf 945863679390810138) (lf 11342585993)) (node (lf 1071961176731410574) (lf 963870386754863158) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712273) (lf 1135001672554086444) (lf 1712273) (lf 1712273)) (node (lf 1675405039931916340) (lf 9127100424) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 44531361898509) (lf 878285499884830736) (lf 1071986461069115428) (lf 44531361898509)) (node (lf 8120639529) (lf 1135024764781297750) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068439) (lf 1117012562812010586) (lf 135804653068439) (lf 135804653068439)) (node (lf 1135045111048913082) (lf 76969169682444) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 14563877015) (lf 819744752848519196) (lf 1108016358136594482) (lf 14563877015)) (node (lf 12819292319) (lf 6346391613663047041048) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 1157560354231730198) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 1044913185855143950) (lf 3244301) (lf 3244301))) (node (node (lf 30239724216359) (lf 981877083783847976) (lf 9224480056511715786868) (lf 30239724216359)) (node (lf 15638077577) (lf 1134992876461064220) (lf 15638077577) (lf 15638077577)) (node (lf 137454927315179) (lf 1126007669787672644) (lf 137454927315179) (lf 137454927315179)) (node (lf 3309875) (lf 82466727837718) (lf 3309875) (lf 3309875)))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 1071986461069115418) (lf 24740957921293)) (node (lf 11879702673) (lf 981891933633462330) (lf 11879702673) (lf 11879702673)) (node (lf 51132995625029) (lf 819754096684089396) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827109511223) (lf 945830694041829384) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850312) (lf 954842291477438480) (lf 1107993268392067110) (lf 7674638256168252850312)) (node (lf 4228341787) (lf 1135039055815114819) (lf 4228341787) (lf 4228341787)) (node (lf 1777879) (lf 10805641224) (lf 1777879) (lf 1777879)) (node (lf 139105067245757) (lf 1098955282677383180) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10404369013426366930954) (lf 1080971123422527516) (lf 8560235113882099269700) (lf 10404369013426366930954)) (node (lf 1564849) (lf 6198817663272125448220) (lf 1564849) (lf 1564849)) (node (lf 778329) (lf 141303753916442) (lf 778329) (lf 778329)) (node (lf 3293463) (lf 1071934784022134798) (lf 3293463) (lf 3293463))) (node (node (lf 89464347826477860678582280) (lf 963864889196724268) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100344827939109294114897932) (lf 7896026205547059920926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399416012) (lf 1157552661676752978) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3195205) (lf 9076680872263355498518) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112711552966797) (lf 3539321) (lf 108856349179940) (lf 112711552966797)) (node (lf 33538661834789) (lf 1135019264605519939) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771141) (lf 1116992771602710582) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393833) (lf 134149546344456) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 116558702772370) (lf 734172511369134104) (lf 1071984262045827110) (lf 116558702772370)) (node (lf 8389107771) (lf 6420151563962208682000) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 1098966829160628236) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056895) (lf 129751768203276) (lf 1056895) (lf 1056895))) (node (node (lf 52228882915351) (lf 878304192522305566) (lf 127557442535506) (lf 52228882915351)) (node (lf 581699) (lf 8043537106642709839900) (lf 581699) (lf 581699)) (node (lf 1826977) (lf 17247387686) (lf 1826977) (lf 1826977)) (node (lf 3359007) (lf 135249460641806) (lf 3359007) (lf 3359007))) (node (node (lf 163830319906826) (lf 927848737299611694) (lf 163830319906826) (lf 163830319906826)) (node (lf 61028197523471) (lf 8855419026968287068190) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436039342) (lf 1126030759531855982) (lf 131957436039342) (lf 131957436039342)) (node (lf 3457359) (lf 9224434968838395494422) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 2483101701) (lf 3440993) (lf 135247849373722) (lf 2483101701)) (node (lf 3288719375) (lf 981891933230809140) (lf 3288719375) (lf 3288719375)) (node (lf 5436465169) (lf 819749698637578284) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 675614713312362504) (lf 16443662547) (lf 16443662547))) (node (node (lf 113811198713999) (lf 94568939282476) (lf 14093533220) (lf 113811198713999)) (node (lf 135252279746710) (lf 981901280086278228) (lf 135252279746710) (lf 135252279746710)) (node (lf 119311441748119) (lf 981896877409255500) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 7231799293808627335180) (lf 2056315) (lf 2056315))) (node (node (lf 819742003801809042) (lf 1116982327987077144) (lf 15570108466) (lf 819742003801809042)) (node (lf 4228341791) (lf 918813497277120528) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 82465788272662) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 9076473702282449567758) (lf 3449251) (lf 3449251))) (node (node (lf 1319069) (lf 783718698635870248) (lf 9003056058540317540434) (lf 1319069)) (node (lf 15637995717) (lf 9297996768450533867548) (lf 15637995717) (lf 15637995717)) (node (lf 66528037642281) (lf 141303753916466) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 1107967979624284182) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006739467) (lf 3342697) (lf 945864778902454298) (lf 1006739467)) (node (lf 3288719405) (lf 1116992774085738550) (lf 3288719405) (lf 3288719405)) (node (lf 1522263958689046594) (lf 8855274920576303972398) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 134706483601589) (lf 1107960283042971656) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 82208726765350394861289480) (lf 756694357259911184) (lf 107756703334438) (lf 82208726765350394861289480)) (node (lf 12416639129) (lf 1080983768276009050) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 1135043453995942008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1130536563082215610) (lf 945832893064970252) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 7969822190145161576584) (lf 878304192388087836) (lf 108864805060676) (lf 7969822190145161576584)) (node (lf 516145) (lf 7895918115857467949080) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 17247272986) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 78068681326606) (lf 3244303) (lf 3244303))) (node (node (lf 161631833538599) (lf 1116985077504344104) (lf 161631833538599) (lf 161631833538599)) (node (lf 1044949476048404616) (lf 8043537107742221467678) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 62129722466349) (lf 1062958374515998790) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359031) (lf 945838390623125526) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42334217805837) (lf 3309941) (lf 1108016358136594458) (lf 42334217805837)) (node (lf 16174686381) (lf 1135009371618508858) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262711230546) (lf 1135006070600597556) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684412239320891446) (lf 107761266884616) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14161207443) (lf 981874338628845584) (lf 1107994367903711270) (lf 14161207443)) (node (lf 67623924949019) (lf 131954482593904) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 1157554855733985288) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345131196) (lf 8707745985290935238668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51129237069837) (lf 1135014318951071772) (lf 9224444001326417690692) (lf 51129237069837)) (node (lf 1548465) (lf 6715326497336932417564) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 3355738145) (lf 761937) (lf 761937)) (node (lf 3424537) (lf 8560172033800502018062) (lf 3424537) (lf 3424537))) (node (node (lf 101166882300040) (lf 1116987276527599660) (lf 101166882300040) (lf 101166882300040)) (node (lf 130306960629957) (lf 7600896314765679738910) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399170220) (lf 1126015366369067090) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3162439) (lf 115458787917846) (lf 3162439) (lf 3162439)))) (node (node (node (lf 918828892453707914) (lf 3277179) (lf 129749620244516) (lf 918828892453707914)) (node (lf 11363716799950966136868) (lf 954876383787122766) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804037) (lf 8043708259921224646714) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955258445950943288) (lf 8707809033486695284744) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237015) (lf 756694357796782104) (lf 1108016358136594470) (lf 1237015)) (node (lf 4094009373) (lf 6862891436130552741904) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051474) (lf 78073982910478) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105597) (lf 137448349712396) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614550798350) (lf 954849988058832926) (lf 135254024044626) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 9297933718055750565916) (lf 1728707) (lf 1728707)) (node (lf 1810593) (lf 127550328455201) (lf 1810593) (lf 1810593)) (node (lf 3490079) (lf 8707908115977032499214) (lf 3490079) (lf 3490079))) (node (node (lf 3288703013) (lf 981880387217866798) (lf 3288703013) (lf 3288703013)) (node (lf 12322920488879407095822) (lf 1080950780444147742) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 62129722695761) (lf 630578717038575624) (lf 62129722695761) (lf 62129722695761)) (node (lf 3227987) (lf 9224480004834669281302) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 4630814725) (lf 3539297) (lf 409626) (lf 4630814725)) (node (lf 7449468943) (lf 1135006070465912884) (lf 7449468943) (lf 7449468943)) (node (lf 14027448525) (lf 918828890439909420) (lf 14027448525) (lf 14027448525)) (node (lf 1126035163149394130) (lf 8559964864919107715080) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 783713206245908618) (lf 102265520676922) (lf 16375513124) (lf 783713206245908618)) (node (lf 3825655861) (lf 1135023662652096579) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 1135020364251758670) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243499579) (lf 882782497342177292) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386419851410) (lf 734173611149213724) (lf 16509747250) (lf 963870386419851410)) (node (lf 8523341879) (lf 6346382606463792283672) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 10066599958) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 9529671694) (lf 3383707) (lf 3383707))) (node (node (lf 24741763391493) (lf 918826693899681832) (lf 9076870056433054236754) (lf 24741763391493)) (node (lf 15638143175) (lf 8043708243428550230044) (lf 15638143175) (lf 15638143175)) (node (lf 16712081641) (lf 13154656324) (lf 16712081641) (lf 16712081641)) (node (lf 3309867) (lf 891795194289356822) (lf 3309867) (lf 3309867)))) (node (node (node (lf 122891) (lf 3244399) (lf 15838576666) (lf 122891)) (node (lf 3288703017) (lf 107214598553654) (lf 3288703017) (lf 3288703017)) (node (lf 120410953375891) (lf 9298086850338686091310) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664330421) (lf 9127116808) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849055752) (lf 810737552788455440) (lf 127550328553510) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 1117012567442522202) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 141302814277665) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 1125976880844144652) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 32437539397643) (lf 954852741669879836) (lf 9224263857341322543172) (lf 32437539397643)) (node (lf 499745) (lf 7896017195049270280216) (lf 499745) (lf 499745)) (node (lf 14967070935) (lf 270362) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 1044913185855160334) (lf 3440913) (lf 3440913))) (node (node (lf 22542605918217) (lf 783720904101576748) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 774706005782396958) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 17248698450) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375425) (lf 891795194289471510) (lf 3375425) (lf 3375425)))) (node (node (node (lf 95117487743115) (lf 3277175) (lf 3355754532) (lf 95117487743115)) (node (lf 32439284441139) (lf 927853684363739212) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311307530437) (lf 837769594705231926) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775308983) (lf 8560181037701221892104) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147990675) (lf 1080943082922860560) (lf 15838576678) (lf 12147990675)) (node (lf 137451705696443) (lf 136350381621368) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711884953) (lf 1157507577001721868) (lf 16711884953) (lf 16711884953)) (node (lf 69827243729007) (lf 9224254819355742208012) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10478164998020239958028) (lf 774706001822973982) (lf 130855172161606) (lf 10478164998020239958028)) (node (lf 1515681) (lf 7822131141761518780444) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 2105380) (lf 729121) (lf 729121)) (node (lf 3244315) (lf 108861181181966) (lf 3244315) (lf 3244315))) (node (node (lf 1044936280432255112) (lf 94568939765804) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1062970472298815684) (lf 8855274911780210950174) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129856700463) (lf 1157562558757945448) (lf 62129856700463) (lf 62129856700463)) (node (lf 3293511) (lf 134150485868566) (lf 3293511) (lf 3293511)))) (node (node (node (lf 25840603766799) (lf 3416479) (lf 891820483057057828) (lf 25840603766799)) (node (lf 1499191) (lf 981897981551394894) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 8043744288718243676218) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 9003056017858387312648) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 47832447049751) (lf 878297595049787416) (lf 13153894450) (lf 47832447049751)) (node (lf 12685107373) (lf 6346391609265000529936) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 1157532865903755278) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 9003056020057410568204) (lf 3187075) (lf 3187075))) (node (node (lf 122608365592719) (lf 981871586225709086) (lf 134155988795496) (lf 122608365592719)) (node (lf 1459212463387459588) (lf 783712105525526556) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2105553) (lf 135247849373729) (lf 2105553) (lf 2105553)) (node (lf 3227941) (lf 9224434964440348983310) (lf 3227941) (lf 3227941))) (node (node (lf 7315234829) (lf 1116988373153112110) (lf 7315234829) (lf 7315234829)) (node (lf 131406606491847) (lf 8043618178033072422952) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279994892218925104) (lf 8707493781512778776584) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3375445) (lf 115454224138266) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p38716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c2d886f918de1bdc63886ed06b60d4c9878c4f0c86189417a82ab1be235ac2e28c610a1a1b2444087170f6a09d416a92ff85ba317a6b5c6f918de1bdc63892ff261e313c31285870c861bec51e85d7077e0f6c6b552ff8b0e1bec37c86f70afe15d41b2835b040e175c1f092ff08f6190297fd30525fd4c3e2c386f90dee0d841ad930f0c8209f2987c5ab0dee31c42ba856d06b60d4c0758b8905c213e462f8c6b261b050c985c69d1aa14c1637c8c6f0dee31c41b0835b260936ae6f882d51b2535ae6d58d6b2613007c1be93078b0a1f344388820a60b189413e8c4ea60733b40fd8d66a60315d41b3835b02cd4bfe678836506b635ac10381fb182d4bf61ad835305320b7a97dc35b06a6187416e52f985aa487297bc6fb0dee16a42e747f98876001c3fc88410e114bd601387870e4321c4390521fa44a06da3c8c791243e0e2a979c2830e054bc625392e2a5df14640b352ed8656061a975c5a10d294ba6283852b25554b9e12981d696ef4b9c17782eb16ed4b9e5b982f9172d4b9695687c2a5c70dd41c852c9884e4b22955d2ab02bd4b861a9856d030d4b7e1aa9274a54b4a942b252c7832e4b1a96ec37709694b1e28c92c6a5b30cb496c52db88424b2a96cc24d04514b5e0cb8301064e0da296ac32d05214b4e95c84f4a5a30d74967c34d04514b3630a8592a59715141c78408a5930e0c1da52c78a82160a962c3730a824afc95a46118df610b430852c38706146c1f052c18df6184295fc5130a2a0e1295ec7c1069147062c291c103dd4aee2fa85e2a56b108495a8582a5731114223861d09f14a6e94d8348a56f184c3324183832a060a95ac39508114ace1ba8012a563186433152af8e3a207a956c71710cd4aae2b2876710fe2052953c5010a564a9a954c1970a4601bc0b352a7898210d42b28455254b2054951c87f1001206e38d881b0ac94a860b3806300254a7e2b484088fd320743f4414d83c6053294ec29f0ca60d24930929b8f7e222644588888e9321cc3a447b390fe1eca94cc27706921ecc43f87c0a52f136c349529582a21fdc3afc85d0ebd4a4e263845ca52316ac2ea528f88f609f2946c5a50d294a2e2d585d2a513094c1828206a50f066490b857b06d14a160af82770ed24a0e43487b4a50318642c9527f860a09f20c0c195030149f62d58592a4f71db41a4871b0f8d49e62a184f4a4ef148436e5275864e0b6a92cc37324b149ce420879ca4e30dcc00941378332137409b5217833204da3c4d2170f1149be93387daa4db0bec92f526b811a49a63c5926790ba1cda932c0d50025498e2d685928dd71bbc29c86eaa4c31bbc375525f8de214441a4815f0f82497643f8766a4b70d24425884d0f894966235844890eb1fdc42bc85d10e91fae44587ea8ff71fec318870f10ad20e64388838a4af48940d948239046161292ac78d0e9b21043a6520f8c36483a3efc8110fbd494e020924b23a91c163828006a4a300fc10d81f2a49f0304050524da38647523d0d1fd0f0d1c4e38987a0a4971e7c924c0070e1b1c3c38652478e261e4291ec791071a487e38987e08e6b21cc39a47038e0606da14cc353053216b437b835b243e48f2906c285241a480a922c36f0df61be42d381b9071206cc921c7df10221e3a90fc353053216b437b85750ada0d6c27a861d243d490637d85e8a47f1f6490bc8730fe90a6637b835b06a60a6490b923d85b61aca91dc7cd0dfe1bf637e8006a473007c0d6479b803e1c1e3cd81a90e0e1dfa91bc37108a248823c2c7130f0948d68e181eca4670dc421c5231a3fa1e5a917d1e30fe5477600391dd03591c2e133870b0f5948b61b886250c46099490d8438a45720443fd522990821fe290bd2170aea15b427a4827843a07ba385c70b104e0dc42c2522785a647ba912c5850f1221cc411522381a6004a910c4390ff21c2c900521f85b61aba90ec3710876099c90dc7fb10221eba90cc221036d485e14c86f70c3a475c3575215850a4812909c1c10369484614291ef8b0a47bc133520f8df20d841a986630cca12a414847038f121c0c3d48266a41b06dc905d1b90f51482613192078f521c0c3c481b4a40b0a0c6975203850a099a900c8270b0947fe3d391fd90e21dea8fdc0df002547e68fa91f7a3de16128fac27304c947ce37c86f708da19028f8c58504ca47be41391ed90821eb28f5c85d0e0947961bb91e4a3d3470c0f851e78086028a8f2c46b07090a6637b85870b56475c14c86b0a3c721c43e651e18df212943314deb808603040514a079bd60a146c849f387060f7a21fc57f0ada035c2538391023e103404d8012853315d42b684f506a60d9411585870df235146e38dc5008208748f182990cc61994254847f087e09fc69081b70f121e34381870b0f321d340f7810503fe05ac67391db1a050a6637c836106a6372c2c291b5140e27fc8f0864d0532129c4f951e3904a1c1c3cd91d505a6362a8f0c6f913ca281c32789fea3bf06ac00391dd8ef621c437e51db8b1616248ecc0430025475e1ad835305b5475602081f2a3a716141c691d19046473e43987d8a39b16148e081f2a39721743cd51c9904a16128e3c4a7089547168db91c38b0a47063cd91bf90ba20928dec21d236e06dc8ddc799237321cc3c451b7808208740f951b586de36ca8d9c36506c207628d8c38f0765) (ReplayFast.packedGroup 6 0x31bc1b28361072e37642cb81df17f92d0e4008c610f6a00842bf836706ca2d0a51ec80118c21ed4010857f06ce0d9451e8b4381a24c145894a3d8f6a00842bd857f076a28f437d8c6d0dee31c44008c610b661ed401084850afe0d9c1b2800900864b846a580cf1a122f4c589816b01023494631838f023d28f63da80210af615fc1de85950df631b437b8c71100231842d986f918de28ec51f80131686038c3128c4e90031ed401086fb0df215fc2bd8a3d10020e0c2d383bc90031bec63686f918de28f45fe8597055e121437b8c710dda15fc2ba8c650c46131c284867d10ca1c54400845d06f20f7a51ec7b500420d941b08a3d0b2a078251ed315090a4c846f083bf1bb22e243da8485147a1be437b857b0ada192432082690c26185c6f18dd11b1e098c3d386ff0f9a4c946d483971b7212cc2438c66a64b00641be4b89890a15fc2ba89f296871be463786f718e228ec51f86ed1686004c07180e1189e2e24155931aa643121437c8c6f0dee31c42bf85750c4627cc6325315890a15fc2ba931507bd4c76071801296871be46378a3b147e132c5a180dd00254c5637b8c71262a1be463786ed06f20e0c6328623098e142498e85950cfa219438a880108b94c763da8021182f0d941b081e08f6b1be463786fb18da0d941b087b50b2a165c5fe8c1703c14c5e38a87e507994c1637d8c6d0dee31c42d9848506ca0d6c67680532649305e37d8c6d0df231bc3da859717fa00bc589803116864c74990857506ce0d6c98b93292656305c0279304a65712141b2835b04214ca637b8c71090a1bec636836506b633b42da93258422305a98bc6fb18da107437c8c6f099606440238c5f817e219e39f87170eae04aa3dac4850df631b437b8c710afe15d498b85b50b66305c630931510ce317c1f4804700da01bc5898b890326092428882fb0f6a1cf438a876702bd4c5637d8c6d0dee31c42d98c610b6a305c24286f918de28ec51f857b06ca0d841ad82b1263a2d0c90b821101a6019c00948678df231bc63284c70dee31c431186fb18da4c5c2d98c610b6a305c24286ed06ca0d6c33e88670e2e1cfc99493151626092499253298df231bc63284c70dee31c431186ed0cfa219c38b873f0df631b498b85b318c216d460b848506ca0d6c990932584221ed6023806d1626064c3da5317890a1be463786fb18da1bdc63886ed19ae37641d183ad26424c94424871710ce4c7498b8c650c46131c33e53178df231bc2428cd7263a37641d183ad0df631b4990932510921c5c3c98da91b7228f422693170986132c5a1803117fa074400f838b06fe4c9e8f187d6a63b0abc1588bfd00622d0a98bc48519ae37641d183ad0df631b4990932510921c5c433875719821be463786f718e21bb433e867b0c4a4c746278129262d4c9624286fb18da1bb42bf85750ada17fc2fc8419082a10742ec8c6118c62c4c1f480c1081d4c86123824917fa00bc589531d81ee192c242857b0ada37641d18db90976123c6334c5f890a1bec63686f718e20e0c63085b319ae0eb46ec47b5883a02fa242c4850f6a16c437c8c6f0df631b437b8c710dda15ec2ba856d0ba2173c62f931d0aaa156c26184c70996319c6328b43070611f431080e701d22e2432182fb0c261b2425b887d025a1c5498a8847162609242ff531d98be1bec37b87b50b9e1be46378c710af615d498e86210c4631941c1847ca63b12142d886f918de1bec63686f718e21bb42bf836706ca4c745c4818f0a220bec98d86c906820abc158887d110a2ff45a187150e36211c3b685ff02be10740238b130062034298ec6fb0dee1ed42e785d1090a16c437c8c6f18da1bb498e867d10ca219c43687150e2e1c6c43e88490eb64c845a181910256008498a8b132647092420e85fea6431bdc63886ed01ce03946328c4f0a124c7e17a86c8a63b0ac41558b4301ca313a98dc2fb0a2219f43648865263321fc43e531781d22d0a98ac57f06ce0d9403680d0a627188c26385090cfa115c9518864a6231be437d85a6a61f1f543c281aca5ff185c8f952fb8f4206d26d5c78318d720443e94c5f8df61bdc3da85d10df231bc6388a3b147e0d841ad835318d6164c30e927f189e18946d592fe890b1ed451d8a3f090a317c635c6170b25317e24286fb0df231bc3da86f718e228ec51f83610ba249fc62786250b264bec30e8dab18bd1d7638e875c890b121437d86f918de1ed42d886f718e21bb41b085d10b9e49fc627862505ea31ac1bc838318ca131c28486c911021c5c401845c98d71be463786fb18da165c5fe85950afe15ec2ba847d077a00c407a806f2601121637d87b50b6228ec51f86f70b9e0efc63585930df231bc37d8c6d0b2e2ff42bf85950af60ef40188b4309960ac40178b13083a09240c980210c421bdc63886ed0aea0d9c1ad84850c6e313c17a812b0eaa1d5c38a871710fa1cfc36480bf0a22011c982c1671711121637c8c6f09960ac437d8c6d083a09240c986210dee31c451e86ed18ca142409587550eae1d6c38a87170e36200439f881710da117422b80bf0aca19e400e837d090a19643e6887110b131ae37d86f70f6a173c63686f918de165c5fe85950dda15ec2ba856d06ca0d841bc83830c823194309861509e60784635802f07322c4c2598193083a4a9c6334d6b9b1a0b546ef47b58b56)) (q (ReplayFast.packedGroup 6 0x30f462b4c9582562f4c0af4c538f52216e439885a81c7038c37b86f90df619042c386130b9e2e2437d86f701c61be432085870b9e326451e40e3947a1bec37b857b0ada113423680e306d60dd42c48ad715ce173c2d98db91ba2363c51f84b31bc6121c55a4b9d85ae47ba51fc6f90dee184c33186650c8611fc13f8269086e1c2690d82628dff4c1c1bf46378dfe208221cc709000d06966928d8f06c20d4c14a8de3050e077a071c1a508da1f4c21c8a3d0df61bdc2ba836706b61c3c0ef80e30b0e163c30986370b9e2e240708a3f025a034c95080ec947f15ec2b684b7147e29d2071c1a50e1e077c2368a3d0df61bdc2bf857b0ada318c62984b714ea28fc5c48b9d0b9e4bdc5a380e323b610349714c638df21992629c1a50e1e1f4c21c812d01a6045c51e86fb0dee0d9c62985cf168e476c9704c5399322e22387c6f906c20d4c14882930c2612c433141a588da11343e98a3d0df61be437b857f0af60ecc0d286130cc6199432185a708fe09fc13481b90e1e1e540708d792412363a387c6fb0dee175c2e785ab03ea34f20d2c7d3087211b42268a3d0df61be437b857b0ada0d841a984b30526077c60f8a750e1e28fc5c485d7173a07d413485a7037206946ac92151aa9307e09680d3023528fe37d86f919291c3e6c2870f1b591f4e1b98a3e8f9b36e46e884871bc51c3e1438d1c887328f464d86fb0df2169c6c08d8b087232646d440e18df61bdc0708c53196910e61b281b9147a1be437b857f06ce10e4321864118da09a4226879518c603443e68d6719da069402b805315f510e60dc8a3d0dee0d6c1a98615087209a4387879505be373407082d519211f361b2835b0422038460f470f99ae379c6b3801903561dec37f87a705aa099221cc6170c2a0db40dc86f90dee1924226870f19ae37446f3801906fe1f3437f87f30872139c6a5470f86da28f437d86f71abe007c1bf87d30e1e1e0c0d485b70b7232d26c0c3610df61bdc97385d69a7b34f46ac81a51b0934f669e81a51abd34f66d38d3d1b6235ae27392f8834b0db400f81a51b560dfa660c5870c812e266c78de306c20d4c5c44c9b8afe15ec1de4c998dee32642d985b70f2a30ba64cc6fb0dee32d43ca80e0992f1be437b80e701ca192264acc750b6632cc649c651194931d637c86f7196e19446534c6d8df21bdc32180eb0c81314e2db8c2e983f1bdc37d8cb50afe0d9c1b2835b01a2084458d8c2f00a616dc67640e18df6038253acd97240a3602070c5b30b7230a206fc6f90dee038406f864894e715fc2bd83b4947f11ec1c24a3d8dee327451f86fb193228f42da8795183d28f653981b9262228f2539ca3f1ace29cc53a86f919361bdc64e8c53192a188c6f08649070a09a46d4801f18ce0df2629ca3f1b1e359c53986f919361bdc64e844d18a636a400f838118da1f3413486250dfe37843d387f30c8611b430986151ba2378c6f384370872194434e826698a728fc37c8c9b0dee32746378c530c4a11ec6f04c6f86c20d6c9474c6d8702319e6d581aa8e8b1c743a24c0586ca28fc37b8c9d0df632641ad8211183e16d49814a3d947a28fc3ca4bfd8326092420e80bf09962c5e1588866947b28fc37c8c9b0dee327437d8c9906ca0d8460f85b51bb2165c60281e1004200bc98186fb19322c5c20e8a3f0dee327460f85b519820be412186ed008e2ff405f873d147a1c5443e86c298cb47442c24c638afe0d9c1b2807900ee010c0674c61831e4a12627c4cb02552e266bc8293050a077a410c8210b0928fe37c8c9b0df6326437b835b06a6175c51f8b890b9e16ac94485a7180a0b742cb8d6b18e92e2637b86fb0df2326c64e8c53173a18942e785ab147a37c25a3c6f70df620042eb4b439b5606a251fc6fb0df2326c64c8047147e00845fe8b891686314c1558b9d1bb6330c2cb8c05005e00c458b8b47049210742658c5e973b1bec37c86f70c86161c2e74b43808e1bdc37d8a3f00422ff42d886f9187a173c2c385ab0c822d0c0758b9c987b0d841ad827c97fb1be464d86f7193a18943118c53192a03ac0748b9d168e063c28882fb02be132c158812b17a71d9c43f8754947f1be464d86f7193a2f4c3128a3f18a52f4e37b86fb0df2326c64c836506c22e240f08c050b2e173c2d58a3d1bbd2e2637b86fb0bae011c2d88c990dda15fc2b6836506a616542e792f70b562d0c5ce8069162e064c124841d0bfe213c38d8743017601ec117840d187a020c6494b438dee327437685750ada0d6c1a9818f0a220bec36488850e361db40ae82e109f231d40a18c9696271c644254a3f8dee327437c8c9b0c4632540758b9d05f616c428886ed031e011c0af876d0e3622143638a3d8d2e1bdc64e85750ada0d6c1a982e109f231d434e8c9690030d941ad82068f6b1bec37c80310b4d1e561b2835b0411121638e879483bf121437c8c6f0df631b437b8c71147e15fc2bd87b50042200463085b303be31943118de1070a0ef46d485a7003219240dc82691b1e098c3d386ff1ace1dec0d541df8afe1ed4010857b03be0eec2ca8a3d06f21bec636880118c2106437b8c710b66143437c8c6f147628fc376836706ca2d0c02383cf0fca1f9c38a8719108e220c2ff833d04921b245898625019e313c07191d883bf28f424286fb18da1bdc638880118c216cc3da80210df2) (q (ReplayFast.packedGroup 6 0x3294245848d19d2334c05a856482131bdc37d8cb505f6144437c8cb3004230a465086a902122d2c2658c1682131aa437b86fb196a0bec288818f01b61bb42bf857506ca0d6c084815b0eda1c6c44286c90b62084462346a9815a03dc37d85750ada0d9c1a9818517ee04ec09e8c8b195613e427a86ab0d521d9c5a5810923e63722614c0ad01ee1bdc37d8cb505f6144437c8cb30dda15d42b6836706a6188c2638c29030a2fdc09e8cab09f213d434b84330d8a325e4408ad78e2e2b5a614c6f90df632cc26386f7196a188c17d8511031e036c376857f0aea056c3b4876d0e2e1c6c401888508ba1b241bc83e1147a038c1e28cf0982f063c158812b17a6056a56bc80308ad1d9e37d83530ada02b407b8367030a2fdc5698ad70af603ec07c8ca503be10f425b86610b2502b637b86fb196a144405687150dda1be4659887d0ece16c46d68c5505f61b243108c3c8ecf02b438a8767182e325c37d80db06b60d9410881ff1851325e37d80db06b60d9410893031851311e1f280e11479305e37d86f7196a1f0617d80b18a2202be0c7815e815b1bec0c786f919661d540568b4b09960ac409340ad8df602b462a88650df232cc37b836106a602bc08480e91a52328426380b1054a077c14a86130c8102c61b081091a520d4c37c86fb19661bb433c864b052a077c97f8c46815f036c37d857f06ce0d940578b19025a0342057c6f90df632cc60b8ca5098620543b886f7196a14440c780db0dda02c419a82a503be04340968bf70a6e15940bc80b3015e3322058c8650df61be46598c17194a130c05887c10dee32d417d818f0dda0d6c1a98349021219e432881df021a2fdc18b8c9681631bec1a08245181a1be437d8cb30dda042409680b10cf9305e37d80ad18aa21943e086f7196a0bec0c780db0df232cc376857f06ce0d94087811117ee077c152831d0692042409680e901a2328458c84c7048a19f4602cc0d0163165460b40ad8f821dc43aa86f70df632d417d818f01b61be465986ed0afe0d9c1b286250556330c5a58c050a9e130c2638ca51942337c087811117ee077c18e834902f201ec0668b19015a02c266fc0db1a2a34a2056c6fb0af60d8419b8245015a30340bc803117ee043c90b40b18df61be46598c05098632942a7875519862d2c15587c10ee21bdc65a82fb031e036c3768cdf021e04445fb81df063a0d240bc8245016230340188cc8980b1be437d8cb305561bdc65a86250dda219433e875519862d2c67e86f70df632d437c8cb30c4a09a406d8c051a52192468ac0e308f63612602c5950df609a40a980db0afe0d9c1b2812d01a6034458c8051180a15fc2bd83bd070603ca67ec5950df21bec65982ab0dee32d431282fb0a22036c1b2836119be31840968cc903c207246064cc38556063c2658126992b04f49854c938322325262fc6f9256d311e37c86fb196615ec2b68d2f096e324a3ddc6f90dee11a430b86408edf0d2409487c30eaf21a43ab47418f860d22085c3670e81036e37d80db15ae2b4c91186fb0dee0d9c1b2835300861dbc11492e1188e2fdc03f8b1900c2017c51e85d701c2042c6bc40db8df6036c5a58d210df615b41b3836106a606141488bf701f2077a3b7c6f70df632d42ba856d06b60d4c0218cfd05320b8427c8d1519161a74655473f880617ba085c6fb06ca0d4c03d822902151c7e97283488217086c62341078322317a06ec75710d21cfa06dc04701b6041c07b86fb15a61bdc65a8ad70df232cc376857f0aea0d9c009804301ba4b845d58bf7031e144417d8db90ed21db438b871b10062214084871f1a9a1b240ef80e30b6204441ef8ca506f211ec261845d1941042637b86fb196a1be465986230c4a32840748c54820f03dc37d86f7196a1be465986ed020e0364085810901ae2fdc5d58ca503be19a42618651054a0c746a78dd51b2e04f409d922d191619e497e886f05161c743dd471f8dee1bec65a82fb0a22063c37685750ada0c74661815d0eca1db438f871b0ede22140ba86c50a621a5c27c8caa99871bec1ad835319851ede44587b69a9b1bec1b392e117ee0d6c1a98d4d198704ec64bc2db1915036e1b2836106b60d4c06d928681bb1bdc37d8cb50df2325c65940db808e1bec5698ad71bc2004c1b386f70df632d437c8cb30dda15d42b6835301aa037406d80d9030a328462a864917562fdc284862305ea330c6dc8d4d0eda04f438d8cab110a13dc34b86c49bc30d9c37b86fb196a1be4659856d06a6010c0c48bf723b62eac64bc0e7192e01940318ca1147a175c61486230b7237828edc18d008e1bdc37d8cb50df232cc376835b0a220bec6dc87670e2a1f048ed8c2900623034157823f06920c7418b81df24ea322a8edc6f70df632d4288818d008e36e43b387150e7a010c010836506b60d4c02f8067163228f420d80bf0476311c11792f7041137c61588679025621b46f3c81d0eb5378e11e85fe9bbf16a42f44d1d9a3a36fa6dcc2fb02bd36c606a84469b5b189498f4da98e3606443ad812a9b4f1bec37c86f70c82161c2e84d858afe15d41f04d818aca359e3ab8869102d1d0602192e08e331c643a04d55908a352e445876e9a7b15ec2b680d501a612d2692c5a90bd534762738d4499af081c2e8438586e60e1231bc6370ef5326e37b8de10df232dc65186271933) (ReplayFast.packedGroup 6 0xd9c02f80cf163615b42048c9f0102340a02fc6f70df232dc056802100be165c60787cd006200bc5a68b1b0562132c20e8107008e02b437b86f9196e017c2cb8c0f005e2c6c018857f0af616541d980db00c230f498080f480c3011c37b836506b60e0c64e8053040e30ba02fc6f70df232dc07181a50dee017c58d81930042018440e875b0df232dc2078c0f0062313c5a6440f83724c42030c6f700be2c6c3b687cd015a1bb442785fd0bb21c6a02fc1a5075a008406d86f70df232dc1b3857f06ca0334017802d008e303c5a682af0996018402f8ca3081e30bc0348baf10020bcc64c440f8dee327406d80ad0df607d42db85d71935017e37b8061193a1be465b84cb008e036c5718ae70af615d423e80d50026017402f8baf185e143c20740618dee1be465b84cb008e036c5718ae70af615d4030806d00d6004c6178baf05ee200465180d508f920062858c928edb008437b86f9196e02b41b3857f06ca156c2ab841d08322c6c64e80cd005e00b4036806b008e303c5a68c2f175e0abc207c2f7192506963e680ad0dee1bb42bf856d1a0e36d420781a50bfa10542048c9e834b008437b884b109a06945a6812d0ed906963ac886b197e36d437b86f9196e1bb42bd856d0562132c33d81290c96123c07b81a48f9b02b437b82470492303c0178b1a881f1bdc2bf856d0bb20fbc2078c9e8e3715fc2b6836506a61c6a3dac18717f11e5667c86f70f2a30bc0fe8d088edb1bdc2b6835306ce06245fc8d071a4605ac6a4471b881e08c437b8c9f015a312c2ef86f7193e1bec62585ef0106343a38bc84f0e1f20743a1448d8492107405d41a58976329a085c6f90cc5038e15782b1181e00c45a640df9b9e348c2448ca681b74bfc246871701be036c37b857b0ada0d841a980e30c261ed42598293169a31c460f8b6a81c71bdc57380e30e1e361457186f90aea15b40d28c6d02162ebc27a8bf9175632c238bc0df0e1e036c38ac57f0af60eca387c48d01be036c37b80ad0df21bb42bd85750ada0de43dd847b1946369c32086150c260eb427b84b31962329c21a87cd197a373c2fb92a6891b037c06d86f7185e1be42bd85750ada29cc3dd847b1946369c32086150c2612cc65387cd09ee32c421a8c5e81bf037c40041a58c864c7432040df8dee038c0378baf00ce1bdc5718ae700261bdc57286f906ce15d42b6835301aa034c27a818519622fe409e8c551a8e34ec3098c2881b7038c06d80470dee037c004810b00ca01840d28c2f0e2a123438781fd1ac51c5607186f70afe15d41ad8353072e0b6c1ef8c910ef2305c5fb448d8dee2fe45d785750ada0d6c1a9870f1bb235246d3848d0b5604ec23682df09ee2efa387c6f7175e1be465b80e3015a15fc2ba856d06ca0d841ad83530b2e303c0f0839900620f7c077848d0b5611b416f84f717ee2efa0d2c621015a1be4376836506c206945d68b7915f6090c17c85b5032610745bf887d0e2a1cf442380bf264600842ca859703c22dc20d2c0e30c4202b437c86ed0afe15d40c7851105f6057c3b387690b6216d438b83df185a200c1bc847b2526309206fc70f06ea188406d80470dee1bb42ba856d06ce0d6c1a9801301be03540698185188606946178b7905f6063c288815f0eda1c6c44286c50d2e0b7c27b8b88834b0d4c2b68367030a02b437b81a50b6a2ebc5fc8c550c26311a62ac6f70df232dc2bd856d06c20d4c25b8295194e077c32880ff1a5d311e37b83530ada0d9c0c280ad0b6a2fe437c86650cc609fc23f8c55188e317e0fe8d6098ab07f46ac4c47988e07f469b4c47827a04ec90e4c438df21bdc6d3848d263a161c32141a58df21bdc0d28d8f1ba2184c1b88c288ecf14446dc8c1d0d911c3e05686f70b162b8c4ef870f091a16d43b346a98df61bdc3548a3c96d71bdc63a8b6b194d30a651f844d0c81309e28882fb0d92056c60ec885175320743b64b998c26164a5b5c0fd1a5d2c465888ba9173205245b54b1196222f9409e8c86982f1bdc30a86b0981b0e0c1f44c0586ea035c30b91c697ef2fdc601c2d905a6366a084c6f702111de637b85750ada13e427a85ab0c3a1aba38ec71d0ef12fde6a882d51a752efe6438be5175704f46a24b898dee30bc5df8c27192a3072246c6fb0dee1742070c6fb0dee28f42eb80e109192dfe37b8baf0dda15d42b686c90d86141434b84f917512d2e92d85fe963302b437c8c8f0b2e300a588c14302762fd23b3cc5f171118963128b7e8d570b640f846258dee312c621930d187512361b2835b19da08342468afb00ae2c42246c05100a62de206dc57f0aea0d941ad80e307ca0f8423d82071b4d02b637d857506ce0d6c06d80ad02ce2eaa084c5ab0d6502b606d86f70df632d437c8cb30afe0d9c1b2836106b60d4c05680f7021203449438b191696123451e80511992009460680e319e2189462a92890d53175c0708cec891b1be437d8cb30afe036c37b8cb5091a188c9618ca0891b12342bf80db0aea0f942d886f90df632cc1b2835306b60d8405680f702124a1c5a582b109960d9c0688b190dee32d43768cd926360094602448d8afe036c2ba83e107ca16c437c86fb19660d941a9835b06c202b407b8109250e2d2c15884cb06ce034458c86f7196a0bec288818f0dda15ec2b686210f761b2443e8715102a219433c864b096e)))) (q (q (ReplayFast.packedGroup 6 0x1cae3de872a8ec720443b1474f90221d3a398c8110e611ca640887288fdf21343f747e7909a1f9a403c869100d200e43488028fcb21fc3f2480991162022416c84110a91d8642087609053217441d472f90ba1cba40fc873105d1c8e4398722903321c4429481790e220b22c2c8290b09159640f8564902b20642b24813902e15923e3c8150ac91f16409856486931f1c1a447118f8a0d22003c711000d1c063808006886f0dc421b443b86e210ea64fc37323b105d60c6817482ef06340bb40bd832602f21c6c36f071905e60c68178993b1be494b484b8dee212a433c19b10cd20ae0cd882a86cf0bd41b3448d832612323a1c5070e85326e37a932299330ddc6d84c9586e64afa648c4d52591322e0cb92ee98f706549764c79884e4b0a63ac6f724ed31c615d927e81a3066c06840cb8336032a064c19b0191033e0cd80ce819b066c0664167832e059a0c4c195031106160ca81848c1f1bec307460d8df61832305c6fb0c15111e1bb8446888b0ddc222444386ee110a224c3770891112e1bb844a8dbb1bdc36e46958df21a52349c6f90d251a4637c86908d1f1be43474187832a061a36dc6f70db51b6637b86d88daf1bdc36b46d58dee1b521dcc19b077131b618592a88f87073c1a487c30f2721a43c94c6984ce1eb40f847c98692159495787c898bf1dec3c34c5da5f606a23dfc7bf0691315e1a487cb0f91315613381f30f5b49cc3d6483f8086030403a439186ea100c1c844118182027a205c585237e20fa119c4110ad6102a116c22d069e08ca39bc03d0e6d042e1b7810a8f47222c3d14c4fa39e1df2625cdcb090e36fa60ccc191a05311e1b78c6485bf1bdc16f4c43a4d606da61ec273034d30c613f847f16d51ce64088738982f007c60b4baf8dee30cc6208c3f18621a6c5d78d82985f19bc32b485f9082217a43bc84110ed306660c8dc6985b470c9284c2986de0e34612d1cf0f3130661f78db287130dbc1c44c178c6e06b2605c6f9015a32bc2cb8c0a969b2d3458d86f703be2d3434d8c6898271bec37b80ad19521a6c64047db86de0e342f18c110fb5209635d85850d42215c4124b6b86de2daa608c85d107d1dee438877b03511f3e8dc87ce981f0efc2e74bf99afa36441418d26977f06dc386c0070e1a1e3a5d7cd9b050634ca5bfc585000e1c344144a7596fe346453a82871add2eb61b8921e97572b9437d8c790bba31ea5c4c27f23dd1f661b7838d000e1f64439870096ff29d414282891a352de614191ee8bcb1b7c2f24b71a49607ca41ec87310792dae91e81b6969b1bdc0ef8c590d32317258dc69f0d3a017a58bcd4505b24932587c04123d12bee60985db18212b9e60c8b7300a22c3a572c5e10bbe02b2539c58523a20e2243ec3db0b9d1cde0b5808d000e47ac39b486b831e0ab4095486784aa03321dcc43104ba033a1dbc3b70af20ee2425c30f0db5211e21385150b0517f637a85fc905710bc0664801847a17ea3e6c6f7057e18ec34847b585f61b1a3cac5670ad60f923c8c4cf0a8a10842c147798b5217c23b6c1490d3a097c8144743831e0bb40a1815a8ddb131407d812682bf064c028850f02bd1aa60c782f7009e057a1b3c6f10a1218a436440e18c2e0ddc06a846d0891036e15884cb0aca359c093405f81b6017c02186f715c62b9c1b385750ada0d6c1a9801301a6035416d818519222fe45fb8c550c3213d435840db8aea15fc06d83e101c10b7e30c86ae81c31bdc1b3857506ca0d6c64e8b47041a30bc354805702ce2eba06fc21d1b8d036e37b857500be037c1ad83670086059c5d7857f06ca1be437d80db075a034458d80ad031e01ec376859501c216c4991884f103a1d0c246804f185e014464e8009072e15ec2d392c9251203ca070c57f0aea0d941ad820d07ca038206fc6f715c62b9c06f801282171e440da40df81b60e5c37b83670ada0d6c1a980d301aa34f40c28bf918aa042c30c82df17ee324206dc05f00f61bdc37c8cb7015a15fc2bd80db0ef2328c26380df0b2e303c1dd802f006200843e68b1b169a064c20e8b170179037e3b680db0dee2b8c5738db501be004a3bcc0db0ef21e543b686f715c62b9c00947959b6a1bdc06fc0d301aa34f406f477981b6017c03d86f70df232dc056857f0af6165c60783bb070600bc01087cd0062327458d8b4d08321d6e0c9875a8edb036c02f807b0dee1be465b80ad06ce15fc2bd857506b6010c0b38baf031e1db42cb8c0f077600bc01087cd00622c6c5a6841d0eb70ac426588670179036e1cc80da82131de408440db8dee1be465b80ad06ca0d840f08c0f0b2e1db202fc6f70df232dc056836506c2017c3da80db072e341c2cb8c0f01c70e640f040db8f6a017c06d86f70df232dc1b3857f06ca038c030875b0f2a2c6c1d180ce8f2b1ed465d80ad0dda16544008795008e16c424687172645038e3da8cff01b6344437b857b0aea038c68248018f6a337437b83670afe15d41ad8167175e01441f08c9c8f6b0d9c2b68353030e017c3da83a306ce1bdc2bf8365019e2c6c1a98bf900fe08a462547b58dee1be465b80ad0eda165c8d98c0e8edb036c6ed8d630dee0d841ad827d1b1a09cc62b475b9a22341c3378d128e3748940da440f905616120d2c61b0215038e23e84511945018630d91e080bf1bdc1b3856d06a61ed437b857f06ca) (ReplayFast.packedGroup 6 0x19c43e85930b5637346e580670e2a318c13f80611b1636fc16a870a97f31c541cb8dc0975f08746ba4bab843a487a58bc21d036d195638a837500ce21f42c985ab072e1be46e08dcb1b9a19bc36f8ae10ca919862ed8c448cab19bc36f865510be4802033c6f70df6161c2e780670ba20d6c312c3db06ca081a30fd21701e1019e0338da281c70e5c37c8c49015a0d941b0859701c62fea220c2991ae9042600f81a880cf349438a83790dee1bec2c385cf0afe15d41f085d100da019c22083750b1e004c0378c230ada0d6c1a981090c3213cc16e861f162e1034971866117ee2eac5d786250bb630da58bc3750b1e004c30f856d06a62fe230fc6f90afe15b4258866925c6044c58b41099a4a1c541bc86f70df6161c2e7857f0aea0f842e8806d00ce1104610835b06a6187c16d810897f3061404f444186ea163c009857f0ada0d4c22080d717f130861bc86fb0dee161c2e885cf0b1e1c541ba8d250afe15ec2ba856d06a6185c30983e100da019c00980d3096e2fe60c292e3162f027c2064afb86da1612503cd7d04fe1be45038bf9096219a2572d21b2465214e38681b48e2b34946e386f90df61c542d381b90afe34942b6840706ca0d6c6d98d5f15f6081c4298ae5043e340c6f591e719a202a400b802707121cac3f0485386b61c541b28afb040e36cc2bf8d250ada101c6ba86f90df6169c1b28361248a075c6f5885295f7357c37d857f1a4a15b420386f70af6175c2e885ab1b9a2bec0fd8ce707b630cc1da4afb8df62bea38ac6fb0dee0d941ad8715162e335a5a3c21d23812c5e6928dc70afe15b4203835b06a616ac5a385c5162e30840f182dd17552c5e2d58dcd236a2c5a5a3cb470e2b349438a8dc70afe15b420386fb0dee15ec1ed85cf0b560eec6e68c339bd6340c429821f186521f637d86f70b1621f4980530396262242980c6fb0dee0d941ad858b19ad36a63ab812a988336a41a44c338dee30fc620835b06a61a6c1708c32984734946e34c158b561ab257dcc2115f63052610cae50df630842ee8c22a5f300ec0f752ef83f6103c3c28cba9a4b1bec69252ed81b2004a975c2b90d254ba60b3830701e14b9e28f830102cd4b9628984f8a5c30cc40c352d5865a4b2615b8292a587029c05092bf849e03426a4c2d31a914ae636292b7a6324af2957c28503694aae19582daa5530a240da4f0f85123c3a953c2db0d6d4a861438266a53b0ddc2d68daca52f06140535293860a092c1b4528f84d249da946c66f0b394a1e31f86b483630a140d8528588a218c293bc28504c549ce337862ca4db10a4960526b90be1e3292fc12d01e1496e0b481048d67122c359523d890e0e2a916d29b0dd1489e23f838ca42b0b4c62a5209894e4bc42108d9b073e36e2902d1ed087147fe30e8449088e124c6dc51f386121b728f5c2b90d2146fe8df807296872d0c1be51e182c203b28edc1f123a31eb4132429b945e0a5e14d834d052d471e1699202a37f0c2c10451b3a44e3ffa71dc47f071537c60e381b49bc7035423384489bc3118c67c4ddb8c3a03542358c990892124c1c98db89bb30a1470d4dd5877e0e126e8c20912b9373e26784ba9b7313bc27885829b6b20e44104db188d20e126d6c61d0b25366e30e844a9b2f48ec1be4d8f8b5a4b326c6c4290c193616211860c9b07094c03a4d79837235ba65bc5ad196d35be2fa859a9acf0c3c35a47398e721e7a6b1c6910b4d35861438d2e8d670a2408246b18d66161c3584cdd837e33726acc21f03dd354600b92489a9f0a240db4d4d8e9204126a4c28518a9351e3bb83489a7b086c0db48158fde205269dcc65071534de26886909a67007c00b8e3a9a5f09cc1314d298412277a693c2931a470adc08c4d1b837e495a68cc21b03dd3456337862e995332a42c24d13870a1134688c38b247e10da687c74d0871342600c92489a0f49243d782629a0b10ac0674cff89be03c2432c86526321b1267ec8190f4d33e61ec838499e311dc1c24ced83fa337a674c48709163e7a66fc1c919bb005c0d44cd9861a1b72384c709086d334e30a86cd0d6933261318cbfa3fe06b265ec2d318d132ee00d81a8996f0dcc9664cb58cde208c659c85b0cad32c61b98592995f04b40774cab9036224a654d22b086d329e3808ca5a39e0e2a651c62904c93286589881498c300b40674c278876138435b4c19863e4a7221fc377087d28fe0c792aa9117063c97440db8322036a3b3c18f0ecd21fe1798c6090e71bc498d487186e228fa435c6f31be121a615a92d490bb0ddc95c4855831e497a429c5d9183121360c78c2690831bc4989483b831e49b2417c4c910d5200637a88008ddb064437647b58de21ed240ec6f51bc5204637c92ea8fe30ad414847cb8df24a321bdc36d06f50e061b683808cfb1bcc33e467b8de619ea33bc6f30ced05760c7815c82b7063c0ad4159831e0562373c6ef0dcd1ba637786e88dcb1bbc37240b7832602da05cc19301710dfe1b6837e86fb0db41be46798de619e2361c6f10d850e2e1b7838a817f064c05f40bb832602ea2fcc6f50bf117fe37a85fe8257064409541278322049a092c191024904a60c881288d8b1bc436246c98de21b22360c6f10d811b1e37886c68bf71bd42fd47a58f961e923dec81d0fe11dde40e8776800f1ef400347b18f7a1ec23a8c7bd0ea1)) (q (ReplayFast.packedGroup 6 0x17c6dc484780be211a3c8c05f0f2127a602f92c490bf017c963473f80be4b5a2c1c05f25690da602f858285cb017c1b442e385c60d2c172470b984a0e2237dc5b50bba48d237ccc6f17e515fe09e8b96806f00dc9244575987230ec34c8c348adb1ec413244f3803e319c1bf4441864a1ba2205c823103e35ba1bdc8890dd10d965cd8be7027631ca1adcb51177a050c5dd4353887a13d214ccba902b5069616c81f281bf17f438b80bc815b0a0c13140678e2607c2030cc6b06fd017e02f836506a608ac033805f06b6100c971847f042635d40308dcb01be4bc46908289036e1e348dc924710be208c056865717ee370206fc06700be2e246e682131aea1bec37c85750ada36fc279837124ae06e42d38dc125fa2c62030c06700be0d6c20192410b0e084c6ba86f900c219946df827f175902b6033839701be368a033c05f042635d437d86f90aea15b41b283531b660dec1158dc10b4e49140dc83eb036649043c785870b5a1f7c1c58c1308fe019c5fc8d2101ae1c2a02fcd750df6017c05691b51b6608746e38a3d0bdd037e1b6840e815b0d6c02f8d7501be1bec39f405f9aea1bec37c805f06f637042d381b903661e2c8e58d450532300c8ea406788fe12242478dbf034a372a02fc4411b8e019c6e2840b00be35d437d83750afe37042fa80ad13f20a64604457f9aea1bec37c89e8881735d42208dc70df61be42bf856d080e102c6e089e98b4e0e5c0dc8da306da495a205c3eb00ce371437d85f5257627ec205444186b635d437d85ef08060fac6d9837b248a37021adcd7506ca0d6c1a98d030452086c2208dcd05ba362c16a89e9185931be642813b174d2d3601e8b4c98cb129c2254c6381aa496262dc1c124ad312e23e80f09893007c622c637035530fe157867c986f102c2f24c3388a20dfa615d2010def47b41314661807e022a02fc05f0df61bdc3308c3e9847489490c4c21803e492a39cc7390119303e5ed8bcd01fa2cd25f2c69917c930062368446947b0fac539437ba36a019c6e28db318020fac6078dcb0df21bdc1b2835b1046473c40f8c331b8e49042d68dcd06f6372435d866f0412357c0fe8c2a86f736cc6078dcb00ce37148da8823239e46e440f8c0107d630846198dc70df617bc611858518d61be437b8641089a30dc02f85b306f628f41c18da2986f084c6e58db31aea06dc329838a9867019c6e285f5184702b42cc864d071530860338dc50df6161c2f488231b8e207c2fa8599015a19bc36f8dc90c2a3732607cc0107d636cc0338dc5236a1bec2ba856d06b60d4c6078c130b0e186430d85e91046373416e84f31b8e207c6bc8b1898271be471d8662981f46d46324c0b8c9a474a604cdc700ce37146e685af0dbe1aec2c98dcb0c263722600cdb3236a29ca5fdc2d523dd2e2637d85ad171217a25fbc37106da36fc6d1806117f52e2637d836506a6100c2d682290bd52dae32586e6968736d42de4871903220823cec28516d50e0600f83808cd31c643ba4109838206ca033c36500ce0d6c37d86f717ee17442e783db040d019e0338dc102120efc6d1836d2612357a1bec01f1685042637c86fb0b4e06e437b85d703ea368c1b68d5f0c6e042216fd22f086d019e1be887117ee362c8eb8dc900ce483c6df406785be373416a806704261bec37c86f7171219a423f85d103ea07b43cf879d245647b421b82650c52189c6464b8986e22e225fbc06706ca0d4c2d4822a90e31be437b86130c82113497f8dbf10e2362a572cae504c91e863d081b28c4b06cc2bdd247106d0df6312857b1b9a368c1b685ab1abe007c98386fb0dee303c1be462586b61bec37b857b1b9a16ac2e886250b9d1eee13f82628af70d6c1a986970af60b743dd4b1b8b52164a3ddc06704261bec37c86f70f76372c3378b1b0dbe371c2d492f70ba20f6c0fa8ce725f2472c8e48a550d362b6a3ddcbf706e236fc3dd8dc897ef1a5c03382130aea15b420787850e2637243dd8bf709e607d458c81ef1abe06e400081a897f70dc46df8dcb0f7619bc6e44bf78df61bdc2eb83831b4d2c6e37c8bf7191d15ee2ca857f0af62c6c1d94b1997f62c6258dc0670df60d941a9822b045216a420185e896332c6458d8c0a97f71bec37c86f717f62c6c34c8c89191a165c6004bfb8dee304c5fd859718121a6c5ff4bfb8df21bdc656869b19052fe66258db297ef0b546c54bafa60617ea5a6c16b011929d6987837c940f1ebc133487d844206ca3cdc03d24911c564d989bd0bba265232aca050bb627e2033c44100ce373221fc21d03650d863cd81f080cf34940338dc683bf4c643e340e399361c5c246406781c6019c0ef8dcb18c609fc6c58da305aa0db48f741df8d2e0d6c1a982dd00ce1c54692864b0dbe0d840ef8a750caa10fc5fb8a5a86c31a5c2ba856d06c20d4c14a865501ae129c385c4f90895195634b835b06a60b742ba856d09e62fdc68e8c8681c7019c38a837506b60d4c43e85930b560b743858bfb01c609fc6118655169a281c6c94b4d80ce1be437b864118de190a503c6df05aa29748f740e397f61c2c5fc871506ea019c43e85930b560d6c1a982dd1a4a1be42ba856d01c6281c6c88b4d05aa13cc62d87bb0cde37a2071c70b17f62fe438a86df175e038a5fdc71506ea019c43e85930b56373232ac70b0c961952385c71506ea) (q (ReplayFast.packedGroup 6 0x15dc92c86dd0c4218fc5f5850b268304ac0af845d0046365a92cc6bd027615d40ca819706b20d8c6058bf30f6a16d4104835a98ff16041b18c7e974f065437a86f317de4cec5f84ba5832a1af409d897d13020d642c0857706c62e9437a86f117de300c5f94ba58d7a065409d819b161609a4176818b032e16042bb83491752057c1b28ba513e62faa5d2c1970332496235ec19706b215dc0cc86bd174e1b745d28dc38c7618e407a4c41804a09146204ba5832e066c57c83630b021af45d38b39174a0ac4265934125822e8c12486f30aee0d6436e8621032a2d8c18b857503162c4429e82c918ae225443786e90cfa17d46e15341832e2e94379857706b21b6c36e8621032a2d8c18b819b15f225244a2818b0b020d8c2ca8d8f0cfa18344378ba30492315c175820916e91af60ca819716c60c5c59c86b905de4d045d282b109961ac435e534582de049a35ec6f1032e066c57c819516c615d40c5858106c63794588853d0d7a16549608ba3049217d491646bd832a065c5b1853d0de2066c57c818b268a2e8c124841d18ae1f2443786bd0cf94d160ca819716c614f4378819b15f2062c2c083630c1a1764374888f112622549568c570cfa08ec35e8b7d1036179c20b8b9ea6830bbc37886b9032a065c5b1831703362be459c85750afa0d7c0c5858106c61ac45888de526824b0434986951bba2e8c32586210bea0924372888d112a4c6462b86c5055214245c193438c7a2e829a0c575032e066c57c933f19b600942d28b6ea67f066c0cc85a500654cf60cd8195160a09245ef4b95832a065c5f0813d172915fe0ca81970afd36de0ca819703322c8c09e8b3499572e9409d8bf0981704ec2888bf2967306540cb8199167204ec59345758aee0d6434b86db033606540cb858106c62c4499b9335162a15d46058249048a32045ff8c7f8b464b02605c197172215dc1ac86970db6321428882fb032a2f7429e83250dde062c2c0836319560d2462b889510de4984325933d19024b042ca8c0b0b3e320a605c197172215dc1ac86970db63214288819517ba14f40cc8b4503362c5452686ef031619342658c7f103619f420b86bb181631dc1c78db6a67b062c62b885103322d140cd8b150afa0d7c20e84bd0f9216542658693190532ae0ca8bdd0a7a0c940cc8b4503362c54377857d06be062c15682a305620aa45ff8c591906314499d8c81083a169434993290c96197c63e926118fe1304655533b8b020d8c2d092c08aeb15dc1ac86970db606540cb8b11266e4cd42c083630bb2183464085dd0aea0d8c1a8822aa67303e41518d4702f14cde0ca81970d3e1a6c37c5335832a065c34c857f8afe2f8a999c21d1a91334e28a8cd2a6634b8c23f8ddaa65f07ec0d4532da6420ef268cc03f1a314cae0c78193031a00b457a4d778a7e12d266ac36f1a7533366bb8cd5038233326bbc1bf039235da2f1c21f0bc535b66ca82731ad94ca615f863d0d2911d601e800688df11bc23a8368a64b07f465f81f0a6470104003532188424b8a98fd23103594c760b58100a6370c3498ac24b040d4c4e30c85ab0d6d1ce639c81f2a62316ac30a86cb0d694c3e28a83e4a61b207c3be530b8846183a984c20b138d4c1e2c38641057e191a982c4a525c521d691988750d414c0628e92ff8a420e1297ec5210da948861b892209977080465d52f78b4a0eca975c1bf06f932fe0008cbf04c94b5e33f864299cb00ec67252c782b605d46a5876494eb007c53a52c5824e2f4e3ab874086670ccc19a8bd3015d4ae629e832502ed4ad617d86c4a52748141335259889a03d2922c26901e949061b6924886a7144c29f8352841f139c21d420b84160d5c10752358066133c2178368a45f003412c824d014512f6124841d0bf9037615884cb0252037405e44b9897a15a425c521f86ee0dd42a284090af212ca90dc37306ea15c42b983b2a41f0ddc1ba84cf0965482603f832102f147fe1b983750ad615a41d951d786e6148436583dea3830ac433c51b586da44da71dc4e7246537a62b385730819376e21b922f06fd37361288d8a9b9701a40764dc989a21a3a6e3c489086d371621780ce9b833d2c6dfd11b07de44226dcc44d01e136d635886b70c2a1b726d9c5e90be2369e12892c09b474b8c6bac53f1ae9364e2a392e09b23077c3624d8b885a183a399c4b102350f9e20f840c87c70f9c2b983e28e43009c39087329afb0afc0784cd18cde33442ce4d798a8215142254d75899e211a6afd2eb0cba164a6a2c547031134962a485f09a43094c17f82e49a3b00fc0034d03833606640194ce78a421b6266bc4230bce09443074cd18fbe20d2656c0d508d60e142238449075614fc4234c8f885a182a396c5470305016e02d80270e461cb2646c32b0a860612429c28310a532262f480970bd5321e8f5865d24f9319e26886928abf15542ae855f0d360c6495c4c3b81ae12a430d84468f970b0c3e54c398a224c6492e86c705b20572616c2430bf504562a38115065e0612612c25d01a115ee0e3859d0af606d2609c4cf1813137408d4c038c1a2fe636d85ad259a1b725fbc4b125c52f4e5e98126977b18d418485930b5a1b6a5ddc6010bd12eb630085ec972f145428d8448971315c40b1846701e603bc15e921680bf017c9494b5180be376a58cc05f241128f602f91fe93f7) (ReplayFast.packedGroup 6 0x2c740c586bf0c7618fc5b38b5f0562132c280881b16220c6416483488d7f15dc1ac86bd032e04fc0588149033606540a18af504222d9412486f503322c742ba818b0b020d8c1a88b5505d20aa458883190692315c38788950dd217745a9822f00f6123402383e5041a2d6c029835a8d7b04fc2a8c197032a21b2108c13f032a065c436813f016205240a186bd0aa206540cb8923123e16041b1860d17f22da428286f1031615943ae86bd032a065c0cd8af503322c741088c7f16ce2d3c158802502551af60ca8199032e2c74265821116cd15460588195027e05240a181971246247c2c083630c1a2fe45b482ef0de217640cd8af503322c742ba818b0aa2105c5ae85e704222c445a98b67063208ec158922c816304fc2ba819b032a062c0cb83590b0215dc1b18db70d7a25bc5ac8b0512d625fc0588b9505621afc2a8841d082e2f7c5eb860d0bce300c2ec8b11178615fc191823b05f648b235fc19503361af4582813f1b6e065c5ac80b1172a0ac4265897f0a0e062c588852f0aca1afc011814112da2dfa42ac02316fd1afe3ae812a816325fc0ca86bd027e065c35f8855016221b62978b1090ab065435e819716b204fc6db857d06be13242628bd917b62c44108933d10da2dec34986952652197c31c8bc7179a15fc17a82a9063e21525bdc211267a06545ef86bf03362c141b183510b2a16945da8025017e1c3c42785fd0bb217741158bc290db06540cd8b05032e2d642c08577008e01446068bd4842316041b182108d7f06540cd8b050b020d8c20e86be816304fc0ca81970d7a2d64283818b0b020d8c40d87c70aca221492e92a30eba02c435fcbdf0423167c96040b1827e06540cb86bd16b205042838db70aea0d642bb86bf0c421b742bf87b50b6a0d6c0ca819716b20bec1088047016108461ac836304211afe0ca819b160a065c5ac896d06b215dc95a8be30dba18e431d8bd9178e0aa417993408d7b04fc0cb83590aee066435e86dd0d7e370c5ca46bf8aee065c09f813d0b021afc0cb813f027a2dec5c98531032a2c44377819b15ee10746db84cb126a051c2ba818b1036224c20784410e2617740f946bf8a0614045c589f3171d1af65c0819b032e04fc09e8af716f62e4c20e8249032a2c4437786bd0a6236dc2ba818b0afe1ac42828de51bde17d46ee8ba7172a0ac426587c910361afc436867c974f066c0cb8af7267e336c01285a516d92e060cd8197027e04f457b8b7b17261074124819516221bbc35e85311b6e15d42be835f03160d642bb85d90dd222444498b130bfa16545c686db0afe141440d84cb172a2e0434a4b8d86b215dc2d68db49703188444693191126062c0cb85050d8a206c17a84c9170218f45c74b7b832a065c58886ef0d7a04fc09e8937126614c46db85750b020d8c30692c10bb216545fc86e90afe1ac44478893112a14146f292ad16f6167c5ca4b7b8336065c57b818b0562132c33e881b0d7e105c62b8b8d0476179c5bd46bd832e06545db413f832a065c09f8bdd176e065c09f8b91032a2f745278a4b0b020d8c5d38c810c1a2fe463782fb0a2217640cc8b450d7a320c26582b112fe066c58a857503162c4429e86e91126225440d8c57082e08ec63b85e71869110629e844090cb219433e4bf986b215dc5fc4ba7833204fc5a286bd1906132c158897f032e2e440cd8b15032a2f740c5835906c62fc40b982f70412306a0b9c173083a09243e4834902ae1c3c6f3848d02d6049a0b9c24902e52e9612484cb05620bec5d2817382e605bc9624ba585f6144420e824909960ac43e4816d01b51af64bf813f03322d140cb819b162a06545ee85750afa2e9435e82ad05522ffc628933b19022c4420e853d0f9606645a28197172206545ee818b0c4218f431d8c7d18de142c2648d9092ff06540cb882f8dde2c4235ec13f17e22e9435e8199168a065c5c8819b162a06545ee85750afa0d7c0c583590aee0d8c1a492bd0e1e379c98c8ba717fe00944178c7d12fe1b7434a8c6f0b3e14443da8c81083a16d405f8c1b008e08425d3c13f17e22e9435e819b162a15d499d8ba7083a32025f8c19517ba065c5dbc32516212e960cb813f172206545ee83590aee0bcc17d8c51174a31ba5d3c199168a065c5c8819517ba15f40c58349257a379c98c87cb12fe31f428584c9268a1f224bfc6210c7231bc28886c48d7b066c58a824504922ffc99d8c80827f15d40cd81950316065c59c86bd02760bb4585813f0a9e15742aa84c909962fac5f88ba7162220146208c57048a09244bf8bb6988315f40ca82ad05522edc5e5863d0f9520162be835f032a225444386e70c961a44310863910092e9e0ca819706322c4209fc1950d7a04ec0cb813f176e2c4459c82ad0336065409d8b0b05da062c3778319188104fe0ca86bd0276066c5858b390aea062c0cb83590aee2e9c09f833505460ac41548bd117e22f2c99d8bef083a2c44371864b0cbe2fb429a86e71126206c6058ba58c761b72371c195032e04ec588819b16161074176857d06be062c3e6869323d6302c5f986b10b2a18846f986c511062214589881b0dc612f209fc2cf0d7a04ec0cd8195161604fc124897f98fe2fba402c6c517e504fe35e813b032a2e945e58b3903362c2c0c58ba705da1d043ab834918fe2fbc5d48c57100a221c4bf813f06b2))))) (q (q (q (ReplayFast.packedGroup 6 0xd942e683338df208443634173833606546a0813902762c2c17680b10b62065c20d841d06ca2e8c2e385cb0df20d6c0278c3882733504058835f033606540c581970b020d8c1a88199149e292c5ee8b45162a04e419983450aba2dec37984cb079a2c44192853d02e632042e185950c1e16a44398c7719ae30d45cc823b00fe4ce41498b5490e7062c6a0819517ba066c58a8199168a15745bd86f309960d1409c819701622c441928173190214f419985b1082e02040ab82411836172437c85111036221436441578e221f2438c815701750f360cc8b450aba2dec26586f3068a04e40cd8b15032a2f746a0818b032e0f346408bb702e50f360ca8bdd1a82065c5db83cc8c6b186493e43cd8aba2dec3798345066604e40cd8b15016216c40c58197079a315c31a88871836013c67780790b8e1be4437c5110d910f360cc8b450aba2dec26586f3066604e40cd8b15032a2f746a080b10b62062c0cb824118360f342e586f918e62c4428886c9083614f40ef45c38de616c4439867d190a21bc2e48c570482306a2aec345066604e40cd8b151a8202c42d8857d06be062c5f8855d198a1a542ca8b4b0b3e32022aecd4117e20d14199813903362c540cc8b45032a2f7405885b10316065c58886ef0aba3204124817318ae1554264888718fa1b2431c8c848abb02c45258a4f178d0d16199813903362c540cc8b45032a2f746a080b10b62062c0cb834505620aa45bd8c51162214f42ae863b0c7a1be463e851109921b243b38885009e014440d8c1b06ca10742e58c808abb06645a282b116f60a8c5aa82ad17fe0d045258a4f016215f41af83590aee20446438c810db2170c37c433383322d145258a4f016215f41ac85770c420ccc64286d90aba0a8c1588b55190e2dea2aec19b162a28fc60d8241027235040c58a4d0aba15543548ba917e20d22526c0b106b215dc3108333190a1b642d58a4b149e35042be8195032e2934287850b06ca31f41c18dad08f929360cd8b1503322d1451f8c1b009e09043108139032a2f746a0857d03161aa46498769175200943ab8bff024e1f2c0b68b7b0de60d22199c19b162a28fc60d804f048206645a2819517ba35042888a4d16f6132c158883b02da0cca526c62103362c5451f8c1b0482170c640857d06be167c34a4a3f8c4204e40cd8b1503322d140ca8bdd1a8202c42be835f079a1be437885110c6a0d04122824917fe320440885cb16f631cc265841b00a202bc51f876902de1f9e3ab81268c6b0f3437c819b162a06545ee80b10ade16042e18c810b9631cc20d80510c6a1c6405d807b00fe020461a8c770bce103231ac19b162a02c41e686f90b8632042e58c7302721dac0af45c38de2066c58a8199168a06545ee8d41016216c42be835f03162e9420e8b7b0d2a2fc42ca8c9b109e21443878ba70f962ffa1e6c13903362c5405885c90b9a320463980510a1e0f343b580ae879b066c58a841d016216c43f383cc827335040ca8bdd0272066c58a8199168a02c419d833d05ee055417982fb1836314464285c9190218d401285c317fe1884638463583362c5420e8199168a02c42d8857d017e041c38784c90996213c63e8b7b0bfe165499445c3983602c42e18c5103362c540cc8b451496293c5268025004649243c181a70b2618d46b44c0d8d92106c0ef4b4b849210745a54c03832e066c57c8b911a8202c4120824916ea17245d14bf98a0a1b025fac5c726692fbe20e8ca119352f9620d8051262e1f1a5edcd4117b602c431085b1032a065c0cc8b111b8606540cb8b59064a14c40cd8af70afa0d7c2bf93350a0a1b0443d888311122c4c373864b0d26165464d8be38b3e2e4a5edc0b10c4235042d8857d06be066c0ca81970286052457a8b110d3e14bc18c8bcd16d20bbc361887b1106222458986e70c961a4c2ca8c9b17b3167c5b24bcd8332065c6e147b3832a065c6a08b1116c60c5c59c862103160b2c99b82d70c762e0c15492bd0f6609d25d1c195032e2e8c09d8bee978f2e145c64ba7804a0ab405f815518ad2e362be835f0b3e1a4a5c2c58106c6184c33f8b1b0c1d2dee6a08b7b19051be66a08195032e1be25c0c3190dcd2dee0ca819719552d566a08195032e31645e6813d17092d4e1698b4f850a288a3fdc2730ff610da4f9c5a90c0217aa4bfc61b094a112a436cb1b04551e7612485fa8d7f1b7c32c46bda4964be2276c5050d3a13b22bac67f0b4d0b26243879c85332ea43a1421184221a7434d8bf484232f945ee413f85320d22058cd410afa0d7c0cd81950316065c1ac8577033215d409f80b10292050c58e8af504222d9437a8249083a1af416485d916222e3418c86db0dd22da4446889111121414177931916261f1436285fd099618842ca869516cd157e6d4881285931af40cb813f016205240cd819502862bd41088b65083a092437a8199163a15d41ac85810aee0b2436e8b690a0a0bbc58886b1063237942d98b5b0abe13244f98b5e8abf06540cc8197163a15f40c587c50f92222415182b10dce2d5c5b3864b23d50b2635e8197027e02c40a4819b032a050c57a821116ca107412486f503322c742ba818b0c420b245b4850505de1b14442881b0992132c5af8b670c7a2d5458882a90abd0b2635e8197027e02c40a4819b032a050c57a821116ca107412486f50332) (ReplayFast.packedGroup 6 0x25ac2be835f03160d8c1a88c57064616945e186930c2621b208ec1391a82055c09e819502862f840cc8b3503362c140588197176a009408e9311179a2c4499a8d0319b504766a0813902ae050c0cc8195027a2cd40cd8b05004a09145f0896f12d602c42d8857d06be065c348869502e605bc05f804f00a20d6c5ea85cd0b8a164c2bf865d0cb618641088c0f023a34c20b7c19503362c141af857d0d2a05cc2ca82450e1e213c2ff816e82e710740b7c59f17bd055e09c8d41016216c42be835f0336065c0b78bdb0d2a08bc0ab8db715ee08c40b9841d17c505ce0cd819715ee2db4012824502e602f2118c19b032e2bdc5b68025055a06545ac835f0afa1a542ca85b102d6167c5c98c9b109e379c09241738336065c57b8b6d048a0d7c2be86950b2a1c3c42785ff17c5055e1af857d02722f6c34a859502ae192c6a08195032e05240b98bd9032a065c6a081390292066c57a80b10b62326c422888916221a7c5c0422f9a8204e40b7857d17b61f2a0b9c1390aa235020b7c195032e2e540a48b6682af04e42be835f17b61a4209ccd41016215f41af819b032e04e44a4894517222be40ab824504922dbc5d1816f16f620442d08b850d2505be09c81571a82065c5c8819b15f209245d1816f048a2dbc1a0819516c606645938351099605cc09480f701f21fc45c341738272055c60186f9032e066c57c824116ea02c46a08b9104922e8c2e58b9b0a1a0cf42d8875526320d14363417182d605c46c0812882df065c0cd8af9048a2dbc1af836302bf00842d181e082af06540cb813916c606645938b911a82055c0af816b045e0cec1748b8302e62dec2658127032e04e40af807b032a2d8c0cd8af900fe2df45c88d41162205bc0b883170ea62224118422f832a065c6a0813902ae057c5b18b110dde05bc0b8816b17220c5c0cc8b270afa0d7c0c5822f05962dec19987bf0e8222243ab86e70252192c26486910c722e82165c4cb05621dba117c197027206545b1819b15f235045c88145033208bc593423186c60d4437485d9046105be0cb819b02722be40ca8b6302be35040b581571722051418b8199164e251c0c583590aee1a5c16586d916221bbc3d98b7b09960ac43a0875710aa04a20afc15702be065c09c8b911a8206545b18145062e0664593819b15f2251c0c583590aee05bc34b82cb0db22c4437787b316f60ac4388871910aa02f20b7c199032e04e4593819b15f205bc5c88d41032a2d8c0a2822f928e008c92481970272251c2c2416f82ae057c0cb8139172206545b1831703362be4058857d06be062c05e870f02de08bc5bd869106661f349888b83198e0ba41a4422f832e066c09c8af902be06545b18199164e0d7c1a880dd01ee03e414a8b8682df065c0cd813915f2057c05e873b11121c3c5c8819516c60c5c0cc8b271a82192c1178b7b01ba05bc3738b10845f055c0cb8139172206545b1831703160ccc1b2834905d208ba1b2c1971a82065441743338332065c09c8b27055208be0b98b8282af057c0cb8139172235040ca8b63028a0c5c0cd8af90df2055c2a6850d0a120d945d0833316221ac411783f1017a1cec1e6888916d50fc60cc8197164e066c57c89470046365c1c18dae879b0ccc0cb813917221be417786f1032a2d8c18b8199164e02c42d8857d06be062c39e870f26320d2436182b10c421a445bd422f832a065c09c8b6303362be41b1835100f601fc5be822f0272065c0ca8b6303362be40408b9f00fe2df46a08b110666057c5c880b10b6217642f38441175e2e8a199c19702722e4416c8d4082af065c09c8b910df206546a0815706650d160ca81971a821be409c815717210cce0cb813917220bbc378815f032a2d8c18b8199164e350405885b10afa0d7c0c586c710f62214443888918ae0ac41548b7b17062c4429e86e71036192c26493430d21057e0cb8139172206545b1831703322c9c0cd8af9128a25246a080b10b6215f40c585610aae106c20e83651746172c2df85c70df22ddc0af86c7110e315c15682a305622dbc5c38b7b0b42357a0afcd41032a065c0abc69b162104e66a0813902be0ccc16781568667066c0ca8d41027204ec58580b1032e1bd43788ba317e6171c2e48be700f2014465c415f833606546a0813902762c2c1248ba30162065c120835b0b962f9c2e48c0b0df20bb42d882110f6a22145d4815e82af06546a0813902760bb459c818b032e0d642bb81570a9e155426484cb17d62dec6208b1118ae201434b93370c721b620abc1951a8204e409d8b39016216c40cb815705460ac41548bd116f62f2c58881730df2302c99b87b5110a21ec44483330a6a2fb432f8b8d0dc62e8a199c19b032a350409c813b1616062c40d841d0dce2e8c3258b8c82e702c42be83590aee1f3431d93130db1055e0cd81951a8204e409d8b0b05da2ce405885b10afa062c0cb85810e22315c95e83491626221c92e8de702e6055c19987c91816143c285836502562fac2e3802107062e8c1de859516950cce6a081390276065417680b10b6215341a285fb17460ccc0cd81951a8204e409d8b0b0162065c2e486a906b50d1603d81951a8204e409d856f0b0217641f8840d17d1055e0c5813905da4af40b98c57110e1c4438c819b032a350409d8b0b016216c40cb815701761534027805106b6)) (q (ReplayFast.packedGroup 6 0x70414481b524d630ba3d9c27324ed1e7606b849708c31184223476f86da4c8a395c72b106d1d9e26980f08ebb0dfc993838a8353070400f836d18b6103c5bf878503ca06a2056c27301591d6e3e7837e8eb311fc66a47538a0a103a3a2c01f16fd1cf62448cd48e730b5437c471180820b4c90291f48df307f498f93248dc709fc33546b184fe19b4333465d85ae139c572465b84a208a22e2c4510b7d170e0c8933880b7005402d45bf86e232a22bfc6ef183115f637a8bee85970644165456583262d2a2b0c03f0e71157e5de91f28abb01046a441578626055a08ec2a1023901360c9804c8aaf010499940db8de6036a2a8c2fb0ecd153e0c8886a82e709240b94139847a04e22a6c01b265d14161b7800689fb16b494044fb8de22132058c4cb0161139620e879c83bb144495a41db83ba0d740ed44e38b5a17a21f8c4cb23810f3606b8c6486cb16a45d6435f8b522eea1adc6190cd50d1628887b4867b0b0c408433b86de46d219ac4db0f950cce2188c2484631494425422f884a0332108c6010b4d06561a7835d052105ce20e80bb0e2e1e720b8c4fd0ace13ea0b7c34f040d057e125822882af0ba414f87108273177c2fe411d8646131407e8653035e04a414587b70ea502c6158867a804706540cb8d4100462c42026c2eb0482315a011c11d1a8204e40118143032a06640cb8149163a0ac4265819b15ea1bcc05885b103161a7c2978319009a2da428282ef0d8e2214443881b18ae106c20e824116b62d942e5835a809b008c18c81390a5e1a7c08e8d41028606540cc819702922c74158819b15ea1bcc05885b10afa062c2c0804d0a0614045ad8b5f0b8e17345b2835b04920bac5a58c570b2a225437486e70706176c32683b316ba0e3c5b0404d8162350409c80230286052402683190a5e1a7c08e81950332065c58e82b1099624840cd8af502961bcc1af818b06a21f142b288890eba1b9c325864f16ae215409480f7052901360cb819b032a2bd420d841d16b6171c5b24023827206540cb8d410162008c09e8b110a5e066c5828507023a36dc26586f30b62062c5f281391a82008c09e8195032e02c4588852f03362c140a08507023a36dc15884cb0de62f540268211032a066c582818b17be10742af404d832a25b40cd88551609008e09c8d41032a065c5ac819b15ee36dc0268023028e24d45bf404d832a065c6a080b1009a2c4409c8b590a62066c57b8621023a36dc15884cb0de616c40c5815702be2e4c0b7833d04822dcc2e585c9171630342bf416f832e062c6db819b15ee06545ac853102be2e4c192822f083605cc5fa8b8a82bf092420e822e82af3504058804d262204e427284e301c2375a026c11d1a8204e46db82b109961bcc058819b0316065c0ab8531027a2bdc0af8b93049210740268b7302de08bc28285030afe17345c5416f832e04e46a08157027a066c57b8935028e21546db404d832e04e46a08157027a051c6db80b106b215dc0b785050a061404271857f17162e3c36c85c10462350409c8157027a065c0cd8af702be2e4c20e8249126a051c08e8db70562132c0b8816b02521d6438c80bf009a2dfa118c197171624dc499893503362bdc0118d970b260e0c30e8da482e3066c0cb8af7083a09243ad416f8336065c09c8d4102ae04f457b815f1726107412489350a62051c08e8db70562132c379818b0aca1d1442a81710179057e0cb81391a82055c09e8531023a36dc26586f30162062c199823116da05bc2b2875d1b6e0ac4265835f06c6057c095416f827235040ab813d032e066c57b811d1b6e0ac437980b1032a106c5c585cb16e60904588832502de05ca118c0b11a8204e409e83330336065c57b8531023a36dc15884cb0de606540c5823108362e2c2e3857f066a1a645884335827a065c0cd8af7031636dc29883330462106c5c585c70afe172c5bb8025048a16c40b986c702da22043ab81288667065c28285030afe171c5c54231804a0914117c1710aca1d1405e41738336065c57b85b10316155c20d8b8b0b96171c5bb857f18ae221c3634157823a350409c8db70562132c058819b032a065c5828b590a0e055c5da802502e6106c20e8bd517be08462e5835b05ee013c6494157832a066c5828d410162065c0ab933d04820d6c2e58bd5083605ca0abc139032a065c5ac850703362c1408e8d411b6e0ac426586f3016216c40c58b110a5e055c0b781730836107420b8bd517be2f5c2e585c719ae0d6c2bf8bc305ee1b1c19192b682e7350409c8195032e2c440b7852f16b2141c08e8db709961bcc05885b10afa15bc1af818b06b215dc1a88199103622143da857f0db216ac98986b70c3a036c07b8295096e303a0b7c3590aee1a5c36c933482af06540cd8b05031616542d18bef17bd047609c8d410afa06540ab813d02862f8408e87cb023a04e46a08157027a06540a18be10a0e02c42d881970b020d8c3108bcd162215fc297933505f61b2443d888902de0cdc99e86e90b421764307416f8c42055c6a08139028604f40ca8be1179a15fc17d8507016216c43648883162621ec444819716224cd4297811d03362c142be835f02de0cd4373864b0d2616542d081730bfe2f7a0b7c62102ae350409c8143027a06545f08bcd0afe0bec28380b10b621b24443819716220474377819512de) (q (ReplayFast.packedGroup 6 0x5ac1108bc09a0b0a145ff4c0f81a63f6a5e2c4f500452d7e01d8e8e968b00f47b2428b86da3422136c28b04da007c5e2487f82d60542136c87f05160b4c020826d06da0f7486d487f85162ef22a7c4cb0a9d1fde22891f50f731ec43ea428b84da0a2c3dc801f05a60db45bc90648f732134145c7b905161fda43ac21f03e51fde00780110b26184c3fac36d2086114437f47b9803e3ff2145c26d051616a48208635208e113c806465d837e1c6a227c28305aa2fca145cbf1207d09b66e3801f176a034c5e18dc70002007400f800f002221fc2c986190c2609b4227800f0022164c30c8fe284db192c5af87f508a2341416b84e70cba38ec607826d0fee1ff43af87b1029e099c18e828b0f722ea43e0887490ff371c5e18b451b4a007c682844f85ae139c00f801d00020db48e4920123de48dc910875f23da0a04227814f10fe09926d2cdc7003e36925a2cdc7003e2fc42d58b449b8f21345e146358022003c31a4ca985aa00fc6544dc385aa3e626dbc25512911c7e38f86789b6b08740fe804103dd069602081a49a830a1c66d4c8785060a1c8754bf197e231646434bf1a03e2fc46a04daf84e630aa6a0cd41177936b606a90489b5303540698fea9ad300f40b58d69087132f60fe8041197935065f88d41190e007c1b6900d178648442078b7f248e07a46a74d41990e0db45878d41208a321c1b68b0f190e003c00885930c26186400f9047208609cc39c4d419a82321c1b68b0f208935066d4836d190e2c3c643801f06da07f46d68d4126622dd482084031e3d350664381fd0b0e11342288d409b5b08748e488231042472c8dc91fd03da06dc12f81ac9a83007c5e19043050606a4664903d04d235026d4cbf1201930e601e816b187210e25f8cbf1190d1f2641191b90f911ace2458287240247bc3a692290d66052421d4da581a63e6a5c6c01d1719365e0698fdc9b23034c7f04d8181a63e5a6b4c74d0209357e3098d40990f321c8324d4da4c235260bc871d8e3a22526a0c67f0c8934c623c86469a0b034c7d64c8797923ff464390709a0719fc3314cfd85aa4062677c6470c82319e15f8c6699b73e5c1419016998f0a1c5fd4cc585a60a0c8de4bbf85062efa65cc4b1072132060e08c8099571bcc1654ca9a4964942650c2831a0d321e1b68c0c87bb0a0c949404d854201321eac3d507b932160fe81ee99074c346b74c818e1a21f21fdc40107f60da263fc4ab08024b8a63ec547014131de5c3826698e70d3c1044c6f84360422632d2251a79317e1ff92e2983b30741a2484d8082213262dc03b1d452dd601f924916e931660208c51803e2132626c0c100e5311e3628c1d0f81310616a826698731d840a84c35880637aa612c2d3236d30661968228981f4a5491947d58faa0dfa606c2d316f1302e141921898070b4c5c24bff84361c0a40ac81507e52fd600f836d16b52fce10e870297e30db45874bef83fa2d825f6c2870d7d2dbe1b68b6e97d713d435b4be985721a525f3c32b03092ebe06a8bae97cb034c7e04be381aa44525f0c0d31fb12dae5b5826697bf03548074bdd83fa2f6e1698b610f5b1eb48fa4bb781aa2eda3d1c7a304452f6616a81f296c301045b04bad81aa2eb25ebc0d501a63f5a5eac0d31fbd2f460f38264979b01045be4bb581aa2ed25e5c0d501a63f9a5e4c0d31f412f1e00f801d1d692f1606a90969787034c7c54af98fbe2be25dec0d520752eee0ff81f0970705ac5c14bb781a63f925dac0d31f452ebe0698fc2975b034c7c64ba78a9206125d2c3eb244d2e8e0e0854c9743070462f8108973f007401d8b7c97372be491f8dc6972b139c16b8824972720ac0194b9184ae4b025c7c36f0b092e3601c9248971702b49058b5c970f05443b187ae970b086c979473786de0fbc11087369707123c0824625838e18942cd4b81902e16725bec36f16fd2dee0df8b77a5f606aa5b7c01f16dd2dd63cf8d188fb7087c1f787da811b499c046479b86de1e6a587c1fd05a62c3a5b9d03305a6441a5b7c03f16fd2db61098d4e96bb07045ae4b6b9a9a1ea25b4d2550d652d9e060803288eb0dbc23a4b65818201c25b1cc4716292d8616981f096bf034c7c245c58b8a400a5aec28303690e060698f9485bf0b7c1c04b5b807a2dfa5acc28502152d5e24e92b096ab034c7c84b4ba0ea071c82f4b4581a63e923e7c4510f9d1fd60698fa886fb00cc0dc837c828b1fd490e8749028a041259fc2d723f121e63d88878967b159c2b984069673139c9104b1589120e32588c33103092be6244838a95ef159c2b884b487bb0f741b44af58a824b92572c1c1037e3842526c01f06da1bfa51fc25704ba01d24b6c0711a0a01da4a4c3050411251e13e830701dd24de15f8694926b065c0cd807092430bf413e4873857a03ba436c6bb0d4121ae0b180ee8eff06b42de88290efd21561ee816300ed21361b68b7e909701045bf4845860649d2417c32705c920466268bc501f62cf2402c54303051fee3fd8bc901f22cfa3fdc0ff01fa2cca3f9c33103111fc606a84670fa3058c07946f79e9e09cc7c046b18faa1f443d8882d04c61ac4317420583561bdc3c04203840a080c1724767899a1d9a318ccfd0c611f3e139801f086e1fec3f991fd23c606b42dc83808f970b0c34a47c9843a353a3e2c21d02111ede24385be8f6b) (ReplayFast.packedGroup 6 0x40406c802d04eb064c0c688b3116a004a080c091031a06449938b3503c62cc459988f511e6488c4348d571659024603181910316064c0c680090086040413a8aeb0186024459881e3166a0c04417933884eb00b408080630086064c0c6827506020c3c1838b0d04ee0cfe0fe81ff19c109de0c68193160a078c5808b0306860cfc09680e710d22c2457e862906ce0674440928304ed09d61a1833f032606340b380e501ce148c2928b0316122c1c58685b90c520d9c440928304ee06740188afc8203018c0218191032606340808aeb15fe0c2c13a410180c6010c061810109db0c2c103410183220634597802b031a0644597803504fe04040968d1e820306345d8895f0202356c0c68191165e06840728bb880c74cfc0168062829b25744b08012810f25ac4b7801280c7018c99f827f025a0394018818d03262c0c57f8191031e2bf40ce8d3519ea345c020931d0e96499c3af814d010d018e99f830b268209d40318193031a22d445992ec84eb064c0c68c8b02ce03940738b0b0a4a2c0c5848b0d04ea49d458242758c5215641a1833f0aa61a74362887b11022024941827505a613b299fc19103260634575933f26830c2c034933b0ae6059a99fc193031a06445758b2f264e2cd40f18b31065a093c1144d57833a34d41698d56a67b0c0416d533b80d2219a99cd2e701e148fe035923ea66b030499a533780660ad46875335865e0604999c11300254cc6215806b0a460f9290ec43124394cbe0ce92b4a6530cbc2e24d0f86160b941298d0ea64f0c0493a4d0f84aa00ca080cd0f02012ca62329218964f06440c78b2716521a645954a7386de29ca400cb13043a2002417c2b3105d474616991d116c14c5e1b89248a6231b2c2d586aea61b473c91e52fba38e010490252f388da486430b84471abe14fc8d984ba96b303b4078851f02cd20462438b588ff71fec40847a1802e06fc3d081aa90ff00f443f52d7a05a4b168a084e722994ad67fe9299a146139c84b5091a1b6439c273900c907b3e9c85a848f2121179641e85e4a007400435d9002a52b0af408b5293899e12da948c57109752e9e04f8ba7014549661749236a49714940b3523f8a46059a91bc2a70f7d1e963d28894a44f04b408c521d84ba033290cc6170891482e196825105c947ce26d868ea3d718042e985cf061a147436c51c18c2e11a422351bd8b5a1ab28dbc513099a14fc1b451b5801e03c28d9ccff0c89441e21685cea1d3058c2935077865e0a4a83ac3851aea112282ac4511bb51eee3dd8664a09f086c10f90e88b6b27e44df85b514013e960fe8ba0972b0dc45ca45c3863a170a2bfc5350afd15f60c9857c8acb1bd42b24ead9aea0e125c4c0d51711154637885508273105409c41c584363cca0e1c1c503864a6261ac103209e098a426c73d1099303601a8b7e98070dd48ec484d909a006400f836d180630347144c03909a007c7d2801d1d5a41941418cc518060b4c381909d1e5a084c61a4ead86da30347564fa5909a007c8444b6b84b61842106c253061a08323fcc56909e9052e17f82da828f070462e414589120a0c3fc81450296051c5b547f98506122421c87f91f4a0f72827c269024203c2824c5450cd5403e0b589809793184c96b476f8ede2f245e14ff98d964a427f2c2851a793eb636585d09a2311446884df3869e0b6a6edc01f1bb5342630a8d0897931dbc426801f17911dbe6f9876e9f530a0c4118b7f23de46e40f481b68edf1dbc81a873d109a007c3b790889f4b1d340a48104828b12240a2843a98a7191c32082690cda098c62986569f2307040854f858b0a1f7c91e4101831a06440804df386da2be42c24ddd84b618326d7c487086d36961b6801f00821d4a6c4c17d01413606309867f0c811aae02086aa971b139c8b2476f88661dba43cc6cb0b9d1ee602090468edf09b43dc88790ede2fc4020836d1b122bec8e487632456215c5c6848b223e18d489082d91c76139c0a786a108a20e042a8476f97e20db4207876f003e41da5dac259019d2e361078437224211446f7911c90f309b480f47f7885e0ef23dcc26d17c91ace43c86a287030db45c6426d84da007c359836d07022d543dc438184da0e0400f86b306da01041698df31f490e061c08bde84db09b4359828707020db48d947b987022ef2136c38104da42a2359c38106da2eb45da801f1095171615a82928703171400f87f706da0e045aa836d17e21fdc2e283810d661ee41418bfb1b021f247c24d81a08e35ac82146b38fee0e042e2801f06da1acc5aac04105a60f72359c26d20890e062e2801f0fee0db4359828510962fc41b68b5517f637746f78daf07011ace2e2801f04da0db44258d808b8b1fdc136836d1792428435987f704da42845e4848b05062fc4800836d17f6401c6f785c48e130a1c24587089ad700440078d8e998f01041b6874520d91fde6d28cc71f220b4c3fb8fa5050e122c6b590e717e2438c6f790de9f4b09b487247f7803e1fda7c8ccc71b4a09b45f882d321420a1c24592a11ad61ebc915843708a2426c8518def213d331e6d2826d17e20db47fc901720221ee480a8def198e40623dcc01f08a21ee46b04f85a09e41546f790589be748149504def8022003c6f2c5ab259937760698f989baf1c3490c4dc78d961ab2682c2d31a09342636586469783)))) (q (q (ReplayFast.packedGroup 6 0x2ea43ab8885024e0d1407b869705ba06144778a3301f225f2477c6970d3a4ad484881bf133912de27f894512aa23bc4a8892f191a12dc44086c705de0b6c49944b7899615cc2b88567255a1d5c0958127004203dc07e8941077a12dc2ca864b0cf5323634b869d05ba24ca445c51f0a363bbc3e7c00b00e636dc03b47818b1e378a317c5730ace11c206dc58b0a3a146c2ea83c1191a271c84d851f124e015428989d1089a09a427f90df223245141e181ad0f061e0491591ed105a11e48c3846701d202b48b888f90c5e036c29584368df3163c2c58ed31d962f1c39c86f91dee0b1c35a43c18a3e3234493851d13b60bec378851313a2146c4e3800b00ee09a42b9856708f211c423380e911f2329c75a8ef31da63bb476587cf078213144454ca78b1e162c1e2805521fe42048a486f90d760b1c35a914c991b002c28f851b00ee147464681ff194b07f475a4c8d8b1617540058077182b3bbc5e9c1fb21352f1626287c6977307ec95a4bb192aa16e449c4b8d877209741c8860e96a3390c74082851ca1018e2ca8063199a354c0e38cca966b092405e4b3381aa11ac0114b31a5c64c842a08368965f00340059262965b144c22f83fb0b0127a697884a713d22bd2595c283164f06dc92a8104964b034c9134b23a61a1ea2590d18704e6426a58fce271cd638bc7378bdd1c992c7673f8e3304e6394258cc6190b5a1ada57ac44715ea112a586c46900451c1e38381f0920f0ddc4834b0ba0960b54810456184361582584c39d06d1008e0118446871b06cc921838c960f108421684e28047008c83a4471804611c219cc02306712c16011920a88ef008c23b4b03804646da417c023105d0f5601183d487f7008c1fd42038046080a237c02308dd2c060118da295ff008c91a4af1804635d2577c0231d592bb60118cac947b008c690405f8046017a4fdc02316a127a60118b18926b008c51e4847804627ea3c8c023108d160e01187908b03008c4f445778046160a1b4c02306d10b9601182e486c71bbc18f874086a30cb405241998c3a110a0cbc37309f9008e011819906a1008e2c08577032e0f841ef8363126a2bb401149078c3a49f20cdc37116fd065e6cf8aef003e0074671819b032e241a577c36d0336065c1b1807919ca2dfa49ac00b12692bb60068934833303540cc41a78382069a575c1bf25ea06d2574c36f12df1c340d9435986b249424b0c01f0355257e1b78ca6920f0d8c03c48fb994a1ea20ccc197033211ac07748f5802e06fc8ef48b5a3ea005c90248338b562e622b7c1b902150df610d925686b346ec69e43518ade0d642bb835111690d8e1be836306b2081c104819b032e01cc005800d0047008c2d58593004615bc2bb861d09ea20ca011c56f0aee13e4011437d86fa0d8c1ac8209040e0f6c6cf48b585b62f12457c25f036d0b8630c91bc8047008c1ac835105c10df61df837c90670d641a888ae86fb07d46ae837d106522be16d802286fb066c0cc837c9067333c6ae92eb1ae51d7e097847301dd11de2388cf9072a0da2238c47108ee0da23a5c4d719fd158e41688328ab3134c26c84468aa7133c8d8436784b203421a1c18d01f20a8c5e98124867f0b6416a8ffa8673133428e836884eb0cbc08d81828317046c0c24099a06a2e348ac406381320adc031832f0685044e2b183470672154c2ed85fd01b34c0c37440c3849e17ba031c09900c64caa04cc0630322063c0c68b1d065e02640c0818f0322018c47788f1031a2c740898099002600d413f8d011a7e030c90a8d868187086c6b84099831e064403188ef03262ba40c68b1d11e2023c999818f0322018c0c98ae9031a2c740498b2101322c7c0f18b23065e030c0c580d905ca0c0c64680c1052a0cfc1718619182903660c7819100c6064c574818d163a024c5908099163e078c96f8b228133063c0c8819300c62ba4060809906aa156204cc18f0322018c0c68b1d065e064c57480c303160b9417f830d01820a541058185031e06440c68b1d03262ba404a8b2501262c842a1931316562c9c3bc85e11bd9018e031832f01b2026408981850ace059c1aa82908133018c19780d901320c1c0c582b305ca09d406181870ace059a13ac36700c60c1c0c88193264e0cbc0c582b305ca23d4687875e81330d9c06c8b5911f622d43a5836700c60cbc0c8819306020a4413a88af11561d7c04c922284eb1d2c1b3827500c523ee3a5836701b2018c1978191032623ec1ab830118321d7c06688ff8ad6061a47dc36701b22d6247ac24d006522d63a5836701b2018c1ae82b517264ce401982758126023c0c8814d8202053413a80128ebf2bbc57681e315e11d2e1b380d900c60cbc0c5830b1a1e15661ae820686cf0d9c031433f867e35940fd8cea86cf043415b832f05210366031832f01b20adc1a1c10d05210366031832f0322064c06c80c1008622bc01988ab0026044c0c2854910d237aa06cc06301b24c9c02e8069018a0cbc0c8818102263064080814d266a09d647c81e311f9053647d81e311fd0406482890700250366031832f0322062c0c9933700662bb496c8aef03c64c9c578409184aa081a031c0910202018c0c680d9029a09d4185825504ef01a410340638202018c0c88193031a2bac5978069018613b2080c0910322063408080e511e623d48fd41018122) (q (ReplayFast.packedGroup 6 0x12c0a089db14ae050c3b541418ae20af449b858b04fa0bf42c782af09c21ad406d800f08920d5c1a5804b0ace002c3a989c5113e1e040a0813d010e0614096810d03ae288c4ce92b52122067c0d78b708f0319f43bfc69914b51d4e2c7800f09c211240a185170d3a2c2c803837108a240cc1cb8cf901323aac3dc801b0ea518be00784e10b16163c35a844901de249c4aa893f12661a7433e8149123e0614096810f03ae2504492843521da42ac0df8e7a896f003c06d80ef057a09f415784b70c5e25444aa8623127d18be06d82af05fa172c2c5858f09c21ad402581430c5e276c3b5c67d0e831a7c571467da0a607f4803462f8d3a414c80381fd139a188c4eb45cb94ae294c3118a44896f003c06d80ef057a09f417e82af06ae0d2c0258567096d145e0a1905b05aa409225bc00f09c2162c2c786b5089203bc95a909120860a94493895512661a740fe91a8854b003c005813d0286021c0c2812d021e04340eb8a5714a629145238a23133a10d415281c11081106e0fe9050855f036c00783090a4a0abc439827c855f145c290858f01b6003c22485250612012c13484ff0c4218ec36986cd04f203bc25b82af069e002c03b838505c64ad484892d70836154c2e589330292247c295832f0662249449781af1251172e17b81431482294c5228057098e172c057441b8c5e249a157c58f01b6003c28b84490a420e1436684ff00960c2429286210c761b4c13c80ef096e002c16e92d721224ad4172823500ee09a42b3841b124e254449f89330aa61bcc26382eb02920abc48f8185021a043c49789410cce0a9418984350ca2374c3a0441b883618be4e689d7138a131c3a185cb855e1da220dc41b0286154e0fd81fd1d4d0abe956836d055e312220dc2f71482294c5228057098e02bc3b4876b255a0abc4ce825904b609344628a5113ce106c2db8800855f0abc0e0867c896f274455d8a9514ca251417b84c700ae063c05787690ed62ea49568b130aa60b7425b8a4a8aa71bcc188834f0a5626b411f82af069114ae01881d6896f0b9411a84b7055e26b412c803104b6093446b81db156e27dc20d85950b6e207225bc6f3069219e4189864b052628ca1e0c04f00a2271a025c3c10096148429286d30f010f0618280db001e49fc1ae82bd10d6081a025c30501b60f04270804b21d21232025c3050ae2159c0258949017b0f54103404b817a0c141e0862100960d3c12a84b711ca1f045d4888503ba1a5c34e82dd118912de06d804b060a163c1e084b7017a095412582530c5e159c2b883d50b9608d41a7818f077e003c27084490c4207d429587c10ed62ea438c888503ba1a5c34e82dd14a2107447780be8a57036c67c858f001e1384224862104d215cc2b8856709fe2a7456686f5083a14ac557877f0aa60e3c2ba84b28eff2804566858b0bda2a248f380830bbe3ccc7ac801f0efd172e67c818f0b1e003c27084490c4213fc2c58551153a2b344728a010dea10742958aaf0b9617b454491e70106177c7be462f84a6092c12a818f0b1e003c27084490c4213fc10585b107ae154454e8acd11ca280437a841d0a562abc31785cb8ae6172c2a9462f94022394566800b0b1617b454480a30106177c74945cb959a15c42b385950aea038c2598083071e2a2205ec4b70a460f042708621060a15c42b385cb0b620f541eb8091040e0d3c11a824b0179172e29184b71296255437880db127e0c142c78641057e0f04270862109fe082c4a48cf900da0d3c12582531162323449489250326107429589410b9615d4149862f125d172e49488b10ae615c42c7858b0d26154c32f893b23ce24bc3568083035e3d1a25bc2570b9625221e0c3c1096e148c28a8944896f0c142c780db0c82003c005858b070a12340b187cf00e612dc07743c1860a163c06d86410c42003c005858b02a603bc1e08ac10a2a325424687cf00e612de2e785730ae200b42cf83bc891b162c25b820a8783054c02585670aa21f042d8876b0416252438c87cf069e095412582570a2a235c4fb8ab7091a01ec03f818712f9012e18284ff0b16011c1058091040e16c41a7823506ba092c12b827d0c421b4c2e785230a2a0f5c05e804b156e2b0446b89f705f610743648883162617ec2ee8ac480970c1402392890122082c2d88207069e08d4125825706ba09f431086d30b16173c291851507ae02f406d800f01de163c5cb81f504d2012c27d89b9153a28041e08a390c5f06bc317452b8a5610d42608ad7102518be2c7800f172e162c16d8cd321210f0650088e500160654088810d155e027c4c5843500fe3c82025c58f001e2e5c2c5814305b62314669804b111502f62b985710ace25144aa88b11252252c646841d17f2220c38c8b130bf620742ec85df0b2a24ec1de840d004201ec05e40db8b16146c28e862f0782011c06d820b060a12de2e78257040d0f061e08479096d222e0a181412532227c8ee43c18a3e146c2d883c10f031f3c10544b781d2144c3c0862f0a3e147428d858b0016003c44585d5060a49fc638834d053a0afc15984b715b2324c48889190f822ea444283450d2e1a7416e810095b32aec56c87c1175222141a286970d3a0b745294c9389fe163c2c584cb194e26e464982db0d69324e56082dd14ae4ad484882ed037e324a653c56709fe0bec3e08c930ed2) (ReplayFast.packedGroup 6 0x36c28a86ad009501564dc84fb1249013610d85b480970a6418982d901b61454150829906261a7402a8945027e012c0268621054a16c427d42a5808e0a92189c0db0a2a012c171813f001e163c5cb8526854b07fc1524299809604fc00780db0a2a0b8c2c78b9705320c4c293cbb914950c4e0fd82d320f90a8609f805501b61454171804b055e255452b8ac102862b8c34f829983f6401a09fc05501b6145417182af027e255452b8ac102861d0414c413f827e003c02a80db0a2a0b8c025858f172e15c42b38933128a1a7414c815d07aa4ad416981fd22590a6606d804b0ae2159c33e83d51d5504fe09f80db0a2a0a6434e869b15890a6606d851505c61dfc525413f80960be4026862109fe311a025c0db0a2a01540268621055e012c4ed813f055e036c28a81418b1e162c356413f827e0b8c4e2413f93a2249c34e81dd0532221206dc2af0096036c2c583850baa04fc0a089c7138a0c4c150441b883644b416c902288370b54169905286270c4c88c82d3207d0c4e1e290ff05df0b4c81642a180960abc0a089db00aa249c17d813f138a002c03b804d0c4213fc0ae8697188d05760ae8ed105a63aaa0aec2d905aa3a720a0c13f0b16012c15785d50016015403b814112aa29b452b8057194a05741524141827e015427f826901b60abc02686210016012c03b858b0baa149c270814082bb0b4c766414185f2163c2c586af028205a417785b90d9222145d482a102ba256452d8057096d05762dc82f90d3624cc02b815d1d9a09940208b8685430a84783805712650bbe5208a710d360a840ff8768854312dc0fd90b28283050449c8a4114e225c434d813b0cf9050617c85b9054a1b2443d888511122ea40a08959123e24cc29e83190d36110437390f30aae44b20a0c057015d04fe17182fd0b16012c15785d500aa013431085730d2e0b6c1a7832b065204fc4ed892713be25744df81dd10f6222422085d90bba18344ea413f855e162c02585d5027e07fc5e9413f85fa0abc02a82db06560d3c1888697009a162c02585d5001601dc310857309fe3bbc5d882f7015e1d945d48889110a04fc0ee8a6c827f16dc2dc8acd15c6262c306853d0bb21ba202ac58f055e036c02582690b16148c28c816300aa01c635682e280ab162c2ea858f0d6a01544e287b9182901562c7800f0892162c2ea838500aa276c0a0807080ab162c2ea858f001e11241c2813f00aa01c209fc58f001e11241c2889713a24ad460b92d6809b0abc02580db04d213fc2c7800f0b16013418385230a32058c072827d0baa11241a6829d057e0aec16d86b5027e276c4e888f9139a27144eb899121224ad434e84c905de188c0e08864827f162c2c786b5001e11241c2813f00e201540a0cac117a6080495a4071896e1da40388ac10df24ad2038c5b900e104fe3dc85cb17a63c0a02ac05517a501c634e8a6480ab08042dc92b514c9013615780db0b1e003c2c580ef057a09f417e86af0282013406d800f01de0af413e82fd05ce0d5c1a582af009613fc02a8c9519f20e141eb8ac113a2292c378813f11ae013c35484b717521da4442876a80ab050402680db001e03bc15e827d05fa0b9c1ab834b055e012c2b885670b1e002c02a8b970a2a2b044e88a9514960a841ea8071062625f409d8b0b0cfa400c20d84510d7640c2189c5730ae2159c0c28187012a04b408792e307690a86378856709fe04fc46b804f04821aa45d488850ea6154c09d897d030a04b408681d7146626b418982a11075154e74f84511d4904fe0c785730ace13fc068812d00560a440c289ad146625f411f8313054204ec09f405581b6003c07782bd04fa0bf4157804b001601dc2a980550f7207fc3c087688f73295c2dc8a408f0307f416a8eae8ed71aec3a9476983fa3afa3a9c6c505aa3b3a02ac5530b16012c15785d50282036c00780ef057a09f4173835704d215cc27f89c713b627342d989d52582165402a80af0ed24ab4295859f1322275c2638623187d01564e383c500aa453487f87392101154e2c5804b055e175400580770282036c00780ef057a09f417e83570ae6154c4e389c5096e014445d802d01a1154e2c5804b055e1754005807701b6050400780ef057a09f417e8357069615c42a98a41148a015c7818ed71d9a3b142e584510d223bec61d82911d360a0c51145538ae6159c25b804f00ae231c06882a5025a04ec0c28970896f3c1c16a8ecc8283013406d800f01de0af413e82fd055e012c005858b124e251449f89330a2a01dc2ea8bb1096e050415244b7992a13bc5e98f031dae114477d42a58aa640020a0cbd31e0e0b5c766404d81b6003c07782bd04fa0bf4173835706960abc02585730ace13fc2c7800b0b16138422485270d6a05042d8885507ae4ad496b82a5124e255449f89330ea61bc434e81490d8e247c4438185025a04340eb80d1125e2494458831300990a962c780db001e1384224858b057a09f417e82af0d6a15c4005856721224ad402588550b620d5c1a584b70c5e27143a9813d054a021c3488185021e04343354753a08611440fd8ea48c5f050c28b8451161512de54e8a450e861a7460e4141801e036c07782bd04fa0bf4270858b0b1e0abc35a83570696012c2b384b70c5e05044e68a9d148a050c34e867c82830af42c5827d05fa163c15784e10d6a))) (q (ReplayFast.packedGroup 6 0xb74066933b0e861d4c0d787408ea742444e881e3149504760a982750b1e162c97185410a92100411786ad05ba04743a1c99b0d3a4cbc519411d8b16163c356811d0e8326e44d6895b0eda267208ec1af21222b14488811d154d1c760258033085e0da40108a091202266436489e1035e1be4509811d14411be64f08a1d0b1e162c2a2853f0be2283c3568a151442178434c90f88d9310bc2c5835506ba0d34968822b012e03041038c790baa36ca35ecfb31f7a121c7db46a9858a003c6be469f91ee06bc47e469d938601a4497469b937e01a4494467d8a8e045c25c42cd859a14f416982d50c5f05d438e86e68b971bd412387be8b9314dc29e8ab28aa7189c15586788a2f0c9c96444fb8cb617a2233c58f001e119a230c58f001e118223cc12f06d1119e26a84cf088d0cf61ed83848627003c08c92d5023d0a862c7800f088e14fc22442758b1e003c24f92e30a82112a10cc1bf002e2ba20b7c1fb00361af20b2c021004a26642d281da8287007c0d68dab06fd01c620f807480ab09d40c3404b80aa012a028ca5b0bc2279a025c04b08ce014202ac58b00961474289858f00e101462c5804b0a3a144c028858f0d6a01540a18a4a8097012c007816f0096003c07980510a460e1484081650b16148c028909b0b9e175412b82a109d905962c7800f0a321124291804b0c8e014484f909708a2298c15083c51d69050e19f907d05a6401a0a0c00b04160bfc0a040558b1e162c35a92b480a3012c2c7800b0b1601442d8814302ca01540fe89c104160864289851b0a3e01cc12a820905fe282c35a82cf85a60a9616a9046843301442d88165009607f44e082a1041501560b280510b62012c2908055041627041008ca482cb012c007816500a2050c13985730ace086423c82a508e24522152c36d161e410a10cc2190543012c00787d0843301440fe814304e616c4025858f04164c2410c89db0b66275415083850c8e3bcc1e29148854316c498482a1078a11e477942a18b62082c28f89270ae60a841e088bb04ba0ccc96083ad08f24522150cef308f63b4a10cc04b001e08620a1c04b001e050c10cc51d02df149407941658a460a9202ac00b0a4a01dc039830d00a9050e028804b001e050c079816302ca148c246838502de43fc1e28eca82df07f44e341438286144c028847908ce447435d8ac1222a139c80f414380a2144c233911503fa163c2c5837122421ad416391e90082407a0a0c07300ab095410440518b160144291852500aa173c2ea825702c613b202ac0510b1e147c02585250c8e0c4c028804b02c6082c4e081fb1ddd0146025800f01e601440a0821900960a842898055142a28742c7858b14161ad40a1869d20a5014610c80510096163c2c5816f0a36144c2e7825b00aa0b3c32182c30b420762167c04b0542050410c858b02de146c02885d503ea144c50a8a1d113606e42c78a0b0d6a050c34e8517205218dc61e416f8282086402582a100a2163c2c5864702de28442e48253067a081c27d835503b20b3c2d185ce859f012c2c7800f172e1454167433d809628442c78647143a15c42b3858b008e0f542e7833d0aa5172602582a11422163c0a082190c8e287402885710b1617444e0833d03f6154e50d86230aa113ee12984b785fe081a167ca150b1e162c50586b50c5e4b5a150c2190096163c69882a104320b3c189cb2122310b4601581d6859f012c007858b054a173a157c00f01d90a86028825b0096003c15085a300a1050602881410b4601440a0804b04b6003c150c1d9058203b20a0c04b125a01442b885670b1e162c10c89550282173c2e8851b0a2a0f541298647127e2514103862905fe1ad449990430d3a0b4c8994141809624b410c8955001e03cc23c8513128a050417189330d3a44b413991a880a3012c00780510a3a03ca14cc30d0b92095c10442198a3a154a028c0510aa6144c02a40db86ae0b6a02ac58f0b1601c2028c5530a26036c025858f0b161ad40288999137224944ce89ad02861a74814827300a9014600585130b16163c35a851b009606ec0de80510baa01dc10c819d0542271210cca0b138207ec25b4051837a06ec289804b09fe014450e892d14160bec15782cd0531014628d8513037606f40d082a114ae24cc5258a4105ea0144139901f113e212a028c18f0de215cc27f800f00161b242a884fb110e011c028813d18ae2314043821910ce024c4f342a18a26162c2c786b509fe0ba414c827305a60b5423c905a8533162c2c786b505320a8437882af128a1a743638d99256d0abe378818f257a4c6492e834505b2056a150c9551582063c0a187431a7249ea14cc2cf05a240a20b7c3d7070904fe125822a80ab26e449280550aa20b4c02381fb133a264417f816f05b5036e025813f0a4e036c23c90e281b7437c2c583130baa42ec0fa804b05a609cc14c8a0b008e036a09fc04b0b1e162c09f82a1055e0c4c24682ff0aa6144c35a901920120b541398a0a8aa7012c293c00f01e50c4e025800f05490abe025858b055e07ec4e089db04e618a486089cd0a361752157c04b001e162c76285d5054b146c07942a1a022011c2b8856700160f5403b81f520120a6602584ff04e6287449682fb015e2ea4442834505aa32fc3d681f0827f012c00780f308f2405206dc2ff0919012e2c7858b055e) (q (ReplayFast.packedGroup 6 0x23743a1854710f617a4475811711664b442ed80f9110e06bc7dc4743804a2304007811b11a203f43d6865311d515fe34783bb09564b8a0e6c35d0e820084067800b0b160b0c15c82c506aa0d340e685f30afe240c44d886a8aff0d743a08021019e07342f9887b0d36091c0688165023a012c2c7800f0b160b0c15c829d06aa0d340c887690a86024c16d844b0d6e1b643a98743107629f455389f7158a177c2bf483ba12206fc95a4743808e28ec4f18a390e860c8c41d47698be6002c2c5835d069a21aa3a9c2e905ea295a0e6c35d0e820084067811d039a1da21b1c00f00160d541a6875312050736294835d0e820084067807b02ca1a6c08e804b00160b0c15c82c5053a0d541a68595112e240c4848915123a1bbc18f889b014e23cc115818d0bb2180436e8209123223e417a819d047e0d8c3df87931112352c0e686eb051205e244dc58f001e162c2a3854301260b6c22589110d3e1adc84848978d060d743a08021019e059408e82b9058a167c0078a3510f6046c55580fd0f5a194c569416580421d0434d811d00960afc15c82c506ba24040b288bf019e136c1b487690b2a225c2cf8a18912f14a450789011412003c2c5835d069a17cc123841510f6046c50980fd112e27842f681af0bbe3ee244bc07b0456024c2ec89650bfa0c74445cd5502f121ee005858b06ba0d342a3886b8bd208ac053476989b61a3c63f83ba8e830afc16287690e8224040b2842f117d1da616282bf05861d943b482b914121a6c2c5835d069a10bc21687f7103b17a411547f7917e283c00589e1014606bc0418e0681bf0d741a692d1045601ec2ec80de8ecb10bc01947418d360ae41628355069a20743fb842f10d61a0c3a081bf21420a1483847418e82097c85d47418e8200943b247418016003c3a0486b885e0b1415c869b103a003c0058355069a1dac583825f05ba231401281008fef0b1415c82c30d36207408e835d069a08ac3fb886b0ed6097c439876b001610bc21680a3110e087c43d8f291e8a22848fc488791fa009445e487b843e177c7948f45114a47e2439d0ef039241a2435c2c505861a6c1ae834d04560ae440e87f7023a002c21783a50736028c19d886b0eda23ac45e8dc11e76178412f803f21ea22d4834486b804a242447e884b81063cea40ec903004a10bc46047f78d3e06bc012842f11791da640e869b05720d741a687690fee28143e7822a903b0474400869b035e0ae43b48a3a9003200471c47f794760d541a6871d04be0b6c52d4769823a1a6c3fb8b1d0e3a1da440041258eae0492400ce4704e638a23fbc6ef023a1a6c15c82c5053a0d741a685950f9e08ac42a87f713da28a4484831b047206bc0c88e391c8e09c43e147f78bc2176c2cf89f88f9f162c30285e88d37047402582c3057e0ae4162835d069a26643fb884b09b61a3c3e789a30d3615ac400881d15fe08ac4ca89bd0bc2215671a88551ca51a6e16187cf1096047426d868f058a23dc15f89990572012c00783690b3e21ac08d869b10cd21ae4d989a311ee266c007858b0a8e26f42f4811712b6176c07c8fc51f720a143d647cf89b60afc1618999023a0ae416287ce90970afc1618999058a047415c868510961f3e21087ce90971a14025884b058a0b0c2178369057e266447b82b9133604742c7866b095e151c4ad80f910cf3f7c7d082731f8121561398e8490970b0c34287f7057e266408e804b05720b141ae834d0066212c37b88550a8e2196216836890ab22dc01989a311ee266c007800b022e256c05080f90102380a425c8f7001e046c34d88419c2e386c1398e208fef0b0c15f8999023a0d741a687f7084210bc21686f7936622dc4d1800b0b1626f42f485db0456265405180830dee3cca40ec59511ee06444cd8355069a176430289b30dea10bc45b82db049212f44ce8b1302ad200647b899b001e20723fbc2bf0586266416288f70572266c08e800f0fee200440ec11b13521a6c3d686531379204e1428fbf090e3f0a400c7d1023a1fdc34782c3058a0ae415f89990f9e268c025836911ee266c007858b0a8e045c4ad89bd01f2167c4d985e90bb63fc47e282851f711fde15c87d100960da401086830fee12ac1dd47f78b1e19aa3e7c04b06d2163c82487ce8fa3003c15f874a8f9f23dc4cd804b001e0da42a48545137a045c1a189a90f73194c3d6cfc71f5609cc7fa4781850e0a0c724477f9c3e385c0e08e188edb10bc465476b969606fc0e490be8b730efc005858b03ea067402985b900ea175475c476585b6231208ec765023a1a24345800f0016162c15f82c506aa0d74078847b0c720ef4213842d0b9e082403a8b588ed30704717471d8e3a38aa3b2c11d0d121a2c00782bf058a03c423d87f68ea7097c3a0c2db02011c7671c81c11ca11b264ca819d137d1aa62a384b28d37266c07e89a886870d0c51780f912f10d0e07d80fd12cd0476344868b05860afc15c82c5006610bc35486390e3a047423d83b2845f025c968411d809600cc21783690042003c1aa835d069a1b240768153023a26544f188fd14021bc417a874125c61524200822f12c61a6c18e823f06851d06500858f0016162c2a2853f0a8e12b42f886ad13ee029c4b18a050c1e1a64066933b01f216d403585d51fdd04760a982750b1e002c2c5811d0a8a14fc2a386ad014e) (ReplayFast.packedGroup 6 0x274610e92f8939b0acc149834b04f926b612c80c893230a146f845638cde49cc2b1859c92ab4b8c1ca84ad06d1254607882b31249033612c80cc928f04b402a8b24928b04b449bc033085e0eca496c12d0892111c07880ef09460c1c28c827d05762bfa492c94701e124661ab835d04f924460e08960920324047f084a722c5240625284a91fa523e697480ee91ef185c60048ef849e37123bfc5350efd1a8629a86a091af352c0ba48c3821a0622452c25b056a0b92450c5ad0bd5226e016813683a3133c1c781d08f4b14f404285e11a99088e93087a50445225e16081d6911704e404283211115221e18e853b02f121ee042808113ca230c43bc24f019921be2a0840c90d7118c1c247178b9e4c6c2e9468f899e0da225ec4bd0e2e1a3a42ac0110a92151408c485185860b92424c61708da3262420c2fb10dd20ee12d85a31b1520a62cf8c9c8187097406148018c721a523fdc10f03091f4624c84068f730b5489f4793862e05da0acc04702b11dfe32686e68ed318e43484553898e154a3a1c2c509be485a3a0c51b0e3b109c1b446f989be0b1434846a18ca61b9a34dc4190bf51a3e20e8b348d1b1a3484781ff1d651a360fe81fb1dc9170e64b86c48b77186c250844a8b6b413c79e457fa3da48a443b8265246618a435044858bea35bc2dd88291061117e1cd839f06d20d8e24f8c5e8573117c1b4422f8392320c67641d188420eea0e6c36f1f0907162128366824b006400e8df6823b0afc15c82c5001e163c08e869b024a07142b585690a8215242a287f7089619ac34781cd045e167c0e8422f8b1e19ac117834311e603fc486422f845e0d8c0128901123a1ee4486436391d623443dc88be845f0084025835d045e033c1fd8363037e06bc7d58a050ca627c21b1c6bd1f363ebc7dd827314250746010858f0cd6012c2c5835d120628ec5178a3506860094460822f019e32244f183fb0bba1af40df8fa6839b07142b4811d057204942c785450cd61a3c007854108960b143fb8549057e07341d6886a839b07340e888010ff638620e6c90314120d0c42041c5824a0596025814d89b610841b441258d36012c00782b9058a1d040b2814d038a049438e81cd06d21a14268878102361dfa0e6c14d024a1d0408e85690afd04960e2814d02ca1d0434d811d00960b0c15f82b9058a0d541ae803309b647cc1b4864b0a520734960860f0bb21de4968809300f603041038485024a242454789c912e61bbc178823f0b85049614e812506c6064407c85b486c7247447c88f30dde0c7c37582f1047e063494d412580f6012c1b487f70a520a7409288f906c606747ce4125832204942dac98f12ba1bbc18f85b4824b0c740bc81250ee512164808a0f1442259418f86eb01f235220e6c7f706ba0d3434f86f9045607344808a0f143227842ef81af1f7203e407e89650a8e284a0e6c69f0456121434681cd035e087c79b82731e8907364fc81cd13d91a36346905f1e52097c01f821f03e622648e1468d835e19543a14485839e41a483c82831f4d073e0e781c1234609cc89541cf839e43d20e2c14d02ca1d0434d811d05860afc15c82c506ba0d344818a09145206440e28801006647cc3468a350d3e08ac4f185df21ea41a40e7c2732185071616282b91206064451482bf141205340b287410d36047402582c3053a0d541ae834d090a00cc26d91f306d21a3451a869f0456278c0e781c10df2177c0e246f98b1e21ec335469f8b1617a2346c64b14520a741aa835d2582183c2ec877914764b4404986ef0182259c1038325138616d637582f1047e4a6a242c2bf029a1d0408e804b001e1d2c2bf8368829b167c0a641d18fa23764711414d8d3e0b1415c82bf0586047434d8165029a16542c5829d06aa0d741a685e903a10b76123823f13a90746025822b0e86073c0d789f9048e105416e81d10f2621242ff85b10dba08242da42dd835e278400786c91b96081a0e7ca09146a278c1238139109e21445d4848503a206744e1820700da011c34e8a2705e6143c057414d8b2a059434d82b9053a0d741a6814d1452167c51a8247082a073c3c988490bfa04e42ec822b13c5053634f874100961a341b4868302ca0474007858b057e0ae4162835506ba0d343b483ad0746167c0a6887b0bd24b4406680ed247e01a416d85d30dba1be487082dd103b27b454085dd151d0b766e0825f00a105362c5881d00960da442a87f7001e002c05380cd107621ac42382dd01da01a40a683431f690536007800b029921ae025800f189520ee025858f001e20ea42ac04b0b1e003c2a385431077112c62547f7801e045c2a3811a8ed3003c0678e390f0238640be81168d3f1d04025868d06d21a0c0b2869b023a002c16182bf05720b14019869f1c72200450487f70f024b446c48e188d3f1a7c2cf87688fa31e041448e548d3f0ae434d92d1058a0b0c0198165023a0afc2cf87430b1617b434f89f9035e28d23a1ca29035e27b234fc69f1412278c2ef88548d3f1fdc0d78855039b176c50241658e821a6c08e804b05860ae416280210fa20da40e6816512062424455857f0b3e24543b492d10d3e1d0a3b4c00b0b160d741a6881d01451d0e2c592d10bda221c2ef80831e8505963a0804b0fa20da40e6816500421a6c08e800f0b160ae416280251182232c2bf86830b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18543658641057e017c12b82e50b56038c2cf87791b15038e19486ae817b150c63d405f8c2a16ac10185930d9616ac2e786150c8202f434382031b02170c4a78d0908b6038c1a38595060a0afc2d88621001614cc21383690a521abc02f83650de2028c49883e115122b344728a391402020c0d785df1e851bc6036809087c31a5c378888316260f844658c9b15010f8634b86f111062c4c63683e1048e17fa1f0c94b1556237454c818f082e0f822ffc4150bfd1bc6378884118da24fa071c5950d9616ac2e782bf0b62185431085932512011c036806f0d5e017c4d38551125222c449d80e31295269e5448acd11ca2804071c08301c5253e5328c34868f0d1c299c6cb0b56173c5788c34868f02f42ca82030c2a1b2c2d585b10c421a5c2c989a3135226e44d389b3082a14cc1f086f1068e220c58985fe928706340c98afc8b8716ac30a85c292631abc3fcc3270525017e194805e83c3094c0f04603850e314a05ec6cb0c2a190468482bf017a1a4c6338615186a15a42b88c9909e902f636585ab0b9e342422d83050c2a19043408603017a342430a86cb0c8216ac30186af186a13c429f87f892473d543b78f648c07185436585ab0c061aba1f0c4c107c123a60b4847f068603fc481488b92b224a43d2893a8de3142436043e18de214241f046039116116a101c6150d9619042d5837506e6080c301488b869e052a3fcc2bf0c2a20bc61a866b0d2615c43fc46e584ae183a301c885084e441a2bec53d1a921b92101c6150d9619042cf820287c31f1c98c86c0876b185498842038d9616ac2e786150c821a1c1b9845b1a120afc1da83af0afa080c1f085c38a2a371a2bec6150d9619042d585cf1a12116c34383b5075e2a4c6368595060a16c4310834f040e011c03683d50a5230d42a085430d5e20bc19485c30aa22a845688ab111d21304285857c8b87248c4a7892b127a250c49880ff11150ed62d585cf06e60dd421383b488b73fe422d83770c06170a303c0a3030d180e61a851524f1170e30a86cb0c823fe42d585d10852116c54980111a120afc30185c30d5e0c9c1484603885216ac3658615023e1abc17e882f0c0e180a549c4d1186a220628a853f06d1170e30a86cb0c82116c2e1837706ea13446bb8c348b87170c440488589b60eca440c45b06ee3fe461a851509e9180e3018d208b871b2c30a86411a120afc2e185690cd61a4a2e1c5ab0d96174430a859f0c81116e2d586cb0ba21854320859f1ff230d468486cb0b56185435782fd08b610cc2e185d088b730d430a85ab08b611fc6f784471ff21b2c2e88d090d5e0bf416d855b24ea170c19592e30cd60d7c08f91770f823f0c7f48f8d0aae3eda3e0c48f22ce442c81b8cc521a5170e21482db0ab6348419487788ab714542a084f488b730d42e184bf1a1209ec7fc85ab0d96174421486150c8216c428a83690a7e116c549859288b710a425f851506d214fc2a18a650ab6155430a86210d2e132455786c11102220c44288030e322ea422d837907c2011c3e08d1f01ca48fc59d8b3716922bcc04082410175347e4a08592955f0afc55792811051170e68f8ff90b561b2c2e884290c2a19043108697186a14541b484d10b8534866f9860e9a3f30d42d586cb0c2a188434b853f0b87164c5498aaf139e0be428485c29a2f11b407846b38d664a82318c2d304e618c48fa4bdd9d423b9c7648ee517ba3aca2f2c875043e17943cc440b8bea323c4da840a97b300fc10f8bd89a2b186c2254d0f870a10842384d01803e3e6a5d3c04301822e9a67fc24d065a08aa4e8c43f23762742366c6cb0d9a0f92642c03f19092c460508b11014533d61bb861b163533ae1988d4499cb0dd404a840882ff0034202817f044e029a671c6390a3a11f2669c52119a533861bb801106ea19f231dc3090c75334e2e383de999f288450789650f4a2782364c6c9033a25744ef89c90f4b0c843d24ccd84b60762665c58b1b66182a664c6ef2459301e2998535180d32fe26f82c50d2532b679581bf1c1521ce65388731c89329e0df81c11cf918b640c862c99473294777437b8dde0c641bd9258992f14842e086da8c770afc31d827c99270c943734c8d8f2a1e42641c56b0af212d2638c42906d1317e1eb83d106d1316e2a08543014d30d630a85ab1b8d2cb65fb84b10c3630ec1e68b2d1869312e23492189893127c231836890e321c468a4c478c2e2cca61fc385084e0f92322c5870c8930f6210842f01410b8635c922923da16b430c82e10d5e13841638ca3246530d626a932d13d3035c4f44c1d8a260da260bc61d1665304e0968116980303545fccc9f0b1e008a575c01715d52f4e0259321178b304c1b44bb98c2619fc3324bb18a3e11f25cbc5ad09c617c41288c18970f30bc08288638ea2218a5acc49306d12d2e29f84f8966b000416a91da963b10ac2e94b0b85122c9a574c04118b52b662bc929e95af05a423f811e958b1294560c44b1577111c55bd2e32642150428984d506d12a9e11f82f1069119a605d86690f252a7615180fd024d2a5609e815a947b0ca451e48ef805a23ba53ec191178920be17e882e94cb150420f836894c7136c3484a4586e21c0250ec74d23da30d250ac34b06ae08a243ac03f10e9284658c90908e1735641f7870a93cb09cc00d81fb1991276e12692cf03ad) (ReplayFast.packedGroup 6 0x261c311864d024e04e428b811e827344c487d82971fea0a0c4b34127801e0464479829706863fd206dc00f12f213044c786ef0a6a013400586970d4e021c18c80db130e19343bf888d111e224c92e92a3255a1d5c2a9896502720464479829706860ac409341398612012c15e80e504fa247c31086cb031e0bb4285881b015e1174209804707860de41f4897081b7263c007800b0d4e021c4bc804d023a04e432980db12cd04e631d8965001e002c35380870b1e11342238979009a04e408f896704be3f1c8938343091223cc88883e1997e0e8c3a14139801e002c3538087023a013406dc29705260c4c08c834b069e258c37c86cb0412078c4ae406386060b6a026c063256201342c7804b0b16036c18183e10d6d044e007874a81b7018c958858f0cd6012c2c5814d0a8249d435b4063809a163c335858b00c6211435b4063a562013431d858f0cd6192c007800b0b161a5c353806306220d2c1a7828f065a17c405380db010e25e44c7897312ca258c29a86e70bc22244589811312b608e41bd8d0b043635ea089c11d03b216542d081391305036e08e80db0b4a076206dc5c9031a162c2f8863b01b62acc4548a5b151e28844de8a0505d20a9c11c8085022649641a48d4b0e1e1e4c0bc813b01f6256448e8c8b0e86011c01080b7005a23aa089ccf719f634340ce81e9168d036e0c686ef1926224c444877701b60c5c04285e102263ccc7a18f4f1416267413781bb04d61efa18bc9e1132a116c123823f13f20a644df4113810a17843c982d31e9d036e5218a0f134627b411c925880c7013435392b10c7604742c7866b0c961a5c14880f701b6018c0c685c902260c5c37783251926224c444877702f201ec5cb822d1116333c18782e5046a116c3d28a4324b2268a22dc9e724b2265218bca5b144225644de831705d20c3c153845b05322c140ac445b951e06342718ad30b96352c0bc807b010a08b4502411380c60134958811d0d2e044c52d8959061e0b94129824d02b3277c0a9c1e31409044e2e4858f0cd6047414880f70c96012c1928c931122224c589877702f201ec96c888b061e0b944528b25046a09641a381db0b2a19fc36e85b10bf223740408a8080c74ac4026863b023a163c335864b001e002c34b808712f2263c48f897312ca0c6429a830f0dce0b94444806312b6094c126895d03c6258a031c2350dde0c6492c819300c6044c459825d1305036e007858f0cd64ac408e8291023203dc02686a70c76192c005869702a6063c0ac86ef01b614d422d8555010e0c6437388890a6603ca2aac64b0d2e0c94649813b1126290c3bb87a502f2279c03d8b97045914ce26f811d0c72200407483350b3e25944ad8983048e496222dc6970c9603dc06d8535001e4b8c00580c9010e0bb418c86e7111a4974592815b0a1e142c4b88c9112e9056602686a70b1e19ac958811d052203dc007811909be4b8c559898f14b62a3c29b831705da04ec0ac8555258d05663538a5b02760c5c176858f0cd64ac408e829101ee2acc29b81750ee21dd458992a324ba0564538850f258d0566958811d0b1e109c0ac82e5046a116c3108d030c72221455183790a16117222dc11d00961a5436e85950b3e16c42ff8ad282b31a9c52d82ed0da2056464640db92f2291c09d80c8809b4ac408e858f0cd6012c007858b0d5e1ab419382910232137c0268a6525c64cf40258a65023a163c21382db02960d5c17e80db0d2a22141c1864681b7109c025800b0b16167c27185d104564c3c1ef80a7075a25b2026c58f0cd6162c357832701b60132064c5c9064a18ba026c04d0bb2162c958858f0d5e1ab4335832702961754025822b0192116c1a383e18a820532064c58f0cd6162c3578327009a1764115882f2562047439f86ad0296003c148811909be03244234347903a19542f085df15a50326005807701ee04743258b2503ae0d1c21280a701910d1e990800b0bb2027c119834712e229c44f587a514bd0d1e2ec800b013e08cc29983470407087479d404d8b164ac408e858f0d5e1ab433583270296175400782910232137c07b864b00161a5c101804d108e0b6c990835705fa0c0403b85c30d2a2ccc59281d707c208ac217800b013e14cc119834707890f8630283e08a6726544f089bf117a16e45004347868e01fc0418972878b3df474983c51eb10d1e45988eb0f4a1db2026d2b10b16163c357866b064e047414886ad02961754007811909be002c02683471a060b6c1ab83e12582108c21880a1172d0d1e08e858b0b1e1abc35684df0d2a0b6c1ab859f07c101362c592b1023a163c35786ad0cd60c9c0a585d5001e0a4408c84df01ee192c0058347070a1f4c34a83350a660eb41d2847101ce03a42a0807705b60d5c11580d1013e333c37b86c9215e3ccc0269068868f4ac42c5858f0d5e19ac193811d0522003c08c84df068e340c592932d076d0d1e958858b0b1e1abc3358327023a0a44007811909be012c23e82db05fa0c040794203823a25c44e38a6d05f20d1c31083351242080a2e1c00f11ed14ce06d845b809618342b584f487c3012c45084e3045215041b2c3fd06d10d1e5388a6d0882223498c81dd267a24e2101c97114e2267c50689c7031a172419282a7047e332202fc6150d9616ac3208203186a017c2a081650b25017e684845b060a)) (q (ReplayFast.packedGroup 6 0x1be4365910d041207f44df41bba172012c2c5821d0436443c7a485f1080a0ff423c40c9812201342c7800f0b1603240dd8313023e04644f882b70ff21abc35b8a47024e42e40f1821d139e0c6488741bb9566163c007858b052e28bc327814f155a04e408e84db193a1ab43b483a30c76187a0a7cfbf051242e209cc4db08b50326559809101b6013400780c9027204bc08c4139852e28bc3278aad09be243407c8fc08193024402680c902720c4c14b8a2f029e3c3c79b414f827201341898fc1009a04e41898297145e024406d828902d6402209cc0c91566024406d85c9009a1a5c4f88139064a3cdc10e844111261ddc0bc80f705120a6a09cc04d01b6024406489f1070e012c2c7800f0b16021403f8a7911a208cc21283690a821adc0dd858b0bd62acc14b8a2f0c9e2ab408e88288193228c8e9804d01222acc06d800b0b160fac05380a106260a5c517864f155a047444d8829121a322455580f90bb63f12048c04d0122447a057c4310bd1024606d804d001e0244064829f03760b1c007858f088e172434b8297027228ec5168a2f11d2324c4498777015e4ae40a78489086a28cc0938bff21ad053e5ff90ea815f172434b82971476324c446925d26320c94517813911d228b4163800f0b1e111c0c6804b0b22162c0b580af21d642a47ba8cc50e06467c10982150be2056c2028a0925a60394519813d125d02be02082c70d2e10d41338a330f5e1eac3538763239628e40a7850905f60d145dd80ae853f003c026827f023e3f8414190e484d701040cd40c9801e036c02680c904fe047c66d8fe1042f03fc1698a468193162c2c786af0d72024402680c9214209ac13187a71032085c8c486cb232227949428ef5067a452a10bc217214109ae02690a1012209cc8c8805f2312085e65e9044824f137422d40c9801e163c22391768123036c2e4804d0b1e162c34b812701221abc0648a3b145e324c4478893112a2224956877714460b3447480e914120ba419286ef031a0b4c95c807b04d60a7416092d118ae085c18b426b81d2282426c8769146e130c155900504e619e2064c58b0b1e024435b84e10d5e049c22680db009a003c34b829701ee0c4c08c82b709b20a4c3b4831106960d3c064826b05a6296c4f3821d043615f2135c6b920da0b4c31890fb0d9643c410481fd138903262e4818d019205d45598a0514b62b7c3b98d4b0de6130c9568807092248cc3fe87b104c60ba415587bf0cf20854139906c81230134007809103770bb408f4091858e049c06d85c9009a1a5c14b8a3b1926224c3bb813901224ae45ff90168123049c026829701b628bc47480e914120244836827321f611b423d90eb109a433a048c0db02d6013414b8a3b064a17240c68697008233143818213042a02420c7c8471b35056e135826f1991024614b889d04ce0f743d491b9036a002c15381a119923cd417382f305e2027c4e1869d012104e62e482971476324c4498777064a3ef40bc807b043604e44f1412781b617240c6804d001e09fc18e811f02b62acc07f8fbd1a5a3eac140818f053e277c0fb81bb03f21eb43df83491442352c6f38127043605e20ddcfab03fa07dc69686970c4206ec57182f9256e1b0a14fcfbd00160bfc0a5834d069e0ca41038a05035e086c4de8f170822075a0ddcfab06061b2c16d8fed069e07f4694418f8786296a0adc44d0b92163c2c5869719262234447925d255a056c7de8fab0192063c14082cd0d5e291c35c86311fea18e452984c30cf1056e22680f901fe0a0c486906d01d2284c139826f21f611b423d80e7190e433c4a0884d05be143c0ad418f858e172464988930eee223c3ab88950dde0c740c68fbd1f5603240bc8281008201ec10d8127027222644f087ad04de315c23d81f71f9e30840f541398652285416d412785fa03a416d832913e21bb447e40db809a1a5c4bc898f024e0a5c4b3831f0d42223c3ab80db11e6131454e40db809a263c06d8975024e0fa428b89790d2e0a5c4b3831f0d42225432986ef0b1e162c26c80e912ca0a7c0dd8283031e41b46bf90d704e609bc22d813918ae1ab461a823503ee0c0c6e841bb852e259c14f8d2b1f7a3eac1378c57042a07dc0dd896312ba256c1608a3c831f25e414b89670ca60a0c244906d031e09cc23681388a2f25e414b89670ca6447a1f4c9790d2e263c0268127052e259c18f86a1112a194c06d89750dde163c007800b0b161abc04383e9068623cc074896505d20a7c12f8d95218a41ec62b823503ee06ec4ae895b0532225c0158983049222ca22dc04b16610fa6007800b010e3f1c1e1c2d31f2d049e06d8975131e1bbc4bc8535009a163c007800b0b161a5c07b8313023e04644b1827f056e136419187f90d5e1adc043876909c2261c32684c30efe223c44a92ad100e124409390c5043a078c897895d06330a642f54127a4661ff43d8826305560ba433c8d6d04e6315c10a906c81b7263c4bc804d0b1e003c2c5844d088e049c06d86b712fa10d40c7829705db348c3fc418f92f2003c08f89670ca6449c87582831fd5049e4c78979009a163c007858b0d2e1abc4c58127023a1fe408f8967063e194c350888d111e4c643ab818f0c4218a44908964831f1fe44b3898b098211342c781390c8e077448f80e5153a23ca093c98b089a25e42c7800f0c82) (q (ReplayFast.packedGroup 6 0x162c3b284210bd20d1406e89bd136626a44d1864d0bb6463a06ec76508420d142d3858f0cc6037c5698aab11ba24543268245004a037471b81c11c91037e3b28421068a162c2f485a70b1e198c12385970782037448e80df06f6242206ec02501b90f0647588d10eda19341bdc5db23490d162c585e90b4e2b7c56488e1122e26dc54280250bb60c6206fc90d123a193448b40dd9d020374475864d11a103767218e8116a2104c0268345155628bc1978297052603dc06f80dd043627c21a2d3211cbe15ac209804d0536123c19780dd00f6061a18cce35194e391218bc00b05ff108405142fb804a037202bc2df00ae249a17ac1fd1d6d0b7e17a804f05bd0bd6458805312710bce460825f11890bc61198a81146a294450c825f1b810bb64d9899b133a266437a815685bf015c46342d19d8a3ae40df8dfe80af0f0402b88ba859b096416842ab817e092411d89f885530944115429f837e12f2130c3fd0016162c05184310bd9093e126822a83bf143437a85b303be1b1a09dc13b1e1908f611e8963010622ca11ec085010222f211bc11d0b4233320f3cf3b03823cca0eec96712c606bc21784211166212c4b9415b8016027c21280a682b3007c7d441538d7a054c245848f21a5054e8bb848921ad053e4098fe08277087478a4139801608ac116824f0141044e474834311e5036e06d81c703923ca206dcf2f037e3cfa064c0db01923cda06dc21b043e430a064c21d1e9d02467c382851f2d013602680910192044c06d8297145e0a1c1428fb481b7036c0898ab3064a03242e4804d0b1e003c2c5869701ee0c4c08f811913e20adc3fc86af148e0b4c0f18175139e1ddc14c889315561774374412794b6193452941138192024406d85c9009a049c14b829b0376044c09d8653029e09a40a9862102721a9c31c8a33145a130421a850102b21ffc22b41598d2e20242744139852e0a6c0dd813b0ca6053c13481530c420c9416385c90b1e162c34b86ad0c8e28e409c84d705ea056c310800f11ee05620adc89d058e1dc43bb93191126077436186c50dd224bc2d886fb0a1a176499e8a35144e0d3c6c64159889a13843298325052e1a5c0ad93192442056424184811fa9056e14b81dd125e039c47486bd06b205e20acc653064a1bbc0c68697111a1d5437481590f8e144449780e712060aa437641598bb2012c20983690a8228a43e083ed02f1053e3298325058e0a6c0dd811d0b92163c007858b0d2e282413089210c7618f43d586210d5a28e42238a2d239604e40a7888d0ee21ba42ec887502f2122c3e0414f8982142498c92a30d82115c9928ce882770a5c14d81bb023a163c007858b14760a14143813b1442248431d863d0d5a111c09c86bc82773e6c08e858f001e162c13482731f7623dc3a586bd0d260f8409c839701e2338c3564113812201340938297053606ec064858f0b161abc31d81131476296c12f8a20822702440268127052e0a6c0dd858b0b1e1adc09c86af0c76032406d85c9031a003c34b83250ca622745118a0905a604ec0a789c303ce054c3108639088e28b408991b50e8603cc0ad86e90bb205620adc4c1111a224c951877702ea122c24784590e8a422a0acc00b045a30f4016885f0141054e08e800f0e961a420a7c11d061a092c10486cb14c504ee14b858b13c6078c4e182990bd628d411e85dd02b620f2093c0c90122036c2e4804d0b1e003c2c5869701ee0c4c08f8119056e1fe414986af06220d2c1a781270d96082409d814f02b218ec0a98a0a82b3053c0c6826902a6279c4e2823705e205642208cc911260a9c3bb899d2412075c01588c482b3279c2ec80510bba290c6c28a5082a71bbc0c682d302ea352c3bb88930dd2054c295831682a717640f185e10bba27246c289d4829f056452d413b855604ec326815314b504ee52981e313f9049e026800f023e046415b8293069e0c443fc831301ee032404880db0b92063437c89cd05da2c940eb813b0dde193452989fd136e0b4c093413b831a296c5028adf137a0b4c37981278472235c92c40c98122036c2e4818d009a003c34b80c9024e121c0a78313023e046413f82b70ff20a4c1a5834f053e0b344e6813b164a0b7a176ca210c9a286a16fd0bd20e6075c72782df037e26f209dc00f009a036c04880c9024e053c08f82cd139a046415b82930696163c3fc818d0b920c4c13f834f053e1a5c223844d164a2ccc07381d705da417c7fd82df14b604ec4ac42ed86de0bb469986ff216d0bb60c682df14b625644de813b037e389216fc64d14a627f44db8a1b043a08541bd42cd809a036c0c685c901220324093814f0626003c08c811f04fe0adc3fc829306960d3c14f858b0b1e1abc24386cb04120aac00782cd11ee4492166c00f03fa23dc83942ab93be19344eb429f8b16163c357848706de003c34b84df0df218ec3b486cb088e44941049073217a07f44ef89c5137e270410e821506f61c6a0a7c487091e163c00782971f860a6c22381bb09ae047447b8690824f032404880db009a049c14b814f053606ec1f088e91f810a6e3268651147506ee56f8653146d053e14b858f001e3efc0a7848b11d228ec885864d088e28dc0748cbf25e61be2093c0c9012201342c7800f0b160c4c08f8119056e1fe414986af0d6e0d2c1a7812720de06ec502864d13fa) (ReplayFast.packedGroup 6 0x18c053806d0096003c07980f102ce050403a842f18c105060058063014e013423f858f001e01ac12b8af118ea0f6c11e8449068902ee00580a700ee20ac11e80571d2501b6031804d0096163c007800b0b16081c05d825500da01a42c184cf085e0da429f83050d6e0a64186814105b60dec1a6832924fe029c067802d01d9052e0a58157850a0a1c7dc414b92ce28a404289e2827f370406489ec8177013426780ba81b7087470340bb809a012c17e8299061a02ec06d83d5049608242c1835e81cb087479440db809a012c2c180bb0b2a0bf4186829900c6012c00580a1045a08f41a38f331e863d3c06d81d7041233641ae82530aea0a4c7c18285118228d414f899a81b7018c00580a1045a08f417e8299068e3d3c79981f50d963e045ed8f2481770bf4186829900c60134025858f001e002c05d825303b20ad4104834d023a0b043658583022e02840af823d0cca162c2f6847f068e3de47998f431f023c543da8f8281770bf414c804d009602ec0b980db069a075c365869524fe160c031804d00160284116834703ce073a06dc2fd061a01342c7858b01b62bc495340db82e602ec1b2806301b60134025858f0b1603941b4853f02961ada072c207027e0bf414c830d073a104c0058073068e00cc0108063013e011c34b82db01ca04cc09682e5052208d40ee82f1031a1bd417982ab0e761c644448441147628840ab8a5a85e722fc3b682f31b810d9602683198096160a176c0a1080a0d920b9c2fd05320134025858b0b0617a205dc2fd061a0a64103804700c6250c45b89b3049202ec12582090b621b2c2e68319133e176434d8173162601ec0af92d118320ca493f82ec817726cc20e824900c6256c34b899500fe02ec39d88890e2a11044de43c39e7e08747bc431985fa0a64031895b040e011c026804b001616c418c8995045a160c0504319936622dc025807f02e6177c2c189a285fb012c1828369085a0f0a06dc00b014208b416f831901b60bf470281c11c0d0f0e18282070b1e162c1e181d702961aba1f6c58f0b164cf435741cf8b4e012c2c181ce87ab162c2f543c38b160f542e74207840e082c2e68256861712641b44305809a163c2c5853f0d59095e026858f0b162bc43564207840e0a6412b848d096e13b4182858b0b1e1ad4007830b009908f611e8973119601fc4f643459f023d6479990551ee50ce61b48339062f134c492420784160dec2c585cf061a081c48c834f0096052c0b38316865725ac462807f13cd0c6611e821f13d90c5e2c5804d0b1e003c35b830b86a603ca0f3c23d03ce3de20e7ca0f062e073c85642fd81b63842031c04d099e018c026854700960abe217836881bb3a2c74682851d2902f6026804b0b161b2c02f8ff90ba213346384063817a013403182fd021e0aba05ec0dd017a018c02682fd021e012c2c7858b236a059c9738d6681bb02f4031804d05fa043c025800f055e0d4c97440bd80c6013417e810f0b16002c0258547099e0da4213858f001e01cc03a830b255603c41a986b680c701342a3804b099e0da4213842d0b06002c2c5806306f6174c48c927f069a061c05184e301b9018e02685470096133c1b484270b06002c031807503ae252418c818680c701342c5804b0b06151c2678369085a17a402682fd021e162c005804b0b06163c00780bd014605ec06e891911f2018c1a99286817b013417e810f0096160c2a3800f030e0d2c1a680bd04fa059c31f80ee85a3014c65282d085fb01342a3804b0b06002c588872d00990376198822a80c7003c16d830105fa03b2026c04d0786018c06e804b06d20d141f6858f001e19ac958810d09ae0caa1f6c00f20ee30221a2c04d0b1e018c2c58be70d6e0374025834506d10fa651489e30bc228ea1f0c193032222aa195c68112490c6600582550496028a031c04d0b1e162c2a183190d5a0cac03143c3809a0d54955831901ba012c1b48461009601341aa92ab0632163c2c58bea87831b2c321434588c213d218cc58f0b16150c35b40dd885a037217fc30f01d902f62c7858b0d5e0cac05e40dd885e037216fc873063241a40e390ac817b163c005858b0d5e1ab405e92ab01460d5c11540dd884e03720ebc34b18e5037602680dd053604742bc858f068a19ac348837b05fe0f040eb424f9d7607f478041d78416015c651858f0cd6277c4e789d51386194c78481d70bb6093c4e4405785be015c4e343c18096163c2c581670d9e0c0435742ff8ad6002c03a8073061608241a7824b05fe061a1a2c42106890dee2c58878868b013414d832f068a04fc2b5800b0c0d0d1606e804d065e0a6c2b5804b0b22163c007800b0b16174c2108345014608ac1ab92750d5e1adc36e863925a50d16026832f11fd0a6e2c584210bd103762b5804d0b1603742f585e907fa4b8206ec04d0b1e198c06e81bb031210bc8c78421068e0cc409f80df0b4e109c8c0858b0ba6002c03a829b0bea237453489d500a6329214dd0b121e23c140e0829a862f2a142cb8a80853707ec4e8424f813a08b20ebc9df13aa17744df41bb865e4b220c4c24f03762ab206ec42f0b1e198c2b5804d001e162c06e93290236075c1d784210bd2037c18b8189069a0d3c0ec41d78ad6162c21085e901be0c5c0c4834d069e075a127c29b1566193c51740df8662093a06ec58f0cc6)))) (q (q (ReplayFast.packedGroup 6 0x2fc7fc80bd06ca036c03d8063009a012c2c58369017607740a4823d04ba183205fc0bd06ca036c03d805700c60134025842911020da418280bb186a334c66583ad0772077411e40bd86ca036c03d80c9017e015c0368063009a012c2c58697017a0da429f8305039e30d41168995137e258c4f689f9047a0d1c50282dd082a11044488b130bf617f42db85950b2e27ac4fe9331023a200431d8526817b0d942b5869f0179036e026804b0b06032402b806d00c6013400581e7027e02f429f80bb186a036c05383290271036e11689bf068e3ccc0fe8f7c817b032405f805700da018c026804b06d202f4213800b187a012c11689bf13da27ac4fc85b704960e7406e80da827f012c43281e700ae01342b5853f017604fc61a8df30c19079e2c585e90016018c0f380a7044e012c176843106d202ec09f82da83cf0134025858b01ca0da405d81cf02920776194865a81cb162c0ee40db801601d44ca89bf13d60b4445e40c9809a012c2c5821306ca03240a488650bd90326005806304260d9405380e5009a012c06483690a7e02ec09f80db03ce0d1c7b541e7809a015c29f8c3500da002c3068a3f0fa6081a06dc057186a002c0318213014e3dac1a38df31b190326005806304260d9405380e500ae01b42b580bd084e002c064842f00e9032606482071ed60e9c1d280db043a0f0c1178f4081cb084c031804d0096162c072814906d2079c11ac4230bd5079e2c585ed086208f20a4c5450be1039610f8148817f015c031804d0016079c05f821301ca15ac2a2853f014e30d46ee834704133dac0a4c21b21c10396025804d0b06052403180bf0426012c1b4815b00da079c026800b01ba109c11e80751ed603942ef89c90eda014c52f414980c602fc025836900ae01b405e81e7009a20ec0a44207819208d44e3820307890526109815b0096260c4ea85831502021411a80c8817f018c103896300da26fc0f38057009a1a5c104856b0a52151429f89ed186a28141928ddd13f20d1c12184150dd2224438c8b130bfa165405f8c2d0b6e27aa05fc1db004204fc182856b00ae1b3402380bf117a09640ec834d02910826036820703ce015c031804b06d202f421782088497092c8ae83ef2309092e11a8f308413056c4b189bf04120f9c11e8f2d046b07f47b44209917a22644df81b9001601d44f58053049e08241d383a503b508260298ca51d223ae47628ed700fa21f400f870c840f079c031804b001608b4126822b065202ec61e836883cf0134025858303cd07de1698b7083cf018c02581f706d2079c05d41f78b1617a42f8804b001602bc3e792d1199902be1fe80af05d9079e026858b0a8a07da02bc057009a012c2c5858303ce02ec0fbc13f0be20ca416d41e7809a133c025858300ae162c1b481dd885a17a20e7c5450bd1052e21185f0827f0c1418180ba80af04fc1a6805706aa013402584cf06d2052616d80ba80af04fc1aa806d0096162c02b86dd084e077202bc13f069a015c15b814a827f013402b813f00da012c00781cf069e0d5c0ca8293095e044424e836903ce1b740a441e78b16182421385d2839f015c036804d0096163c007858b039e0b9419380bb0d5e1adc36e833915e2077621685d283af14f40bc41cf80ae04fc026800f06960a4408882ff00ae0d2c02682910222052e09f800f02930fb4076413f8b1e162c48c82b3105e052c13e4057809a012c2c1805681cb087c10e8e8a81c715143e8836880af01b4031804d0096163c007800b0b16015c116813901420d2c1a6832901c602ec35b86dd01ca0da4581831681cb10c458e40cf843a3d62064c0e51e65015e031804d0096015c05d81cf019e015c05d800b00c6029c026804b001e075c0648f1d12c6279c0a489f7027e0d4c27a842d1269075e02b800b00c6029c03681e703ae07744df896313da278c29d831d031a0bac1698f1b1e3233cc0bb828103ee351a0eec2d3043a3c6a0ebc89f13ce08747a291f91e51033e02b800b00c6029c0eb80cf03b9079e7928f331f020b4c1398265113e47da0eec58f068e19947928f4f1e862d4c7c140cf8016018c053858f0b1619b435783470d723c947a78f331f020b4c06741d780ae02ec031804d0096073e06e823c82970c2435740dd899e0aba05dc04d0b1e162c29f86b680af018c036804d0176052c06e83470016029c0e78077243a08f402b8e8e839f012c007800b06020b6c0b3834d00ea2484218876706d103760a580bb00c601b4026847f0ad60c141a383031a42167c16d834d068e002c2b58d210be60fa4053804b0b1e199406e816700ea0ee40e7812d0fed073e00580a7074604fc0b9889b039e087c3ed896311fa03e47d941cf8016029c79d4173850a0a0c7f040dd8016029c03b921d047a015c06e414b8176012c0a58305068e0c0c2e386dc829702ec026804b0d1e10a41a3414189a2134c33281172525033e8fa82730c5a1e9a05dc06d00c6033c1ab83030602095c05d40cf809a133c163800b00c6029c025800f05b60d341a789210282033c12b842715e231d41c187410b8e11f42dd82751a6e324419d813f0766169c0b9802f0479033e026800b00c6029c036804b0b1e003c2c580bb06a6059c07386ad00ea045c36e842f019e174c307859f07460eb4332833b027e463c0a581739e6647e47c041418016) (ReplayFast.packedGroup 6 0xdb47e5836d22960fd40b6847f0b760e742a98e568aab0afc69b430b89560c2a1fac3f50b2d10f61d3836887eb0dbc1b68c17226d05b61fa861516660fd42aa816d0d4a03820b6c3f501c20db419d84a52296129c7e5861508fe10f40b6455586d610521fac3f5009a0db465b84c287eb0fd42cb44e99622034495f834f252d119614484d8882b013496643f5816a0db41b8800322e2130c8b990db212e08740fe8ba107930e5c8b74349809a241a123c61d02ab13bc6f140b5816a0db42ad84c3093e0554123846d01c2017c27c424788fe156c05a836d0986129c7e584a52296055430b84650da605b630190fe82ab156c05a836d0986129c7e584a5229616ec1c7849f099e16c423f914909d2395c1d1839d228647cc1b4866f170e30bc27f8a870aaa218442c81210e62205c2ce859903720ab420a82470b8200cc1b68ed30152055403d808510ee27fa0aac53b06da36746d0800506de000c1fa87ed0f7a40b43f2816d07920d240aa80588b830db4019902d018205ac7aa44e986da02d42ad84c3094e3f2c252914b0b76127c267847f0042154c1b48b8909d1154e1b6914922960e6c217914323e619bc617855511c621640128b8089d30db405a8ed30042156c26184a71f9612948a585bb071e127c267847f06d20ef402589070666154c27445bb86da0a1c87f44e9816a0db402584c30ab6241c1c785bb015613a47aa45bb816a0db48a6855b098612948a5835f06cf23b436f9146866703441b3833306ba358a2a9c36d229a452c0b4810506be1d3c8a388610d7d13a61b690ff000a0294109850f18a902d62ad84cf06e20dbc2e183d707b60f4444083690a5212ac2a285470aa6127c77685c122ea0e5c1cc8c7922de47cc733866f150e2af457089890b922a6c2dd850113fe13a495f880d11c61fbc05a808107e917061b8855b099e170c1e883d706d2127c2568fd709560dbc2a983db072e0e6463c916f1cce15ec2e0864904d2445414382630f4e47f40d5c1ab212d17062ad84cf0b860f441eb8369093e0dc41cb916f09560dbc2a988810a8a30d48bc84ad1fae0e64733857b0b9219c41ed8c790c4236f46dd852906da171c2e081cf22e61b7c5488ac7154a2b542808415254a114a2e4c371157a2b8434c86df15b645cc2e38dde8af70dc48b7866d21b60a242bd45c3870a156c2678393189211ec2ad837122ea170c1b89175072e45bc1cc8e67212e07242ce88370f0a0bc488a45c38ab60e5c1b8916f072619bc8bb84ab08e116ee1b882130ef217848b945b986e23bb473380ab1ec9156e2ad859786de0dc48ac455b86da0dbc89b855b07a20e142c8c36f06da11ac89b455b8ab604841b6836f226e133c23f846b1666305c1c2852b2212185c8b283d722c6160c8b0836909463f4c14381030aaa1d3c337886122b62fb42bec35f22bd156e1b6836f226e133c2ad846b18be0e122adc36d06de44dc1b8847f094214fc2a2855309463f4c235836f22120a1c1b7910906da44dc60b80d501c24594078916104d2098c3d4885b0d7e30bc8af835f22b5155608188630cad154e8bb849f22c5126e24d83688a6718741b488470946112a295c61b1665077e99081de8a4f0dc492944ed81e613b407741e5a4ae20840f2877a8a2f168c5b54511a462337a287cb7305b20b5480d450d85aa2e12284c289255249ac32c45078a0e006c00a8e2c8a0f3ac400b8df889db0af409b439f837e2582129d2e3095a1c720efc39f06d104a61588128839710640ef412b84a62142058c4cb255a1d5c05881cb0255068e0d191f089b305ac10d8b26898b41c47fe9097109a3e82261c371228112de086809e86c307f41b04491a56630cc01a836d2475123663581c286fb07041be448396da17c2240c273188911e63cd878e88e70db49124461861e492a22dc3ef185221d222cc28505aa0d6222bc16b161510d61108c0b24d22d32218c79d128910a600f836d0f0a1ec40038bd12471104602684fc861309cc18443ed803e49021f4c5470ff500ae160802b242d0f9e1ba92dc87ab0b547a643c58856032a1e1c03f19410ee601f821b12dd0dfe3db906c86f70b642f24365873238ba0cac19518310d1e6928182868b1cb40c1854925c50ce688a84e722410c5e3a78304861307f459a873885fb0a1417e430589160a1c082430185a621fa17fc28503820bf69038d2e85e70a1415740cf85e6033c79c42f38436087c86642f184e606aa175c04d06ea185458d42dd89622fdc592812d05a3152402a42af802e2dea155c5150f2a13e206cc0d909c90a9e2a080dd0ab6145442e41ab8392005c0d542238646088a14fc07b10f505be01d816e85330354979425788e646ca048c257012109d61538aa684b316a48f5414586de051212bc0f71a81095612981d8849f141c54a424d807e1c2a125c0d30ebd075e19281d683c30aec0f0423d8a923392103c6131a05079e19788c283bb135c3b44125803e04920e1c01f06fd04fe28a8a6481bb13543a040db837e070a064c67f0c2619041848d5e817f082c12991be805f10bc0178bb4817b010481e40bb80824032036c66b0cca2bdc641854709a20da2031c009187a4b0a02bc331065a045a026c04d099e015c03680630016036c1b280bd017e3fe405d843100ea032460a81ff194503264ae89c9010222ea05dc05700da)) (q (ReplayFast.packedGroup 6 0x133c1cc816d093e129c292836882db0e0c1cc802302aa02d41b881ab06161484733916f22f245c40f089bb02da1aec8ba41e18392425a0d5c1ab004602d40f041ab871e0e0c1cc84cf02aa02d41b883d91cce45bc8bb820104a63f5c2bd81ab0c1649b46d983570db633020d5c0b506d606ac1fa85e884030dc48bb80b522e205548bc916f0daa45d46e4845e83ff0dc41b7859122b107861b8909722e245bc86d8eed0382080410589928247161c59940f598920e12041c0831df607ec852408383fe0bd2018c2971139008e0dc8155016a0db407a80230676453425384a51f96452c1c785170b7600c486481b50bde1e2c10991cb034a40b2018c02306760db407a84a52296129c7e5815503c24532011c4cf010600c407a846300461494091420d8ab625da091c0f510d600c6106803100860dbc07a8335024602d48ae815522ca0a7c36a91610d76229c06a9270853f2bbc070420d866a02d461f4123893e03361c98368804703d4235803101ea035c5fc80f506de129c77080b522ba05548b284a90046458481a86bb03fe1aac3cb88391baa16f2041c0f5016a0dbc04183a7099e033407b84a7094612a4480915d1dc20da419a83ad03a212ac0ff915b0f96458433783bd041a2762066c399061a11ba041c03101ea010c24c83990182133c04184bb0a8a31f2041c4a309fd00c607a81b9016a0db423f808300620cec8a28ed3094e12947e5914b019a04842dd810306ce1d1a066c08302460334018833b071e0a7a1b3d1fd1976420214fc12300620db407a833b094a452c0418ed31eaa05548a680b5228a0a7c8a38ddd06ce1b7c56a80ab0bea395c1d19142853f048c05a803101ea0cec24f84a506da129c7e5914b1eaa020c28b85bb0bde1fcc96c8969053e28aa091c03106da03d419d84a52296129c7e580831da602d41f18f5502aa45348a28d9d1b42104c2968e57135a02ac45688c902460f1c1b385d907f223342a986e111d9154e1b7881486cf0db48a5815506ce4532296c39d067500c607a846b01ea00c424f84a709260e641c98369070a149629180d509d9074630b8cef0a4236c2018c30d010603d40dc8155016a0dbc8b1833503a20eb48ad84ab0046458401883bd0ac608c492240238c2e36c4011879501ae373a255c36f016a45740aa91650d721aec8b0861719dd074619a836f01063b847af8e5d135a02ac07a8155016a311c0e844558156239a1dec36f22c2458c1d691f308a90cd623580f4861b14ac07a41d186de45748b291610d76239c97f86d4810703d40aa80b506da0dbc18684a5094212a424a9165226e45747af83bd22c21aec24c8591095615cc36a8a9f074a074401783351516239c2cb808319d6280a24cc0f5094a128424a836f06da13fc89b43bd9b62378438e430d81ea0c341de8499073211bc251849709ff0e9c255445588aa456a237c36f22c602d48ae815522ca03d426783ad0976456c2b3853f01c247cc237449981ea06e405a836d0676452c8a29081094e3f2c8648003051207f462e43bd81ea0db41b78e5d09fe395a186c0f5061a126424f84a7092600840aa836d08fe13fc8a58fcb077a16ec2b9855309f2038227fc49f09260e4c255cde106d1126601080f502aa02d41b6836f22ca44dc8ae916322b6133c1dd857307a636c46e4846fa2c21b5422fc6bb08ab19bc56d430d81ea06e41b6836f061a44dc8b18de106da0dbc89b83a91ebe02d40aa847f074a4b2c1b4853f0a8e128c7e9846b06de45748b2800322120a1c06a80e1143a1b548b087270d76009c545808113190c3607a8397094e0c340108b8908bd0c361b68155229a03d42538fcb229607860dc847f228e1b7c28490c8839f0db4261836f06e20e5c8ac40f586da130c1b7837122b20e5c1b684c303c211ec1b8916f01ea02d41b791590a2e06ac0f0836d09860e647338393071e133c8bb836b061a25541b48fd7039e15ec1fac58b0c8a157c660430d86da130c1c285211b6633049838c9c83570dc48bb80b522e205540d5917883c30dc41b684c301ea45dc8b780b522e205548bc91751b921aec3378adb26021b520d5d1730bea1b7c56a40f586da130c1b7837122b20e641b880f522de06e4733836d09860dc41b7915909560e4c237830b070a05b630985210c82191c33682690b3a20dc3c281aa81eb02d40aa836f06e2456425584990f9605b4666836f06e245641b684c307260c2c24c87cb016a45c40aa917922ea1aec07a8acb15b6148436b8a6b061a16dc4ec40f586de0dc48ac836d09860e4c18580b502aa12ac24c87cb02da45c48bc91750d7645bc6de8dbb0ce603d41c7839908e213fc97f836d06e22b3c54f8a8b143e17dc0f089dd08aa16dc9518a6f0f8e2c042968ac281eb0dc405a917102aa45e435d82690c4e0dbc1b89159061612c4255836d09860e6409b847101ea149454f416d86e245c48bc91750d760db4261836f22b20d5415d86d7143e2b6c3138a9f072611c20aac15506da130c1fa839707ea170c2d6816d016a0e3c6d945c386e205548b9815506e20db426183f5079205541b883f50b32436c1b684c3016a45c42fa83990c4a399a2e0c0031f4916661b8821d21b505b60aa83f506da0e4c26141558c3a05540b645978ab60204471862311cd156e4c48623131905b660b83f50926127c1b484a5094e) (q (ReplayFast.packedGroup 6 0x45cc018836f22b20db42618023072e45bc1cc8e6703723d9484b822f25c645c41f58de901ea16e41c281550f2e47f466f81f52516175c03c830f08f61b620aac371009e00c400281f303de07d49459179027b0b6481d40f5809e000c390866081a3390473a81c11c61032e20080311a1d022e10f8202809f022c018838508d61664027408b86da013c10e90c8809f084c1b6804f228e022c7aa821b2191022e1b6836f226e0dc48a0840307224c14978847f016a05548a58fcb229a16ec2f7842d011205a408287490f52310487f4089814e0294021825d01a20e8c308405b809a4a72027c04f03fe016a027c053009e0dc48b9807f80620162027c21300a6013c1b8838f0bde45ca029c46b00b5013e027803100fe014c1c88393072a03d2029c39700620e4c372860f04b609741cc909d10e6264c4d088b900a63bc40218a3e80ff013c03f8089072e02d46474089a5c64c84437829e80ff0d8c1c9839506d2118c02dc0310709013e1cb8371009e45ca02cd2e307fe343a027c371009e3d9410d90da809f0dc48b7839107260e6405a80231cce2e448b881e1212e07f44c9403186e20dbc065915900620e5c027403186e2032c1b79159009e0e6402780cb06e245bc02c805b01120f641ed9171037205b41b8803101963d941b79159009e4b8c2bb802f07d60ffc2a491731ade17d441888df130a304403f92ba8113032c1b8804f07b645c41ec8e6702da0dbc8ac803103c226d42fa917325c60ffc2bb405b809e01641ed83710196399c8b7842700623d949608da704b6436c0f0821b132d01661b880cb1cce45bc01883c50b72016c0dc80590be6000c2cd872b004d016e1b880cb0331016601883c502da032c2dc88d3009e0e0c46784c111be0dc47768e6722de3d946de8dbb06de45641df836d000a000c0dc802700b61c9439482430e5e499c41a80590b3a142c17b92e307d61604044808b11b214c4190813d09d6203c4058c57100619d4229416d86e20dbc0659159009e00c4011816d07a610ac1cb839922de399c2dc819983c222e20b6c1c5009d032e027803106d60dbc0cc8f5f206a032c0b69109053e212406a80dd182e14ac270851509f245848b291630ad2150c16b820d1fa62c941dd825304ce1eac42b886d0d46457436f857c84a709fc08f420d800a05ac1438c7682db032c027836b0ae615ac14f846b01aa4b4a065c36f033205548b280b522ba40d40188f5f009e109c2678af102da0eb406a8e5d1896458435d820d07b2148477080cb08a908361b7815522ca02d48ae91610d760da436a8547094626340b58fd28333013c1de8198838b0e5c0b6419986d6013c97180dd853e11ac06a85150a824b4a031c4a725c6035c2538383054e1112027c03106da0dc41b7913722823d54027806307d606647e580d71582186c30e914b229a40b4153844501ba0ffc1bd9146835734148a5419986da43fc0188f5521920a0c1b682ef06b1018e1b6833b009f109c1b68371228203541b79137094e3f2c05a83e3092612940188f5507be2204290851b0fe22ca42aa9149205a0d14106403186da0dbc0188063226e0e3c018836d06de018c89b8401009e037406a83f910b9018e0cc804f00620dbc03180b502aa2bc48ae91650b06148488480d516520fd2031c063075206aa0ccc39700c700c420f816d009e018c2028199035615c442e80d5009d06ae0278031027e0a7a0ccc51b0571018e018841f02da013c0318401072a1e4414f40638062107c0b6804f0706101c2a08252809f0dc4018836f22b2100c8b9836d0986107c1df839507320e5c1fd8e6722de0f5c1ec852322e2182c77685f5129a07842fa840b090a071402788de806300c41b8836d09860dbc8ac8397084e05b49714031806211ac1e3836f08263f4c88483670062109c0d583a9075a06648b2844307b60f5c1b4829f06de13842a1806306be40d4223915f05ae186c181916288870d9c2138031053e30049874199908e06620d5c36f08260d9c0d5884922c106ae209836f22b600c421383c706ce18840d583db07ae110c1d580d5088a111c423861b05c60bd48b191f30cde2952221c3bb0ad22174004c00909d106ae213841306ce00c422f83ab03561e4498785430086493a0d5c36f22ba188422181990c36459435d81aa88bf109c1dd857108ce0f9406a8c9e88270d9c97143c786ce4b8c1e343f98a2a146c22243c780620d9c1b7910901ae47041b58383088a111c61d85150c3a458c8b2903525a60b5c0be82e30232292452e86f90c9a29521b3c03106de02d40aa80d5078e0d9c24b84a3094e45748b2842711020da4625852107eb458481a86bb05ae0b8c52c43c780620dbc1de910886cf00c41b383bd872e0e4c0b643678062164405a80d506ce0a8464f879486cf2bc426784490c3612ea018c36d06d60dbc89b90ff260a452c1b380b5094e0f8c7e58043050e00c4932436786da0cee1b792e3226d0cd61b484d109ae2172186c09325c10c0e36f86b285eb0bd416982d922250bd680e82d520710a7e2358252852b11a430b8442841b05ac106425381aa1112100c427076505b6267816d07760dc41b791590a560dbc1c18af106e24564884815522ca02d425591630356185c62581d119de035c36d8fd3206a0d2c1aa8303050e0b5c14a8a2483574bf41de416d8706) (ReplayFast.packedGroup 6 0x87410a9261112a315c17381f902562712073c21d231d01fe02682e3144600c4025800f0016039c07c8283050e021c2a380cb01d20da4266849500fe024466390ce81d301341718a5b0426438402885dd1486108c52840e7806202d40748f9b024200c41398fbb01ce032a074c00323e1039e00782691a2d02d623f821d016903662c7800f161902d6001804d0b1e3fcc7d38f93008231442c28fcd2456083c5998fe880af003c00580fb0201014e02b842100ae012c2c180e90196013402b80d900a600c4171858f001e039c2a48119032a02d433581a5169e3f82073c0e90196015c06c80530062012c007811300aa0c4c14b814d016a06247f040d980a6015c025800f01b203a406580e7029e0b4408c414f8a8a126c20440e980ae0134025858f001e03a457a8b590811039e02682e300ae014c06c80e700620a0c07a800f001604045118297022615142a480fb948e03ec04341138096163c204830b01fb053433140e7809a0b8c0d289e704363c4a06cc42100ad014e02b800f0b16014c2a492e10306079c0878bd301fa08d41194053829e3c7c029804d05c603644f380570656086c21280cb01d203f206cc14f01cd014e0a780e7045a176402b85e7009a285405482e30096003c005858b010e292c52d8a510a620c940298113077e140c20c816d11de231406c84e50d32213c52b87e90db60f3c0238716822701341718057029e003c520841f01fa151407480cb0226047c13f83591e3d014e02682e300ae003c0058087029e00c40298a41083e03f42a280e90196044c08f827f17fe3c7a029c04d05c6053c47788c51e3e0134171822d00ae179c5288a5b064a17640a7804b0b1e003c124807d00a605520b6c04d009616c42d986db14ad055620c804d05c6015c0548a4b0a62032c95a811301ee05d43ba8b130d3617f40e08360829f015c0a7842101f9053e02682e300620b4c02b8541149603a42a2858f0196053c2738f651a0a2ffc3719176829f015c07480cb001e002c02682e300620b4c2a480870a8a055408f827f17fe3dc207ec04b09ba0da2040c541010103a62c7800f1af1039e02682a50061015e07a805681030134025858f001e13dc2ac836880af0134171858f001e002c07e808700ae06645238a5b0102073c511866b023e03fc042c6531fc10206026800f00160b8c07e8085010d015e02b804d05c6292c521800f001603f4043853b0096163c52d81c5064a08b450a92d1039e1764511813b111a224c92e8777010205b422480e101d2039c36c8a0b12661d4c127413b809a0b8c52580310b1e003c37492610d32192c142864f14ae424452981dd0891020607b804d05c6075c04088ef118903f602682e300ae00c42c781e101fa032c09d83450e5a0604523832f144601b4141814e8277013417181e11496015c07e8a5b0b1e043c0868a470cd6288c3299045232a139c8bb40fd8b1e003c09d810f0895015e02682e30b1603f402b85f101ea290c4f3805104110786026804b0a8613e202bc00f0b1608b402b84fa839f162c1168a1525a22c142f441c5809a0b8c042c085148503f602682e3001e002c07e80f50202071402682e31486003c005813b010e02164f380850b1617c40288f6a838b003c005804d05c604ec0438213032a288c07c8f8b000600c42c780411f4207dc599801f1f95069601882d3006201346e14199809a012c5a5413b8b1e003c402872d089503f62c5816d0e5a060419783310be203d4065804d05c6003c0058101148e288c4f380fd043604ea0b6c0cb009a05c401882e3001e002c07a8a4b010e044c0aa84e71fae14347b241559ee205ac7f14113819600c47c58b851e3d03d6018804d059d032e026817100620b8c8488a4b05a633f205ac3430506044c5a040b38016316a055c4d70d02137c49240a9809a012c2a084f880a7160c57a403180a601340b882e3203e00c419c8a4a806300c416c901e80b3000c00f840f2646407a029c58f001e0164224844d20e22934029405980a6013402584f905421134526907080a743fc026858f00a6016203fc04b070a133c38e405980620134171858f203e0b645258b330671014e5998170809f015408c4031809a4482011c0030afe4802002cc6500070db401190ff06da008c864804f000a0db4011805318aa0dbc00182850506452c7e589010061014e1b6802305dd00c600180d706da0dbc0119137165a30ec5fb897f26420e842a08c1c804f198c5f4866a8047014c001c371039e425c1b8836d09860dbc8ac839906e245bc01180a906da130c1b79159009e00c40018e67039201640fa81fd22e202d41c98b8d004e4a2c39291792396069481d4059809e001428881ee80470dc4011836f22b2016405a836d0986032c971405986e2073c8b79171009e425c2e090da80470dc41b684c306de45647b283991cce008c8b883c906e2013c0b6909680470dc41b684c306de456401183991cce3d946de804f0062000c2d880b5072e45bc0f08997134226ac45c80b301560e141e583930fc61fa43f287eb109e01646e692e3156e055420689af0f3214a4281872314fa00a202cc04f132e0dbc2ec84e5136a335c4d28c0707e5008e1b8836d09860dbc8ac8031004601fc02c883a80ff01fc07a416d990a48c4676407f86e20dbc8ac836d0986008c03f40f586e2))))) (q (q (q (ReplayFast.packedGroup 6 0x9402880530096003c2c5821304c217c4202836901be012c012858f0b06198a012c05100a600c402682e30096163c007858b004a296c01589e71a4a09842f8832306d2025425f80a9118a292c0c9823b00ae288c08a9077148e2bd414e811d05664ad452981270166282a02bc04d05c6009452d80510b1600ac2f880530152292c29789e7012a231411d8193009634941308369097e0c8c2f586ef0bb200c402b8285050206bc930899d111e225411b825b255a315c529867b0cf2165413881d90576282a02bc04d05c6009452d80510b1600ac2f880530152292c29789e7012a231411d82611a4a176403d804b001e088c065864f066a294a015c02500a2014c018804d05c6163c0078331005603dc14b81851446151c2a18283148e0e44225815280570134171802500a602745218093118a105c03d800f001600ac0dd90772652040408e899d14a6091417d402b809a0b8c0128053013a024c025800f0016288c0158b11178a0094029809d01ca0142015c04d05c6009452d80530a8e05f40428a46804b01341718a5b001e002c02682e300a2014c025802b00ae288c14b8025014e056c20283690632291c08c84df024d0096007800b009a0b8c043805300f600ac02b8a23052e03dc0eb87730eae1ddc19286ef031a01441968313044a0a4c2e2811106aa0474159899d0202294c50584cb025209d46618025138a24cc13b88c480af003c005804d05c6021c192853d00a21764029807b0062012c2c582870ca6193c0eb8a4714a61ddc268811d112602bc1b4853f027500ae001800f001601341718087064a14f402885d900a601ec018804b24c2224c3bb81d702ee03dc14b8a2301f20a0c10b890520da134c02080fb05da084c0158b71133a067c0d091d080a3014c02682e3001e01fc52380570102026452d805101c6288c08f808480a30134171809914b601fc5238051024e194c08e90771445014600181690132013404082e31486014c018809102f6014482b91ad216a0104628858523f245543b191ab01b20544273919e80a3296c02885db05522942048c099009a024417180811486015c7f8818506620142048c0990102015c02682e300fe291c02980310b1e003c0518a2314b6194c05a854302fa112c52580911fee139c7f540b580060134171807f148e02040518a230132296c3298a4300ae00c4007800b023e021c04887a524990266040807f0b1e026433580a380a6038c0be80e8813301341718081148601fc029807b0b1e003c0058a5b0cd6198c071832f01d204340808099061a33fc15488c5133a00cc05a409980a60204025800b014610bc26d8368810301fc2c780810cd6013417180811446015c03f8a47001e296c32980990a92047c7f0409982ca0134171808114a601fc5238a230ca2014c0078099023e02744f3807f009a163c0078af501ce032a059c6f304e609bc38f409980060134171807f148e0204511865100ae00c40488fbd238a3fc2040c057009a0b8c03f8a4700a600c4007800b0102027404a832f01d2279c462810d0476296c08086ef0646026414985c5023a0acc4ce803314a6049c5058025059609bc71b409980fe02042a4804b0b1e03f2040c27f00ae0134171807f148e014c03d80310b1e003c00580870a6e020452d832503ae1ddc44980990c96498457a8bf3019502660078d27052d020602682e300fe291c007800b010e14dc02b805300f6163c188834b069a0d3c196817913ce056c6a58777112602cc14b81190102112c525812f00a6013402583fb01960264073821d090e45ca059ca5b0dde291c29b818d009a012c2c7864b0cc649842ee8a51261608dc103899d04fa1b6411c8a0b0ea648da02bc04d05c601fc52380530062012c2c7800f01ee02cc1418a23052e03a402b80e3056e02a457a86630522292c26f832d07f6279c04c821d091245ca074c2970b1e0cbc331811d0521038e00580a7065a04e206fc11d015502ce02682e300fe291c029804b0b1e003c00580cb15ea112c27c81e10166021c09c80ff065a288a03fc053009a0b8c007800b00fe279c06f85450a8e021c09c80a1069a0cb451180e301ee03e444d890481c7037c07180cb09463ed2071c04d05c6037c52d805300f6003c0058547010e075c3bb88930ee64ab42a2807f13ce04e41a7856b1486038c2ed8a510c1e16541968a2306960c9429f8a4b0a5200c4025828505021b9c34c8a570db2188433b859f14a5038e02682e300fe279c06f85450a8e04e41968a23069a296c007800b010e0c9429f852900a601ec018813b21c2224c141877703ad037e02584cf06d210bc02682e30632290c03f89e714b6014c03d804b001e002c58880a1118a05ec06f810f05522bfc4ce8101016b294401285db097a165416f407f80a601ec02682e3001e002c109807f022a296c04380fb097e134c268810114a60ac405a829701ee075c3f38772816b01fc029821300160454053815b0096038a03fc21300a60134171804b00fe241426980b501f6151c074836881f7012c00580a702b615141b440b5809a0b8c03f89051446084c029803100160a0c0d780b5133a043c16082cd013d01fe02682e314460c6c02980310096163c007812103220a8c03f81170fee05ec52d86ef099e0da407484f9050a06bc525899d0a5e039c2548665256a) (ReplayFast.packedGroup 6 0x46600592228227000c8fc40a3894e028a088c2850169043e25383cd01ae2aea085c1c101e9040610985f081ff06fc07ec28501e9036e23d805e8127113402f407d822e364c08d402980163792003c00300163ff4806807d207a00a4821901f17163e2c13981c1000e0dcc91180d3006a477c00d8ea3193e0df478f4029a01a3ff403e903d038200a40038093203e0e6404b90351f16026e24482830215025e0058373025a488c069847b070a32bc0788307006101f603e80299ffa4034713801700523e2c80f809180063ea2014cffd203e000c7138097207a00a4821863705e100a6005900d01a6001c713801700520dcc309847b070a109c04883bb0ae21374340824b04ae23e43208269193e0f6c11887a11e3e13f41109040812f000c0038017201a06fc014809b08f60ea41d283851b0214841b484af040d0256001840e805300a48228007201a024c7fe901f012a3e2c1d6903d16ba1e3c1cc87df247a40d204ad045201a407c0498029000e03dc5e18399206a4c3407e87a9251d01f61d680068097334491e404987de08841c640298006389c7fe8017201a06fc0499045000e407c14292af0f1e1e1c3c687290e9e48ac924881723da49dc901826904e6410c23d881115d600a481a8121072e03c481e8bc3028e166c24583050482012420e843b0a6201f43344007a01a025c04a902d1ffa001c81a804b2086036c06f901e81b709fc02590430126407c1418f8b183e11fc688404b8126407c00f876f01b602cc13480ff207a07047c8804b0912113492f8f8a81ff024c80f80db016609a46af844d01fe2e6c7c540ff97921dbc0968bb901da0a3c146830f08c20b9406281d30065036e049901f003e1dbc13f82831f1604b460f847f177240f43ae838b089a1f5c07891fd04d22442003d02d203e002c001809301b6410c00f876f256600d403f8f8b19422914003826923721f545ae844d1abe40f206dc00b003e024c3b78490812b3ff406d8003205a4114806901f050a024c04b876f206a02cc134809501fb1edc07dc12d1b71036e0058003205a3ff400f9045201a407c1428093012e1dbc1d1903d0382081413492b3006a214c7c5812d01e2113452640978126407c713902d201a3ff40df80972086114413984f2812f3ff48068e27037e407c06d80f5205a025c30980930ede09fc1418f8b076e12c4399932d09be199a04bce27037e025c07ac0030e35025e33f8613012609fc14186671f1611fc2589035012e376c134844d1abd0396001865c81b740b471380190126411480f87f5201a389c0018621050a34fc6a18c2b23de208c17491b9255e06dc18a80da8197002c2c94093977a032c81d861b0126111c22680cb203e40ec30d8ffd012621245999043205a09cc35881c281c70a7c5928c950a860142065d0451ffa024c81d900d01c6407c14280e5208603d481680cb207a2e2c7c58bbd025a307c235895081eb3ff480f9045201a038c14280e5208609cc049903b06ee007c5bb81b9011e2ef402e8f8a811f000c0ac405d80162c940969223183e0cbc01989cd0526023c076835d00ba2e4a074c5431649039681d80931091038e71380e3203e024c81d8849208609cc15740e3850a407a06fc2730165036606b846b1259032e13982af075a389a05ac003175502ce0018c2a812f0e2c627839e8127000c049903508fe34ea049d03b012640f404b902d01660e64058901f20863ff471382f103921df440f928d0a564112059c097205a024c81e903b08fe129c25280af1f164114821901f050e30bc42d87a91ac23ff2058c2951b620e5409f92e2815f129424f849308d2074406640ab8006375a054c00317f5028e30b80d71576301204bd01f012640ec81e8ffd003e403404b80030382212404dc481208502662538abb0799024e80f8ffd2076024c04b83972059025e253900d0006025600f8fa91f15024e81d8093208a2ef4043409381260e8c713827305e64032049d03b1092410a048c00b01024aca043c61b1589021625383908103000c606407f89622fdc16e809b1649015e0018b4680a7000c9004051875610f2026c00b1065012e3ad81b48063148c032816680573d9c8be83ef22b5009629f868e801f000c92b400b81ea013417180571446009432580510bb2014c2c7800f0016162c52d866b0cca1bbc015831f023a279c112822705ca0b9c018809307d202744628101148617a43758237133a0f841518895048a315a018c04d05c6296c01589e700ae163c01286650cd61344511831f0c9601442ec805300f600c4025800f0016162c04382ed015e14f404b836924c2290c25088930eee032c141888680af009432580510bb2014c03d804d05c6003c005807f066e0d0402b8a530102045452d8087005614f44f39261044e223c449877703ae03dc1488869056e2674058810080af0134171805714b50206012858f0cda198a03fc04d05c6296c012864b00a21764029807b00620134171858f001e002c377802b13ce089c02b8a530cc60454043818d0a7a0c94930888f11262224956877703ae03dc148829d056e0acc3df8101141609c41f8405780a2014c02682e30056279c11380250c96176403d800f0016047432f8291148e03dc29a805702fa021c1928d4c80af0144025805706d210b414d4057823a009400780aa8057)) (q (ReplayFast.packedGroup 6 0x12404980171cce0b740248093003e450410f82d3070e2ffc13f82831fae06641b7917285bb012488a421f873245620d5c343001d04767ec82ff1fbd036e5ae92551705012e1108b4d24de2c52024c09301b606ac1c380170092012c2d68d0505a62ffc13f8283043e0664738861905ce047458f421f86e610447f041998b5a307c60984cf03321aa2025c01700020b4c02582dd043e39b216ecbff04fe025c1b7822382264632025cbff0506000410f8fdc8093024c06d81ab0092012c2d68199223d012e04980db0356005c24384651c9a3f0404b911d075a445c0e0804a8093024c06d80171c9a012488d848908fe086c00083ef1f822c9460f816904fe310a024d11b000201220d5c223002e007c72b807d870e06ac1698bff04fe0a0c7e5812d06de307c03e9147095e22842d685f108461022111c01f21fd036e111809305ba0dd420880da85bb007c2d6913703320e32111c09301b60b7400b801f04460c741ad42dd802e007c1bd8223a1fe451c89b8e57198a0b747e540db81260df400f821b03560e341ad8017003e0d2c084878d23da0e6406d8222871b458c682910886fb005c00f81ab06f70e5c1d68e5c835706ac87f435b86760a8c8bd434ba2b60c8e8a183991cd1024e5e6809286430c848be42a198de445a132cc5121fd05360a692b084bb00f41f783230fb209fc23f866a83d709fc56b41298f361ebc3cf803d02520d04150911906960b4c0ce8264825311d43f0879b0f5e1e7c3c7803d043602341508d3d04fe04a40f582050c020d6c2718b072595081688d81e7231907ae10b923d223d04a62d5861526220b1c0f581f5033a3eb413286012235024e1028f650252024c7b4804103fa4c5c3cf8b611e9504a604985ab1ebe0dd40208415046e3d2c0948f6d1ede3d5422887b3091a1eba049c09304ba0dd401e93170f3e0d0488c8c2503ce4614175c1cf230d097601e833903870b4c10d825c8127024c0c9803d262e1e7c3c7821b0212445c61281e722fa0bac8bf41938642456a049c093072e16ac1ba8237082a00f40c991e3262e1ebc0e18217a38e079c8c841c3a1fe30cc88e4093807a4c5c0498373042d024e01e819323c644dc61981c301264582068c1bf01a104a67a580db1eda09cc094836d8732383a18ec6190239088e7268e6f0f6639c210bc7af0b5608dc8b191090f66480c8b082c7076907e60768bb101e107261418208806f006c01b41bd837e005c05ac003028d02ae14180b4811b088c1f781fd043a00fc111808d03920a840ca8217015607e418e8843037a1cd42f185650cc10c3601d836c816702cc0d080f483ff00ec1864037807607ec01b821b0f1e1e7c0db81eb04be07fa046c03f043602340c64371a0fe21347cf436f87de116c56b856083cb0b4c0f241998c3206621b6c01d028d0dae020836684c30a14130416f843a05ba1a5c2d3069500e600d803916f90d9e16981a2809301240cfc19f00ad0d8e169854d03f60d2e13381af03d50d1602093170f1e10fa1a1c19f06310d0610d8c84867707f418c4339a21a07f41118f48866f0874007433580820b4c154432b8082051a192c21d05390c8e01e80aa8643070415042b9802e06fc15c887c83a307040e8431f83820a9218cc2cd1a310c5606b8532862705b43cf424b850a00120b0c2d5034504be14380a8806311ec069800b012e0e1421383bb0ae204bc12588f902c200c2187c397015d0a067cb8f8f05023e52087c61d021d0c3600d8146834702540a38713034607c2185d1f5060f05b43d7421f843e09c2182c0d5010d0c0e826866f20b50bee0e4809485e70b5413842f1806a004a177c04301aa004a176ccb302e90ba61cd836885cf0dcc0b241b5802e051a0d9d1b9239e16b40da81b304fe084c1ad8ba50be10b7e10e821885a30bc43c28094859f3aa40eb8f2484b309641c2406783fa019c04a40c986e605943e9847b0192325c6c042cb85963c9a166c71301290b2e0eb8eaa85831f1415cc16d0f1d0abe0e0800e8553087413841e5843a0972001c00303c90a9e0018870854b000c97742a380060df20d1c00303450a8600183b8853b000c68d429b8006489214ac00307850a060018cb483ef000c0fb400b801649c213ec00b19e909de0018b3e84eb000c412427180064732137c003184505be001816e84c3000c683425d80062dc212dc0031169065e0058196806f000c01b425780064bea129c00b1805093e0018c38848b000c5df42418006328211cc00316f108de0059280846b000c1ee423180062d52117c0030f91088e0018b74842f000c640421580062c3a106c003195108260018d68840b000c5ad420380062e720ffc00323b9079e001871083c3000c5a141d7801647620e9c00b163507460018852839f002c6c741c9800634720e2c00b24f906ee0018c36834b000c6a84199801632c20cac0030e01064e00186fc831b000c3824189800610e20c1c003104105e600191c882ef000c2c241758006208a0b6c003249105960058b9882b7002c95941598016327a009c00b0025055600191ee829f000c908414d8cda18aa0a3c00316fd04fe3e291bb104d04ee0058377250211b407086a51b0104e6252820680c7018c8f2412b88d2470462581d1169504a600188f4824f09cc1794121872624d2057c0af01610476005837324f9) (q (ReplayFast.packedGroup 6 0x35c00380e70272072403e40e7a2be33147e9407da31e33147f0404d8052052403e8011039e1854026825d04c6039c0b2867f256211fc689838b07061f7432291ed04d21eea073ce7101ce0a72131c029029201f459191c7000d0976014814900fa0eb4026c76f0022073c8a381cd229601348a2817902ea472c8dc8db5162e0a0c5e1407d8ede00440e7807d04ba0e5c10b425da28e0c9472b407d8ede0eb403e4149805205245f1405580aa45020a4c25d048a05240034245802e39320a4c25d048a052433f92b108fe01044af414982920734738425d875a09061208028848b09141cb9108848b00a4122876f0022073c8a38e57000e06fc00b8344848b0eb4120c76f21fd08de24f82e8842f3974192915e83a3005c0cd4149828e06fc001409382920f9a014c0290326001c02481d10c3a2ccc0148017003e395c0248029003e006c003819303a20ddc0eb80931d2e3b1c662805b1db1074600d81d106e6075c77641d1803e0b7488040298052305c0148193000e074402442059cce45cc02082de83a30dcc00581d7006a05b43c1879f0f5e3bb40e89114805300a40d5cbcd000d0206021811880970c4c5b040298326001c0d58205009600a489b404b8326001c025802986ea01040f3825702da02043cf8c2517de0bac014404b9cba06fc02082d306c2012a102c1ab0326001c020816d0f3e2fbc1d1804a835706ac87f41e3872224047eb8cb922ed06ae62c80068327001c0c982dd035507460208362838701041544029a30a00a410241ab8092064c090c01f003604820d0c04104c9067e0cf8336832709ac0034121a1fe056476541098346003c0c180f504be078c8fe81a681b7086c0d540b5838202d204dcae5054a37d2046cc1722b102061ba85ab069208dc8bb404ba2b20d248ae40498092001a002c2890009012602480d501020124046804b1eca3d9c7a581c101a6026c789404b8022012c084812122de45cc06984111fae45dc14180da8243012c0e1801117c2365c0e0841110223642084c04b07de088421a8be102121e2c8e58c2480970044025911717c62f9420881c102d6064a046c121003e005c094808d1ebe0db4491408d803e005c0e88011034207940b5808d042e10446b5832316ba2e2c3c783172321085e8a383991cd9023607b915f011a10443c7831722c507960088d9717c210440e08d911ad60bf45ea41d1a2b245041cc8e66834308840e8828318161e348f682630342003a0e8c2af17c1064e88f814596d24aa2094d10921fe0e647264121824204a406981928253004401e816d0f5e04a419084111ad6085a094c03d03c9048617f8f4a8103012406a8049010204847b2812900020d9c7a541299e9605140698f128243048400b801f025245041d68e668253048400b801f070e004409481d10b5a073c208824101ee05ac244828309720a5c5958bcf04260d1a120cbd51b222c8c3d941d183a2070c6cb41d187de088421a82c91b2218d419d8c0e8387122414184d8825343fc1d68e4c82430044094911504ae45dc30c825d082245ca025d11b17c62f941f7804a8103012402a80811eaa0e5c7af408180aa004401e8081004206fc15c81a50f1e04841cb910922be4abc2089162824300440e190ff08224abc8a5408186f6015472b807d874644da02ac76f22b209b488a40498102005c02a807d00923d2c09081e71ed904863ac88488103020400f807d009218745998f548103020402a807d009204841bb82f103a104861c38f131e9604840208240824309a413982991ed9025e24787b4810301f4024861d0102007c70780971ea9020602483770102046202ac049024201520c9c04103a104861bb8013006a06d202ac07d0092015400f81211c1a27ec7054121803e01f40248377052a0914009819302423d5c06782ae848b007c30e8244852b007c30e83a3048b2ccc7a9405580fa383c03e82451ebe01f4024805502b600d40e8cf131ece07447a5424580fa0e8c7af41c9850a0636169815480fb012403e818d003e005c30e8b331cad065672e89fb1cad06360ca8049007a06348e58349068244620e1ce570572451a0a5c5ad029622820cac03d0385064e30e8b2e82773f745ae917c811b3f4c5ae915a80fb0a84024861d011a007c09d8b3300f904ee046801f0542012430e813b05a634145ff828312022b0209dcaed226d0236150803d009206540c9813b011a0c8412281c9068606ca122c2470c3a1e7418e8315084210b42b592e10bdd04ee01e818d2396024c0e4813b052a0d241a08b20839300f410d8d05048a3f820c9c2470c3a07240c982e79582124c24f8b08839300f40c487610c3a024c173847f03923414480434383823f6410d824486730ddc208429583ce0a547ef42e788960e8c27083011fa50a86024861d0542007c59990fe85430124173833908f20a8219cc0931f821cdc02d911a863b2c9418e84a300a10c761c38b25182610c423f827f0add0b9e173801f00920c741d181210546440a090c46b02410c76173801f0092187459990fc85cf0b9c17f40558c3a015217fc03d032a46e41504055879a129c09680d909e2015206cc4a71649025e04b80d885cf01241d183490671024e123861d0f3a0ebc18a40498126012416ec00106cd087e1698112809301247a541998cfe081c61886648093) (ReplayFast.packedGroup 6 0x339c2e8412b80763bd208ec2470205037e16c82a880c70604197866a80930a1c06f40279fc62cb48ca400580920e5c0028049004e3dbc7968f671e76070404a92472552018c7894005800a012408e852b21410476024839702560014024909900c63e8414480f5038e0d92002c12b0092009c002911f072e009c8c08063061e3f845c59190800b01241cb812b0092018c1878005023a3f02095c12b025e012401390a0825f04ac024816d00c6428c838812f1f4105b64fd8048825704ac02483970092009c88f80af2322460416883991ce104ae06a8049000e05b41cb86970c9604ac16c90bb0226438a0b6d0e700920bec1bc8387002e0e640ca40e1a10e007475f404980923d2c01f826520e1017614180a88093001c024805d1e5a016c7b8804102c10176070805d1f42035c04390a1021e428c22c9064827704b4717405d81c20e1c003803d0276062416b816d01ae028c043805d0616464202ec0d7010e063c87191f50f5e069402e8e3e831f0c1c901416d9f6a05b43d7920323ea24044248fde8313038409d8007007a063c7f1818921ce035c139808704c246520c7c10f011906267f180a323250386070906503121434851418980b60122070c0d5000e038406a818881c3021c16b803d031e05b40708a06831f007c097914a831301240c7808701c200f40b687af041234bc23f8ac100b6185c8c940e1807a06243b082870602079c27080e12321063e00f805b2299052601e82d7046902c630d80ca80af02543898bd880930354024909d20e2419404381e5000d012602480572176448488d8f4b0442021c88f81bb01620fac9788fc081630a241374057809202c409d82fb1e763dc40438007012a3dbc16b80568277007c00b8fcb1cae015602a805c816301240588f3b1ee2113c7b540b180920bec0e2801f228e113c8a64099978e3b4c00d908080930354024408d9f4200a47da4049810e026430e8387016203dc25389e9088e001c2268849009242ec046907080930124850825720c9012602490e521ba052487140b181623cec0248f2c8163026400381cf036611fc6cd84e1049e13bc278803d02da1e3c0b580b1031e077c11681db0276022c5d982d30ed639320e7cfa100923ed20c7c61d088e13541ce818e8277438488d813b213906ce10481b321ca0a1c85d4099860a187404c81ce83cb155c85041cf83620a5c0e28029213a41c47d081730162001c1168bc0838b419400f90c8836700a484e90a11f42088422b41b19eaa007c79640d985a609c2058c72d100a366a013c61b094a0e5c0588395004d017606b84a706ea036460f8849265201720d6cd011f6106ae0d58e5b003a38020d5c01500323b720cfc2870319066e16b814e81670a140594193867e09c20b2c01b1db9056e16a814e829309cc15340dd86ee037203fc00100fd01560698054824b0494283414581a6304a0a0c5ab1f5904fe15d82548273109411e41298ad20502084c04103ed040e2498236820338c400a8eb681cf0a1406fc18d000d02f6014907080af1ec4901404d86ee0bba014c0df017a006c00f80e700ae00a4024804d06ee040460b810882030354026c01b003e040c0268bb681bf02f406f80e6817b04a40148101017904a6014810122b6015c8b7861d01ce0354562918104ae001a080c1ab009204a409c8101027e0ddc0408ae9028d04fe0e08fd304a60a9474c410180ae04040d591588203012402b81290272039c1298eed038200ec0fd8ba3027e1df48b991b9028a16b42018101036105167eb917722e606cc65c9158827304a40e080e700ae2eb416980410e0e053c0fe8da90c6a2f2a094c09101cf039c02b8be282430cac003410983ae3b5205ec0bd16f9040e77c8159229d039e08180e7063e01241bb81d71d95040e02b9114811b015c024808d010b44547e09109010a446a046c0e700ae0124003808d175e0482046c0410581015e08181930052015c0e0808d05062d743c691ed04ce03f61698006811b0cdc0f24057811a005c08181930ede00440148be10506001c1698cc504ce45f43d484110696473c02b408d8206064c0848091038200445e180fd011a36442088d968213040c0c9802901222f82081c0e703261dbc00886970212005c5f28103223e04a4208911b0f8a2be43c7410383820a2424592a90a12051411787b50f1e11043a7922b111a040c21b843b25461324280845c8213039c0e0819300222f9480f8041068a05b488d878f08224aa488f40e78052445a06fc1c10002042203fc1c10005015e91e918080ab01fc0ad404d850602ca014c04d0052004402a805701be039c00382d3044633140898bd481cf016c208917681bf015c02a802903922ef202bc055009a00a406f800700221dbc02b82d30082023411184112322096c1d68e7080af45248a582730c3210440e29147228a07f404a80570f0a00040d640df80aa013401480df000e0e5c0738b23238d039e10f916081bf0a143b780df229101560148be300aa0eb4003824504d50236020819f03350156014824117c501360268149005200440e7805501ce02341d6813901ae001c295807c827300440e78205177902360a4804d005200440e7808d000d039e014804d00aa2ef406a8da52281023606a855722e501560268055072e023202ac04d029200a400881cf00aa)))) (q (q (ReplayFast.packedGroup 6 0x67e16980238046427a0cdc6ab1e3902ee3558006801316c400480bb2146032c0188151a0e201747d040cba146003c1b980c9019642a484581510102001c95a81710416020c16c82e3183505467d1907305aa0712065d0a1211248f424387dd2452083c00340bba146032c84f80bb20e1032e83990a705aa4ad413a4009872e00240ba91b900920242004c00f06e616c463f8395072611c41b481510fa6184c23b80cb0a4616bc2018cb9009200242764151800e05448519071172a427a00dc01b0361066630a819e832700148bc40dd81ba4792080c19b020100560d0801482a3001484b40e1834a03820a6c5ab10f104ee01f8b5e8007034c65740018002000a061c53f1649003e7969065001e422409d909d018641c209dc14d06ea001c8388d0508224282031c72d00c502be1eb8cf0801f073c84b906520e20534057861501be16b400790a1050a3f945ff878f058e48ac0a8400f829a02bc10d861501be003c84c867f033219941f58b96801f037c0a680af1ad6086c06f8a730e7a0fac0468b9719aa003c23f81c70276046a0a6c1db20e102be0e790970392064c057905f20c241ac228837f20d6037c8308451029907268388193015e427c8408451039242846d787891fc9072684f845101be053602985bf105a0b8423f814c815f073c84b81c903c202ba0e4c1c920e107860cb8192839307240c94197832e037a0e4c0df032e07220efc3a906d1076e8518085807e02120e7c0df03260ce40e74193807e419410d819305e6036480341cfa0ca07248384193832641f20e4c24b2141071624788fb254106ee1ed825883730b5403341b39e2621347aa40f58ec247b407a41b1821e07ec98f41ad89ba0eea07ad22905ae139c10780f504cd005600a8e2e835709ec8f041a5803e006c76f4165803e05920d0c01b002e37ea0cfc2790781066e00d80171bf9063e39e8be4831b07f40f04061812a044c38980611de505b600b931682d3007c00b8e5682af0dac003415583f63bf20a8c487184d04961ed87d2823b1dbc840411185aa039a025c0410095043e16a806081cf0b34030c03b00c1035e06b80e6820b08742934015802a3ad2081c1d7024903ee1bb808081ef087490640f583d6054206fc0df2139039e2548d1481bf037c83840e581ae11ac0968caf11f2148c1c240dfa0ca030e19a800681772e5400340b380762eea057c1cd20d902ae04a82d50ad902260eb8eb28093012400340878166051a042c21b05e501860fd81f080930e6402490710092068202ac27f02890126002837500c20124136809506561c4c02a404980924202030d0650093316402480290a1e06540d14049a19201245fa801f000a09b479d82531d8607ec5b091d10f3e09a407d8060809301244268fb480ab0264169925103ae06c2024c399000a44548a0804921b6425c002801f005245e416b814f000a0e1c118820d03c63d92024c00522e6445419a90da804f010c28a8519189900160038055000a012425383910156009c838911b064a3932013c04901ae021c042808901ee02bc850919104ee009a057c0af0336428a057c285029e039416b8e72815742ec042808921ce419413b90e280ab015402440a386a20a4a048d0a1213241c44c88e2e8113043c024408581460126182804880fb46045d18ef480b70d74115400b81aa002a024c05b223e016c7e08049010a001403e840306be00141c8847f0736100c144809501ea0bb43a89247037219b46a785a70426496c044407d810a016c03e408580b642ea03ec22f2235016e0028433070e01f404281e3010a016c024800500fa0e4408183a3072e02445c481aa80fb021402d807d000d0216073805ba1ca3ed402480ab0c3a035408e8ac08093012402d80af086617640028387010902be02d911f0092001402d90bb05120e4423f8403015e014c04a85a90e9a491c0828d4f02d2084c05285ef01861842057c095248e120a02dc04901be02ec02d8005072211fc2198387015e078a02dc15501760a0c02d811082ab012405d805b01be00141c8847f0506053c05482ed05a60c0a05dc05b0175037e024805b06ea185c0e980bb061e0014219838701be014c8f681e3050a471c6208f9881bf01ec06f411182aa02a4169905c81bf0a0c1ba809102aa02a4169850f083600745f882ca81773ed405590e4815f0a140a782d30501016e02d8049815e01240ca8111217602ec7e2912b225e0a2407a81c70732394a05dc0bb045e3f0205dd02701be44d2057c0af017604440ab8ff100ba46b20abc1570319044660b804881770124057821d182e04440b68f9705a6010413840af809202ec7c3818f015e3eea0c7c2d302263e6a05dc049188e27ec055901721f60b4c089906c8093012405d8faf1f8a3e2402082a905b23f240148f9c8177012488d80490176063c88f821d08e6353a0cac041000d063e1179104817742ec024c04901763ee47f881c91f2502ee02480bb1f2e0cd47de40bb82223e1c0d6832a8093012405d905721ee062616982388177055c05d818d0122001403d843306ea00a40c49084831b02a40a782d320b1062600e81c91b5a0b3a05dc18d202501260248189045e02ae143819f01524062024c0ab0092187480b90cf01760b4c57d815505161e0406a824705cd0626872816d998a113c82e412f8e2e) (q (ReplayFast.packedGroup 6 0xddc058402d800643fa015c03f1e25002e01d801d0a0900260a584088007002405e80028013000c00380090052014c8f691c7214100260018029032d000e00480d5000605640158009000600b40188b33015e47941e8861b001605d48dc80908017311c1d481df0666002a018c009006e11fc016800500ba05d2016c02b001211ac06a8005006200b405791e507a206b447c402d801200dc23f8c47005600140164037a3ca109c03e4031805600240018c4707520e942958333006202bc1b4800b88d6035447c800b026e05f4251811f01ba028a018c009074a00ac623800500fa11fc016c17902ea060c8e591cf23fa0e2c17a8bdd016604f2015c009000611ac06a837303ae001c0ca802b015e23e4028802d006201142c18547006d01768e7838b21110116003829f01ba150c01bc0a5042603648384031801211ac01580d506e6000c0eb80af11f200b400283ad1666186c02880e5188e00dc2c18547006100de004846b005603541b9800303ae02bc47c802d000a0eb4599861b00a20394623829f01ba150c018c0a5042605d401891b900ba05cc0db402b86e6000c00480d503ae00ac072846b01aa001404185730ad615e425d885c80570024623846b00060dcc06a81d7000a186c2238c6308fe128415584f90a3203bc0168cd504160b8c17a868d15ce2f72005c35511f2059c15e80f2800700242358003067a0112001c00f001200dc001800b01360f4c8f2400b8006002401b800f08d6035403080ef0136002c03291e480070e9c00491e50012011401b809700f211ac1b98003006e05d48dc91cf0056003a001c11900ca000a015c02b001101e6623846b01aa186c24a84a118c622041b485190fe203bc48c8949005a01e204bc00f08d6038c64c861b02ea473c8dc802a810701f400280e523ca1e5494883e480fb4794987829e808b01140054061800a06b201bc00f0012311c29583ad010600da02ed11d223e445c04b8fc080570014623803102460e9c1c483eb1b6600ac6e08173242500c6018915a806f003c88c91871cd6049c8c44031a2c244245c58fd2802b00ec74c4009802a00240ca911502c245e200ac009002a017401b80ad015e0344053806105aa0254054807d0e260a0c064810f00623a62056c373067a0494040844d00a647b491480bb232644840568fe280fb060c0a791fd00f901860688061014f3bdc18f918280c30b54030403780ba0024053813b006e0584068d117063e3b2a066c31f22d5029e00a800900ba0cf4226800716723dc4151918280bb03340538009002a01741cb8373067a0eb4040844d042e2e6c7ee83251c3903360538015074a02bc0d081de814f002400a80cd014e017201bd1211ee200dc77b40cd86e616a40e98601019a04941d689f3142a276c1088633262a1742066c6010b5206ec4f98a15262a04ba064cc7f072a033205dce3b000d01761d6805d1cda05bc6fd40a7867a11341d6805302ee48a400381951c7605b47394067807e067a00dc273003501760df800103a1005602e80150012019c8bd807f2316058488c4067814e019c23d87d3077e07f40c1818d23fa205c35c80c922dd019e0fe818323fa02ec03f810b034e019c12f9114817746648918309232d029e05d87d3077e11ec0fe8183031a47f440b86b9014e03260e081a70b3a09a43368648814f025438981fd014d02ee0fe83730306025419d91fd248e1c4c05d9213034e01fc18f806704be032417a815d031e075a064c19b1ea102ee8c1917f0612445a053c0bb230501761d68009002a017406480d1014e04048cd912501fe39da080c009002a017406480d1014e0254389818323fa054409e81cd02aa04ac0e840a7830647f40fe8cdd1cce060c8fe81fd19ba029c08081cd1caa04ac0b08e888203392c732815b1cc50346068819322e205d48e7923d231103460c191fd03fa0cec66e8e091c2a056c709405d802a0024080837301a202040d28151224a467402e8fe682a30dcc0408150834b060c8fe81fd014e337473c8e7b0612393a068c0d10106032c0e88e6a832744347b0808522d9040608080950e2606f40aacdff1d0607ec05d413d8d1a3374730410183fa02543c2871319ba02ec73940d1810645c2053c18323fa0dcc04081fd19ba397439e8e1c8107060c8fe81fd06763374707401580920e5c00480a7032a00540c9808301a2040409e8706802b029c02481950029029e00480a722e2064c16681fd0175029e1cb8009036211ec1ca8cf907260da40ca8cf9072a01240c1809523fa1c4c05381550369029e0fe833b03de337410981a500860fec053854725c506c60248397001206c40da819502ab106c0aa82a9230906d606581c5054606d40d241c5a2523ddc04291a08363060c8fe804903fa337458f41a59c223854704807f02c1055602992290722001c23f820f231500560bb8015262d026e04d815515ca0a94748415586320a8c0aa409b830647f40fe833b19ba026a0cfc0db028d030e2a180c282a3457439e8fda819700fc7b4402385063eaa004c00902a2428a004d0a30196003c00492b502e2008c01883950726426c057836907f605f4256854a8047425c00382d9004641c2065c397033e1f4c06583a9074a0f5c1b4800f01be0686202835e833f037c1d680092146426c0dd9071000e4ad40cf81010655) (ReplayFast.packedGroup 6 0xddc50880be80a304c402e804f90aa0044058921f009d00be1bb83750972054c46a8a31047602dc18d87a30e75009e109802700460dcc00390c906ee436c85d884d05a6010462a80551f69009e1ba800d066204e404e854902be01c4204402580460ddc2c68375001a1624012812d026604d401380c1005e01441f580a1066208ac1488357030a0fa416d85430d6e19ac84880d080a3008c1bb8025025a3ed41ba90db16c64342017c0c106ee16341ba800d0b1237ac04f8b3d0a9212d40648be709ea054c35b90911551009e1ba8f3b046608b401389ef01164382013d0d107de4382012c37500de0304119802306ee3cec00780c5018e01d4013801106e6011c01083b30b2a00bc01283bf00d603b40778269089a146c1ef847d0b6218840d5863d0c7e0b941888051219213cc11f805f1b7e01a448d8add12ae064415686f305ee1f0a034c22d06ee0be42a8892b12a623c42da854f0e1232aa02fc93d0aa22a32028c373015900be0fa806901da03bc134844d01c500961b9806f018e01d41ba83b3018200bc119802306ee3cec00780c5004e00440068077000e058c039892501e2009402f817105c642445278a7f05a636fa012c3690a520dcc1ba83b31e7618342d385750f9a0094028807d1b7d01461168375046602bc53f890b151a298453b89cb150601440c884c905f2072a012c37706ea08cc1b9802500f101ce1b4837706ea08cc1b9858d0b1203ac23e80731ff218342d3857503ba1ab41a98079818601f40a98dc114f501ce1bb80a280df01d4013837306ea0034019806f03b208046c1406f804e01d4019883b00de008c1bb8373001a162402380210b4a025c03980790a3e173c23e86cb02e2020a04bc0330b4a0ebc0138075107601bc011837706e6011c1df851b08fa0f7c1bb83730b1a008404181710d96050432181f504d202b2041c377186a424455c8abf12262ff446d406f8066008c1bb801106e616341ba800d008e0084077892501e2020c1d785a50c8202ec03791d702e2424455c8abf12262a5c4e988db0486107404b40bb86ee00340238079029a05c48488a6715722afc4898a9711b6106412480978562131c0834083827e035a03ac02700460ddc008858d06ea00342b885790ad2101c26d808309aa00cc49280f1099e0ec400384f50c82076409f834f245e01d402791d701c9020e01180110b1203140608083001d009e04b8027017a003c1ae80230022162405d82bb0066020e26a83b101de362c04140bb812e004426a80f0812f009c05e80bb012d02f61a6801106ea00340608deb0166027c2a48b3d0b06062a05dc37700220dcc15f80dd03f1020e9a0806b0ba6020a04bc34d00460ddc008837306ea003404b81d505760ad401791ff24360804078818709ea11f403c8007022e02fc0cc9090812f008c1bb800f06ba00441b98375006624dc06385a70c1a025c07680f12682147c035847d1ff2028e0b890910179025e1a6835505b6001c0118377002216341ba82790566028c077816306d2199433e80bb02a6243c7da8181012e28c2051c34d06ee00441b9858d0b1211f42b385130a3a061c35a80a301cb424405f40e38286431c12690cc81bb0dcc1ba82c3058a1a24345893681a3054c55440bf9e763ed40c0900e817704c41a680110236045c670818680bb163414680d10cc9016e0a9897a8047008c0164027869a016a011c0270052037c06e802300ba136c5ab405d80460374071828f04fe001c05f819505a631a462a81f5042620fc02e8deb0176052c291885506d1038e06e80bf0046307c072849d025a038c5b340e58052037a071c3730b1a0dd458392f70cc9037605f80d9004502c6060801116ce038c907811b01ba02c414940e3801a05f407140d981820ddc1ba800d025a2d9c06c84cf0d5212cc071c855014103760088131056a046a06ccc1f26522c9205fc007008202940bb80bf05a600b206bc20100e903461b9837505860b143428683126d01862c6803d0166199201ec2c3058a2d9a011c023005a009e003819505a602fc0bb4023807a02940148007004e2e9c109802d032a0b4c62a855d0045009e01480a501be03041bb858d001a1624113817f013e2f9c35b802709e900f603080c9001e029401e40c986ee16341ba800d01822e9c04f80b100d900f6016837702e2001c01e82e305a60324527403d86ee0dcc01e8b4503663d2a064c37706e631449624061842601840528007005a010416991d5017e1e7a030c21306ee0dcc1ba8007005a065416981f30f321e7c05f802900c20dc48454061a37203041bb858d06ea00340db806104fe0fac03680a0817f001c1bb837302e20b8c527929907da4b1205eca17136206744e940bb8182003425b8ba681670adc15a8b6681630034196832f013d02be1bb8375046616d44f740ada0ca29d4864405980b2051a053cf4b042a003a025c1fd009600b2052c029001d028e15992948137000c0b4409781f225ea048d07f005244fa00ec01f00390226846802922d501fe03f81610059020e79d80950e26437c870808b190901f60038041012a31443898bef219501e605f8074803b003c00e808880b300fc7af402d805a01648384065801e075c75f4061a39e0e2202ec04316c901462738006808b12a4103403b81ae30ec25480e925c900de01d8ed28063))) (q (ReplayFast.packedGroup 6 0xb4c0078375098a012402d8105007a427465c90a0800b01740294003800a000c71e801120c50016001908901360482001c023000600148638f3b007e314483140058006003c0118005003e0162002c00f012200bc7a94003804200340048ee1211200a40889164800300340028067001a002c0028001000602940538f268017000c005800d014a00140098f4d1efe0f5406581a280270154002c00f0007008c0098003000a0034014804d00f60ddc00080e100960142000c1fd005a0b540dc80a9012a000438981af03d9004e0ff8005809a3ad4011830d2101000e00680030016004c002908f009a3ae484180272001004e0098023009a002c76b801f06563a9a009c023001a00a400580050026454c5cf916c80270444016400b8016008c1a480050026005489f913920fe01fc86340158026002c0128349000a0ddc00e80150056003400b80b50111005e16a807f029e45a200ac0050026002c1bb801d2112002c0128349000a005400681110199005600580250692001400a801721b2006c79d805704fa435200dc0370049005e00283490016005c17d80611ec5005e005800500fe456a00acec11dd601fc77140138016009400a8349000a004c00b84a904fa081c06f801b1dc1005e0058005002600941a480170057418c84a815b2125005e00283490016009400b90d902223b0200bc00b004a0d2400281ff1dd6056c77440138016009400a8023069200141bb801320fe431c00b913d050a020401540178016008c002802506921ee400a84a9040e044c89d40138016009400a8377010200140058377003a002c0028058801700840098023069200348408195012a002c00a800f06ee2df402d805f010200ec16a814f1d79004e006802d0026003400b8031012a3144923842903d222ba018c0230692143a00bc14f0226005c2d4834906ee074c0188617235d005e1bb82d5022609f40e98617029e4642009c00d0046005c03f800d0046005c1a480130352019c7ae40178066004c1a4801722a22dbc7bd40178692004c0198035002e3c8c017c0db005d00d67bc8047234d004e019804501be0ddc00980350086001c0278c470071013e0438165028d0116019800d01be0054254800706ee013c4248039807200a40ae81131dfe01fc785403781f60052019c3770066037c00f806316f900ce006800301be00a4032803706ee016c0199157043a04248194033802a019401b80df05aa044c0738033008a03ec76d403385aa044c0de8e5901ee00ca032c03701be003403280031c16033c65680010431019606f805580ce003201bc00d006e005406f80290006033c287803b0e0609fc1428f5b00aa455201bc00d0006037c00680290012005401b850f010e039c0898edd008a3b6a031c035002501860028377009e3baa015c0050f72018200ac015001a03f411c4015802a387400681bd1f4100560028fd3002a311c046886701563f8a00ac00d002a003c052802b1fa2011c78840158012025400a80990a0900ae0158c508037458400d9164804b00140124061a18e0d647a9402787022e3a00ec0270039017e013806480bb009c07a405b804e040a02ac02706dd014601382ca809f009c0eb4009804e0022009c0270025011e042802c807b095c016402f841a00b2013c00d053600840138283036e087401080270506000c01e802f0ede011c04882032055011e0bb8003008e04740174047a45600a401780210ede10cc013804925ae001c21d847f013645348a383910292248a01ec177004e2be4017c0d5005d00ce7438c471cb500be01e802f00660dac5ef403da0ce00ce01780270312000c0178027205e023c7ff402f805a42f2013c0d3004e3f2c3b78bd6804f000c7da401785ae070a008c0170021009601690b88047000c0064021805a0032008c32b2015003685d815720c900260eb8589004a0024006807b0be217a4128822918320cc40a280090b1a00841bb800d00f6162401285f10bd2094460c866b002208a419881290652008c1ba8fb51aee001c58c816b21222602006c0231e76009c01280091bd6089400680c1014216242f48033016604345b3802f03b100ce2c48025001217a40608deb044e003405080210b1a19ac33283e9007a167c6668b66804f00940048deb044e003406080a100420ddc2c6837500c20a440364021801200942ec802306ee0dd40238021004e01ec06080330972054c53d88d5082e02e439d87eb156a14e41fb403381b2009a017c5a30065009e01183771e76002401283750b1217c42f48251183208a41988145000e3ed425c815302d625ea004c009004e04b402740278012009c012858d001a162401780c1080a0ff404f817b0bd6014424e83e9022a0da45b386650b42486a028c3730b1a0dd42c485eb0cc6167c442402f8012009c012858925b600bc6928b24805f00444a340098012001c013802500460dd42c48fb5005e032479d8ad902d60154049805080ab1634031837706ea162414883270bd6108c204854114222602028c58d0cd500be0038027004a1764011837706ea011c01084b9052e054c4fa805100f60304017405186ea0ddc0a984b91f6a162479d816b068e25ea004c007004e0094011837706ea0d341aa82db00a23ed45d38f3b030205ac00484b900b500261bb837500aa1504004817080ab) (q (ReplayFast.packedGroup 1 0x425a001d081005a003c005800301be001c00285ad14e60fac2f88213021200645e380091c5d00160008007005a131402080052145002e0038001005a) (ReplayFast.packedGroup 0 0x2102ae008c00680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38716 : (runProg 6 (evenMask 217) (s38716,get4 s38716 0) p38716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h100 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s38716 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R (R Z7406 u77 77) u82 82),(R u1 Z4 1)⟩,⟨Z1114,Z4414,Z1114,Z1114⟩,⟨Z2021,Z5371,Z2021,Z2021⟩,⟨Z2867,Z6729,Z2867,Z2867⟩⟩,⟨⟨Z309,Z3876,(R (R (R Z7523 u37 37) u82 82) u101 101),Z309⟩,⟨Z1362,Z4634,Z1362,Z1362⟩,⟨Z2197,Z5743,Z2197,Z2197⟩,⟨Z3081,Z6872,Z3081,Z3081⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4070,(R Z7690 u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z4770,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),(R (R Z6137 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3319,Z7027,Z3319,Z3319⟩⟩,⟨⟨(R Z771 u77 77),Z4236,(R (R Z7806 u37 37) u101 101),(R Z771 u77 77)⟩,⟨(R Z1737 u50 50),Z5116,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2485 112),(R Z6444 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3493,Z7167,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3765,(R (R Z7437 u77 77) u89 89),Z141⟩,⟨Z1167,(R Z4466 u127 127),Z1167,Z1167⟩,⟨(R u112 (R u100 Z2061 100) 112),Z5484,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z2946,Z6776,Z2946,Z2946⟩⟩,⟨⟨(R Z348 u67 67),Z3943,(R (R (R Z7544 u37 37) u82 82) u101 101),(R Z348 u67 67)⟩,⟨(R u32 Z1418 32),Z4668,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2227,(R Z5849 u127 127),Z2227,Z2227⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6937 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z565,Z4123,(R (R (R Z7711 u37 37) u89 89) u101 101),Z565⟩,⟨(R u32 Z1580 32),Z4907,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),(R (R Z6264 u37 37) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3351,(R Z7075 u77 77),Z3351,Z3351⟩⟩,⟨⟨Z897,Z4279,Z7836,Z897⟩,⟨(R u100 Z1853 100),Z5173,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2672,(R (R Z6539 u37 37) u101 101),Z2672,Z2672⟩,⟨Z3525,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3823,(R (R (R Z7464 u37 37) u77 77) u101 101),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1215 32),Z4518,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2125,(R Z5565 u127 127),Z2125,Z2125⟩,⟨(R Z2993 u114 114),(R Z6811 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z380,Z4002,(R (R Z7583 u83 83) u89 89),Z380⟩,⟨(R u96 Z1456 96),Z4702,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z5934,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3179,(R Z6962 u83 83),Z3179,Z3179⟩⟩,⟨⟨Z627,Z4166,(R (R Z7741 u37 37) u101 101),Z627⟩,⟨(R u32 Z1636 32),Z4996,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3395,(R Z7102 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z993,Z4318,Z993,Z993⟩,⟨Z1936,Z5223,Z1936,Z1936⟩,⟨Z2768,(R (R Z6608 u37 37) u101 101),Z2768,Z2768⟩,⟨Z3615,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z277,Z3856,(R (R Z7491 u82 82) u83 83),Z277⟩,⟨(R (R Z1275 u9 9) u17 17),Z4592,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u74 Z2166 74),(R Z5679 u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3041,Z6851,Z3041,Z3041⟩⟩,⟨⟨(R u74 Z492 74),Z4038,(R (R (R Z7608 u37 37) u83 83) u101 101),(R u74 Z492 74)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z4727 u127 127),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2295,(R Z6045 u82 82),Z2295,Z2295⟩,⟨Z3223,(R (R Z7001 u37 37) u101 101),Z3223,Z3223⟩⟩,⟨⟨(R u74 Z714 74),Z4196,(R (R Z7773 u37 37) u101 101),(R u74 Z714 74)⟩,⟨(R u96 Z1654 96),Z5067,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2468 48),(R Z6376 u82 82),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3446,Z7140,Z3446,Z3446⟩⟩,⟨⟨(R Z1041 u82 82),Z4370,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1972 u101 101),Z5265,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2807,Z6680,Z2807,Z2807⟩,⟨Z3651,(R (R Z7375 u37 37) u101 101),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R (R (R Z7412 u77 77) u83 83) u89 89),(R u65 Z28 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4422,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z2025 u101 101),Z5410,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2882,(R Z6737 u89 89),Z2882,Z2882⟩⟩,⟨⟨(R Z322 u3 3),Z3880,(R (R (R Z7531 u37 37) u82 82) u101 101),(R Z322 u3 3)⟩,⟨Z1380,Z4642,Z1380,Z1380⟩,⟨Z2204,Z5748,Z2204,Z2204⟩,⟨Z3093,Z6883,Z3093,Z3093⟩⟩,⟨⟨Z541,Z4090,(R (R (R Z7697 u37 37) u89 89) u101 101),Z541⟩,⟨(R u96 Z1558 96),Z4777,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z6152,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3323,Z7032,Z3323,Z3323⟩⟩,⟨⟨Z775,Z4243,(R (R Z7810 u37 37) u101 101),Z775⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),(R Z5137 u127 127),(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨(R u113 Z2516 113),(R (R (R Z6503 u37 37) u89 89) u101 101),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,(R (R Z7296 u77 77) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3773,(R (R Z7443 u77 77) u89 89),(R (R Z165 u3 3) u36 36)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4482,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2070 112),(R Z5505 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,(R (R Z6793 u82 82) u83 83),Z2965,Z2965⟩⟩,⟨⟨Z353,(R Z3971 u127 127),(R Z7550 u82 82),Z353⟩,⟨(R u32 Z1425 32),Z4676,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,Z5864,Z2231,Z2231⟩,⟨Z3150,(R Z6942 u77 77),Z3150,Z3150⟩⟩,⟨⟨Z590,Z4134,(R Z7718 u89 89),Z590⟩,⟨(R u96 Z1600 96),Z4919,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2401,Z6284,Z2401,Z2401⟩,⟨Z3357,(R (R Z7082 u82 82) u83 83),Z3357,Z3357⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4290,Z7847,(R (R Z906 u17 17) u50 50)⟩,⟨(R u100 Z1858 100),(R Z5186 u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2708 113),Z6552,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3555,(R Z7317 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z250,Z3828,(R Z7470 u77 77),Z250⟩,⟨(R u32 Z1221 32),Z4531,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2134,(R Z5585 u127 127),Z2134,Z2134⟩,⟨(R Z2998 u114 114),(R Z6816 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z400,Z4015,(R (R (R Z7589 u37 37) u83 83) u101 101),Z400⟩,⟨(R u21 Z1474 21),Z4710,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2255 48),Z5956,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,(R Z6983 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z634,Z4172,(R (R Z7745 u37 37) u101 101),Z634⟩,⟨(R u32 Z1642 32),Z5030,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),(R Z6328 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,(R Z7119 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z1005,Z4338,Z1005,Z1005⟩,⟨(R Z1945 u37 37),Z5241,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2775,(R (R Z6620 u37 37) u101 101),Z2775,Z2775⟩,⟨Z3619,(R Z7352 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z287,Z3861,(R (R Z7497 u82 82) u83 83),Z287⟩,⟨Z1307,Z4606,Z1307,Z1307⟩,⟨Z2170,Z5700,Z2170,Z2170⟩,⟨(R (R Z3050 u115 115) u127 127),(R (R Z6857 u37 37) u101 101),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z501 74),Z4044,(R Z7614 u83 83),(R u74 Z501 74)⟩,⟨(R u32 Z1520 32),Z4733,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2316 u37 37),Z6076,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3235,Z7007,Z3235,Z3235⟩⟩,⟨⟨Z724,Z4207,Z7785,Z724⟩,⟨(R u96 Z1658 96),Z5071,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R Z6390 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3454,(R (R Z7147 u37 37) u101 101),Z3454,Z3454⟩⟩,⟨⟨(R u21 Z1056 21),Z4379,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1976,Z5287,Z1976,Z1976⟩,⟨(R (R Z2834 u115 115) u127 127),Z6692,(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,⟨Z3677,Z7379,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R (R Z7418 u77 77) u83 83),(R u65 Z32 65)⟩,⟨(R Z1147 u82 82),Z4442,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z2029 u101 101),Z5423,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2892,Z6742,Z2892,Z2892⟩⟩,⟨⟨Z329,Z3884,(R Z7535 u82 82),Z329⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z4647 u127 127),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2212,(R Z5752 u127 127),Z2212,Z2212⟩,⟨Z3101,Z6896,Z3101,Z3101⟩⟩,⟨⟨Z548,Z4102,(R Z7703 u89 89),Z548⟩,⟨Z1572,(R Z4812 u127 127),Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z6160,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3327,Z7058,Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4254,(R (R Z7815 u37 37) u101 101),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5143,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2520 113),(R Z6520 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3506,(R Z7302 u77 77),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3795,(R Z7448 u77 77),(R u100 Z187 100)⟩,⟨(R Z1199 u83 83),Z4492,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u112 Z2076 112),Z5524,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6799 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z359,Z3978,(R Z7559 u82 82),Z359⟩,⟨(R u32 Z1432 32),Z4688,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2235,(R Z5868 u127 127),Z2235,Z2235⟩,⟨(R Z3154 u127 127),(R Z6949 u82 82),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z599,Z4144,(R Z7730 u89 89),Z599⟩,⟨(R u96 Z1606 96),Z4923,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),Z6290,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3378,(R Z7090 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4296,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u100 Z1864 100),Z5193,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2734,Z6568,Z2734,Z2734⟩,⟨Z3561,(R Z7322 u83 83),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z262,Z3832,(R Z7480 u77 77),Z262⟩,⟨(R u96 Z1236 96),Z4538,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2144,Z5603,Z2144,Z2144⟩,⟨Z3009,(R Z6833 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z405,Z4026,(R (R (R Z7597 u37 37) u83 83) u101 101),Z405⟩,⟨(R u21 Z1481 21),Z4716,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2274 112),(R (R Z6000 u37 37) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3193,(R Z6991 u89 89),Z3193,Z3193⟩⟩,⟨⟨(R Z644 u9 9),Z4178,Z7758,(R Z644 u9 9)⟩,⟨(R u96 Z1646 96),Z5058,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2458 48),(R Z6348 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3430,(R Z7127 u89 89),Z3430,Z3430⟩⟩,⟨⟨Z1015,Z4350,Z1015,Z1015⟩,⟨Z1962,Z5253,Z1962,Z1962⟩,⟨(R Z2782 u114 114),Z6636,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3637,Z7361,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3866,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),(R Z294 u66 66)⟩,⟨Z1314,(R Z4618 u127 127),Z1314,Z1314⟩,⟨(R u74 Z2177 74),(R Z5707 u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3060,(R (R Z6861 u37 37) u101 101),Z3060,Z3060⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4052,(R Z7625 u83 83),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1530 32),Z4740,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z6092,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7012 u37 37) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z739,Z4218,(R (R Z7798 u37 37) u101 101),Z739⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5087 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2477 112),(R (R (R Z6417 u37 37) u83 83) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3462,(R (R Z7151 u37 37) u101 101),Z3462,Z3462⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4398,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1997,Z5304,Z1997,Z1997⟩,⟨(R (R Z2839 u115 115) u127 127),Z6708,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,⟨Z3686,Z7393,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3761,(R (R Z7422 u77 77) u83 83),(R u1 Z39 1)⟩,⟨(R u21 Z1159 21),Z4454,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2044 48),Z5455,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),(R Z6766 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z340,Z3919,(R (R (R Z7540 u37 37) u82 82) u101 101),Z340⟩,⟨(R Z1411 u83 83),Z4658,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2223,(R Z5813 u127 127),Z2223,Z2223⟩,⟨Z3108,(R (R Z6924 u37 37) u101 101),Z3108,Z3108⟩⟩,⟨⟨(R Z560 u67 67),Z4114,(R (R (R Z7707 u37 37) u89 89) u101 101),(R Z560 u67 67)⟩,⟨(R u32 Z1576 32),(R Z4900 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),(R Z6244 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3335,(R (R Z7068 u77 77) u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4262,Z7822,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 Z1848 100),(R Z5147 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),(R Z6529 u89 89),(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,⟨Z3519,(R Z7306 u77 77),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3810,(R Z7460 u77 77),(R u1 Z199 1)⟩,⟨(R u32 Z1206 32),Z4506,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5540,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2984,(R (R Z6807 u83 83) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z375,Z3987,(R (R Z7579 u83 83) u89 89),Z375⟩,⟨(R u96 Z1446 96),Z4696,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2239,Z5879,Z2239,Z2239⟩,⟨Z3158,(R Z6954 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z620,Z4154,Z7735,Z620⟩,⟨(R u32 Z1630 32),Z4932,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2409 48),(R (R Z6307 u77 77) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3388,(R Z7097 u83 83),Z3388,Z3388⟩⟩,⟨⟨Z989,Z4306,Z989,Z989⟩,⟨(R u100 Z1868 100),Z5209,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2754,Z6584,Z2754,Z2754⟩,⟨Z3578,(R Z7328 u83 83),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z269,Z3850,(R Z7485 u77 77),Z269⟩,⟨(R u96 Z1244 96),Z4547,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2160 u10 10),Z5658,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6844,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4031,(R Z7604 u83 83),(R u74 Z486 74)⟩,⟨(R u21 Z1486 21),Z4722,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2281 112),Z6020,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3207,Z6997,Z3207,Z3207⟩⟩,⟨⟨(R Z692 u10 10),(R Z4186 u127 127),(R (R Z7769 u37 37) u101 101),(R Z692 u10 10)⟩,⟨(R u96 Z1650 96),Z5062,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2464 48),(R (R Z6360 u82 82) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3436,Z7133,Z3436,Z3436⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4359,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1968,Z5261,Z1968,Z1968⟩,⟨Z2787,Z6656,Z2787,Z2787⟩,⟨Z3644,(R (R Z7371 u37 37) u101 101),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3872,(R (R Z7518 u82 82) u89 89),(R Z299 u66 66)⟩,⟨(R u74 Z1349 74),Z4626,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2181 74),Z5728,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3075,Z6866,Z3075,Z3075⟩⟩,⟨⟨Z518,Z4062,(R Z7629 u83 83),Z518⟩,⟨(R u32 Z1534 32),Z4763,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6116 u82 82),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7016,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z749,Z4230,(R (R Z7802 u37 37) u101 101),Z749⟩,⟨Z1712,(R Z5101 u127 127),Z1712,Z1712⟩,⟨(R u112 Z2481 112),(R Z6432 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3467,Z7159,Z3467,Z3467⟩⟩,⟨⟨(R u21 Z1100 21),Z4406,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2009,(R Z5312 u127 127),Z2009,Z2009⟩,⟨Z2862,Z6721,Z2862,Z2862⟩,⟨Z3703,(R (R (R Z7398 u77 77) u82 82) u83 83),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R (R Z7408 u77 77) u82 82),(R u1 Z7 1)⟩,⟨Z1137,Z4415,Z1137,Z1137⟩,⟨Z2022,(R Z5372 u127 127),Z2022,Z2022⟩,⟨Z2870,Z6732,Z2870,Z2870⟩⟩,⟨⟨Z310,Z3877,(R Z7526 u82 82),Z310⟩,⟨Z1374,Z4636,Z1374,Z1374⟩,⟨Z2199,Z5744,Z2199,Z2199⟩,⟨Z3087,Z6877,Z3087,Z3087⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4074,(R Z7691 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z4771,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R (R Z6140 u37 37) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3320,Z7028,Z3320,Z3320⟩⟩,⟨⟨(R Z772 u77 77),Z4238,(R (R Z7807 u37 37) u101 101),(R Z772 u77 77)⟩,⟨(R u100 Z1749 100),Z5122,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u112 Z2487 112),(R Z6448 u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3495,Z7168,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z152,Z3767,(R (R Z7439 u77 77) u89 89),Z152⟩,⟨Z1173,Z4470,Z1173,Z1173⟩,⟨(R u112 Z2064 112),(R Z5487 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,Z6777,Z2958,Z2958⟩⟩,⟨⟨(R Z349 u67 67),Z3951,(R (R (R Z7545 u37 37) u82 82) u101 101),(R Z349 u67 67)⟩,⟨(R u32 Z1419 32),(R Z4670 u127 127),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,(R Z5852 u127 127),Z2228,Z2228⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z6938 u37 37) u77 77) u101 101),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z574,Z4124,(R Z7712 u89 89),Z574⟩,⟨(R u32 Z1581 32),Z4910,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z6272,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3352,(R Z7076 u77 77),Z3352,Z3352⟩⟩,⟨⟨Z900,Z4282,Z7837,Z900⟩,⟨(R u100 Z1854 100),Z5183,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2673 100),(R (R Z6540 u37 37) u101 101),(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3536,(R Z7313 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3825,(R (R (R Z7465 u37 37) u77 77) u101 101),(R u65 Z221 65)⟩,⟨(R u32 Z1216 32),Z4522,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2130,(R Z5580 u127 127),Z2130,Z2130⟩,⟨(R Z2994 u114 114),(R Z6812 u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z385,Z4003,(R (R Z7584 u83 83) u89 89),Z385⟩,⟨(R u96 Z1457 96),Z4703,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z5942,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3180,(R (R (R Z6963 u37 37) u83 83) u101 101),Z3180,Z3180⟩⟩,⟨⟨Z628,Z4168,(R (R Z7742 u37 37) u101 101),Z628⟩,⟨(R u32 Z1637 32),(R Z5001 u127 127),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z6319 u37 37) u77 77) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3397,(R Z7103 u83 83),Z3397,Z3397⟩⟩,⟨⟨Z995,Z4322,Z995,Z995⟩,⟨Z1937,Z5224,Z1937,Z1937⟩,⟨Z2769,(R (R Z6610 u37 37) u101 101),Z2769,Z2769⟩,⟨Z3616,(R Z7346 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z281,Z3857,(R (R Z7492 u82 82) u83 83),Z281⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4594,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2167,(R Z5686 u127 127),Z2167,Z2167⟩,⟨(R (R Z3046 u115 115) u127 127),Z6854,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z495 74),Z4039,(R (R (R Z7609 u37 37) u83 83) u101 101),(R u74 Z495 74)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z4730 u127 127),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2302,(R Z6046 u82 82),Z2302,Z2302⟩,⟨Z3228,Z7003,Z3228,Z3228⟩⟩,⟨⟨(R u74 Z715 74),Z4198,(R (R Z7774 u37 37) u101 101),(R u74 Z715 74)⟩,⟨(R u96 Z1655 96),Z5068,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),(R Z6380 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3447,Z7144,Z3447,Z3447⟩⟩,⟨⟨(R u21 Z1044 21),Z4374,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1973 u101 101),Z5266,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6684,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3671,(R (R Z7376 u37 37) u101 101),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3737,(R (R Z7414 u77 77) u83 83),(R u65 Z29 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4426,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2026 u101 101),(R Z5411 u127 127),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2887,Z6738,Z2887,Z2887⟩⟩,⟨⟨(R Z323 u3 3),Z3881,(R Z7532 u82 82),(R Z323 u3 3)⟩,⟨Z1385,Z4643,Z1385,Z1385⟩,⟨Z2205,(R Z5749 u127 127),Z2205,Z2205⟩,⟨Z3094,(R Z6888 u83 83),Z3094,Z3094⟩⟩,⟨⟨Z542,Z4092,(R Z7698 u89 89),Z542⟩,⟨(R u96 Z1559 96),Z4779,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z6153,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3324,Z7035,Z3324,Z3324⟩⟩,⟨⟨Z777,Z4246,(R (R Z7811 u37 37) u101 101),Z777⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5139,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨(R u113 Z2517 113),(R (R (R Z6504 u37 37) u89 89) u101 101),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3501,(R (R (R Z7299 u37 37) u77 77) u101 101),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z184,Z3774,(R Z7444 u77 77),Z184⟩,⟨(R (R Z1196 u83 83) u85 85),Z4483,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2071 112),Z5506,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6795 u82 82) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z3974,(R Z7551 u82 82),Z354⟩,⟨(R u32 Z1426 32),Z4678,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R Z5865 u127 127),Z2232,Z2232⟩,⟨Z3151,(R Z6945 u77 77),Z3151,Z3151⟩⟩,⟨⟨(R Z591 u10 10),Z4136,(R Z7719 u89 89),(R Z591 u10 10)⟩,⟨(R u96 Z1601 96),(R Z4920 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),Z6285,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3359,(R Z7085 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4291,Z7849,(R (R Z907 u17 17) u50 50)⟩,⟨(R u100 Z1859 100),(R Z5189 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2712 113),Z6560,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3557,(R Z7318 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z258,Z3829,(R Z7473 u77 77),Z258⟩,⟨(R u96 Z1229 96),Z4534,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2135,(R Z5586 u127 127),Z2135,Z2135⟩,⟨Z2999,(R Z6830 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z401,Z4018,(R Z7592 u83 83),Z401⟩,⟨Z1476,Z4711,Z1476,Z1476⟩,⟨(R u48 Z2261 48),(R Z5973 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3189,(R (R (R Z6984 u37 37) u89 89) u101 101),Z3189,Z3189⟩⟩,⟨⟨Z638,Z4174,(R (R Z7746 u37 37) u101 101),Z638⟩,⟨(R u96 Z1643 96),(R Z5053 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2453 u127 127),(R Z6332 u77 77),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3425,(R (R (R Z7120 u37 37) u89 89) u101 101),Z3425,Z3425⟩⟩,⟨⟨Z1008,Z4340,Z1008,Z1008⟩,⟨(R Z1947 u37 37),Z5242,(R Z1947 u37 37),(R Z1947 u37 37)⟩,⟨Z2776,(R (R Z6624 u37 37) u101 101),Z2776,Z2776⟩,⟨Z3620,(R (R Z7354 u37 37) u101 101),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z288,Z3862,(R (R Z7498 u82 82) u83 83),Z288⟩,⟨Z1309,Z4611,Z1309,Z1309⟩,⟨(R u74 Z2171 74),(R Z5701 u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3051 u115 115) u127 127),(R (R Z6858 u37 37) u101 101),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4046 u127 127),(R Z7616 u83 83),(R u74 Z504 74)⟩,⟨(R u32 Z1521 32),Z4734,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2317 u37 37),Z6081,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3236,Z7008,Z3236,Z3236⟩⟩,⟨⟨Z735,Z4210,Z7786,Z735⟩,⟨Z1659,(R Z5072 u127 127),Z1659,Z1659⟩,⟨(R u112 Z2474 112),(R Z6392 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3455,(R (R Z7148 u37 37) u101 101),Z3455,Z3455⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4386,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1977,Z5293,Z1977,Z1977⟩,⟨(R (R Z2835 u115 115) u127 127),Z6696,(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,⟨Z3680,Z7381,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3758,(R (R Z7419 u77 77) u83 83),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1148,Z4446,Z1148,Z1148⟩,⟨Z2030,Z5427,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z6746,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z334,Z3885,(R Z7537 u82 82),Z334⟩,⟨(R (R Z1408 u83 83) u89 89),Z4650,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2217,(R Z5795 u127 127),Z2217,Z2217⟩,⟨Z3103,Z6897,Z3103,Z3103⟩⟩,⟨⟨Z550,Z4104,(R Z7704 u89 89),Z550⟩,⟨(R u32 Z1573 32),(R Z4848 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),Z6164,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3328,(R (R Z7060 u37 37) u101 101),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4255,(R (R Z7816 u37 37) u101 101),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 Z1845 100),Z5144,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6524 u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3510,(R Z7303 u77 77),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3797,(R Z7452 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4494,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2083,Z5534,Z2083,Z2083⟩,⟨Z2973,(R Z6800 u82 82),Z2973,Z2973⟩⟩,⟨⟨Z360,Z3982,(R Z7560 u82 82),Z360⟩,⟨(R u96 Z1440 96),(R Z4690 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,(R Z5870 u127 127),Z2236,Z2236⟩,⟨(R Z3155 u127 127),(R Z6950 u82 82),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R u74 Z605 74),Z4146,(R Z7731 u89 89),(R u74 Z605 74)⟩,⟨(R u32 Z1627 32),Z4924,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2406 48),Z6292,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3382,(R Z7091 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4298,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1865 100),Z5194,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2748,(R (R Z6572 u37 37) u101 101),Z2748,Z2748⟩,⟨Z3564,(R Z7323 u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z263,Z3842,(R Z7482 u77 77),Z263⟩,⟨(R u96 Z1238 96),Z4542,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2157,(R Z5624 u127 127),Z2157,Z2157⟩,⟨Z3018,(R Z6835 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4027,(R Z7598 u83 83),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u21 Z1483 21),(R Z4718 u127 127),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2275 112),Z6004,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3201,(R (R Z6993 u37 37) u101 101),Z3201,Z3201⟩⟩,⟨⟨Z671,Z4180,Z7762,Z671⟩,⟨(R u96 Z1647 96),Z5059,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2460 48),(R (R Z6349 u82 82) u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3432,Z7128,Z3432,Z3432⟩⟩,⟨⟨Z1034,Z4352,Z1034,Z1034⟩,⟨Z1963,(R Z5257 u127 127),Z1963,Z1963⟩,⟨(R Z2783 u114 114),Z6645,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3639,(R (R Z7362 u37 37) u101 101),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3868,(R (R Z7515 u82 82) u89 89),(R Z295 u66 66)⟩,⟨Z1316,(R Z4619 u127 127),Z1316,Z1316⟩,⟨(R u74 Z2178 74),Z5720,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3066,(R (R Z6862 u37 37) u101 101),Z3066,Z3066⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4054,(R Z7626 u83 83),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1531 32),Z4745,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2342 u101 101),(R Z6111 u77 77),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7013 u37 37) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z740,Z4222,(R (R Z7799 u37 37) u101 101),Z740⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5091,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2478 112),(R (R (R Z6418 u37 37) u83 83) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3463,Z7154,Z3463,Z3463⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4399,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z1998 u37 37),Z5305,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2840,Z6710,Z2840,Z2840⟩,⟨Z3697,Z7394,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3762,(R (R Z7434 u77 77) u89 89),(R u1 Z41 1)⟩,⟨(R u21 Z1160 21),Z4458,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2045 48),Z5459,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),(R Z6768 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z341,Z3923,(R (R (R Z7541 u37 37) u82 82) u101 101),Z341⟩,⟨(R (R Z1412 u83 83) u89 89),Z4663,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2224,(R Z5815 u127 127),Z2224,Z2224⟩,⟨Z3109,Z6927,Z3109,Z3109⟩⟩,⟨⟨(R Z562 u67 67),Z4116,(R (R (R Z7708 u37 37) u89 89) u101 101),(R Z562 u67 67)⟩,⟨(R u32 Z1577 32),(R Z4903 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),(R Z6252 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3337,(R (R Z7069 u77 77) u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4266,Z7825,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1850 100),Z5160,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R Z6532 u89 89),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3521,(R (R Z7307 u82 82) u83 83),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3813,(R (R (R Z7461 u37 37) u77 77) u101 101),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1209 32),(R Z4510 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z5541 u127 127),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2985,(R Z6808 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z377,Z3990,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),Z377⟩,⟨(R u96 Z1450 96),Z4698,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2240,Z5882,Z2240,Z2240⟩,⟨Z3163,(R Z6955 u82 82),Z3163,Z3163⟩⟩,⟨⟨Z621,Z4158,Z7738,Z621⟩,⟨(R u32 Z1632 32),Z4960,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),(R (R Z6308 u77 77) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3392,(R (R (R Z7099 u37 37) u83 83) u101 101),Z3392,Z3392⟩⟩,⟨⟨Z990,Z4307,Z990,Z990⟩,⟨(R u100 Z1869 100),Z5211,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6601 u37 37) u101 101),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3579,(R Z7329 u83 83),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z270,Z3852,(R Z7487 u77 77),Z270⟩,⟨(R u96 Z1245 96),(R Z4550 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2161 u10 10),Z5660,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3028,Z6846,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z488 74),Z4032,(R (R (R Z7605 u37 37) u83 83) u101 101),(R u74 Z488 74)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4723,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 (R u100 Z2285 100) 112),Z6026,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3208,Z6998,Z3208,Z3208⟩⟩,⟨⟨(R Z694 u10 10),Z4190,(R (R Z7770 u37 37) u101 101),(R Z694 u10 10)⟩,⟨(R u96 Z1651 96),Z5064,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),(R (R (R Z6369 u37 37) u82 82) u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3437,Z7135,Z3437,Z3437⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4362,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1969,Z5262,Z1969,Z1969⟩,⟨Z2795,Z6664,Z2795,Z2795⟩,⟨Z3645,(R (R Z7372 u37 37) u101 101),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z300,Z3873,(R (R Z7520 u82 82) u89 89),Z300⟩,⟨(R u74 Z1352 74),Z4628,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2182 74),(R Z5731 u127 127),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3077,Z6868,Z3077,Z3077⟩⟩,⟨⟨Z519,Z4064,(R Z7630 u83 83),Z519⟩,⟨(R u32 Z1535 32),(R Z4767 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6119 u83 83),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7017,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z767,Z4232,(R (R Z7803 u37 37) u101 101),Z767⟩,⟨(R (R Z1733 u36 36) u50 50),Z5104,(R (R Z1733 u36 36) u50 50),(R (R Z1733 u36 36) u50 50)⟩,⟨(R u112 Z2482 112),(R Z6433 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3488,Z7162,Z3488,Z3488⟩⟩,⟨⟨(R u21 Z1101 21),Z4407,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2010,(R Z5339 u127 127),Z2010,Z2010⟩,⟨Z2864,(R (R Z6723 u37 37) u101 101),Z2864,Z2864⟩,⟨Z3704,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R (R Z7409 u77 77) u82 82),(R u1 Z14 1)⟩,⟨Z1141,(R Z4418 u127 127),Z1141,Z1141⟩,⟨Z2023,(R Z5389 u127 127),Z2023,Z2023⟩,⟨Z2872,(R Z6734 u82 82),Z2872,Z2872⟩⟩,⟨⟨Z320,Z3878,(R Z7527 u82 82),Z320⟩,⟨Z1375,Z4638,Z1375,Z1375⟩,⟨Z2201,Z5745,Z2201,Z2201⟩,⟨Z3088,Z6878,Z3088,Z3088⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4078,(R Z7695 u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z4773,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z6144,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3321,Z7029,Z3321,Z3321⟩⟩,⟨⟨(R Z773 u77 77),Z4239,(R (R Z7808 u37 37) u101 101),(R Z773 u77 77)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5127,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6496 u89 89),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3496,(R (R Z7293 u77 77) u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z158,Z3769,(R (R Z7441 u77 77) u89 89),Z158⟩,⟨Z1184,Z4471,Z1184,Z1184⟩,⟨(R u112 Z2065 112),(R Z5493 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,(R (R Z6782 u77 77) u89 89),Z2959,Z2959⟩⟩,⟨⟨(R Z351 u67 67),Z3959,(R Z7547 u82 82),(R Z351 u67 67)⟩,⟨(R u32 Z1420 32),(R Z4671 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,(R Z5859 u127 127),Z2229,Z2229⟩,⟨Z3139,(R Z6939 u77 77),Z3139,Z3139⟩⟩,⟨⟨(R Z586 u10 10),Z4126,(R Z7713 u89 89),(R Z586 u10 10)⟩,⟨(R u32 Z1582 32),Z4913,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z6276,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3353,(R Z7078 u77 77),Z3353,Z3353⟩⟩,⟨⟨(R Z904 u17 17),Z4283,Z7838,(R Z904 u17 17)⟩,⟨(R u100 Z1856 100),Z5184,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2674 100),Z6542,(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3543,(R Z7315 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z3826,(R (R (R Z7466 u37 37) u77 77) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨(R u32 Z1218 32),Z4526,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2131,Z5582,Z2131,Z2131⟩,⟨(R Z2996 u114 114),(R Z6814 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z391,Z4006,(R (R Z7586 u83 83) u89 89),Z391⟩,⟨(R u96 Z1458 96),(R Z4706 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z5943,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,(R Z6966 u83 83),Z3181,Z3181⟩⟩,⟨⟨Z632,Z4170,(R (R Z7743 u37 37) u101 101),Z632⟩,⟨(R u32 Z1638 32),Z5007,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z6320 u37 37) u77 77) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3399,(R Z7104 u83 83),Z3399,Z3399⟩⟩,⟨⟨Z997,Z4326,Z997,Z997⟩,⟨Z1943,Z5235,Z1943,Z1943⟩,⟨Z2770,(R (R Z6612 u37 37) u101 101),Z2770,Z2770⟩,⟨Z3617,(R Z7349 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z282,Z3859,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z282⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4602,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2168,(R Z5692 u127 127),Z2168,Z2168⟩,⟨(R (R Z3047 u115 115) u127 127),Z6855,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z497 74),Z4042,(R (R (R Z7610 u37 37) u83 83) u101 101),(R u74 Z497 74)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z4731 u127 127),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2305,(R (R Z6070 u37 37) u101 101),Z2305,Z2305⟩,⟨Z3233,Z7004,Z3233,Z3233⟩⟩,⟨⟨(R u74 Z716 74),Z4202,(R (R Z7775 u37 37) u101 101),(R u74 Z716 74)⟩,⟨(R u96 Z1656 96),Z5069,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),(R Z6381 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,(R (R Z7145 u37 37) u101 101),Z3451,Z3451⟩⟩,⟨⟨(R u21 Z1045 21),Z4375,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R Z1974 u101 101),(R Z5267 u127 127),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6686,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3672,Z7377,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3738,(R (R (R (R Z7415 u37 37) u77 77) u83 83) u101 101),(R u65 Z30 65)⟩,⟨(R Z1145 u85 85),Z4434,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2027 u101 101),(R Z5414 u127 127),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2890,Z6739,Z2890,Z2890⟩⟩,⟨⟨(R Z326 u3 3),Z3882,(R Z7533 u82 82),(R Z326 u3 3)⟩,⟨Z1396,Z4644,Z1396,Z1396⟩,⟨Z2208,Z5750,Z2208,Z2208⟩,⟨Z3098,(R Z6890 u89 89),Z3098,Z3098⟩⟩,⟨⟨Z544,Z4098,(R Z7700 u89 89),Z544⟩,⟨(R u96 Z1560 96),Z4782,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z6155,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3325,(R Z7055 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4247,(R (R Z7812 u37 37) u101 101),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5140,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2518 113),(R Z6512 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3503,(R Z7300 u77 77),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3793,(R (R (R Z7445 u37 37) u77 77) u101 101),(R u100 Z185 100)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4486,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z5507 u127 127),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6796 u82 82),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z356,Z3975,(R Z7553 u82 82),Z356⟩,⟨(R u32 Z1430 32),Z4682,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2233,Z5866,Z2233,Z2233⟩,⟨(R Z3152 u127 127),(R (R Z6946 u82 82) u83 83),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R u74 Z593 74),Z4138,(R Z7726 u89 89),(R u74 Z593 74)⟩,⟨(R u96 Z1603 96),Z4921,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),Z6287,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3373,(R (R (R Z7087 u37 37) u82 82) u101 101),Z3373,Z3373⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4294,Z7851,(R (R Z908 u17 17) u50 50)⟩,⟨(R u100 Z1860 100),(R Z5191 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2718 113),Z6564,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3559,(R Z7319 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z259,Z3830,(R Z7478 u77 77),Z259⟩,⟨(R u96 Z1232 96),Z4535,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,Z5592,Z2136,Z2136⟩,⟨Z3005,(R (R (R Z6831 u37 37) u89 89) u101 101),Z3005,Z3005⟩⟩,⟨⟨Z403,Z4019,(R Z7593 u83 83),Z403⟩,⟨(R u21 Z1477 21),Z4714,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2269 112),(R Z5977 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3190,(R Z6987 u89 89),Z3190,Z3190⟩⟩,⟨⟨(R Z639 u9 9),Z4175,(R (R Z7747 u37 37) u101 101),(R Z639 u9 9)⟩,⟨(R u96 Z1644 96),(R Z5056 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2456 48),(R Z6340 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3427,(R Z7123 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z1011,Z4342,Z1011,Z1011⟩,⟨(R Z1948 u37 37),Z5247,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2780,(R (R Z6628 u37 37) u101 101),Z2780,Z2780⟩,⟨Z3632,Z7358,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z289,Z3863,(R (R Z7499 u82 82) u83 83),Z289⟩,⟨Z1311,Z4614,Z1311,Z1311⟩,⟨(R u74 Z2172 74),(R Z5704 u127 127),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3052,(R (R Z6859 u37 37) u101 101),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4047 u127 127),(R Z7617 u83 83),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1522 32),Z4736,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2319 u37 37),Z6084,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3264,(R (R Z7009 u37 37) u101 101),Z3264,Z3264⟩⟩,⟨⟨Z736,Z4211,Z7790,Z736⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5077,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2475 112),(R Z6393 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,(R (R Z7149 u37 37) u101 101),Z3456,Z3456⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4390,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1987,Z5298,Z1987,Z1987⟩,⟨(R Z2836 u115 115),Z6697,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3682,Z7390,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3759,(R (R Z7420 u77 77) u83 83),(R u1 Z36 1)⟩,⟨(R u21 Z1149 21),Z4450,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2038 48),(R Z5430 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),Z6747,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z335,Z3886,(R Z7538 u82 82),Z335⟩,⟨(R Z1409 u89 89),Z4654,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2218,(R Z5801 u127 127),Z2218,Z2218⟩,⟨Z3104,Z6899,Z3104,Z3104⟩⟩,⟨⟨Z557,Z4106,(R (R (R Z7705 u37 37) u89 89) u101 101),Z557⟩,⟨(R u32 Z1574 32),Z4854,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),Z6168,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3331,Z7064,Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4258,(R (R Z7817 u37 37) u101 101),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u100 Z1846 100),Z5145,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2628,(R Z6525 u89 89),Z2628,Z2628⟩,⟨Z3515,(R Z7304 u77 77),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z194,Z3799,(R (R (R Z7453 u37 37) u77 77) u101 101),Z194⟩,⟨Z1201,Z4498,Z1201,Z1201⟩,⟨Z2084,Z5537,Z2084,Z2084⟩,⟨Z2979,(R Z6802 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z366,Z3984,(R Z7562 u82 82),Z366⟩,⟨(R u96 Z1444 96),(R Z4692 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2237,(R Z5871 u127 127),Z2237,Z2237⟩,⟨Z3156,(R (R (R Z6951 u37 37) u82 82) u101 101),Z3156,Z3156⟩⟩,⟨⟨(R u74 Z606 74),Z4147,(R Z7732 u89 89),(R u74 Z606 74)⟩,⟨(R u32 Z1628 32),Z4926,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),(R (R Z6293 u77 77) u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3384,(R Z7093 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4299,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1866 100),Z5197,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2749,Z6580,Z2749,Z2749⟩,⟨Z3566,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z265,Z3847,(R Z7483 u77 77),Z265⟩,⟨(R u96 Z1241 96),Z4543,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2158 u10 10),(R Z5649 u127 127),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6837 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4028,(R Z7601 u83 83),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u21 Z1484 21),(R Z4719 u127 127),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 (R u100 Z2279 100) 112),Z6005,(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3205,Z6995,Z3205,Z3205⟩⟩,⟨⟨Z679,Z4182,Z7764,Z679⟩,⟨(R u96 Z1648 96),Z5060,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),(R (R Z6352 u82 82) u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3433,(R (R Z7129 u37 37) u101 101),Z3433,Z3433⟩⟩,⟨⟨Z1035,Z4354,Z1035,Z1035⟩,⟨Z1966,Z5259,Z1966,Z1966⟩,⟨(R Z2785 u114 114),Z6648,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3641,Z7363,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3869,(R (R Z7516 u82 82) u89 89),(R Z296 u66 66)⟩,⟨(R Z1330 u10 10),(R Z4620 u127 127),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2179,(R Z5724 u127 127),Z2179,Z2179⟩,⟨Z3067,Z6863,Z3067,Z3067⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4056,(R Z7627 u83 83),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1532 32),Z4751,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z6113 u82 82),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7014 u37 37) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z747,Z4226,(R (R Z7800 u37 37) u101 101),Z747⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5097,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2479 112),(R (R (R Z6420 u37 37) u83 83) u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3464,Z7156,Z3464,Z3464⟩⟩,⟨⟨Z1095,Z4400,Z1095,Z1095⟩,⟨(R Z1999 u37 37),(R Z5306 u127 127),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2841,Z6713,Z2841,Z2841⟩,⟨Z3699,Z7395,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3763,(R (R Z7435 u77 77) u89 89),(R u1 Z42 1)⟩,⟨(R u21 Z1161 21),Z4462,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2050 48),(R Z5463 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),(R (R Z6771 u37 37) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z346,Z3927,(R (R (R Z7542 u37 37) u82 82) u101 101),Z346⟩,⟨Z1413,Z4666,Z1413,Z1413⟩,⟨Z2225,(R Z5816 u127 127),Z2225,Z2225⟩,⟨Z3115,(R (R Z6935 u77 77) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R Z563 u67 67),(R Z4118 u127 127),(R (R (R Z7709 u37 37) u89 89) u101 101),(R Z563 u67 67)⟩,⟨(R u32 Z1578 32),Z4904,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),Z6256,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,(R (R Z7071 u77 77) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z894,Z4270,Z7826,Z894⟩,⟨(R u100 Z1851 100),(R Z5164 u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R Z6537 u37 37) u101 101),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3522,(R (R Z7309 u82 82) u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3820,(R (R (R Z7462 u37 37) u77 77) u101 101),(R u1 Z205 1)⟩,⟨(R u32 Z1210 32),(R Z4511 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,(R Z5558 u127 127),Z2110,Z2110⟩,⟨Z2988,(R Z6809 u83 83),Z2988,Z2988⟩⟩,⟨⟨Z378,Z3994,(R (R Z7581 u83 83) u89 89),Z378⟩,⟨(R u96 Z1451 96),Z4699,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2241,Z5926,Z2241,Z2241⟩,⟨Z3175,(R Z6957 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z622,Z4160,Z7739,Z622⟩,⟨(R u32 Z1633 32),Z4979,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),(R Z6312 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,(R Z7100 u83 83),Z3393,Z3393⟩⟩,⟨⟨Z991,(R Z4310 u127 127),Z991,Z991⟩,⟨(R u100 Z1870 100),Z5217,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6603 u37 37) u101 101),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3613,(R Z7330 u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z275,Z3854,(R Z7488 u77 77),Z275⟩,⟨(R u96 Z1247 96),(R Z4551 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2162 u10 10),Z5661,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3029,(R (R Z6848 u37 37) u101 101),Z3029,Z3029⟩⟩,⟨⟨(R u74 Z489 74),Z4034,(R (R (R Z7606 u37 37) u83 83) u101 101),(R u74 Z489 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4724,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 (R u100 Z2286 100) 112),Z6032,(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3210,Z6999,Z3210,Z3210⟩⟩,⟨⟨Z695,Z4194,(R (R Z7771 u37 37) u101 101),Z695⟩,⟨(R u96 Z1652 96),Z5065,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6370 u37 37) u82 82) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3439,Z7136,Z3439,Z3439⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4363,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1970,Z5263,Z1970,Z1970⟩,⟨Z2796,Z6670,Z2796,Z2796⟩,⟨Z3647,(R (R Z7373 u37 37) u101 101),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z302,Z3874,(R (R Z7521 u82 82) u89 89),Z302⟩,⟨(R (R Z1355 u82 82) u89 89),Z4630,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2183,Z5733,Z2183,Z2183⟩,⟨Z3078,Z6870,Z3078,Z3078⟩⟩,⟨⟨Z522,Z4066,(R Z7688 u89 89),Z522⟩,⟨(R u96 Z1546 96),Z4768,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6120 u83 83),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3317,Z7022,Z3317,Z3317⟩⟩,⟨⟨Z768,Z4234,(R (R Z7804 u37 37) u101 101),Z768⟩,⟨(R (R Z1735 u36 36) u50 50),Z5110,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6436 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3489,Z7163,Z3489,Z3489⟩⟩,⟨⟨(R u21 Z1102 21),Z4410,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2013,(R Z5362 u127 127),Z2013,Z2013⟩,⟨Z2865,Z6724,Z2865,Z2865⟩,⟨Z3706,(R (R (R (R Z7403 u37 37) u77 77) u82 82) u101 101),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3719,(R (R Z7410 u77 77) u82 82),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z4419 u127 127),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2024 u101 101),(R Z5396 u127 127),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2879,(R Z6735 u83 83),Z2879,Z2879⟩⟩,⟨⟨(R Z321 u3 3),Z3879,(R Z7530 u82 82),(R Z321 u3 3)⟩,⟨Z1376,Z4639,Z1376,Z1376⟩,⟨Z2203,(R Z5746 u127 127),Z2203,Z2203⟩,⟨Z3092,Z6881,Z3092,Z3092⟩⟩,⟨⟨Z539,Z4080,(R Z7696 u89 89),Z539⟩,⟨(R u96 Z1557 96),Z4775,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z6148,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,Z7030,Z3322,Z3322⟩⟩,⟨⟨(R Z774 u77 77),Z4242,(R (R Z7809 u37 37) u101 101),(R Z774 u77 77)⟩,⟨Z1765,Z5133,Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R (R Z6501 u37 37) u89 89) u101 101),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,(R (R Z7294 u77 77) u83 83),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3771,(R (R Z7442 u77 77) u89 89),(R (R Z164 u3 3) u36 36)⟩,⟨Z1194,Z4478,Z1194,Z1194⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z5502 u127 127),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z2962,(R (R (R Z6785 u37 37) u77 77) u101 101),Z2962,Z2962⟩⟩,⟨⟨(R Z352 u67 67),Z3967,(R Z7549 u82 82),(R Z352 u67 67)⟩,⟨(R u32 Z1424 32),Z4674,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2230,(R Z5862 u127 127),Z2230,Z2230⟩,⟨Z3141,(R Z6941 u77 77),Z3141,Z3141⟩⟩,⟨⟨(R Z588 u10 10),Z4130,(R Z7716 u89 89),(R Z588 u10 10)⟩,⟨(R u96 Z1599 96),Z4916,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2399,Z6280,Z2399,Z2399⟩,⟨Z3355,(R Z7081 u77 77),Z3355,Z3355⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4286,Z7839,(R (R Z905 u17 17) u50 50)⟩,⟨(R u100 Z1857 100),Z5185,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6544,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3553,(R Z7316 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z247,Z3827,(R (R (R Z7467 u37 37) u77 77) u101 101),Z247⟩,⟨(R u32 Z1219 32),Z4530,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2133,(R Z5583 u127 127),Z2133,Z2133⟩,⟨(R Z2997 u114 114),(R Z6815 u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z392,Z4014,(R Z7588 u83 83),Z392⟩,⟨Z1466,(R Z4707 u127 127),Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z5951,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,(R Z6982 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z633,Z4171,(R (R Z7744 u37 37) u101 101),Z633⟩,⟨(R u32 Z1639 32),(R Z5028 u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2434 112),(R Z6324 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3422,(R Z7106 u83 83),Z3422,Z3422⟩⟩,⟨⟨Z999,Z4334,Z999,Z999⟩,⟨Z1944,Z5236,Z1944,Z1944⟩,⟨Z2774,(R (R Z6616 u37 37) u101 101),Z2774,Z2774⟩,⟨Z3618,(R Z7351 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z283,Z3860,(R (R Z7494 u82 82) u83 83),Z283⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4604,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2169 74),(R Z5697 u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3049 u115 115),(R (R Z6856 u37 37) u101 101),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z498 74),Z4043,(R (R (R Z7611 u37 37) u83 83) u101 101),(R u74 Z498 74)⟩,⟨Z1519,(R Z4732 u127 127),Z1519,Z1519⟩,⟨Z2314,(R (R Z6072 u37 37) u101 101),Z2314,Z2314⟩,⟨Z3234,Z7006,Z3234,Z3234⟩⟩,⟨⟨(R Z721 u77 77),Z4206,Z7778,(R Z721 u77 77)⟩,⟨(R u96 Z1657 96),Z5070,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),(R Z6384 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,(R (R Z7146 u37 37) u101 101),Z3452,Z3452⟩⟩,⟨⟨(R u21 Z1050 21),Z4378,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1975 u101 101),Z5280,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2823,Z6688,Z2823,Z2823⟩,⟨Z3675,Z7378,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3741,(R (R Z7416 u77 77) u83 83),(R u65 Z31 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4438,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2028,(R Z5417 u127 127),Z2028,Z2028⟩,⟨Z2891,(R (R Z6740 u37 37) u101 101),Z2891,Z2891⟩⟩,⟨⟨Z328,Z3883,(R Z7534 u82 82),Z328⟩,⟨Z1405,(R Z4646 u127 127),Z1405,Z1405⟩,⟨Z2209,(R Z5751 u127 127),Z2209,Z2209⟩,⟨Z3099,(R (R Z6893 u37 37) u101 101),Z3099,Z3099⟩⟩,⟨⟨Z545,Z4100,(R Z7701 u89 89),Z545⟩,⟨(R u96 Z1561 96),Z4802,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z6156,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3326,(R Z7057 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4250 u127 127),(R (R Z7813 u37 37) u101 101),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1796 100),Z5141,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2519 113),(R Z6516 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3505,(R Z7301 u77 77),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3794,(R Z7446 u77 77),(R u100 Z186 100)⟩,⟨(R Z1198 u85 85),Z4490,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z5508 u127 127),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z6798 u37 37) u82 82) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z357,Z3976,(R Z7557 u82 82),Z357⟩,⟨(R u32 Z1431 32),Z4686,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2234,(R Z5867 u127 127),Z2234,Z2234⟩,⟨(R Z3153 u127 127),(R (R Z6948 u82 82) u89 89),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u74 Z595 74),Z4142,(R Z7728 u89 89),(R u74 Z595 74)⟩,⟨(R u96 Z1604 96),Z4922,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),Z6288,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,(R Z7089 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z941,Z4295,Z7852,Z941⟩,⟨(R u100 Z1863 100),(R Z5192 u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R Z2731 u85 85) u101 101),Z6566,(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,⟨Z3560,(R (R Z7321 u83 83) u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z261,Z3831,(R Z7479 u77 77),Z261⟩,⟨(R u96 Z1235 96),Z4536,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2141,(R Z5597 u127 127),Z2141,Z2141⟩,⟨Z3006,(R Z6832 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z404,Z4023,(R Z7595 u83 83),Z404⟩,⟨(R u21 Z1480 21),Z4715,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R Z5998 u37 37) u101 101),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3191,(R Z6989 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R Z643 u9 9),Z4176,Z7748,(R Z643 u9 9)⟩,⟨(R u96 Z1645 96),Z5057,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2457 48),(R Z6344 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3428,(R Z7124 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z1014,Z4346,Z1014,Z1014⟩,⟨Z1950,Z5252,Z1950,Z1950⟩,⟨(R Z2781 u114 114),Z6632,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3633,Z7360,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z293,Z3864,(R (R Z7513 u82 82) u89 89),Z293⟩,⟨Z1312,Z4615,Z1312,Z1312⟩,⟨Z2176,(R Z5706 u127 127),Z2176,Z2176⟩,⟨Z3054,(R (R Z6860 u37 37) u101 101),Z3054,Z3054⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4050,(R Z7619 u83 83),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1523 32),Z4737,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z6090,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7011 u37 37) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z737,Z4212,(R (R Z7797 u37 37) u101 101),Z737⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5083,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2476 112),(R (R Z6408 u83 83) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3460,(R (R Z7150 u37 37) u101 101),Z3460,Z3460⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4392,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1996,Z5303,Z1996,Z1996⟩,⟨(R (R Z2838 u115 115) u127 127),Z6698,(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,⟨Z3684,Z7391,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3760,(R (R Z7421 u77 77) u83 83),(R u1 Z38 1)⟩,⟨(R u21 Z1151 21),Z4452,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2039 48),(R Z5453 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),(R Z6765 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z336,Z3915,(R (R (R Z7539 u37 37) u82 82) u101 101),Z336⟩,⟨(R (R Z1410 u83 83) u89 89),Z4656,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2219,(R Z5810 u127 127),Z2219,Z2219⟩,⟨Z3105,Z6922,Z3105,Z3105⟩⟩,⟨⟨(R Z559 u67 67),Z4110,(R (R (R Z7706 u37 37) u89 89) u101 101),(R Z559 u67 67)⟩,⟨(R u32 Z1575 32),(R Z4875 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R Z6237 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3333,Z7066,Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4259,Z7820,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 Z1847 100),Z5146,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2646,(R Z6528 u89 89),Z2646,Z2646⟩,⟨Z3517,(R Z7305 u77 77),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3800,(R Z7454 u77 77),(R u1 Z195 1)⟩,⟨(R u32 Z1203 32),Z4502,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5538,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2982,(R Z6804 u82 82),Z2982,Z2982⟩⟩,⟨⟨Z374,Z3986,(R (R Z7578 u83 83) u89 89),Z374⟩,⟨(R u96 Z1445 96),Z4694,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2238,(R Z5872 u127 127),Z2238,Z2238⟩,⟨(R Z3157 u127 127),(R Z6952 u82 82),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z616,Z4148,(R (R Z7733 u37 37) u101 101),Z616⟩,⟨(R u32 Z1629 32),Z4931,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R (R Z6296 u77 77) u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3385,(R (R Z7096 u83 83) u89 89),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4302,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1867 100),Z5203,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2750,Z6582,Z2750,Z2750⟩,⟨Z3572,(R Z7325 u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z267,Z3848,(R Z7484 u77 77),Z267⟩,⟨(R u96 Z1242 96),Z4546,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2159 u10 10),(R Z5652 u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6840 u37 37) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4030,(R Z7603 u83 83),(R u65 Z447 65)⟩,⟨Z1485,(R Z4720 u127 127),Z1485,Z1485⟩,⟨(R u112 Z2280 112),Z6012,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3206,Z6996,Z3206,Z3206⟩⟩,⟨⟨Z680,Z4184,Z7765,Z680⟩,⟨(R u96 Z1649 96),Z5061,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),(R (R Z6357 u82 82) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3434,Z7131,Z3434,Z3434⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4358,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1967,Z5260,Z1967,Z1967⟩,⟨(R Z2786 u114 114),Z6650,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3642,(R (R Z7370 u37 37) u101 101),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3870,(R (R Z7517 u82 82) u89 89),(R Z298 u66 66)⟩,⟨(R Z1333 u10 10),Z4624,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2180 74),Z5727,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3074,Z6864,Z3074,Z3074⟩⟩,⟨⟨Z512,Z4058,(R Z7628 u83 83),Z512⟩,⟨(R u32 Z1533 32),Z4757,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2344 u77 77),(R Z6115 u82 82),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7015 u37 37) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z748,Z4227,(R (R Z7801 u37 37) u101 101),Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5100,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2480 112),(R Z6425 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3465,Z7158,Z3465,Z3465⟩⟩,⟨⟨(R u21 Z1096 21),Z4402,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2001 u37 37),(R Z5309 u127 127),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2852,(R Z6717 u82 82),Z2852,Z2852⟩,⟨Z3701,Z7397,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3764,(R (R (R (R Z7436 u37 37) u77 77) u89 89) u101 101),(R u1 Z45 1)⟩,⟨(R u21 Z1164 21),Z4463,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2058 112),(R Z5480 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2942 u89 89),Z6773,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z347 u67 67),Z3931,(R (R (R Z7543 u37 37) u82 82) u101 101),(R Z347 u67 67)⟩,⟨(R u32 Z1414 32),Z4667,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,(R Z5837 u127 127),Z2226,Z2226⟩,⟨Z3121,(R Z6936 u77 77),Z3121,Z3121⟩⟩,⟨⟨(R Z564 u67 67),Z4122,(R (R (R Z7710 u37 37) u89 89) u101 101),(R Z564 u67 67)⟩,⟨(R u32 Z1579 32),Z4906,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),(R (R Z6261 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3341,(R (R (R Z7074 u37 37) u77 77) u101 101),Z3341,Z3341⟩⟩,⟨⟨Z895,Z4278,Z7828,Z895⟩,⟨(R u100 Z1852 100),Z5167,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2671 100),(R (R Z6538 u37 37) u101 101),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3524,(R Z7311 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3821,(R (R (R Z7463 u37 37) u77 77) u101 101),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1212 32),(R Z4512 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2122,Z5564,Z2122,Z2122⟩,⟨Z2991,(R (R (R Z6810 u37 37) u83 83) u101 101),Z2991,Z2991⟩⟩,⟨⟨Z379,Z3998,(R (R Z7582 u83 83) u89 89),Z379⟩,⟨(R u96 Z1452 96),Z4700,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z5930,Z2242,Z2242⟩,⟨Z3176,(R Z6958 u82 82),Z3176,Z3176⟩⟩,⟨⟨Z626,Z4162,Z7740,Z626⟩,⟨(R u32 Z1634 32),Z4985,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z6317 u37 37) u77 77) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,(R Z7101 u83 83),Z3394,Z3394⟩⟩,⟨⟨Z992,Z4314,Z992,Z992⟩,⟨Z1924,(R Z5221 u127 127),Z1924,Z1924⟩,⟨Z2763,(R (R Z6604 u37 37) u101 101),Z2763,Z2763⟩,⟨Z3614,(R Z7344 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z276,Z3855,(R (R (R Z7490 u82 82) u83 83) u89 89),Z276⟩,⟨Z1255,Z4590,Z1255,Z1255⟩,⟨Z2164,(R Z5662 u127 127),Z2164,Z2164⟩,⟨Z3035,Z6850,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z491 74),Z4035,(R (R (R Z7607 u37 37) u83 83) u101 101),(R u74 Z491 74)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z4726 u127 127),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2287 112),Z6040,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3222,Z7000,Z3222,Z3222⟩⟩,⟨⟨(R Z697 u10 10),Z4195,(R (R Z7772 u37 37) u101 101),(R Z697 u10 10)⟩,⟨(R u96 Z1653 96),Z5066,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),(R (R (R Z6372 u37 37) u82 82) u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3445,(R (R Z7137 u37 37) u101 101),Z3445,Z3445⟩⟩,⟨⟨(R Z1040 u83 83),(R Z4366 u127 127),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R Z1971 u101 101),Z5264,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2797,Z6672,Z2797,Z2797⟩,⟨Z3649,(R (R Z7374 u37 37) u101 101),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z308,Z3875,(R Z7522 u82 82),Z308⟩,⟨Z1360,Z4632,Z1360,Z1360⟩,⟨Z2189,Z5738,Z2189,Z2189⟩,⟨Z3080,Z6871,Z3080,Z3080⟩⟩,⟨⟨Z531,Z4068,(R (R (R Z7689 u37 37) u89 89) u101 101),Z531⟩,⟨(R u96 Z1547 96),Z4769,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2348,Z6132,Z2348,Z2348⟩,⟨Z3318,Z7024,Z3318,Z3318⟩⟩,⟨⟨Z770,Z4235,(R (R Z7805 u37 37) u101 101),Z770⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z5114 u127 127),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u112 Z2484 112),(R Z6441 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3491,Z7166,Z3491,Z3491⟩⟩,⟨⟨(R u21 Z1105 21),Z4411,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2020,Z5368,Z2020,Z2020⟩,⟨Z2866,Z6726,Z2866,Z2866⟩,⟨Z3707,(R (R Z7404 u77 77) u82 82),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38716 ok38716)
