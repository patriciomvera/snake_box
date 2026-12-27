import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s27260 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 918834390481076278) (lf 141841429446666) (lf 141841429446666)) (node (lf 3825655861) (lf 3355738145) (lf 3825655861) (lf 3825655861)) (node (lf 663585) (lf 135247849472020) (lf 663585) (lf 663585)) (node (lf 3162407) (lf 1098987168514752562) (lf 3162407) (lf 3162407))) (node (node (lf 82209907429036952849072140) (lf 8043555114444149587984) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292335) (lf 74771354386440) (lf 12819292335) (lf 12819292335)) (node (lf 69826438324271) (lf 1098960780235669526) (lf 69826438324271) (lf 69826438324271)) (lf 3408215)) (node (node (lf 85837127663781805736230924) (lf 7379535384781250838556) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1679437) (lf 1107962482066227212) (lf 1679437) (lf 1679437)) (node (lf 136905775554793) (lf 129749620244516) (lf 136905775554793) (lf 136905775554793)) (lf 3539327)) (node (node (lf 1071961176731410574) (lf 8043744281021662281772) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232641470487) (lf 1107963581578231822) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153061708850118846) (lf 13288128562) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 837761900606865448))) (node (node (node (lf 1188989886728962057) (lf 1135009371618508858) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16711622837) (lf 135247849472033) (lf 16711622837) (lf 16711622837)) (node (lf 1908841) (lf 129749620506644) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 1044943972181000260) (lf 3277107) (lf 3277107))) (node (node (lf 1946361877) (lf 7379454317788934766616) (lf 1946361877) (lf 1946361877)) (node (lf 1564849) (lf 1107960283042988040) (lf 1564849) (lf 1564849)) (node (lf 132507057856721) (lf 84667898560538) (lf 132507057856721) (lf 132507057856721)) (lf 3162467)) (node (node (lf 270353) (lf 7896017203845363302440) (lf 270353) (lf 270353)) (node (lf 1062963875027697804) (lf 137448349712396) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69827377979483) (lf 1126010965704917028) (lf 69827377979483) (lf 69827377979483)) (lf 963877532305375248)) (node (node (lf 16174686383) (lf 9297996781644673400884) (lf 16174686383) (lf 16174686383)) (node (lf 135254360244374) (lf 1044917583901540372) (lf 135254360244374) (lf 135254360244374)) (node (lf 3285391) (lf 16509747268) (lf 3285391) (lf 3285391)) (lf 878300894926897196))) (node (node (node (lf 9814001127880497659915) (lf 1144026466477916236) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 137451705696443) (lf 9076428662987640897544) (lf 137451705696443) (lf 137451705696443)) (node (lf 1117024664621449384) (lf 82466727821334) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3473729) (lf 909835981883523142) (lf 3473729) (lf 3473729))) (node (node (lf 13745439023113) (lf 7896017195049270280216) (lf 13745439023113) (lf 13745439023113)) (node (lf 1468220762355195970) (lf 1107960283043086344) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 139104933028069) (lf 135250265948186) (lf 139104933028069) (lf 139104933028069)) (lf 3408241)) (node (node (lf 26940786663433) (lf 9371909852132142661672) (lf 26940786663433) (lf 26940786663433)) (node (lf 130855441318030) (lf 7305586271203111387150) (lf 130855441318030) (lf 130855441318030)) (node (lf 1135045111048782010) (lf 13556596774) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 878301993096364056)) (node (node (lf 64324987412517) (lf 9371846809433940754486) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564270233) (lf 127550328438804) (lf 14564270233) (lf 14564270233)) (node (lf 3211535) (lf 137452510462026) (lf 3211535) (lf 3211535)) (lf 810743601377476654))) (node (node (node (lf 918820095555379332) (lf 6198790635077291409424) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12685107357) (lf 675614713446580232) (lf 12685107357) (lf 12685107357)) (node (lf 62129722466349) (lf 127553416003606) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162443) (lf 1099005860212703314) (lf 3162443) (lf 3162443))) (node (node (lf 50031738724379) (lf 6641602571436743295004) (lf 50031738724379) (lf 50031738724379)) (node (lf 119310502125705) (lf 693631310173995020) (lf 119310502125705) (lf 119310502125705)) (node (lf 140204444672243) (lf 135247849373732) (lf 140204444672243) (lf 140204444672243)) (lf 3506553)) (node (node (lf 33538124849165) (lf 7379517379178834346028) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399313) (lf 135249460641806) (lf 14027399313) (lf 14027399313)) (node (lf 2089087) (lf 108857154650150) (lf 2089087) (lf 2089087)) (lf 810737553593761820)) (node (node (lf 34638307680279) (lf 74775447896072) (lf 34638307680279) (lf 34638307680279)) (node (lf 16779010202) (lf 13288128532) (lf 16779010202) (lf 16779010202)) (node (lf 3490073) (lf 134156391448686) (lf 3490073) (lf 3490073)) (lf 878301994975412276)))) (node (node (node (node (lf 1335443) (lf 1080963977066709046) (lf 1335443) (lf 1335443)) (node (lf 3825639465) (lf 311329) (lf 3825639465) (lf 3825639465)) (node (lf 194620672196642) (lf 130849266237460) (lf 194620672196642) (lf 194620672196642)) (node (lf 3309863) (lf 127550328815666) (lf 3309863) (lf 3309863))) (node (node (lf 114908697059469) (lf 7379508356586416799760) (lf 114908697059469) (lf 114908697059469)) (node (lf 17114325167) (lf 1044909887320260616) (lf 17114325167) (lf 17114325167)) (node (lf 17114718383) (lf 8560181045397803286550) (lf 17114718383) (lf 17114718383)) (lf 3391835)) (node (node (lf 103364630364300) (lf 8043699236229295472668) (lf 103364630364300) (lf 103364630364300)) (node (lf 59928551710733) (lf 1062926485121449996) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905775456441) (lf 108856349327396) (lf 136905775456441) (lf 136905775456441)) (lf 756694357259911184)) (node (node (lf 3288719401) (lf 7379508373079091216430) (lf 3288719401) (lf 3288719401)) (node (lf 65427317907527) (lf 9076842997451894620174) (lf 65427317907527) (lf 65427317907527)) (node (lf 1056881) (lf 15838576690) (lf 1056881) (lf 1056881)) (lf 918826693899681832))) (node (node (node (lf 110512261243017) (lf 963880282359513160) (lf 110512261243017) (lf 110512261243017)) (node (lf 9150418326558640242840) (lf 135247849619489) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 66527500509225) (lf 1071984262045827092) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424565) (lf 129749620506692) (lf 3424565) (lf 3424565))) (node (node (lf 47832447000599) (lf 6641602569237720039448) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515697) (lf 111059801817096) (lf 1515697) (lf 1515697)) (node (lf 9445818464107209818288) (lf 84667898576922) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3309923)) (node (node (lf 29140078370853) (lf 7379517376979811090472) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027415695) (lf 1125976880844406796) (lf 14027415695) (lf 14027415695)) (node (lf 69827243499579) (lf 134148203888676) (lf 69827243499579) (lf 69827243499579)) (lf 1116982327450206224)) (node (node (lf 11879653521) (lf 7896125296833490157620) (lf 11879653521) (lf 11879653521)) (node (lf 8120901719) (lf 1125982378402168852) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935)) (lf 900814494413422636))) (node (node (node (lf 24740957921293) (lf 1135024764781297750) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124085) (lf 74769340989448) (lf 4094124085) (lf 4094124085)) (node (lf 7449976939) (lf 1098960780235407382) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 1098987168514850886) (lf 3178821) (lf 3178821))) (node (node (lf 84628054252200188107210760) (lf 7527091320773662916632) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14430052551) (lf 1071931485487398920) (lf 14430052551) (lf 14430052551)) (node (lf 1135043461982863540) (lf 891797393312874522) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3506545)) (node (node (lf 57727112241161) (lf 7379481350381815316524) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448785) (lf 9529753614) (lf 5436448785) (lf 5436448785)) (node (lf 114852675792889672658288700) (lf 15972810790) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 900827138058944536)) (node (node (lf 93089501971846011145191444) (lf 9371909859828724056118) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 67626206978131) (lf 311316) (lf 67626206978131) (lf 67626206978131)) (node (lf 3440913) (lf 16375513170) (lf 3440913) (lf 3440913)) (lf 900815593925050414))) (node (node (node (lf 1171471) (lf 6715299469142098378768) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 7305586267904576503816) (lf 16980091061) (lf 16980091061)) (node (lf 139104396091621) (lf 82467935895574) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391821) (lf 1108019656671526994) (lf 3391821) (lf 3391821))) (node (node (lf 1270064576834265098) (lf 7527046286976412385308) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1044953874766045382) (lf 76969169551372) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 140204444672183) (lf 13556596772) (lf 140204444672183) (lf 140204444672183)) (lf 3277179)) (node (node (lf 130304812884109) (lf 7379535393577343860780) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973368901) (lf 1071934784022134798) (lf 5973368901) (lf 5973368901)) (node (lf 69826975227967) (lf 1071967769371164710) (lf 69826975227967) (lf 69826975227967)) (lf 918823944650850332)) (node (node (lf 65425170161703) (lf 76974471151628) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241869901) (lf 15838576660) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 137455329034356) (lf 3375389) (lf 3375389)) (lf 918833290969448500)))) (node (node (node (node (lf 9396355205) (lf 900822190994817082) (lf 9396355205) (lf 9396355205)) (node (lf 8120639529) (lf 1056836) (lf 8120639529) (lf 8120639529)) (node (lf 1990851) (lf 108857154650132) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 135247849734194) (lf 3457325) (lf 3457325))) (node (node (lf 114908697043081) (lf 9371846788543219826704) (lf 114908697043081) (lf 114908697043081)) (node (lf 499769) (lf 9127116808) (lf 499769) (lf 499769)) (node (lf 111225898279995991999184976) (lf 1044917583902031894) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3318163)) (node (node (lf 12819062927) (lf 6715389554328785485864) (lf 12819062927) (lf 12819062927)) (node (lf 100344827939109294114947084) (lf 108861046964236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905641107641) (lf 129749620391972) (lf 136905641107641) (lf 136905641107641)) (lf 878297594512916496)) (node (node (lf 3288702993) (lf 8043699246124900122670) (lf 3288702993) (lf 3288702993)) (node (lf 135804250415303) (lf 693636807732150292) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105585) (lf 16778215474) (lf 2105585) (lf 2105585)) (lf 981877088682983464))) (node (node (node (lf 900812294652502148) (lf 1117002669690388552) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34638576115739) (lf 1108019656671526945) (lf 34638576115739) (lf 34638576115739)) (node (lf 1621361843598065704) (lf 1071986461069115412) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391803) (lf 1071984262045827140) (lf 3391803) (lf 3391803))) (node (node (lf 100615582834835) (lf 7895981166252251250712) (lf 100615582834835) (lf 100615582834835)) (node (lf 581699) (lf 130851011411976) (lf 581699) (lf 581699)) (node (lf 16846332147) (lf 10335322138) (lf 16846332147) (lf 16846332147)) (lf 3309929)) (node (node (lf 30239724216359) (lf 7527172394363048755240) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040681671) (lf 78067875872782) (lf 16040681671) (lf 16040681671)) (node (lf 140204713140467) (lf 1071984262045827108) (lf 140204713140467) (lf 140204713140467)) (lf 756694357796782104)) (node (node (lf 32439284441139) (lf 9371927873127721943092) (lf 32439284441139) (lf 32439284441139)) (node (lf 729113) (lf 1044919782924828692) (lf 729113) (lf 729113)) (node (lf 3547567) (lf 135253218738246) (lf 3547567) (lf 3547567)) (lf 963864889196724268))) (node (node (node (lf 9887797121271134789642) (lf 1117012565295038554) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 4094074925) (lf 891787497707831304) (lf 4094074925) (lf 4094074925)) (node (lf 7449960523) (lf 891795194289373206) (lf 7449960523) (lf 7449960523)) (node (lf 3162439) (lf 9224471024023693590598) (lf 3162439) (lf 3162439))) (node (node (lf 119309428007063) (lf 7527109335172172431384) (lf 119309428007063) (lf 119309428007063)) (node (lf 57729259987013) (lf 1062924286098554888) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023543) (lf 1107970178647883802) (lf 2023543) (lf 2023543)) (lf 3277175)) (node (node (lf 128105521160329) (lf 7379508371979579588652) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712333) (lf 9530015758) (lf 1712333) (lf 1712333)) (node (lf 139105067245757) (lf 111055640870950) (lf 139105067245757) (lf 139105067245757)) (lf 1080953530968047640)) (node (node (lf 134153036562613) (lf 7896125300132025040954) (lf 134153036562613) (lf 134153036562613)) (node (lf 50033349713947) (lf 127550328455188) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 130857453863016) (lf 3211543) (lf 3211543)) (lf 981880387217866798))) (node (node (node (lf 1187983) (lf 7379454313390888255504) (lf 1187983) (lf 1187983)) (node (lf 4228341815) (lf 84671522357256) (lf 4228341815) (lf 4228341815)) (node (lf 139104127393965) (lf 1098960780235522070) (lf 139104127393965) (lf 139104127393965)) (lf 3195219)) (node (node (lf 120409073885339) (lf 7379508363183486566428) (lf 120409073885339) (lf 120409073885339)) (node (lf 58829040082955) (lf 7305586270103599759372) (lf 58829040082955) (lf 58829040082955)) (node (lf 1144050661371822262) (lf 15972810788) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3473789)) (node (node (lf 129754989961356) (lf 9371783753541599313964) (lf 129754989961356) (lf 129754989961356)) (node (lf 7852417045) (lf 1044913185855406094) (lf 7852417045) (lf 7852417045)) (node (lf 115457138711701987074490430) (lf 135247849734182) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1134996726765027356)) (node (node (lf 135802102669463) (lf 1056788) (lf 135802102669463) (lf 135802102669463)) (node (lf 761885) (lf 16778215444) (lf 761885) (lf 761885)) (node (lf 3490077) (lf 5503483954) (lf 3490077) (lf 3490077)) (lf 981883685752750132)))) (node (node (node (node (lf 40134926016521) (lf 981886984287633466) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416639129) (lf 671777) (lf 12416639129) (lf 12416639129)) (node (lf 15906709733) (lf 111056177938452) (lf 15906709733) (lf 15906709733)) (node (lf 3408175) (lf 1099008059235991602) (lf 3408175) (lf 3408175))) (node (node (lf 936845489248239752) (lf 9371648634557661675544) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1056825) (lf 909801896485896200) (lf 1056825) (lf 1056825)) (node (lf 111225898279994892218925104) (lf 9076897045045469675542) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3473761)) (node (node (lf 12751945870) (lf 7527055300772736909352) (lf 12751945870) (lf 12751945870)) (node (lf 130305886871693) (lf 129751768203276) (lf 130305886871693) (lf 130305886871693)) (node (lf 9445854497302812229816) (lf 1044943972181000228) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 900809545336029200)) (node (node (lf 7583703057) (lf 7527091336166825705524) (lf 7583703057) (lf 7583703057)) (node (lf 135254427492550) (lf 82466727706644) (lf 135254427492550) (lf 135254427492550)) (node (lf 3219847) (lf 15570108484) (lf 3219847) (lf 3219847)) (lf 1144006675268616232))) (node (node (node (lf 5033271307) (lf 981896879892283468) (lf 5033271307) (lf 5033271307)) (node (lf 11585104751533025091610) (lf 76974940848136) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 136905372803241) (lf 1126034055449444372) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 1099008059235991620) (lf 3350935) (lf 3350935))) (node (node (lf 118209782161559) (lf 6715425574329711493144) (lf 118209782161559) (lf 118209782161559)) (node (lf 1663171) (lf 74771354501128) (lf 1663171) (lf 1663171)) (node (lf 68727597867061) (lf 127553684439066) (lf 68727597867061) (lf 68727597867061)) (lf 3244397)) (node (node (lf 1384489) (lf 7896125290236420390952) (lf 1384489) (lf 1384489)) (node (lf 130855844004038) (lf 78070828662798) (lf 130855844004038) (lf 130855844004038)) (node (lf 139105067229371) (lf 1126035154961088548) (lf 139105067229371) (lf 139105067229371)) (lf 783715955561054232)) (node (node (lf 1482805) (lf 8043618185729653817398) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 3355738132) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 129755928952906) (lf 3326217) (lf 3326217)) (lf 1080958479508570156))) (node (node (node (lf 112710479093893) (lf 1135039058432458864) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389107757) (lf 1071931485487005704) (lf 8389107757) (lf 8389107757)) (node (lf 62129722712141) (lf 10066739222) (lf 62129722712141) (lf 62129722712141)) (node (lf 3342663) (lf 1107996566927065162) (lf 3342663) (lf 3342663))) (node (node (lf 118759605084310) (lf 7896107267041817853976) (lf 118759605084310) (lf 118759605084310)) (node (lf 57729259970569) (lf 9003056017858387312648) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826975031351) (lf 3355754532) (lf 69826975031351) (lf 69826975031351)) (lf 3408249)) (node (node (lf 127555698237576) (lf 8855247897879028072492) (lf 127555698237576) (lf 127555698237576)) (node (lf 14027432137) (lf 127552879132686) (lf 14027432137) (lf 14027432137)) (node (lf 9445872513900345131196) (lf 129749620391974) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 756694358065217564)) (node (node (lf 31339772796967) (lf 9371927876426256826426) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 135247849373716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375385) (lf 130857722298476) (lf 3375385) (lf 3375385)) (lf 1116988376039227438))) (node (node (node (lf 9346855575561) (lf 6641602564839673528336) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341879) (lf 9224065665972369047560) (lf 8523341879) (lf 8523341879)) (node (lf 1135037413527748780) (lf 909809593067536406) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3342675)) (node (node (lf 85835946946058649289785356) (lf 6863008536317934354460) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291233316286277107722) (lf 9395535884) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 113643749955258445950943320) (lf 4563812388) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3383707)) (node (node (lf 91277957943850287122137102) (lf 9371846803936382615596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 9076689875064563744782) (lf 1761367) (lf 1761367)) (node (lf 140204310388927) (lf 1099009158747635750) (lf 140204310388927) (lf 140204310388927)) (lf 810740302842593320)) (node (node (lf 1107989974287310998) (lf 134148203487252) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6376087639) (lf 5503336468) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 134148203774002) (lf 3227941) (lf 3227941)) (lf 1144013272338382900))))) (node (node (node (node (node (lf 1204357) (lf 963870386754863158) (lf 1204357) (lf 1204357)) (node (lf 3825655849) (lf 8657453092) (lf 3825655849) (lf 3825655849)) (node (lf 106390194915959185433296928) (lf 108856349327380) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211559) (lf 1107994367903711282) (lf 3211559) (lf 3211559))) (node (node (lf 82209907429036952849072136) (lf 7379481334988652527632) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564855) (lf 891787497707962376) (lf 1564855) (lf 1564855)) (node (lf 1648379043718709294) (lf 1107967979624628246) (lf 1648379043718709294) (lf 1648379043718709294)) (lf 3424599)) (node (node (lf 103914386186381) (lf 9297996768450533867548) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535388921925) (lf 9395552268) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905775554777) (lf 134148203626532) (lf 136905775554777) (lf 136905775554777)) (lf 734170311808974864)) (node (node (lf 130854635823246) (lf 9371909854331165917228) (lf 130854635823246) (lf 130854635823246)) (node (lf 65426781003847) (lf 8707908115977032499214) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056895) (lf 13556596786) (lf 1056895) (lf 1056895)) (lf 878304193193394216))) (node (node (node (lf 92919001391241) (lf 1144016570873266234) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524441) (lf 5503483937) (lf 12416524441) (lf 12416524441)) (node (lf 66528037642313) (lf 130849266352148) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 1098987168514752580) (lf 3309875) (lf 3309875))) (node (node (lf 3556974613) (lf 7527028270378879615000) (lf 3556974613) (lf 3556974613)) (node (lf 1548473) (lf 9127215112) (lf 1548473) (lf 1548473)) (node (lf 132507057856689) (lf 1125984577425539098) (lf 132507057856689) (lf 132507057856689)) (lf 3195235)) (node (node (lf 303139) (lf 8043591156435308150824) (lf 303139) (lf 303139)) (node (lf 129756332400780) (lf 1098955282677383180) (lf 129756332400780) (lf 129756332400780)) (node (lf 69827377979451) (lf 127550328815652) (lf 69827377979451) (lf 69827377979451)) (lf 981874338628845584)) (node (node (lf 11879686313) (lf 9371783757939645825076) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 1062931982679457812) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 16778215492) (lf 3293443) (lf 3293443)) (lf 819749701120606252))) (node (node (node (lf 1155085) (lf 981902377450422358) (lf 1155085) (lf 1155085)) (node (lf 137451571470490) (lf 78074452492296) (lf 137451571470490) (lf 137451571470490)) (node (lf 1080992018976014504) (lf 891795194289356822) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3506497) (lf 9002920943954426413126) (lf 3506497) (lf 3506497))) (node (node (lf 84626873552489231146975240) (lf 9371756720948718764056) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 179225227747394) (lf 74772294172680) (lf 179225227747394) (lf 179225227747394)) (node (lf 139104933028021) (lf 137449289236506) (lf 139104933028021) (lf 139104933028021)) (lf 3441009)) (node (node (lf 57727649128487) (lf 9371927866530652176424) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 675618014934253582) (lf 1712209) (lf 1712209)) (node (lf 1144052310303523002) (lf 671782) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 837759151089598488)) (node (node (lf 64324987412501) (lf 7896125297933001785398) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711884953) (lf 129749620129812) (lf 16711884953) (lf 16711884953)) (node (lf 3244303) (lf 15570108498) (lf 3244303) (lf 3244303)) (lf 878300895061114926))) (node (node (node (lf 918828891648401540) (lf 6346364587667236257808) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16980091067) (lf 82472499068936) (lf 16980091067) (lf 16980091067)) (node (lf 68726792233005) (lf 134150485868566) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195211) (lf 1108013059601662034) (lf 3195211) (lf 3195211))) (node (node (lf 50031738707979) (lf 6715389547731715719196) (lf 50031738707979) (lf 50031738707979)) (node (lf 128106595147913) (lf 76968230027276) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905775538391) (lf 409636) (lf 136905775538391) (lf 136905775538391)) (lf 3539321)) (node (node (lf 59926403915789) (lf 7527091331768779194412) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948497) (lf 137448483930126) (lf 16174948497) (lf 16174948497)) (node (lf 69827243729007) (lf 1098987168514752550) (lf 69827243729007) (lf 69827243729007)) (lf 819744752848519196)) (node (node (lf 30239992635415) (lf 74769341095944) (lf 30239992635415) (lf 30239992635415)) (node (lf 137453651968154) (lf 13556596756) (lf 137453651968154) (lf 137453651968154)) (node (lf 3522841) (lf 135255903092846) (lf 3522841) (lf 3522841)) (lf 837768497676632116)))) (node (node (node (node (lf 1597587) (lf 1116992774085738550) (lf 1597587) (lf 1597587)) (node (lf 3825639449) (lf 1056806) (lf 3825639449) (lf 3825639449)) (node (lf 1990885) (lf 134148203773972) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 129749620506674) (lf 3326247) (lf 3326247))) (node (node (lf 114908697059465) (lf 7379517363785671557136) (lf 114908697059465) (lf 114908697059465)) (node (lf 2089151) (lf 1062924286098178056) (lf 2089151) (lf 2089151)) (node (lf 139654084812974) (lf 9002902903167637831702) (lf 139654084812974) (lf 139654084812974)) (lf 3440987)) (node (node (lf 12617752716) (lf 9298077833243826683932) (lf 12617752716) (lf 12617752716)) (node (lf 59928551661581) (lf 1107962482066243596) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905775325369) (lf 111055641018404) (lf 136905775325369) (lf 136905775325369)) (lf 878294295977984016)) (node (node (lf 3288719377) (lf 7527082325669036064814) (lf 3288719377) (lf 3288719377)) (node (lf 65426780905495) (lf 8781713106670514438158) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105599) (lf 15972810802) (lf 2105599) (lf 2105599)) (lf 918841537642201128))) (node (node (node (lf 756688309946753156) (lf 963880284506996808) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1531963) (lf 134148203888673) (lf 1531963) (lf 1531963)) (node (lf 1621361844068098120) (lf 1099005860212703252) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359031) (lf 130849266352196) (lf 3359031) (lf 3359031))) (node (node (lf 152835740336151) (lf 6715389545532692463640) (lf 152835740336151) (lf 152835740336151)) (node (lf 2105529) (lf 9127477256) (lf 2105529) (lf 2105529)) (node (lf 9445818464106941382832) (lf 1071941381091803162) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3342691)) (node (node (lf 1315075283132653602) (lf 7527091329569755938856) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 16040730823) (lf 1062926485121810444) (lf 16040730823) (lf 16040730823)) (node (lf 67627146502203) (lf 135247849734180) (lf 67627146502203) (lf 67627146502203)) (lf 1134996725959720976)) (node (node (lf 16174686377) (lf 9371864822732938641460) (lf 16174686377) (lf 16174686377)) (node (lf 5973401625) (lf 10334978068) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 129755660517446) (lf 3449251) (lf 3449251)) (lf 900827139401121836))) (node (node (node (lf 42333143965709) (lf 1144031964036055126) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124077) (lf 9126969352) (lf 4094124077) (lf 4094124077)) (node (lf 8255283307) (lf 1107967979624366102) (lf 8255283307) (lf 8255283307)) (node (lf 3195205) (lf 1107994367903809606) (lf 3195205) (lf 3195205))) (node (node (lf 84628054252200188107194376) (lf 7896026202248525037592) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117661167575234) (lf 8560181037701221892104) (lf 117661167575234) (lf 117661167575234)) (node (lf 1117027414004498612) (lf 909811792090791962) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3539313)) (node (node (lf 57727112224777) (lf 7527055302971760164908) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965257) (lf 9529769998) (lf 7583965257) (lf 7583965257)) (node (lf 114852675792889672121417788) (lf 16375513126) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 918823944382414872)) (node (node (lf 93091568025198314593337364) (lf 9371927874227233570870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232909905995) (lf 3355754516) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457297) (lf 16509747282) (lf 3457297) (lf 3457297)) (lf 918829992434565166))) (node (node (node (lf 25839664226315) (lf 7379382255796850196496) (lf 25839664226315) (lf 25839664226315)) (node (lf 12684992669) (lf 8559964864919107715080) (lf 12684992669) (lf 12684992669)) (node (lf 139104396091597) (lf 891795194289471510) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457357) (lf 1126035154961088594) (lf 3457357) (lf 3457357))) (node (node (lf 12550643867) (lf 7895981168451274506268) (lf 12550643867) (lf 12550643867)) (node (lf 1044949476249747592) (lf 76970377510924) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905775308983) (lf 671780) (lf 136905775308983) (lf 136905775308983)) (lf 3342715)) (node (node (lf 103365905588364) (lf 7527109346167288709164) (lf 103365905588364) (lf 103365905588364)) (node (lf 6241804357) (lf 1098956382189010958) (lf 6241804357) (lf 6241804357)) (node (lf 115457138711704186634747966) (lf 1098989367538040870) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 963859940924637212)) (node (node (lf 65424633159703) (lf 9395511308) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869853) (lf 15972810772) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 137455463252086) (lf 3391773) (lf 3391773)) (lf 918841538447507508)))) (node (node (node (node (lf 1122313) (lf 900827140340645946) (lf 1122313) (lf 1122313)) (node (lf 8120639513) (lf 2105412) (lf 8120639513) (lf 8120639513)) (node (lf 1990819) (lf 1044943972181000212) (lf 1990819) (lf 1990819)) (node (lf 3506477) (lf 1099005860212703282) (lf 3506477) (lf 3506477))) (node (node (lf 936828446616682632) (lf 7379400274593406222360) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 499761) (lf 74770146443272) (lf 499761) (lf 499761)) (node (lf 111225898279995991999184944) (lf 1098960780235784214) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3375457)) (node (node (lf 12819030159) (lf 7379472340983537303592) (lf 12819030159) (lf 12819030159)) (node (lf 100344827939109294114897932) (lf 111060070252556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835801273) (lf 130849266237476) (lf 136904835801273) (lf 136904835801273)) (lf 810737552788455440)) (node (node (lf 7583703085) (lf 9372026949020989390894) (lf 7583703085) (lf 7583703085)) (node (lf 119311441649815) (lf 82465788182548) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 13288128580) (lf 3162371) (lf 3162371)) (lf 1080956280485314600))) (node (node (node (lf 900812294652559497) (lf 1135017068199903304) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 67623924949019) (lf 630578715964833800) (lf 67623924949019) (lf 67623924949019)) (node (lf 136905372803301) (lf 1099008059235991572) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473723) (lf 1099005860212703300) (lf 3473723) (lf 3473723))) (node (node (lf 118207768879251) (lf 6715398552731947221016) (lf 118207768879251) (lf 118207768879251)) (node (lf 614467) (lf 134149546344456) (lf 614467) (lf 614467)) (node (lf 16846348531) (lf 108861986488346) (lf 16846348531) (lf 16846348531)) (lf 3342697)) (node (node (lf 1324083581899038754) (lf 7896107275837910876200) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 13624729743) (lf 9529622542) (lf 13624729743) (lf 13624729743)) (node (lf 140204713140443) (lf 1099005860212703268) (lf 140204713140443) (lf 140204713140443)) (lf 878294296514854936)) (node (node (lf 1378131176279400482) (lf 7379535399074901999670) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 8120901705) (lf 1062934181702746132) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 137452242026566) (lf 3178761) (lf 3178761)) (lf 963877534184423468))) (node (node (node (lf 112709673787525) (lf 1135026963804553306) (lf 112709673787525) (lf 112709673787525)) (node (lf 4094074909) (lf 74772293779464) (lf 4094074909) (lf 4094074909)) (node (lf 8255266891) (lf 82468875321366) (lf 8255266891) (lf 8255266891)) (node (lf 3211591) (lf 9224480031222948347974) (lf 3211591) (lf 3211591))) (node (node (lf 119309428007049) (lf 7896044216647034552344) (lf 119309428007049) (lf 119309428007049)) (node (lf 40136939708425) (lf 1071931485487513608) (lf 40136939708425) (lf 40136939708425)) (node (lf 69827109511255) (lf 9076689881661633511450) (lf 69827109511255) (lf 69827109511255)) (lf 3309943)) (node (node (lf 101166882300040) (lf 7527082324569524437036) (lf 101166882300040) (lf 101166882300040)) (node (lf 1712329) (lf 108861181181966) (lf 1712329) (lf 1712329)) (node (lf 139105067180221) (lf 127550328553510) (lf 139105067180221) (lf 139105067180221)) (lf 1116982327987077144)) (node (node (lf 16376070325) (lf 9371864826031473524794) (lf 16376070325) (lf 16376070325)) (node (lf 67626072694811) (lf 129749620146196) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277079) (lf 134155988795496) (lf 3277079) (lf 3277079)) (lf 981891932828155950))) (node (node (node (lf 11745239183) (lf 7527028265980833103888) (lf 11745239183) (lf 11745239183)) (node (lf 4228341807) (lf 7453178234893030866952) (lf 4228341807) (lf 4228341807)) (node (lf 1135039063399366860) (lf 1107967979624480790) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3227987)) (node (node (lf 14698373275) (lf 7527082315773431414812) (lf 14698373275) (lf 14698373275)) (node (lf 58829979607051) (lf 675616915422625804) (lf 58829979607051) (lf 58829979607051)) (node (lf 1117028513516011702) (lf 16375513124) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3506557)) (node (node (lf 1433647) (lf 7527172396562072010796) (lf 1433647) (lf 1433647)) (node (lf 7852302357) (lf 1062927584633323534) (lf 7852302357) (lf 7852302357)) (node (lf 140204578889967) (lf 137447141425190) (lf 140204578889967) (lf 140204578889967)) (lf 774711505823563816)) (node (node (lf 135802505322647) (lf 4563673108) (lf 135802505322647) (lf 135802505322647)) (node (lf 8389369933) (lf 4563812372) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 127550328700978) (lf 3522845) (lf 3522845)) (lf 1080962877555081268)))) (node (node (node (node (lf 40134926082057) (lf 981891933633462330) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622839) (lf 1056850) (lf 16711622839) (lf 16711622839)) (node (lf 16443580645) (lf 1071967769371164692) (lf 16443580645) (lf 16443580645)) (node (lf 3506479) (lf 1108019656671526962) (lf 3506479) (lf 3506479))) (node (node (lf 10403111059) (lf 6346436649659320827928) (lf 10403111059) (lf 10403111059)) (node (lf 96718788214909369626001440) (lf 74772293926920) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 132507192107241) (lf 9224480004834669281302) (lf 132507192107241) (lf 132507192107241)) (lf 3490145)) (node (node (lf 12751913102) (lf 6715425583125804515368) (lf 12751913102) (lf 12751913102)) (node (lf 130306155323533) (lf 130851279847436) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445854497302006923448) (lf 1098987168514752548) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 900827137522073616)) (node (node (lf 11879702701) (lf 9371765743541136310324) (lf 11879702701) (lf 11879702701)) (node (lf 118761685827734) (lf 82467935666196) (lf 118761685827734) (lf 118761685827734)) (node (lf 3227907) (lf 15838576708) (lf 3227907) (lf 3227907)) (lf 783720904101576748))) (node (node (node (lf 1812062219) (lf 1080976071694614604) (lf 1812062219) (lf 1812062219)) (node (lf 138001394393243) (lf 630578717978099720) (lf 138001394393243) (lf 138001394393243)) (node (lf 132506789159081) (lf 84672461881366) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375425) (lf 1108015258624950340) (lf 3375425) (lf 3375425))) (node (node (lf 14429905047) (lf 6862999526919656341528) (lf 14429905047) (lf 14429905047)) (node (lf 5167980613) (lf 891787497708077064) (lf 5167980613) (lf 5167980613)) (node (lf 8121131061) (lf 129752707727386) (lf 8121131061) (lf 8121131061)) (lf 3244399)) (node (node (lf 26940786663461) (lf 8043699242826365239336) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362766901390) (lf 1044913185855012878) (lf 114362766901390) (lf 114362766901390)) (node (lf 140204578660539) (lf 409638) (lf 140204578660539) (lf 140204578660539)) (lf 810737553325326360)) (node (node (lf 31339638579237) (lf 7527172402059630149686) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885015) (lf 4563697684) (lf 16711885015) (lf 16711885015)) (node (lf 3358987) (lf 130855440597066) (lf 3358987) (lf 3358987)) (lf 1116987276527599660))) (node (node (node (lf 112711552835717) (lf 1144046257687216240) (lf 112711552835717) (lf 112711552835717)) (node (lf 8389107741) (lf 1098953083653881864) (lf 8389107741) (lf 8389107741)) (node (lf 59930564993069) (lf 10066886678) (lf 59930564993069) (lf 59930564993069)) (node (lf 3424585) (lf 9224471026222716846154) (lf 3424585) (lf 3424585))) (node (node (lf 972878684850667656) (lf 8043681219631762702360) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 99135754527527676485877768) (lf 9076842994153359736840) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1684415537923153974) (lf 4563714084) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3424633)) (node (node (lf 1044936280432255112) (lf 9150395803058917769260) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 16174948557) (lf 129751902421006) (lf 16174948557) (lf 16174948557)) (node (lf 1153060609606975676) (lf 134148203773990) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 878294296783290396)) (node (node (lf 31339772796951) (lf 8855355999663247949896) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407790235) (lf 137447141064724) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408153) (lf 134156257230956) (lf 3408153) (lf 3408153)) (lf 1135014320159031342))) (node (node (node (lf 26939175837705) (lf 6715389541134645952528) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523341871) (lf 74769341120520) (lf 8523341871) (lf 8523341871)) (node (lf 1957999) (lf 82468875567126) (lf 1957999) (lf 1957999)) (lf 3391829)) (node (node (lf 85837127537679366701088780) (lf 7379517370382741323804) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12175328519691862294538) (lf 76969169682444) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 113643749955258445950812216) (lf 108856349179940) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3408255)) (node (node (lf 104465417232526) (lf 7896125292435443646508) (lf 104465417232526) (lf 104465417232526)) (node (lf 48934106587207) (lf 909805195557945358) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153061709118619886) (lf 1126030756914511910) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 878300894658461736)) (node (node (lf 135252279746710) (lf 135247849332756) (lf 135252279746710) (lf 135252279746710)) (node (lf 8523604059) (lf 127550328553492) (lf 8523604059) (lf 8523604059)) (node (lf 3260709) (lf 135247849619506) (lf 3260709) (lf 3260709)) (lf 837769597188259894))))) (node (node (node (node (node (lf 1335429) (lf 963877534855512118) (lf 1335429) (lf 1335429)) (node (lf 3825655833) (lf 5503221793) (lf 3825655833) (lf 3825655833)) (node (lf 1777873) (lf 5503483924) (lf 1777873) (lf 1777873)) (node (lf 3227943) (lf 111056177938482) (lf 3227943) (lf 3227943))) (node (node (lf 82209907429036952849055752) (lf 7527055287578597376016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325175) (lf 909801896485879816) (lf 17114325175) (lf 17114325175)) (node (lf 17114734831) (lf 7453376400973216923670) (lf 17114734831) (lf 17114734831)) (lf 3490135)) (node (node (lf 10537353356) (lf 9371783744745506291740) (lf 10537353356) (lf 10537353356)) (node (lf 59928551710789) (lf 76969169698828) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905775554745) (lf 135247849472036) (lf 136905775554745) (lf 136905775554745)) (lf 878285499884830736)) (node (node (lf 1450033) (lf 8855419034664868462636) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 8781695092272004923406) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056893) (lf 671794) (lf 1056893) (lf 1056893)) (lf 900812295390167080))) (node (node (node (lf 110511187435657) (lf 918844286085726280) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711622825) (lf 8657715268) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642281) (lf 134148203888660) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326259) (lf 1107994367903711300) (lf 3326259) (lf 3326259))) (node (node (lf 3557007381) (lf 7895963151853741735960) (lf 3557007381) (lf 3557007381)) (node (lf 1548465) (lf 9127362568) (lf 1548465) (lf 1548465)) (node (lf 132507057660081) (lf 10335076378) (lf 132507057660081) (lf 132507057660081)) (lf 3228003)) (node (node (lf 319523) (lf 9371756729744811786280) (lf 319523) (lf 319523)) (node (lf 14027415751) (lf 1107962482066341900) (lf 14027415751) (lf 14027415751)) (node (lf 69827243630683) (lf 129749620506660) (lf 69827243630683) (lf 69827243630683)) (lf 981891930814890000)) (node (node (lf 11879686289) (lf 7896107282434980642868) (lf 11879686289) (lf 11879686289)) (node (lf 729175) (lf 1098960780235292692) (lf 729175) (lf 729175)) (node (lf 3318163) (lf 111063962566726) (lf 3318163) (lf 3318163)) (lf 878301994438541356))) (node (node (node (lf 42333143932939) (lf 1080981569252753494) (lf 42333143932939) (lf 42333143932939)) (node (lf 137451705688218) (lf 675614712372822024) (lf 137451705688218) (lf 137451705688218)) (node (lf 1117020815994978472) (lf 82468875304982) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3522881) (lf 9076707920249398837318) (lf 3522881) (lf 3522881))) (node (node (lf 84628054144109948558278664) (lf 6863008534118911098904) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1468220762355195970) (lf 1044909887320522760) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1135043461982863588) (lf 84666959151130) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3457393)) (node (node (lf 31338833174537) (lf 9372062974519473537064) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436448841) (lf 9076473702282449567758) (lf 5436448841) (lf 5436448841)) (node (lf 2072701) (lf 15570108454) (lf 2072701) (lf 2072701)) (lf 878304192119652376)) (node (node (lf 33538661720085) (lf 9371864823832450269238) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117012018962432152) (lf 130849265975316) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3375377) (lf 15838576722) (lf 3375377) (lf 3375377)) (lf 819750800632234030))) (node (node (node (lf 918828892453732493) (lf 6420151563962208682000) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058221) (lf 675614714251886600) (lf 12685058221) (lf 12685058221)) (node (lf 13429788193594314408012) (lf 135249997512726) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3244363) (lf 1099008059235991634) (lf 3244363) (lf 3244363))) (node (node (lf 1270064574820999178) (lf 6862963500321660567580) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 128107132035209) (lf 76968364245004) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905775538359) (lf 557092) (lf 136905775538359) (lf 136905775538359)) (lf 3187075)) (node (node (lf 11068532865974057410572) (lf 8043600165833586163756) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6107619411) (lf 78069889384462) (lf 6107619411) (lf 6107619411)) (node (lf 69827243728991) (lf 1107994367903711270) (lf 69827243728991) (lf 69827243728991)) (lf 837759151358033948)) (node (node (lf 65424633258023) (lf 891787501667663880) (lf 65424633258023) (lf 65424633258023)) (node (lf 137453651968154) (lf 671764) (lf 137453651968154) (lf 137453651968154)) (node (lf 3244315) (lf 137454926381166) (lf 3244315) (lf 3244315)) (lf 900818892459933748)))) (node (node (node (node (lf 106663500726404) (lf 1135007172595253302) (lf 106663500726404) (lf 106663500726404)) (node (lf 8120639541) (lf 127550328455201) (lf 8120639541) (lf 8120639541)) (node (lf 1876163) (lf 135247849619476) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 130849266352178) (lf 3424553) (lf 3424553))) (node (node (lf 114910844559503) (lf 7527091316375616405520) (lf 114910844559503) (lf 114910844559503)) (node (lf 516153) (lf 1098953083654012936) (lf 516153) (lf 516153)) (node (lf 1974385) (lf 9076689879462610255894) (lf 1974385) (lf 1974385)) (lf 3490139)) (node (node (lf 10403111055) (lf 9371864809538799108124) (lf 10403111055) (lf 10403111055)) (node (lf 100344827939109294114947140) (lf 9395650572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905641238745) (lf 5503483940) (lf 136905641238745) (lf 136905641238745)) (lf 774708755769425936)) (node (node (lf 7583703087) (lf 7379517380278345973806) (lf 7583703087) (lf 7583703087)) (node (lf 103367511432038939215151126) (lf 9003074035555431710734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105597) (lf 16375513138) (lf 2105597) (lf 2105597)) (lf 963862690173468712))) (node (node (node (lf 900803498022609028) (lf 981894680869027912) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 33539064487963) (lf 1108013059601661985) (lf 33539064487963) (lf 33539064487963)) (node (lf 1621361844068098088) (lf 1108013059601661972) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424567) (lf 135247849734212) (lf 3424567) (lf 3424567))) (node (node (lf 1252047979033067543) (lf 7379472332187444281368) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1153025970829459632) (lf 127552476479496) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 9445818463007429755056) (lf 1125984577425555482) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3178857)) (node (node (lf 1315079681179164706) (lf 7896026211044618059816) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14027382927) (lf 9076861010750892507148) (lf 14027382927) (lf 14027382927)) (node (lf 13946297033705294348346) (lf 137447141425188) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 1144003925214478352)) (node (node (lf 16174686353) (lf 8043744285419708792884) (lf 16174686353) (lf 16174686353)) (node (lf 729161) (lf 84665750994964) (lf 729161) (lf 729161)) (node (lf 3482023) (lf 130855172161606) (lf 3482023) (lf 3482023)) (lf 918828892922937388))) (node (node (node (lf 42334217707533) (lf 1080983768276009050) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094124061) (lf 74770146295816) (lf 4094124061) (lf 4094124061)) (node (lf 7315742795) (lf 10066640918) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 9076843028238220197958) (lf 3293509) (lf 3293509))) (node (node (lf 101715094462601) (lf 8043600154838469885976) (lf 101715094462601) (lf 101715094462601)) (node (lf 1646665) (lf 8560199052099731406856) (lf 1646665) (lf 1646665)) (node (lf 1135041812513980596) (lf 1071941381092048922) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3211639)) (node (node (lf 57727649128457) (lf 6715425585324827770924) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436416017) (lf 1098956382188912654) (lf 5436416017) (lf 5436416017)) (node (lf 114852675792886373586534460) (lf 16509747238) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 963859940656201752)) (node (node (lf 93091568025198314593222676) (lf 7896107285733515526202) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232909905947) (lf 4563714068) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490065) (lf 16778215506) (lf 3490065) (lf 3490065)) (lf 963865988708352046))) (node (node (node (lf 148437156880394) (lf 7526956208386795044880) (lf 148437156880394) (lf 148437156880394)) (node (lf 16980091053) (lf 9002686722688942260232) (lf 16980091053) (lf 16980091053)) (node (lf 139104396091565) (lf 909809593067388950) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490125) (lf 8781713156148537688168) (lf 3490125) (lf 3490125))) (node (node (lf 14698127515) (lf 9297933718055750565916) (lf 14698127515) (lf 14698127515)) (node (lf 1044953874296258696) (lf 1098955282677137420) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 140204310192311) (lf 15570108452) (lf 140204310192311) (lf 140204310192311)) (lf 3391869)) (node (node (lf 129754989985965) (lf 7896044227642150830124) (lf 129754989985965) (lf 129754989985965)) (node (lf 7852417093) (lf 1107963581577969678) (lf 7852417093) (lf 7852417093)) (node (lf 115457138711704186634616894) (lf 1126010965704917030) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1080953531236483100)) (node (node (lf 93696104730989123407855638) (lf 9396297740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761933) (lf 16375513108) (lf 761933) (lf 761933)) (node (lf 3440925) (lf 108856349327410) (lf 3440925) (lf 3440925)) (lf 963869287243235380)))) (node (node (node (node (lf 22541666230281) (lf 918836589504331834) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639157) (lf 13288128545) (lf 12416639157) (lf 12416639157)) (node (lf 1597603) (lf 1098987168514752532) (lf 1597603) (lf 1597603)) (node (lf 3522861) (lf 1108013059601662002) (lf 3522861) (lf 3522861))) (node (node (lf 936845489248256140) (lf 7526974227183351070744) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 499745) (lf 74771354402824) (lf 499745) (lf 499745)) (node (lf 111225898279995991998988336) (lf 1107967979624742934) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3408225)) (node (node (lf 10335993998) (lf 7895981175048344272936) (lf 10335993998) (lf 10335993998)) (node (lf 130306155323595) (lf 9395912716) (lf 130306155323595) (lf 130306155323595)) (node (lf 9445854497302812360920) (lf 134148203773988) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 819744752043212816)) (node (node (lf 3288670225) (lf 6863008549512073887796) (lf 3288670225) (lf 3288670225)) (node (lf 135804250415255) (lf 82465922400276) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 13556596804) (lf 3187075) (lf 3187075)) (lf 1116985077504344104))) (node (node (node (lf 1006739467) (lf 1144024267454660680) (lf 1006739467) (lf 1006739467)) (node (lf 11585104751533025091634) (lf 630578717038575624) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 128108474212521) (lf 1099009158747635732) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506491) (lf 1108013059601662020) (lf 3506491) (lf 3506491))) (node (node (lf 12282175639) (lf 7379481339386699038744) (lf 12282175639) (lf 12282175639)) (node (lf 680003) (lf 135249057988616) (lf 680003) (lf 680003)) (node (lf 2007157) (lf 111061009776666) (lf 2007157) (lf 2007157)) (lf 3457387)) (node (node (lf 1324087979945549858) (lf 8043681228427855724584) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 16040681615) (lf 78068681179150) (lf 16040681615) (lf 16040681615)) (node (lf 140204713140411) (lf 1108013059601661988) (lf 140204713140411) (lf 140204713140411)) (lf 774708756306296856)) (node (node (lf 1378133375302656034) (lf 7527109351664846848054) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5973286937) (lf 2550431764) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 13556662346) (lf 3211529) (lf 3211529)) (lf 981879287706239020))) (node (node (node (lf 112710479126669) (lf 1144034163059310682) (lf 112710479126669) (lf 112710479126669)) (node (lf 8389107765) (lf 1044909887320129544) (lf 8389107765) (lf 8389107765)) (node (lf 13355992209000642732106) (lf 1044917583901671446) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3260743) (lf 1044946171204354122) (lf 3260743) (lf 3260743))) (node (node (lf 101165338640520) (lf 9371783742546483036184) (lf 101165338640520) (lf 101165338640520)) (node (lf 57729259986953) (lf 1098953083654389768) (lf 57729259986953) (lf 57729259986953)) (node (lf 69827109511223) (lf 1098962979259039770) (lf 69827109511223) (lf 69827109511223)) (lf 3342711)) (node (node (lf 127555698294953) (lf 7896017206044386557996) (lf 127555698294953) (lf 127555698294953)) (node (lf 1974481) (lf 111060204470286) (lf 1974481) (lf 1974481)) (node (lf 139104664527037) (lf 5503483942) (lf 139104664527037) (lf 139104664527037)) (lf 1134996726496591896)) (node (node (lf 16376103093) (lf 8043744288718243676218) (lf 16376103093) (lf 16376103093)) (node (lf 67626072629275) (lf 130849265991700) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293463) (lf 135255500439656) (lf 3293463) (lf 3293463)) (lf 1080959579020197934))) (node (node (node (lf 1433743) (lf 7895963147455695224848) (lf 1433743) (lf 1433743)) (node (lf 8523341883) (lf 8559982879317617229832) (lf 8523341883) (lf 8523341883)) (node (lf 1135039063399366828) (lf 1125982378402398230) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3277139)) (node (node (lf 981886983818403986) (lf 7896017197248293535772) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12175256454401242972170) (lf 9076473701182937939980) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1144050111280234678) (lf 16509747236) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3539325)) (node (node (lf 61026049777679) (lf 7896107278036934131756) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544200349672228290580) (lf 1098956382189158414) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 140204578889919) (lf 1099005860212703270) (lf 140204578889919) (lf 140204578889919)) (lf 878296496611885096)) (node (node (lf 104465954168982) (lf 5503197204) (lf 104465954168982) (lf 104465954168982)) (node (lf 6241755165) (lf 108856349179924) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 129749620391986) (lf 3178789) (lf 3178789)) (lf 1116991674574110772)))) (node (node (node (node (lf 1188972293469110281) (lf 1080966176089964602) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12416622761) (lf 2105426) (lf 12416622761) (lf 12416622761)) (node (lf 16443613413) (lf 1098989367538040852) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 1126035154961088562) (lf 3162419) (lf 3162419))) (node (node (lf 10335994003) (lf 6641584554839210524696) (lf 10335994003) (lf 10335994003)) (node (lf 1564861) (lf 1044909887320277000) (lf 1564861) (lf 1564861)) (node (lf 132507192107185) (lf 10335059994) (lf 132507192107185) (lf 132507192107185)) (lf 3514795)) (node (node (lf 270365) (lf 7379508369780556333096) (lf 270365) (lf 270365)) (node (lf 129756332400842) (lf 134149814779916) (lf 129756332400842) (lf 129756332400842)) (node (lf 9445854496202495295672) (lf 1107994367903711268) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 918823943845543952)) (node (node (lf 11879702697) (lf 7379535397975390371892) (lf 11879702697) (lf 11879702697)) (node (lf 135254427492502) (lf 891795194289242132) (lf 135254427492502) (lf 135254427492502)) (node (lf 3252619) (lf 15972810820) (lf 3252619) (lf 3252619)) (lf 878297596391964716))) (node (node (node (lf 5033287691) (lf 1117004868713644108) (lf 5033287691) (lf 5033287691)) (node (lf 138001528610971) (lf 8559919828922833928200) (lf 138001528610971) (lf 138001528610971)) (node (lf 136904835670185) (lf 82465922514966) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408193) (lf 1099009158747635780) (lf 3408193) (lf 3408193))) (node (node (lf 963870386017198226) (lf 7379508360984463310872) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1459208065542299714) (lf 1044909887320375304) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8389566517) (lf 130852219371546) (lf 8389566517) (lf 8389566517)) (lf 3285391)) (node (node (lf 22542605918217) (lf 9371864816135868874792) (lf 22542605918217) (lf 22542605918217)) (node (lf 130855844003982) (lf 1098956382188765198) (lf 130855844003982) (lf 130855844003982)) (node (lf 1144052860663513306) (lf 557094) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 878300893584719896)) (node (node (lf 33538661834789) (lf 7896107283534492270646) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384921) (lf 108856349065236) (lf 14564384921) (lf 14564384921)) (node (lf 3457291) (lf 134153975529546) (lf 3457291) (lf 3457291)) (lf 1135001675037114412))) (node (node (node (lf 112711552966797) (lf 1135043456478969976) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107381) (lf 1107960283042840584) (lf 12685107381) (lf 12685107381)) (node (lf 68727060930637) (lf 108861718052886) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457353) (lf 1062977062656868434) (lf 3457353) (lf 3457353))) (node (node (lf 118759605084296) (lf 9371846792941266337816) (lf 118759605084296) (lf 118759605084296)) (node (lf 99135754527527676485861384) (lf 78074720927756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1684412239320891446) (lf 5503238180) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3449251)) (node (node (lf 1417261) (lf 9297969755648862617644) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 130851414065166) (lf 14027432081) (lf 14027432081)) (node (lf 1153060609606910140) (lf 135247849619494) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 774708756574732316)) (node (node (lf 65424767508519) (lf 9298077857433082495048) (lf 65424767508519) (lf 65424767508519)) (node (lf 16779010250) (lf 409620) (lf 16779010250) (lf 16779010250)) (node (lf 3424537) (lf 135255768875116) (lf 3424537) (lf 3424537)) (lf 1144009973803499566))) (node (node (node (lf 44531361882121) (lf 6862963493724590800912) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819325111) (lf 9127100424) (lf 12819325111) (lf 12819325111)) (node (lf 62129856929839) (lf 1044917583901917206) (lf 62129856929839) (lf 62129856929839)) (lf 3424597)) (node (node (lf 85837127663781805736280084) (lf 7527091322972686172188) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14698520779) (lf 1062926485121433612) (lf 14698520779) (lf 14698520779)) (node (lf 113643749955258445145505848) (lf 5503336484) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3441023)) (node (node (lf 130854635831471) (lf 8043699245025388494892) (lf 130854635831471) (lf 130854635831471)) (node (lf 48934106587159) (lf 9002920913168100835342) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153061709118619838) (lf 1126035154961088550) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 819747502097350696)) (node (node (lf 135252682399894) (lf 10335821850) (lf 135252682399894) (lf 135252682399894)) (node (lf 8523604055) (lf 129749620244500) (lf 8523604055) (lf 8523604055)) (node (lf 3309861) (lf 108857154650162) (lf 3309861) (lf 3309861)) (lf 900819991971561526))))) (node (node (node (node (node (lf 1597573) (lf 981884785264377910) (lf 1597573) (lf 1597573)) (node (lf 8120639543) (lf 135247849357345) (lf 8120639543) (lf 8120639543)) (node (lf 17181638864) (lf 129749620391956) (lf 17181638864) (lf 17181638864)) (node (lf 3260711) (lf 1107996566926999602) (lf 3260711) (lf 3260711))) (node (node (lf 79724190736521) (lf 6715425569931664982032) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564847) (lf 74772293910536) (lf 1564847) (lf 1564847)) (node (lf 16175194287) (lf 891795195094941718) (lf 16175194287) (lf 16175194287)) (lf 3359067)) (node (node (lf 12617752730) (lf 9371846795140289593372) (lf 12617752730) (lf 12617752730)) (node (lf 42336231399437) (lf 76970377658380) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905775456473) (lf 137447141163044) (lf 136905775456473) (lf 136905775456473)) (lf 734172510832263184)) (node (node (lf 3288719405) (lf 9371927868729675431980) (lf 3288719405) (lf 3288719405)) (node (lf 65426781003799) (lf 9003056021156922195982) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056889) (lf 15570108466) (lf 1056889) (lf 1056889)) (lf 900827139132686376))) (node (node (node (lf 110512261177481) (lf 918844288233209928) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622809) (lf 134148203773985) (lf 16711622809) (lf 16711622809)) (node (lf 62129453998121) (lf 1062977062656868372) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391797) (lf 127550328815684) (lf 3391797) (lf 3391797))) (node (node (lf 1237015) (lf 9371702677753190219800) (lf 1237015) (lf 1237015)) (node (lf 2105533) (lf 108860778528776) (lf 2105533) (lf 2105533)) (node (lf 9445818464107210014928) (lf 909811792090546202) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3260771)) (node (node (lf 417827) (lf 6863008542915004121128) (lf 417827) (lf 417827)) (node (lf 16040730827) (lf 1107962482066489356) (lf 16040730827) (lf 16040730827)) (node (lf 69827243630651) (lf 130849266352164) (lf 69827243630651) (lf 69827243630651)) (lf 1080953530431176720)) (node (node (lf 16174686381) (lf 9371846808334429126708) (lf 16174686381) (lf 16174686381)) (node (lf 5973401673) (lf 1107967979624251412) (lf 5973401673) (lf 5973401673)) (node (lf 3326211) (lf 13288226886) (lf 3326211) (lf 3326211)) (lf 837764099630121004))) (node (node (node (lf 42334217674763) (lf 1117010366271782998) (lf 42334217674763) (lf 42334217674763)) (node (lf 1548349) (lf 74769206771720) (lf 1548349) (lf 1548349)) (node (lf 1117024664621220008) (lf 1044917583901655062) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3547567) (lf 1044943972181098566) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252200188107210772) (lf 7379517368183718068248) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 179226167271490) (lf 1062924286098440200) (lf 179226167271490) (lf 179226167271490)) (node (lf 9298276040563618513076) (lf 891797393312727066) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3482023)) (node (node (lf 57728185999399) (lf 6641611587432091074604) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965261) (lf 84671925010446) (lf 7583965261) (lf 7583965261)) (node (lf 114852675792889672658419772) (lf 15838576678) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 900809545872900120)) (node (node (lf 64324987297813) (lf 8043744286519220420662) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 134148203511828) (lf 1794139) (lf 1794139)) (node (lf 3408145) (lf 15972810834) (lf 3408145) (lf 3408145)) (lf 837765199141748782))) (node (node (node (lf 918828892453707908) (lf 6641512492847125954576) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685058205) (lf 675614715459846152) (lf 12685058205) (lf 12685058205)) (node (lf 13429734148749316948012) (lf 137449020801046) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3342667) (lf 1099009158747635794) (lf 3342667) (lf 3342667))) (node (node (lf 10404369013426366930954) (lf 7379472334386467536924) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 128107668906121) (lf 9395404812) (lf 128107668906121) (lf 128107668906121)) (node (lf 140204444672215) (lf 13288128548) (lf 140204444672215) (lf 140204444672215)) (lf 3219847)) (node (node (lf 130304007577741) (lf 9371765739143089799212) (lf 130304007577741) (lf 130304007577741)) (node (lf 1522266157846519874) (lf 78070828908558) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827243663455) (lf 111056177938470) (lf 69827243663455) (lf 69827243663455)) (lf 900809546141335580)) (node (node (lf 65424633258007) (lf 1044909887320236040) (lf 65424633258007) (lf 65424633258007)) (node (lf 761947) (lf 15570108436) (lf 761947) (lf 761947)) (node (lf 3277083) (lf 135256305746036) (lf 3277083) (lf 3277083)) (lf 900827139937992756)))) (node (node (node (node (lf 9463472261) (lf 1144014371850010678) (lf 9463472261) (lf 9463472261)) (node (lf 3825541145) (lf 557089) (lf 3825541145) (lf 3825541145)) (node (lf 1876131) (lf 137447141310484) (lf 1876131) (lf 1876131)) (node (lf 3522857) (lf 134148203888690) (lf 3522857) (lf 3522857))) (node (node (lf 97316510998665) (lf 7896107262643771342864) (lf 97316510998665) (lf 97316510998665)) (node (lf 516145) (lf 1107960283042971656) (lf 516145) (lf 516145)) (node (lf 62129856946281) (lf 9076707893861119770646) (lf 62129856946281) (lf 62129856946281)) (lf 3539291)) (node (node (lf 12819062935) (lf 6641602578033813061672) (lf 12819062935) (lf 12819062935)) (node (lf 100344237589254090412032012) (lf 9395798028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905641238713) (lf 127550328700964) (lf 136905641238713) (lf 136905641238713)) (lf 783715955024183312)) (node (node (lf 3288703017) (lf 9371846805035894243374) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038939215052822) (lf 9003083042754686468110) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105593) (lf 16509747250) (lf 2105593) (lf 2105593)) (lf 963877533915988008))) (node (node (node (lf 900812294115631236) (lf 1080973872671359048) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 67624059232307) (lf 1071986462344200300) (lf 67624059232307) (lf 67624059232307)) (node (lf 1621357445551554600) (lf 1126027458379579412) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359035) (lf 1062977062656868420) (lf 3359035) (lf 3359035))) (node (node (lf 152837888065559) (lf 7527046284777389129752) (lf 152837888065559) (lf 152837888065559)) (node (lf 565315) (lf 129751499767816) (lf 565315) (lf 565315)) (node (lf 16577896691) (lf 10335174682) (lf 16577896691) (lf 16577896691)) (lf 3211625)) (node (node (lf 1315079681447600162) (lf 7379535391378320605224) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 16040730767) (lf 9076870017950147264524) (lf 16040730767) (lf 16040730767)) (node (lf 13946306040904549089338) (lf 1062977062656868388) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 734172511369134104)) (node (node (lf 8855234388183685070992) (lf 9371909858729212428340) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 991321) (lf 84666958954516) (lf 991321) (lf 991321)) (node (lf 3514795) (lf 134153707094086) (lf 3514795) (lf 3514795)) (lf 918841537910636588))) (node (node (node (lf 42334217805837) (lf 1080983770423492698) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107771) (lf 74771354255368) (lf 8389107771) (lf 8389107771)) (node (lf 8255299691) (lf 82466727837718) (lf 8255299691) (lf 8255299691)) (node (lf 3342661) (lf 9076897071433748742214) (lf 3342661) (lf 3342661))) (node (node (lf 119307280507017) (lf 9371765728147973521432) (lf 119307280507017) (lf 119307280507017)) (node (lf 44535120453701) (lf 1044909887320637448) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135043461982748852) (lf 1098962979258925082) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3252619)) (node (node (lf 89464347826477860678582280) (lf 6862999537914772619308) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965201) (lf 9529868302) (lf 7583965201) (lf 7583965201)) (node (lf 139105067245805) (lf 16778215462) (lf 139105067245805) (lf 139105067245805)) (lf 981874339165716504)) (node (node (lf 12617973941) (lf 9371846811632964010042) (lf 12617973941) (lf 12617973941)) (node (lf 67626072694859) (lf 5503238164) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522833) (lf 129757942218856) (lf 3522833) (lf 3522833)) (lf 963877534318641198))) (node (node (node (lf 11745239183) (lf 6641584550441164013584) (lf 11745239183) (lf 11745239183)) (node (lf 16980091037) (lf 9076473698983914684424) (lf 16980091037) (lf 16980091037)) (node (lf 132507057627309) (lf 82468875419670) (lf 132507057627309) (lf 132507057627309)) (lf 3539277)) (node (node (lf 120407060603027) (lf 9371720694350722990108) (lf 120407060603027) (lf 120407060603027)) (node (lf 1663051) (lf 1107962482066096140) (lf 1663051) (lf 1663051)) (node (lf 1144050661371822294) (lf 15838576676) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3416479)) (node (node (lf 129754184654988) (lf 8855274919476792344620) (lf 129754184654988) (lf 129754184654988)) (node (lf 5570600981) (lf 78070829056014) (lf 5570600981) (lf 5570600981)) (node (lf 115457138711704186097745982) (lf 134148203888678) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 1116982328255512604)) (node (node (lf 93696104730989123407757334) (lf 270356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1024093) (lf 16509747220) (lf 1024093) (lf 1024093)) (node (lf 3473693) (lf 111055641018418) (lf 3473693) (lf 3473693)) (lf 963877534721294388)))) (node (node (node (node (lf 40133852274697) (lf 963872585778118714) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639145) (lf 13288611910) (lf 12416639145) (lf 12416639145)) (node (lf 133056209371298) (lf 1107994367903711252) (lf 133056209371298) (lf 133056209371298)) (node (lf 3359023) (lf 1071986461069115442) (lf 3359023) (lf 3359023))) (node (node (lf 936845489248256136) (lf 7895909108658213191704) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 466993) (lf 891787497707978760) (lf 466993) (lf 466993)) (node (lf 111225898279995991730552880) (lf 9076843001849941131286) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3440993)) (node (node (lf 12751945878) (lf 9371720700947792756776) (lf 12751945878) (lf 12751945878)) (node (lf 114912724082829) (lf 127552744914956) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445854497302812360888) (lf 108857154650148) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 837759150552727568)) (node (node (lf 7583703081) (lf 7379517383576880857140) (lf 7583703081) (lf 7583703081)) (node (lf 135804116066455) (lf 10066509844) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 671812) (lf 3195139) (lf 3195139)) (lf 1134999476013858856))) (node (node (node (lf 1812045835) (lf 963882481382768716) (lf 1812045835) (lf 1812045835)) (node (lf 94905178124558541550665754) (lf 630578717172793352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136905372803273) (lf 1108019656671526932) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522875) (lf 1071986461069115460) (lf 3522875) (lf 3522875))) (node (node (lf 14429659287) (lf 7527055291976643887128) (lf 14429659287) (lf 14429659287)) (node (lf 1630403) (lf 137448081276936) (lf 1630403) (lf 1630403)) (node (lf 8389599349) (lf 10335436826) (lf 8389599349) (lf 8389599349)) (lf 3178861)) (node (node (lf 1324087980348203042) (lf 9371846801737359360040) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 16040648847) (lf 78069889138702) (lf 16040648847) (lf 16040648847)) (node (lf 139105067229403) (lf 1099008059235991588) (lf 139105067229403) (lf 139105067229403)) (lf 878296495538143256)) (node (node (lf 1378133375436873762) (lf 7896044233139708969014) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 8120901657) (lf 294932) (lf 8120901657) (lf 8120901657)) (node (lf 3293449) (lf 127556905664586) (lf 3293449) (lf 3293449)) (lf 981891932693938220))) (node (node (node (lf 112711552868493) (lf 1117024659922944112) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094009373) (lf 1062924286098046984) (lf 4094009373) (lf 4094009373)) (node (lf 1941613) (lf 1107967979624382486) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 1098989367538106442) (lf 3293511) (lf 3293511))) (node (node (lf 118757524684936) (lf 7527172385566955733016) (lf 118757524684936) (lf 118757524684936)) (node (lf 57729796874309) (lf 8707908112678497615880) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528440148023) (lf 311332) (lf 66528440148023) (lf 66528440148023)) (lf 3375481)) (node (node (lf 127555161366664) (lf 8043591158634331406380) (lf 127555161366664) (lf 127555161366664)) (node (lf 1712273) (lf 9530130446) (lf 1712273) (lf 1712273)) (node (lf 1153060609606975724) (lf 127550328700966) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 1144003925751349272)) (node (node (lf 1499191) (lf 9371909862027747311674) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 134148203528212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326231) (lf 137454523727976) (lf 3326231) (lf 3326231)) (lf 1080971124630487086))) (node (node (node (lf 1187857) (lf 9371702673355143708688) (lf 1187857) (lf 1187857)) (node (lf 4228309039) (lf 9076491713382424199176) (lf 4228309039) (lf 4228309039)) (node (lf 1080994217999302828) (lf 891795194289618966) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3293523)) (node (node (lf 15944730714125) (lf 9371756723147742019612) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328511995280900106) (lf 84671790792716) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 2039929) (lf 16778215460) (lf 2039929) (lf 2039929)) (lf 3359103)) (node (node (lf 11142328850567662002190) (lf 8043681230626878980140) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 12544308438262711091220) (lf 891790797048430606) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 140204578824383) (lf 1108013059601661990) (lf 140204578824383) (lf 140204578824383)) (lf 783718705078321192)) (node (node (lf 135252682408119) (lf 8657715220) (lf 135252682408119) (lf 135252682408119)) (node (lf 8389369885) (lf 111055640870932) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 130849266237490) (lf 3195173) (lf 3195173)) (lf 1135006073083625524)))) (node (node (node (node (lf 1188989886728896521) (lf 1116994973108994106) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12416622745) (lf 17248977012) (lf 12416622745) (lf 12416622745)) (node (lf 134156258181349) (lf 127550328815636) (lf 134156258181349) (lf 134156258181349)) (node (lf 3195187) (lf 108857154650180) (lf 3195187) (lf 3195187))) (node (node (lf 29139004497941) (lf 6715371531134182948888) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564857) (lf 1062924286098194440) (lf 1564857) (lf 1564857)) (node (lf 132507192074449) (lf 909811792090529818) (lf 132507192074449) (lf 132507192074449)) (lf 3539297)) (node (node (lf 270361) (lf 7527082322370501181480) (lf 270361) (lf 270361)) (node (lf 114362968260748) (lf 135249326424076) (lf 114362968260748) (lf 114362968260748)) (node (lf 2056315) (lf 111056177938468) (lf 2056315) (lf 2056315)) (lf 963859940119330832)) (node (node (lf 11879702673) (lf 7896044232040197341236) (lf 11879702673) (lf 11879702673)) (node (lf 1108004270018969750) (lf 82468875190292) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260675) (lf 16375513156) (lf 3260675) (lf 3260675)) (lf 810742501865848876))) (node (node (node (lf 5033385995) (lf 1135019267223158860) (lf 5033385995) (lf 5033385995)) (node (lf 104466222637210) (lf 8707493781512778776584) (lf 104466222637210) (lf 104466222637210)) (node (lf 1117024664621449416) (lf 10066624534) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440961) (lf 1126035154961088580) (lf 3440961) (lf 3440961))) (node (node (lf 1253401) (lf 7527082313574408159256) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 1098953083654127624) (lf 1630279) (lf 1630279)) (node (lf 139104933028083) (lf 134150754304026) (lf 139104933028083) (lf 139104933028083)) (lf 3375473)) (node (node (lf 57727112241189) (lf 8043744278822639026216) (lf 57727112241189) (lf 57727112241189)) (node (lf 130855843971214) (lf 82472901722126) (lf 130855843971214) (lf 130855843971214)) (node (lf 1144052860663513274) (lf 13288128550) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 819744752580083736)) (node (node (lf 29140480991253) (lf 8043681236124437119030) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885001) (lf 5503221780) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 135253487173706) (lf 3244301) (lf 3244301)) (lf 1144008874291871788))) (node (node (node (lf 774704907479523460) (lf 1144050655733727352) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12685107373) (lf 675614713312362504) (lf 12685107373) (lf 12685107373)) (node (lf 68727060930605) (lf 10067001366) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539273) (lf 1071984262045827154) (lf 3539273) (lf 3539273))) (node (node (lf 1269787) (lf 9371864807339775852568) (lf 1269787) (lf 1269787)) (node (lf 128107668906183) (lf 675616911396077580) (lf 128107668906183) (lf 128107668906183)) (node (lf 1684415537855774774) (lf 134148203528228) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3473785)) (node (node (lf 26941055082509) (lf 9371756731943835041836) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948553) (lf 134149948997646) (lf 16174948553) (lf 16174948553)) (node (lf 1153060609204256956) (lf 909835981346619430) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 878297595318222876)) (node (node (lf 34638307680295) (lf 630578723279699976) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698496154) (lf 557076) (lf 14698496154) (lf 14698496154)) (node (lf 3473689) (lf 137454792163436) (lf 3473689) (lf 3473689)) (lf 819754099167117364))) (node (node (node (lf 82208726765350394861289480) (lf 7379472327789397770256) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1564859) (lf 74770146426888) (lf 1564859) (lf 1564859)) (node (lf 69826572574767) (lf 1071939182068793366) (lf 69826572574767) (lf 69826572574767)) (lf 3359063)) (node (node (lf 85837127663781805736280076) (lf 9371765730346996776988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119860459299010) (lf 1098955282677268492) (lf 119860459299010) (lf 119860459299010)) (node (lf 113643749955257345633878072) (lf 127550328553508) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 3506559)) (node (node (lf 130853696299150) (lf 9371864818334892130348) (lf 130853696299150) (lf 130853696299150)) (node (lf 52232641470535) (lf 1044913185855520782) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061709118554302) (lf 557106) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 878301994170105896)) (node (node (lf 1515577) (lf 1056804) (lf 1515577) (lf 1515577)) (node (lf 761889) (lf 134148203626516) (lf 761889) (lf 761889)) (node (lf 3326245) (lf 1044943972181000242) (lf 3326245) (lf 3326245)) (lf 900827140072210486))))))
set_option maxRecDepth 524288 in
private def p27260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20e0908082836b049c0da4135824a04d2099c12502650b1e15882c69d57113c7554e6f86963d2a2c7c58f1dad16362c68f46928b0484797463f87d63cea2c8c5891e0d12ae2c884aa8953164425444a78b22129a2c5c5891cdd0b2e15b82ca85ff0ae417f455f8b1a157a28ec58f0a3916062c585808a37163c28d45198b1e146228bc58f0a2d14562c785148aff162c2bf457d8b1615f22bdc58b0af515762c6855c8ab716342ad45598b1a15622abc58d0aad18360a7829b0c7e1b7430646458536100c4a286448c7718ec14d4f558536191c3224f53810e018a74ec1251d393d46229844b1b713aae2248dde83070ac41c18eaa82ff05fc15081829d2700fc1828e928c170ac430546178df2185a75dce7b0bed182e092860a9d43049c7504eab879e3aaa75bc00f1e111b4635e86d0825f048c09746e98d7a1ba20dbc127036d194e373865305870ac41614eb388923a52753c2b11d6639c2747c2b11d6e39c235dc6cf0d751a8e3518ea69d0b049c7474e8185623a02353c6a706cd39f630181348d571aac20446a58d4a3a124eec1251d75276e2048e7d058525ce4ee897308be276a7a7c11d0142083c0654f4d802e06440248f1a9e9716240cb842709313d260d2809485db0d8c0d6809685d70bac20282ec9e8f09bc2ae4eed86a23bb224bc589092d3d160c684949e87096c2a54f4187720d4c2034f3f886e10e40174f3d85760d141894f3b823a093407080fc9e73048402583f502013cde08e8257009204025fac1c1038e2fd279ac213076e172e20185cb018d197e1de80d88c17182c09a45cf8b9e191c32f4f3381420fc47894f318d92173634e85cc9e5f06641a780809e5b12bc795c41b082d3ca608f8213076e031c78c84fe9e4f0fdc12d854d01fa1bce37985f18d3a17c2792c4af082d3c8e75f84989e3f047478f4f21875e047410980a11e3f032c2f580fc9e27047c7894f1d8536032431f85dd8dba1772786c63f05350a9e1538f0c9df33be414d4f1b823e032c04285dd0dba1722315c6f90c553b8677080fe9e331b842f0c69d0bc13c5e0c68498817302e406d4f0589723c1278ac4030b97177436e86968b5b16b42e54f13819617ac0804f1189be187c366c6e70d993c3e21f81548b6316c42e746d78c5e1b5a160c2c11cfa1022786c58f0b1a132273ac1cd0c4e176a362c1df1d811a8635084088557102473a82f6854f0aac15381ce8bd717ac37785da8cbb16b436244cf8dbe1b1c32e44c9899e102c2644f0b801e0032307c5b10c1d3c2604d800c9e0f06641a784989e0b09542a64f038db21bb637786ec9e0317f4326c6910c99178e2d885e29d630af4324c4090c921b943504675856600f417b459f86ce000433a86bd0b3d16ce37285b28c17182c75882c49dff162c203490387d60fe477b48ed8346054a472c8e5049e092c47648e591ca09644814efd8752161c103827709ae3bee14d84fd1df316ac31f4ef79dc2040234dc4030d360dda779c58307ce14a42018ef30ad93bd62018ec51de71bdc3494ef185520a7c0bd4eef8962105a582c1e703d62c12256c59109593bb617e833a8c7b18f414d4eeb891e120a190c2fd06413b6676c829a9dd30adc0064ee789160cfa772c1e317b117a637b85e89dc712cc27749458b621a7a36dc5830b0e25122d5c5ab0db53b8620185eb0dde1a5276fc3e71dbd3b3e76780f89dbf0fe476f41c984e2072276fc3a506ca100c1ba869b8d2a19ee377867a8b5f16bc34d84028cdb34741c28d2a8c27184c34e866c9dbb080426c829b1d8a3b6631d86f78df21bda696c2fd07bd174637385d09a4334b41e88d208393092410081b105363b640e446278dde189a76dc1cd05363b6631386ef0c793b5e1df851a8bcb1b3c2f24ed5834609940b546298dba18a2769c4b3082d3b4620c84169d9f17c414d85af0c853b3613e823e9d9711345f446738cca19ca2e1c6cf0b8515c62c183fd0ae13b262b984f48c5f1be43174ec78cd61b1c2f74ec58b0615c2761c6ef0bd53b062c484971d7f0a6c36286c70c813af620186870df21a4a33fc6f90cfd1ade37286b69d77180c0994eb98d4610222e9c6bd0ba53ade31082c28caf1a4432b4eb58bea18022d4c5a90c153ace30582c71d6316a432c45998b320ac432982c69d370ad475545c18dce170209bc1251d3604da310c6570d2218222d0c6210b423abe2cf80009d5b0ad41c18eab858e0d9c754c6530dce19c2332c6cf0cc9165632485950b27164c0004e97824a3a5a753c449081117fe2d485fe81ef000407b812e9d3f049474f4ea583ca0e0c75046778d2219da353c4090d4e3a8e35e86748c07102430186e70d453a8615a8367036e19dc34886229d3f05d409b4e9d827e04d2747c4091d1e06da74dc6030b32187c0db4e999ce6187a74bc1e5036d3a5635384088beb1b942fa4e93856611342ce4e759cea1992748c409036a3a3e3538e8d8d7a188273cce7905f53a2e159830505f1167617c86650b3a166e2cd80009cf339e43324e898cc23a1e37286489d0b0acc2044e83826e39fe73f86028b4b102435485a38b4a168c00040f78bea1b942c9405181ee0142740c2c70ca639fe2cc85978b2e000273ec6a31cf71b9c3294e798b3a39de35284089ceb1b3c3524e738dce180a738c125026d06ce09381b29cdf0d2c0cb8427092d) (q (ReplayFast.packedGroup 6 0x413e0cc834f092d408615b82b9090a4082826c411081a13142658269043a090a825c2b705720cec2028398a0930adc1dc8398a08f0adc15c8353067541161a483ed0c85410e10984faa08302ec0fc503f86aa12aa81ec54f0a7d40ee2d9801ea0730d5425350378516046281ac2d31f3d40ce1858fa0a06315742664f9b85123e6a817c2d9057940b603c801ea05709e43224dff9bfe0b4c6f9502986e62f727b3c6510d2a3d9a319c397017918463088632a04f048c0938ce28ce716e432742fb879e0bec3398366a04b0a0c05d811a85930b2419d5023870a3a6a810c3550671407e1aa8487034212aa80ec2d1085e0b0c80dc6570d61406605782c70bae196280bc57309dd40560018e7b0b6a39cc1628021026a0de405f81d7017939e61598e788cc704940f18662a027021c0078f5320230184807c26b020d400e22f9002a01b0eec28d500b813e0eac063500984e2080431e500787ee013c23180ff0de6152a802c0b501b1400e0c9849489db0a14276857ca00309b4238855c9fff0f0c11380dc9ffb0ee41e080bc9ff70f0c06c4ff98bd6031a7fbc3c30a393d2e20784409e83019c03081a5012d3cf624d8476854f0a9c7a54407854e3cf211ec2a704790ab61538f40848b0a9c2034243854e0ab20eac243053a09120e9c1d50546074a7fac00f019e3f9209bc175026d3fce01a85a29e033c040964ff1855e16927f7c7970f26117c3b94fed856e105a7f5ceb90d2e3d9a7f4c6f70add3f9e209853d01e614fa7f2c08700593f8e07f8fe1928a3f7e2d685ee9fbb084c1db84fd1fb7125c7ecc65d0dbd39f60928e7c9faf05240994e89860a3a2417c4fd5831a11fc1a78fd3892e3cc40414fd183c606ca7a9c00f1ea5173e2e782da9f9f17d40964fcd807e0bea7e5c5ab0c853f2674a8fc79d1a06ca7e2c427025519d600b8f1a886b00ac21a802c8ca7194c33a4f0983ce3c227e1c44902ea2772770c11d04ae013c7704fc1827e04ca7dfc0d900593ef60e3812c9d6b3ad409946b3826616a43594a1f85661672509c41d082d0a9e50982a7143d3eee32b82c2943b0c0415e4a13943a284a7dcc5fd025514be374852e9f6f05d40994fb58076168a7d9c451024a00e418382f69f631e4c3cc847f0eed3ebe37686409f5b164479889449f570bf41ee4a1d86da28727d4c1e31d093e9e0958fa58bee39cc09a46639cfe04d2329c6530cc53e8e00f82c30b7219627d0c2d11f3f0b0c7cec6650ca13ac61688eb09f3712242c04f9982421a4c32185ad0bba020c14b80ca9f2f0a1c08c4f95859a110a7c9c21903ed3e4627b84dc9f1f19dc1b34f8d87060b1a7c5c6ed0c793e260f281349f0f09fc11f4f8586aa12b27c1c25d047d3e060f381b69eff12b4152855e9efb3abc2f380e49ef707940d94f7986b612b27b2c3871ec93dde1c182c49db33b642b74f7586f20b1a7b9c5430a7a098c2af4f71801e00c27b6cf6d00c107f640181fb83fa0a7c0fd4f6f85a20af27b6c26b02d93dae0f28a648d4b110c21f82250a31199674382bc8b2b165415e42f785ee19943524f6986aa12a27b3c48f085d3cae2588f2a9ecb07ac0574f63842619127b0c13d02553d7e2e980ac83d316ac37e41dd83d2077432242ab85660c141554f5d877614627adc1c103653d6626e842902693d5e16882c49e9f3c142b74f4d810e00ba7a5c23d1e793d1e2d18f458c4606ca7a1c65d092d08f611d823c9e7b12c42a185410aee15441564f3b814606ca11ec23d05593cd629884169e6709bc0854f2f8db21bb42a44f2986da0dc45dd4f279a2a0dbc5e34f21829604aa78bc3d105960de417d86731d9d3a2674482bc9e133ae4783c6cd09b93c162d786fe9def151424684649de70adc7844edd86120bda76bc30505793b3e1e883669d4b1974349490384f23b7237cc11d1ded1bbe08e8ece8dcf047448146e584ea3bca36ec34d1e991b3e08f8f348d8f049475246bd87623cca35cc3f11e411ad608e8f268d5f0ec47a746ad8b123d12354c5871e511a7e1f68f3c8d3b16147a146918b0e3c12346c5891e2d191e10b81f489ff161c27f44fd8b0e13f227cc58709f103fe08e80fe81fb047407e40f9823a03e207dc11d01f5040608e81008adb160c2b6456f8b0615ba2b5c5830ad501fe090807e857b0abc15e44fb8b0e13ea2a3c5850a8d04ae091812a858b0ac4162412d824604b2042c1210109020609080808927162424944918b12124224cc5890931032e08f80ca818b047c06240c7823e031a061c11f0185032608f80c88a9316142a4454d8b0a15322a5c5850a950bde15982f685f30acc17c42f585660bd217dc2b305f512562c484948c6f191c31b46158c8e18522f9c6470be51a1634e868c8c731a7434240018c720002312c6390c49175e31c85d68b7318e42dc45d58d2217522dbc6910b6d115636384548b4f1b1c2d3466b8d8e19aa308c6c70c211a0e36e86828cfb1b7433e465b8dba196a316c6dd0c591a2637786888cd31bbc33446318dde18c2020c6f900811a1e37c86868bcf1af42f346998d9e1ae22dfc6cf0b7d1a5e37386ae8b6b1b9c2da46958dca1ab222ac6b508a91026354840888071a7c20146938d32100a321c6970805190634a84028b7b1a4c201429b8c860a6a2ddc641053501062dd80408b4f16f402040018b4e00021b3c2b506cd) (ReplayFast.packedGroup 6 0x309a52bc36f14ad296619a82b114b20b4c1b782c30ca239ec2fa8e871d720af4224845b1e4230a252cc2b1225e0b441b7833514b23fac898c13f149144be1b78a54978b409c5e2836f17852f16158912f05a60dbc1618e7b1d7211245e2512f86de291a7d1c08718453d9e16a814b1ece0b0a754c2c3037e3aa2613cc23184e01dc16a814b1f45448e88c911aa2430b0c73d8eb9223f11246ce511b9b3e44261b88bdea1cf000c09e8f612242007a7e7c36d17d93ef61b78f5f86da2ffa73bc2d305a22a2c20c8a8888cf102473b86a10c9a1a642fa846705793ace00f91211e4103be00182ff18460d5c04b8f41054a03bc0834ea99f9e1942748c41b16fd388e119844b1d21387e5ab911116a1355675483669847000c5ba90108bf7195c8914435800644bc04d9109010e2dd418c911f086a02fc19a90f505ce00bc09c85fb1807300c6088e4906e6387a601cc032236388a601c371223a300a2fdceb31ebe0ac42fd8c251926383c7328e6721ce35ba2fdc2b10bf62e7c5fc8c21184644c45e745fb86e63ef46f88d5518f617ec7468fd09ebf0ac467e8bbf188a34a46928cdd1a4e070c8694eb3941a0ac48999135174a30cc61a8bd717fe0e1475981e31ebd44d6158836f190238f46ad8e391bf2439e22490e6a2670ac41b8836d1736301c5f98c09179a44c60e090d38892434a5bac00305fe03bc0304b37a1b22dd41b88b36a25f4424897809c96df43645b746eb8c4a1baa897c0872026447c21a80cf21e910d60018434a1c742cc871512d86da2e6a895c2d3058544a601f8e7893b70b544ed50b9a17200ba883d107005518162248dc48907120c3028fc0a24f067c121512586de2f827e2c4491b59119e7e28466a2470e14163510d856a048c1c282c7221a39ec3518c26a243057403b8062a23f0c6420f511d86da446e1b78c14a1bb0e1486e511986da0dbc5f65117891e407288ac2d10bea3a1c34a812b1ede11842175113870a0b12888c36f1665443e2cc85f6a21b3a6c16383c70ca20bfc74383011edd442e0d2816ca21343645a8510781aa03641e0802ea20b0c941224649889a1922881c00305c600c2880c26502d943368668b54a1ff2d542268b5aa1fb3aec16146a7855e1a9a87dc2af21c23c9a87cc659058943de131823ea1eb0c5c12250f385c20b2a878c261020d43be2b9853ca1db01841358062a1d70a1c08d50cf833e025a5b5d0cf167a06fc5b550e9825a3f1e7e385fa82d3157c766853e82cf05a40b3824285f30f4417c50c98ae64322873c1bf21a540468088062a1cb0b7c1c982caa1c717f409650e1807e000286fc1c11ef543761e38e9aa1b7103c2068f0a969b195c1634b3196622d3286ccb3306e62d7a86bc2e3059516761e8803f0b393f460e08fd0a1ab04fc0e0812ca1a7078c7e450d1a0ea1aaa867c1c7166543362298b6296630dcc59850cb83ae3b22864d09108163dca750c23307a63a82863c36d06de2cf27b1c11f1ec543162288e789f93049c7e44eeb88923baa784c1271e11165615785949e2f00fc78b49038b06240a1bbc3b106ed3a962c48ea49e3b047c78e4f2382423c8a77dc11f1df5416609090588b3f049c2cf50c3807a3a027f5c4491fd53b861fa8ee08557113415546e587f61b92857c271215d427e0c8909e8cf7048433d5085823e4212860c12720f141160909044a01309248044eb382463aca85fc2af0b3542ce09185a28dbb0ed436e46cf8b0e1b3a35dc1990d7541d61589074a017082c805500784b2401a7f2c00f1fc91ad62c286b4a147130c8595057876e428a24ac34f092905661fb905682af05641548156a0870edc821500584324012764c4b31d91405e25990168d3b0fdc34e46478502191a83ec28320f942f6145857ca1770a2c08d4ff7844e3fda7fdc2271ff542e611180d8a16f126c22050b585420aa40fa46bb869e020479884948c0b1aec30250b384d2156a858c19b02f514e613185390ab542be12482010b7542b60ce90ab850205ea854c2a9214f0a940e750a5819207bc31585d8a147084c27e50a180d20cfa84fc04d02c919ee12581911ea90dde05080cb06ee19ec2ed509d872e0b2a0adc43b02b53c761db82131e39426e23484169e4706641a78f229d4b0d3c7528590a1333a6409a50978c6e1bd284ac49b091512560cc8494a1271bcc07f4f63876e3d8a2b1c56309bd424618c82fe9fbf3f7c042508f802e25a282cc20f20b1423620d8501087d3bee10983b71df5422e22685a49e5f3cbc27f5059802a065482c80caa11318ac0f650878c861a0c1c650858b0e084c1db8fcb09f9420e2d685ba9efb41d4793c659058528367948f2693cf04747be42c185620b4416049e3941a279c09f89e2941b04f40a58a0ca10328840e08a06a0ff0ebc25b84faa0fb02ec08b4f71812a3dc404b507b834a026283cc03b000141de33c8366a0eb0494000507386a60b2a838c265039d3d261ab8f48942712bc509506f84da066c0b5506d86a20bfa835c4b10a9e1502834c2d902963c8421786970bed419e0b787aca0cb131411084cca0c711243504eeb9cee1aec775506182c604aa82fc2cd0272111282ec4190645188631082c2a0b7031c82cc5dd1e19415e12d85488b4316840db50558bea028c096417187a60d9a0b7c16f054a05c2829c03100560ee4828c3610489))) (q (q (ReplayFast.packedGroup 6 0x333c5ba8d96a0f3349c09f86018c0217d40774adf883e2b7c6cb50338c4606fc0d981e31a85399620d8e64983f309420d8c1e9f7b0dcc5fc4adf95be107c5ba4d3186e62b9a048c41f01222c5256fcccf1a622b7c20f8d8495bf182420f8d271b92024420e8adf083e2f927dac41b1c11333e667841f1b91333e20f8cce9f4b107458e4adf837e2b7a7b7c5730a852eb61dc8030883f2eb420f8d7e9c33071c70c4bad883e2eb420d8fbc9af3316404d8cae975b107c6bc8f6f06de2fec8138bac9f4700dc0004bad85622e6421a809b000200dc5d64f6f86de107c52b8bfa9af3107c048836f15d1107e6bc841f19c935e620f8d7586de2eda691c1a709592e461b7836d15d92b860df8aec8c1f162c0a7c14f0c1e1b2a20fc41f1722049c04882b115c2168c01b836f161d2ece20e8d9e95c3049c1588ae115cd2ebe1858f6e974307040df8bec972317f45c88ba101de04fc1b78d74974302445738bdf006e41d421a8b9b97ce106c7e74b9197920dbc69e4ae1806e168a56fc5fd025e351c0b18b02883f107c20e841915c20dbc6cf8d991962026c62d8fa31a79107e56f841b1722107c04d8fa4883f0dbc6cf8c5b0bf6107a5c8cadf08362b867e78bde95bf35e469182ff078e02448118be715be2b845d7903317652b7e09380910562026c5d08b9117362b7c204830b1f69348e6918d799af23e961b78cb09af3026c7d28d7906de316a6bcc5fb06de18246bc4d2397ce2eac180809b172e348c5ef4fb58c9a17ec7b78b9a9f4b0dbc6cc4fa39fa23a646934e238c4606d220fcce50c46388a048c091083e365a711cfd11a7934c61688fba8123107c0488ba99b922dd61b98be494a73e9407746b3891e0524359842e93b711242d246a38a0e2ea2048ce2314a6107c6cb9027083a107c04886a306023dbc32690270562371c30284088123107c15f8e1f13b634c404846038c06349a077c1bf025902460778b7501220cfa7cfc1bf1f3b078c7b3c13d1e4f3e940964ea980761692529ca53066a387a713c4351b2d388e20f8cce9a630c047d04a5394a6107c6754a53883e294c6678d311afe2f7c0df902719623acc2fe8ea89a63409c4edc2d113b632da667c41b1b85294e20d809b1b86365c21a85a91b0a317c6938d4293b7301c793443585a23c9a20fc435057e388c20f8a5313b63442529c41f1f3a34c47139027013610d415f8ccf14a63d9a20fc41f1f3b10d467284351afe34c420e841b1c46409c21a82b1037e38a46cc86ab0bfe3aa6096813f1a79388e21a8ce51c4634c421a8ea91ecf0dc46fc4ea99c4e34c475484350136388c6679027057e294e7b38a530632366a7b3c1bf1d6617f41b8812d1ab604fc7154eb385623ed2667c371199d3aa6711841f88ae107c2108d31086a35d2711c435083a366c21a8ce5086a35fc15884351c4e026c6988e230836366469881bf086a34f409f812d0bee443c7398379070604d48658da09c47409c6bf81bf1b46388c6584c23827e04b24edc31913b6308c1ab90a08b330e0c2cc4e778706079471ccb4d026938ae7158e39083238ca715c41b083a38ba714d11f1b35389e21a8c5b1a6210d46ba8ce50bf618246bf8d799a4e34f26bac3711aa935be20d8d149aab3664699c41b1b3d2d365a686089a4f04fc69345999ef6166430f4d31886a2f7a697c0870055301e15890789587021c02f4a5785a22b441e38ac305fd10d61b78bb706de3f3c1b7841b02460afc21a82b114ae00ec2cb8e7b05860b445f34a57980e0bfc09182b1083634bc52b82d10586195c20e840917222e8e04d8baa97232e8c2258b909a5f301c86e82fe980f301c88c4d2783c604d2691c2d1184f3e748894c0795860b4420d8bd586de2f9a5e9c659058d2f1612686bc976307943054ba9872a405a5d0c09b17452e465c883db17512b461c28d552225295e5d0809b176110d65298e1f14ae10d420d830115a23e7c16982d1225d2b4620d833506022b447cf4ad39a8e11246a44ad186320b3416890f51fea0dbc614910d174110d65298435060240d454dc36d06de296a52bca530632387c52b8a9b066a2f12563c2d115112a6e19a841b15362b0e1808f9e95370c641589027059a0b446978d3121ea11247fa84090bf6311a52bca53060210d481a836d1519294e70f833513b6294c20d841d0d4634347d18ac31c4e38ac7b38e288d47107420d8a571f460cd4813800315360b4c16186511cf616cc2fa86a302963aca351c2b11cbe1a8c72e4a9b866a2b445698acf222e04fc54d4a578836107419a8fa314ad296667f814919b1295e6938a871a463494247901d02923372529c9db1c3e10d46cb8a5314ae2aac16982c30ca216cc2fa90e705a6308c03b801f02962f441b98d7494af294c20f84571cee295c16186510b66308c03b801f14b234cc0a48cde94b30dcc5db4a57951a0dcc5234a538832295c52982d3058619442d985f521ce296416982c30cae0ac48138d6f06e610242248bd294b30cd46bc837317a9294e56a837314a5295e19a8d27150e0b4c1618e7b0562409c52b83731a51295e3518bc293b7387c19a91230836107452b8fa3204e276c52c8c271c5e37d4563814b1d52301a613c2b12241296655282d51b31276e1588a811a263444687844913b5295e891841d1c3e0cd420d90271f462f1452c8a5706de) (ReplayFast.packedGroup 6 0x8b416b838187023ef273fc03b1cfd45362a784cca297079474f4e7f9cfe3a7a881d13b17dd02ce0599102a2530f4489451499a9e113c6a45147889e2ada8a2cd4320f2370a8a1cdcd089e371a8a0c03f00762dea89fcdb508a6373289ecdc1089e36ea85fcf511bbd133e09384ce8bcb049c85f85e501d144ee17c800b001244ec20b84af175144ee17c800b0012105c25791189adb0f446b651399df213ea89bcc4d03ce353289ac1e303ce35c2697c0031a5d3f1e7e380eea2672a4486b8d448c7318e41c74f8f878e3e3a897c03b0da31b44757511f82461aac2ebc5d71ec9445e1b3852909bd443e1988be2a1eb002417c800b082e12bc7e75063807619863308eaea067131413481ce9f87178c3804fbd86d60da432246d18ba602ba2b1ce950da2158a7afc4af1d053d1e21e858e9d23112c6f24e838a02132a733c50109dd397e17191031ff611126fac28503e9346e2798df509dd30d601e8b56985300fc7f84c1f889a3702608c545182128761668a1c983308cc67b4c1183721332216c1e31d050be6048842d05f22f8256fc1c31a35123e1b78da6885b0dbc7af82f985f22f741b782f91b09102e091813f18210be624782f917460dbc17c840b091e317a205c09b196d0e5e205839709e50a2614484890afd0be617c836d18322f9217ccc19085a00fc0938adf183e113418282f895bf0aac56f4c1986e630641b78fbc983310b401f8127055510b661a836d18523064614842d17d130d65f28c2986de10b41b98fbc967719ac2ef442da11630d4614836d06622fac5db8bc90666049c1578b3b027e10b472f4c3586de30a68458333024e0abc1988dc708921aac8608b5688cf0abc185816308cd2cee0938b3b0076276c61a841b1851397e09382af08921aac86090c69cbb078c7a345a183d63002267c1e30b410b6e27e84cf05b52b560e18fc8891f2b542478cea9cab0c6c12244838892120a5bac4510d552b5656a848f16e939261988dc69c1b00fc6c14ccfa22e443a634c03f1b79307e5f48c19883a2fb2608ce7f1f6d2dbe196824495ab123c6c2906315aa41e47244ad5891e418c60c8b6f060a02446088c1f037e078c2478003036640cc30e85d50c9a17d415e80ef059a04e409e82cb06f202b405f8031159e106c56a4c199cba2b7c83c8c6896df123c0488ccf16de37f4702833316cd2dbe6679063091e02446088c19037e418c0f1848f0366187c7398d271caa0ccc7488b6e999f418c24782af0122397c6fe8e05199e0cc409f8fc31c19397e247809103c6304472481bf0366187c73984651a4e39541988e5f0836399a724c48f17c930467248c11083641e47234fbd9f7a3712873c3db212131a66348e0ea0c7123c6a14fbd883a37227afc0911b4d306660c833316713a4e5a583371a913a2e150816c9ccb048c7f84001a04e0002705c451081133161ed82fe891f123c1b790e69737182409a448f86de123a59ec44d17c510b6224842c891f123c5ee46038afe13c2247c36f176e049c247844d17360abc3018bc88ccb0f4474946618bce03a217cc2f91e2e1984166866496772cf420d8b3a8d2b43d417f44c9872243ca247c36d06de3312232c1e31d3d10b615790630d6e1a542fa848f1fd610b409682bb09ee06e426484649a2308cc6d944c98a8a1322662ccc517c6409c6884df5850a15fa688cd11066634941578eeb166605d45e44d2586622faa688c09117c133165f3841b17d92ee616f83910595107e01f83d1089a3a2a17cc03f05f102460488bb9083e382c20e8e0f1f7a37c25dcc091083e33145dc837117e533161b7841f17fa10747af4c69883a382a613c3df0a852ee66fa841d1bf10246048841f177233f41b78cf88b3b09fc08b40918122107c613859d1bde3444634809b198916766928305089a399420f859d1b09399620f8d788b3b048c158859c984f309c20f8d7e984f107c6929029184e107c6c24d25883e02446c14d1182463442241c48f0905309e182841f184e0b441b78bfb08362ffa20fc41f1a4a33926aac2b10bf717ec2044d259cca34941b88d55083e2eca6adc66b0d252e8e5d18b969aab355420f80911ab6443662d809b1961356e09382b11b2a34f4226803f21a135666ac841d1ab52ece5d98d9aa1f716242c3842c9aab355469283711ccb107c6cb4d559a4a355483c841f1a79355620f8d549a4b107c5ef41798c2e05e2610d0571e32032220fcd251cca447c6108373083d30868868c2122660b4409390fa984344bc20e8e65223e44d41b98c20a26b44cc88f8e6520f2350a899d12f0832447c6e1512fa23e34946e251218b56415a886d10d083a399404883731b79447e1b78e64a22f106420e8dd2a21f373c20d8ddaa12f425c11c510d9a4a02446dc4e65a21a2f9272ece5d083a10647304e5d9cca3972886cd2521cf2fa420e8fcea1bb36e420c8db69a2300fc6884eb185623ac2865c373177d3ed61b78db49a4b34947da90a186da2dd2692c12701223494845cdb51caf0dbc5f14e559caa106c72b4fb59c4e106c88c8dc89c4f2f546e14d25856211341828eb09a2b36dc20d8dbc9a230ac48454cd59a22107468a441f9a5210746924091883e02446754ccf9f6a383a610cc930136335256fcc25083a3082048c091083e2b7c62f809b196e00dc6678123056200047134ccf883e)) (q (ReplayFast.packedGroup 6 0x153c8b0422d845a0b5c11882d106de2b441e88be285af08b452b8231880e08b42f28d44845b2df416b82af060600fc1168c69060608b4157803f080e049c33885971baa39cc6938cf4845b0abc330823304560f4401f8127045a353c259836d1a9608c486090c50cce352420f8573207a351a118c1271f7a3a4a116c2af0cc208b4118823307a200fc20381270d4e43842cb89e70372199c1b7836d1ce6107c50a8d270cc6051c0a181cd0c4e27fc31e4a159bae374c6678dcf09664532181c3031a810e0612f823e8607101c6db8ce920f22f8a16bcb7d080e0abc6d2803f07a21984118822d1a7e36a450b8a150d4e198c16b859f0412050c1818380885b049c216466187a200fc09386609cb706fc60b4e51883a3bba6b5c2d9029640b2634d1531a992df66348b7d19ad31a66348b7d055e0ccc1988d6b024e165c7398dad969211946784d6b80762d22634cb7d19cd30e601d8b4a96fb2df469f84071b52307683c8be097b70b8c55b4407880e453c2f2c3850a5b078c80c44078a5a101c15785e517b60e1c3388c1d0b3e350260ec671024e0e1c0f3912f06662d2a338c3872206454c3118f811eca038c2e8867106cd2f6e6a6841b024e0abc5be8dbf007e438435384cf0cce06e4119841f1bd61b1c6ee45e58a5a101c05381fb074236c41c381e7100a3a844018f2b1b6514b61b684071b5e0abc6f3852d18d2454a296c127070e079c897833316bd101e2968407014e0abc2f28501083612cc2cf83791dc613cc7418575042a07d22f2c407223a30741b682af0b3e0de486b8ab31a9600fc1578d6a8a5b101c1e8803f055e0db42f2841b095e0dbc741852d03721a9c5ed45e58bca0dbc61c4d6b827a198a2f2c3d1007e1792296c453083608cc29645e584661792353c1271cb9101e35384071ad636b420d8e4386da36f26d6c4b3055e2ee41b68dbd1d0606e40938d4103c606cc31185a300762dbc5aa4d6b8d4e101c6d24d5f8a02405a60ec36d19e5101e5be840698372ee48824b7d81be029c1998114880f12cc06f80a7223a14045be857309e242d425985010ae613c40eb901706f2106c7418c11037209a410a81b31d9a101c7c7862296fb447420d84b3055e3a0c60881b90a9e2cc66d68d3f21a636aa353cb310d4e37041988db296631a9c60d841b16622df260dc23307a61a9c06f8c1d07ca2df42578c1b056e105c0ea88189837140425780a71abe078c750837909e613bc2bc81f5042a3a0a5becc1b04660abc1b68d6b099e00ec19b8b7c983b08cc1e980df183a0ae479281d50dd53076198911c8d4f30746f28c1d0d4e106c721836d1cb5390e20c841b024e0abc7218eab06663aa45b14e4386da394268ac36d1bc13076353842116620db468a4c1b86da390a598c41b223a0ccc11983d3024e0abc59846a78d4e37943538c1d06de306a60ec23307a6037c15c836d03aa378479686eb87c22062353c36f17e20db41b783d30466113c3538c1d0a5b12bc7418c11037215140da86eb0a5937d615c800c9663418c86346a7855e08cc2278fa907a6029c3538379166212bc6b1c5011d0613cc27782151be92cc61b68d6306662cc401d85e48d4f113c1e981270d4d3e562a784789e23126c21f4f0985ce3fd2742c54f08e90b061b782c09ceb0e0c67a46d79cf639cc1618f9502650b0616082f922ad1b1e258914c85e70e1436382f320451b1e0938e808caf0dbc5f7462f8c5e08e2160c36f0581182e73a80ca8ad3079c31186d31f0206cc26f84dd049206ec2b484ff0dae08e22fdc2d1027e182a160c2c117e102ae08f80aa8a57114c6c142c186de2f743638ba30582459c81382af070a43d45f48bef03ce112c2048eb91d0a19dc366911685832f748b386c717460e14157865705822e8c813852b0bf5195e005800914263f3a160cbef03ce3c441c2902705f20abc1608f09081213dc5f38657093610fc16691129e23149433886790d9a189426f8527036d14ae2278bea8a4b0e1c1b3852b0a4a3c440db46c78d8e39fe1b78bf08dd30aec17a459f807e0f442cf46c7a28a453c73f83d304661b1c88c800b00120dbc374844b17de284c5f446e986de39fc1e982330d8e446481382f9055e3a5437484af17dd3e8e1578fa28bd317a47624e7f9cfe4492608c4af0a021312374ce8d0dd206d4608852ca2d3112c6d551679cfe2f828b2c3d11b81458e6d984531b4945866d9844f1b5945762a784729f9b0f447e6514586de2f7289dc2a10b0139fe1b780b317b9397e24d84428167458489d8e7f016644d4053915d05f233ac0df91450366187c7398135027204f472f8aaa816745848ae8e7f2276372c62f81e519d606fc0d9861d0bea03bc09c813d027e2aac0598dc2a2c339fc6a14f9582723e528afc4511b8d45765f28e7f86de39fa8adcc65013633028acc1cf044213128a8c21703ed443e1458580a20717547b24e7f9cfe2edc881836d070e453c0f1812705f20abc8878bed17c645441988bf10ac62faa887cbed223e45442298bf09cff453c09382af220607945d19159221e2fac5f183331cfe2cca8accba3024e0be4894845317e2455e8a88fcea2ab00c401681a902a9454e1c381e70da3049c3684563889e158a8a8c00b00123bba059c0b321ad453e1b78bc89f7b114489442d7824e0abc33184cf0b2a167c0a181470462) (ReplayFast.packedGroup 6 0x169252bd027218528e68138eea9457409c73c4a27a04e3faa50fd027143d0bde81382f68557409c1554597a04e165a2c9d0270b25166e813859a9447409c75746aba04e1aaa50bd0271d291a8681386a08813409c2044a15a04e3ae2505d0271d0116561698594941312cc8774595a04e16522d1d0270b4527fe1608d3c8cbf088c32f49f985822f7a4fac1a9013127ce14e81ce93cf0a0c05e8114920702f408b46d589e615f2368c5352179173e1d980190852173c04146c78e861d1400646a584d605aa347c1a302d51a2e14091268d0b0d941eb466f9e0613fa072c3d101c916de1b185b68c2b185451189f506e628aa30ac61513e60dc4513461586da0dbc4fc43479fe62e6a188c26b0486068c0d2802a8247099c08540b9843202e2023c2b1027e048c1688fa1203a1a1416186511cf60fb42fa812d04a2101c023831105e23ae2188c34703260c44337861502c91a167d084612039198e15a85a28c931b347398e7b070607947ac8f768c7b0e0c5d840b9877a02e231bc13d1d6a04b2313c627194632841e78c9e8c4f34841ea83d31a3d184e6bd8cab07aa35a2303c6071ae632a41ea8d668c0f181c1e983cf194d181e6b68cac85fb0bf41f142358c6208d22eac249041218ea2e9c071022916de0d680948b6716cc09e9055004115a61df85148a4b106478844dd907e419c22f883a885b20e415d882c86d711141b4c43f0356054a16bc51107860a4605e828d850607da115c27f0481078669e914f1a85076e1198d4e839b34f409bc1371a9506de207821d044211120a3c26903a105163248ed68287103c352413786e62f22092cf01057902b66ce81751a7902ae0ba8d8a803f007c52b82af003e078c09280ad0d4e3abc2678663085a09242e9813f0286051c13980ab13fe18f4313836d06de0732056c01f015a0cc460e8ce6815b0db405640af8666339a056c2af003e078c16b8125015a339c6598daf1a4e181c7398e8d1d7206dc8b08fc504560f6c8358daa815b0abc00f82d7024a02b419981db0d5604dc64e8b49028a02ba09bc2af024a007c3558449089e04da0edc5a91a4e1b4209bc1e3027e41e48748bed17e22fa40dc8127883a1b1a056c01f19e241e45f5401f83c6007c1c29018803f007c056833119cd02b600f80ad19cd02be01a8af8815b0dbc1b680ad03c60b5c157812505de2f0419986d1169219e436a86ab06d60da4057838703c2149426f84dd07f60f64347868b0d0a18dc2d586ff09fe0a34148856f047204da057c005057233d47968cf2803f0dbc00f833117c1007e0f180ad06de0db400282af024a0bbc093813d03b604d487486631f4e182473981b9037a16dc2ea864d1d720dac5f58449199e02bc1bc838706660b2c2b482cd006a0af400f8349213e184c188456996b22d7c7af8b60824f0dbc1b68005057215a44818379070e049c199836d000a078c157812516663a7c3038e731d1a3ae45f781b3089e11240dc8ccf059628541818bda8ad30b5c1b6890303c60abc092836f06d2279c05780050572174c2ea8e95089e15a4199812693cf078c5998e9f0c121754057490386de2faa056c5e501591b462d48dac8d2b06fc5994671836606fc525466187fa240a30ec2b316e918361598e0a8baf0ac42d1437787e20dda2e8c1211d49158e2c48f22880f0ac47be430385723b4a118c41b182107f620c90b682bf003c7a640ad815a339c160815e83c30e1c2eb9076828b11242278cef21ce33da0a0c14502823b6a0afc1e30572029c6768331001a33c41998b4902fe05d43e28c1b03f502b6056815f06620ae4160800d066604f4009817f03c22d646e8815702ea1dda0f0c13d03c643a40dc81c1037e07f41c381e083fb0ae4160800d0826103c0f1813d21d206fc0e081b917da3a0c5f741e185720b040068333014e1b4433c864f06ce0f1c17f8301057a0b3450b82ca83b704f40f190e903820ae41578da91b5e049c88f8f2b22c1057e05681e3027a0c0c87441279b5236c47968dae815b02b466b80ad03fa0ae4160800d19ce078c53e8ced1692435c198817f19e205d481287c4815b07f48928231015a0de489940ad84620ae4160800d045a029c09382af194a35145488b4b05c60cc46a4815f220a2ee489b8d4d0ac60db41b78d4f07b602b20afcd451522435c5048a0b014e049c15780350b26168c2fa862306da352c4f381b901ee06cc096815f02c2076c0f0860c84630ae4160800d014e078c1b6823106f20cc40bf8127055e198433881751d3e1f143038e7303f63a3475c81b30892113c0dc8a15080e435c559423184620dbc15c82c1001a0db40f18127055e1b4433c864f06ce0f1c17f833106020af416680ad162e374484886ab0892373a056c2cb081e029c50b81b90366187c30e85d10bea02b409680bf0272111401883bb0d2a28e250bcbed13cf104c2078e83099614341ce46d18b522ccc2328d2484630abc11883790662049c33080350b2e39cc23286719ba2435c55846619486435c5ac4231855e0dbc1188035166508c60f186d083fb0ae4160800d03fa0ccc118836d070e0de419980a706de305460b84078826103c6b14303837e2f82118c36f182507f61998da905720b04006833306da36bc1998d3f03c6104c20780a704620e840fe42319a7e078c157833518223a0c0dc8b311f92)))) (q (q (ReplayFast.packedGroup 6 0x297461e8c558296315252ec13d14b91d2e3ef873b048a0d5c1a983551bfe1f943f984270dcd15361a883570686089c2a6874a94bb05240f28d3494b3296409e814b1aa51bd600c87468ac7297453f454d844e1c0c112873104421cec10d873f1f52143c25a800503fe0a8c154829f060215347e385630e6a018c094810b1e9a2b8a2b1c009000a05b461984570a9e1d4412086c7036209c41248a7f0ac6052c52c454d8e06065409081ff05460aa43aa858504aa0fcc814873502da05ac22b80430a9a1bc437a85ad1eaa020413b80691de21ce2814c301000a103c0ae8129009a118c031847915f9377e3d68ddf107d2afe40387f103622062542c13f1509297655f81e514ba2a3a55fca7b037e2922543d029150e29740df877d027e2952543ca4715072a0c5478a89150e07943248abea0531f7c3bc86e703ca04fc5474a5d837e079452e4ff3827e2a541688a96958f2a0c5638a8094ff3fcc53f502784662ada6ffc01500361c6267fccff1bda3fca07cc25301f12f163bc87e50ec2006c5e24ab99bda2ae455d82d1157937b66ff82d505b237b267fca7f19f60b5467f4ff3952604fc55e4ff183c607945d34feb8efa006c3fe4a45948a1f92644cc891776006c54b8abb14a22a0c83c8aca97771df4054878c948b1ff43c28829015231440518a451775322663b8c8905b229a2522c13d14893f3e0d88b989f8f010c0b5810b0e6a013c3974fc580e63bc2628cc5118ae0e0c6294fbd8e6204c439c4bc58e762f143f14fa9844e0014112803100560d8428882449f47093412b8253129d3e561f689389f1f12ec10684fa9f070b2c1c98b6e81ab2ad467a8d8f17de06fc0f081fb18ca078c06087df01aa1cfa32bcda10cae372a7c0c53308e50cae19582449efb101c0f04f6f8566169221ec013002e00543f28779087a055a21dc43b02ad152e1a483f30102152c37685c69ecb0d945128ede9eb3055c00280230446033c0aa824503463d461a880629e9b0294051872e9e8b217425d87f69783104c20781d3043e40ca1b4c157081e0f04111836897772ed45dd8a4717820b640a487849a6f1e4c3ca84230f09341e002802d0826103c880816d054609b40a9872b1066131c3fb87970032296a4f3c9e7023134066808d3703862f0a506ca0d1a1a432c6944ca39a0e30646514f01800a05bc12f8f009dbb3bac76e8dc89e7712142bf4f23a0523632788c1c715d13c0e22b81630612419a780d10b00c13bbe6bf8da3046632c2775d0a12212365a76ed1191b3d3b6e0d18ed784be05aa766c223000a019c03081a31c33008c0a94e1388de05ba615cc2b037e071c7094c2b985607045fd46918146032a337c20d0d2212e43374c3384da11b40d3816c97fb2ff40df8e1897fb2ff40e08c329d73097c07a4af795ee327275ad1651b993ace65a83cf196d3ac637981589d5f09741154ea9961e0c145894ddf902a21042918ddf1642058c67b4ea5853617c407e4af795ee058c65d4ea18092012c3d64e9f881e05bc2398e95834e05aa740c04f16312f5e3b884630ed127de13f8f8291032e945eb81e317fd051e002814707760ee41de839307221eec3d4873503f627dc3d1888120a600b40d48155178f0a7c08d4147882600243d882cb077e0b841e087bb02ae1cd43b98bc7028e3ff427987a31d02135c0548425190629bc8348c4a828f0b2c1e08735077e1eec10982e10746101410a8e93014e0a0c0fb84d11d2a1c3400a80c90bc21b8483f90430f7a12d40a34e9580e2429c04b4e93882607ec0fa828509dd2f1e0ab87730e6a1eec209840f0f3e132c25d80a314b62f1c0a58c2a9d030f0439a83bf0f761ec420980091ffa13cc3d184d70152325a4fbc32d048a001415683bb077a0e4c1c887a90f761cd40fd87a3110225be038802c9103055c3b9842900361b9e54e8adb03ca2af22f1c0a1080a178c00986e71d0221f603880968dcf004c1d18405023e0fe444086e70806010c2f980990c7e423c43e488186ca27da2f1c3a3023e22041fc85e30806162414c896f130b038478f45e38be6178c31f80cb0416253a440c3a312ae26141058f1f0196037c2ef85ad023201a403888811d0706640414e8192ee005c44040d5843e035255fc61f1e752a36137810694b7296c53f8a8d0386291a52dca5b157e071c5264a5b838206fc52d4ad995b22a240e08abc9cf312cc7b74e5d879e28aa60fcf51183e42fa17dc03d05f52d365a68132904f209441384169c170c9c1224dad85f233926bdc58304f23c3202bc05720f5287e1e88a1e9ae711342d24d6d889210226b4c41d1f29359e157800085f7114c17d4d638bfe1aaa6aac4b309e535367398a149a4f00e42268edc9a43160c3224d1f827a04b2667c2b1199e04ca679c4511f99333e2d1860898530ad46148366995b010c0b54cab8b463d12654c1bf1f8d30761588c1c994f04f48714ca1827a04ca64fc48702f931a621286a89853000433c4c1d800243e260dc1530885305e2d185fc868f409c1a34c11a04e3fca331d0270cc505168138144980f409c7d14bdba04e43425e4d0271fe12ec681391289737409c6144665a04e199230ed0270c392df6813912e93b7409c4ed460da04e1832233d02708cd2dd68138d549663409c75840f7a04e03da568d0271d652a468138c068baf409c2eb45a5a04e) (q (ReplayFast.packedGroup 6 0x243c01189f503f2014c058432184da09a42358263129e09bc47082a3048e0a741de88a91f1e0c8426a904112990c8682b86d91d8618fc080895700860c82022c24505fa09b413480cb12b600944a8826f11c2091c02283fd12aa0ef44548f8f05760c344a684d518190c36812907d00e2037c43c80170d7101161368269004a25441a2824504c6253c13a80cb12b60ecc234826f11c2047412384030b7a17cc37b804508f63b1426984d512aa25341de8f8f01fa037c83e40458b9609b413480cb12b60a94254845704da098c134894f0a4e09bc470811d08d200944a883b3068a1a4c33582a5048e155415d869f061a011451545cb84de09b413488e1023a11a401289510196256c1d983450b7a1bdc1228263129e09d4152856d0ade134c23d895509520ef42a98f8f0576303a2aac345023a03841fd9069080617cc07f804b00e221e2219c3fb1e9d0bf612280cb004a09a417e8555086615ae20d8f5e8aab0bf421084d104da098c134894f04ea00944a880cb12b60ecc234826f11c2047415284a908ae154c2358953068a15542b5895507fa16f434986f70cd615b4294895705760f74177830c8ad709b4134802512a2254c1a2826f11c20ef44548f8f057642142b38c0e8aab09b4134802512a2254c1a28263129e09d4234826f11c2047477a83fd12aa0ef47c782bb181110ce21084d104da098c134894f04ea15844ad847b0a4a155c28f8ee30ad60ef437e912111510bf6268826d04c609a44a78275004a2544065895b076611a413788e1023a0a9414e84ab095a11ec2a9846b12a60d1477a83fb07fa255c4aa83dd072a0cd408d40cb88d209b4134802512a209bc470811d0f3e1e8415182a500fa032c25682fd0aaa11ac4af851d1fee145c4a983a3077622a47c7841709ca0d144aa894d07fa081405485ca81970a9403e826d04d21e7c3d0841704da09a43d0879f0866257c21c890f08d200944a884bf019617c62838244819709b4134826f11c2047415182471eba14648288955074622a47c783fd0036083c35e80cb0086177483b864288670a9403e829d08660912234c26904da1e7c3d082a5053a16242c1858712b2257c4ad824500fa0bf4219c5071e6a15f217ec2a500fa0a8c2568555082e138428b407d886611a425640278026005c06e88a8804b0914134826d004a21e413788e1048e0a741d183bf078241fc4ad88a9042601f403480271e26032c021804b0bbe254c2d68e8320d501f603d80fd0bda177406380a7023501ee06f8118804f09a413683c111520efc4ad82130b0e0ee44aa826f11c241fc08e8263129e0a8c12382a5053a01a4013804b00f601f44a985f101fa18fc06f8957022e029c36783fd12be14cc17e45f18be20a6c139815b80ea251a013c3c111520054487801320fe04042f785ad128a056c4ac402584de09b413488e104c6253c12382a5053a0094454824507460efc83f895b004e21f6009887c804f084c2c38f1f1e26037c0218119013201bc08b8027128e029c487827303123c72843c68707ad009615183c1004a037283fc3c11f1d41ee1a88952a0ef09b41348343068a0d2c4a9906b92b211ac1915069868a190476180ff0086012c04a88789f1f029405088a892130fc41f683e712110ebe1d78f8ea0c70d941fc9086a0ab089c1e180da86bb09fc08d40b18162003202bc35d00ad41461e182270a3140f626c856c9de3047c1db85ae9dcb139c7ae4e83869e3a0a72fcce71b56058c588469184161a4252fc3bd04890c861a8832094bb028c1a6820b0ce927d61ab89f48a5f14bc50b45138832397a282c2250436089c289873f0dea3fac28246f5877e15361a982448a0b088410d85130fbe089c2828005044a297a289c54d0a0a103c1128221044e144c122834306ae0d4c1aa8fa908861b9c52d87130fe61bd421387e48deb065454e8ef102621f02373cdff0dea1c0a289c54d0a0a002400282250436089c28583bb077e144c05e80310dce40cc52c8a5d0182079e0f38ee4a0673f1c53f4f6b94b61f7a560cac11ed629ba816c197031e1ee2560cfc703d62b027decfbd0e7d297652c873f14ba0732814c607027a189a7e9c1e518813bc6154829f1de205f4034847b1fa53ea6002802b06c200c2536c40f093e110a532c8091f5a1c5252fc03114b51536532854d044208943bc8505000a086c11383bb077e00c452f4a65844a00141138a6514da41440184a6d8a9a088411287790a0a296a532c2250a9a08843bc8505000a089c0158a5a94bf1cc400480bd1776297c53281c114d9153611282270e6232b42a682449913079463ecc6b070631ba2a6c013044a089c398800904360eec1df8513017a2eec3c282cb19120b4c16a8c7c8a2331cc62581c11931141611282270a221414398854d048a32b61ab83530e971c242b1c0170f09153611282270a0a1cc4288824506860d5c2a68353076a1e122a6c505044a1c241108779044e1cc47d481ff05460aa41aa83510f260664287816b0086028c78d450f8f121e4c3848005081e018c3b98477009a118451f45059f52141428785110442086c11381ff05460aa43a5824506860d5c1a983550a9a37fc2b18dff14fe1c543fe8809032a0ed42138a89025206fc3d18cad1e353f1e0f381e31541354e7e38a6a8dcf354c3738fc794be04fc5304d5394b2) (ReplayFast.packedGroup 6 0x2a406345e3813e094c80585eb01f9174614e82a502f5172e03990ce8b7b0b5487e8f2086c300c4015836105d10d761ae80f48b1f114c6f4458b854a0aa40e8412585a604f40924567889a0c145984555872643ca27cd0731dfd12462f5810089130a2c08b446987fa40f222cc0b5023510de05083f11ff203f21fbcf3700923f7a1e5c573091507be101813103dd0dd625d8026864301c485d430f8b0609242948ed8829f39bc00c8427029d0c361fd827909aa15b40f484fc81ff0fdc12d80fe85fb005c10283b50191079e7f881e717290a66239906f08ed0a5e0f28a5283f30d341da80170416027c78d415ba09e3cc474140cb8b9216b42ee86930532032203dc225048501de08e83f71f5e1a72032c3ad05761a6a022c4370b1d009e10684fe804b09b41348025004e0d5c43c4027804a09a413680cb053a091c151826f04d209b4131802503f2009c470815b07e20d0c032807b01fa17b42f7867d0cd601dc4ac8351008a254c02582bb0d3e0dd41878459079600f4515407786aa0092032c24704de09a41368263004a07e44708069008b0d441aa895312b2012c7f08f38804f23840ad83f1080a011406e88a9004e16244f08959002e0d7c4a84027880a0d0c08e86f90806012c2f9895301fa0d6403d895100d2009c7cc404591c20fc41a1811d002601944ac85890d26100c2d685f31d06011407e406580ee23841af835b12a2254c03282bb00962baa0fcc8e103f20d544ac41f99f1e0a8c20280dd00260a74123894f03f2012c83d41f983320fc41a180850b8e3b0c07f80df01c201ec4ab818186520f7a0adc3ad01970d4c4a8404580d201ea012c26904da09bc47083f1048a09b4134818112be056c0128951008a25641a5826f11c2098c1518247054a0a741d180cb07760f0c4aa88a91f1e178c299857f0afa11ec274894d0152081406385df0cba05542c5890e819709b413483a30302257c0ad802512a201144ac834b08d209bc470811d053a256c21180cb0b5e100c2de86e10d9217cc34381f912aa0bf42bf857d08f6134424b829709f90bf6137826d04d22384131894f0a3e14cc4ab80e10d0907e6137826d04d22384131894f048e0a741de88a91f1e18fc17e853312ad032e1368269004a2544022895912b6108c0c0895f02b61e7c13788e10f42098c14e80cb08f615fc2c085310a66255c1fc8955077a0e541c881171f1e105c609809101e9032e1368269004a2544022895912b6108c0c0895f02b609bc4708263129e091c152829d03f225541de88a91f1e0bf429980ca85fb15f461784d120ae1b645fd8ec3046603f20fcc26d04d225444ad842304de238408e8247053a0de41fc83c512ae14cc2bf8489128e063477e894d016a046c19a83dc830309141d1815b04da09a40128951008a25641a5846904de238412382a5053a07e44ad842305fa115c2a9818107fa25541de88a91f1e30bc2b2856720ae3f64248418188ae0474152829d0b5e1744364887909221a3423d894700e206020fcc3a3023a0eec1e1895511523e3c1fe864308061be42ee85f3008603f406f8117014e03140098017013221e20adc26d04d200944a8804512b20d2c234826f11c2091c152829d084207e40ad84570aa610642bf824512be10fc1d183bb078625547c783fd0df21744021887900e202520adc1f904da09a40128951008a25641a5846904de238408e8263129e091c14e830d12b60c844af8275048a0e8c28683bb0786155c4aa8f8f0a3e0ff42d784030dfe17cc2b780fd08fe056c03d4321853a17c42c0430d83f210841368269004a25440228959069611a413788e1023a098c4a78247053a0ecc17e895f016216044ab84d101c209141868323008603fc2f68ec30b56190482b83f911520ef44aa430d853a160417f8bb906710bf6122826d04d2098c4a78275004a25441d9804512b20d2c234826f11c20474123829d05fa25541de88a91f1e0c344a684d51df6415c0cc818d0db221e44a38ec300e601ec07e42fd87fa134c2d786ff0dc215b427c851f096a155a0fcc26d04d20094022895908d209140fc83a308f61084136826912a20d2c13788e1023a0a7422b85530a4a124428383bb0d9215f44aa85af07fa257a0fcc26904da0094234804503f2091417e88a9074611ec4a88959069609bc470811d04c6253c12382a5053a02c44af8275064214341dd855712aa147c1fe8f4e8643257c13a847b084225444ac834b023a256c1098ec10916066443c8073012e01ec00986b885fb0e8c23d826d04d225444ac834b04de238408e8263129e0a741e183bd12b614944aa80b112be09d41fe84d31de907e623d8421008a0094136826904c609bc12382a5053a09140fc80cb078614920fcc26d04c609a44a7826f11c2255c070847b084200944a8804512b20d2c234811d048e0a9414e83a301960f0c1de843f12aa106c1b283f90aae16f428f90868197253c470895701c225444ac834b11523e3c2f1863f12aa17bc1dd865d12b6413c35c887d10f102c6299857d211a155a022c26d04d201144af8485054a0a742bf855309510116152826d04d201144a9846b095211ec2568421048a0bf4131894f04ea00944a880cb12b60ecc234826f11c204743cf87a105460a741908955078a0ff42698ef51d8a0d3437e88790b5613f41038211129a))) (q (q (ReplayFast.packedGroup 6 0x222c094801b158d08261d880150412265c4b0898d1382028c128827b0b064162104cac71fe62b1415d89990252258a0c7c18f116622e446488691156232c46388cf04f608241f68345024209441d28d20831f063c431886710ca21ac436812902620aec66d418f840604840c788bd116a236446e88ad11ae09dc1d2858304a20fb41a48644831f00645638ff3153a2b1409882bb116d040601981011136229c44f889d114a228c450886104a2160c13c8201074a0fb41a281210c8904061d8818f02022444495891b125207b60268a5c831f0ec408f886f10e621dc43880a307da0d1415d85830d35040610283b1023e063c1a681010152250448a8f951242160c13c82510c89063e10283b1023e244c48e8931126e09441f683490b0640aa080c34d002e0bf456385d90bbe177431585ad010a040448b804d1279040610283b1023e160c13c8d7b208a07b40de891e80fb04f409f8aac804b063c01284b300fa0a94080909b0abd0406012818f09823b4a03ec025031e01f47694025831e1344851830f095e138c27084e51fee0ffc22b846b08da12fc255847b0ab6091c151826304de14741d183bf004a040429880a50146225a298c5310a7206c44e6849113a114e64e18491137914c65fc8bff06da2fca080c6150ad2029429c810109230aec5f98c0b180a0704794410187e204044bc88dd1382013c24885ea82030fc41fe853112c226cc02782750bd20402298c3f10a621bec37e8ec30bba04042b8804f115914e605285d50b6e235c29c89ba8bab237c4e289d3041617ac0548271036242242ec45b787e202941fe85d512c623244da820b04ea1b74762888d0df63b0c0388101008616da2eac3f1014a14c433086fb0dfa3b0c2ee80fd0ae2037c45788d1203e0f840c3863f132115a62ea8569121a225447e80a30a71175648388fb12021bfc449456987da0d1415d8569113223fc48280a303622fca2b4c58307fa3bd413a827911f1009630a826f04c6091c01287010ad217544d588c31336269c027857116761a7a380c9a911ea23044d283ed009e028434f8ec702011bfe100853104f202a40d886fd0c5a07b22b4c8f711e623c42c183fd11a615a22eac3f10b060ff44698ec50df61bf476185dd0baa02842b88101009e26622eac8bf117a013c4734571814217aa2b7ca0d185604fc0e6456987da0d1477a455986ca14da29cc5311f8617aa29bcbbf184a07045fc453184f215c228acaff15c22c8a25fc2a50ab50c3e187909b07ff12b41528558861f130420b41c983622c320c7c94d031e145c25f8416831f253415482a303fe089c1108225043612b4255845708d611b423d8417097e15a428a83a30776156c29c851f0a6214dc458830f07fe07244d18925134e26ac4d8899b135e092c138818f068a0fa415d83f906ca289432241c98ade07244e089c51396233c20089c88adf24f44a189371282229c200c3450576028c7b241c9831e04a40e489cf13b2275c4e98365057634320e4c1b1140633e4681837303910ffe08f88cf1186229c46a812903622802187c8db061e0ffc200856f09b24204518456f823e227c466812906ca2812200c25107fa160c200818f0cc210cc4dc89b5118a0d1415d80a31dbd10ce2c182751fd21752200c583080215bc37f87011eaa061c21983ed07ce24ea219c5830b5e0d1480f8918880309d413c892687ff0ff42c188d30ade1bfc1ff84331246247c1f483450b5d0ffe08f83ff080222e445f82bb12a510ce0c783fd11a615bc38085831eaa092c45d801b0865234e13a8279132910ce1fe85830ade1bf438085dd1eaa032412580a913290c3e2c18433031e0c3c4d689a91182267c1fd83e9068a047c13a824b0c8910ce2c1892d12723e54452893f04f20d1408f8432861f09440c7812911a626dc4e388cb04ea0fec08f830e91a7160c13c88e313aa274446983fb07d20d1408f864491c706c467c8d0306da33f246dc58311b626f44d288d9139a24cc08f80a3031e04a40e448db8b060ff446d8997133a247445e82790496063c08f8ed891b7236c497892911d624d246dc251031e04a447189bf11b6047c33048e387fa0d946958a0509b226cc13a830e91632554474890911c625447c78fa311de22c448a898112da006c4c248ef92ae23ba4aac96712be261c4c1897f12e225e40d88365057637c2474c8e912a325844a8897512d223ac4bb48e98b0623a4458891512f626044aa811f00360fb41a283fb1e2a1a42474c8e911dd255e1a2858305760fb44a988ab12ca047c76f495387fa160c13c84d914523bd2474c10b008623a2477c97d12c625ac4a988eb86ca13640d88e1091d30ff42c188e7868a185434f83ed1ab5238e47188e911ce23bc48488eb04f20d1430a858307fa136477a494d898201f415485168987088426181d0928f3ac407f490f87720eec29248e1880a0e6a454c35b048921f65538a7d03c22ab40ab82eb027e21e616887848f4310748a646f98842078453e8157027e1e12370d14715610fde0c883f68db31a1450c40e5823a0392367c40f01220032342c685141d1af616590731ffa0912346c4531cb9172e1ab85ca8d0b0dbc4f7467d85a23dda1eac3d307aa36d2321c405067518c60df8e0f06de37e211bc2490362402431882368be7073409e8a0c8bdf101418f45eb840a) (ReplayFast.packedGroup 6 0xdcc1b784291cc11e760f081570f1a1e3e03e8a7d029233b23c5c40f088a0d7c7a540ab83c202ac5a7478383c20794632477f83c2104c0eb81e303d613cc6c7477b9046134c40f462f8c5e18ea3a4c749037e070460a474995be2ef23a2c537092206fc29b474189a6135c407473d90be1364405473790960d9442a473383c6078238dcdcb070a36c2385c4d91b1d1c16619848a8e0344946c946ff864e0ca40bf46fd874a0eb441446fb87e20fb43b446b587960d5400385010936157a34dc2bb09c50176238805d02dd18fe078863e88c7118423188588d232ff468044e58f2620bc3dc84e50fe519861ab802e8c8b0cbc12246418702097c0788e9f02ce3c0231fc261047d18b6009815720aa1b9c65687308c5716242c3885689c7138c315814b027a355a315cac50c533fcc563425d84fe03cc08c422184ee09e44c941278a9e107425884c5024e0884838825c8c1f0efc17444c1870e07ac40144bf897e13045db425d8c1e049c2a784b10a7e097420e91588c1f35a420e854f08ea0d6c25884c5048a14342818485227612aa2f5d057076e17a678c80c6846308c477b908c8bb3003c77445d58a2a070c0e08ae28b6f1bd41654571807e287a2b7c4270c1d15a62808e671aaa15d40fa44c1827a052c5e844919a52070c67e427d973a09f45d3437786ee2e94640836f19250dde1bb8b9f06e631ea236c14b185510066248c4103862e4a1bbc37122590956038811a849f093c4ae824b1341093e12c8255049e253a13ec383173d082625e80a50d6907b61f683ef07e2242a04cc2b7057201c419d406f80de3e5a003c5d90ad2001c12283bf0786100415c803308da00c40f681ad0132019c0758a8c83db09141e183bf0ad2001c01884c308020ae4019846d00c615c479984c104fa082428181ed08ae3dfa13ec00700620ddc2b785b7096a1dec3c58a0d037e1242104c21b0a2e12d42db877b0e161ccc3ad820b041107b61df83c3000e018c79984c10ae200c41dd83a304c61044281850b0ab6185429a84f504fa090c2db81850ef61e2c0f6877486ef16dc3bd870b0efe1ccc3ad82010413005c1bb41ed8e1608240f645b7856e138c2db8ff3158916de00c801b0e0915c60038063005e0adc79984c10ae216dc27144c1800e00bc3f387ab0f0e1c6c26080150e911006200824488db069c23684ac8b6f15c42db812905761faa2dbc2bb0f5d15c615d878a8adf0adc55c44018ad20eec1e183bf091a15bc2db84010e92204c05185d50e9220ac00580bd0bd61ffa200c5b70ade12342b48007077e0f0c1dd82b90bb200c42f485710c5612b4235846d0a9e0f7431489e302521cdc3d987af08021eda315c571001602f40d381a10c5204a43d287370f3a1ecc05480a302622e52314c00b017a1e3c3c187330efe028c2f5c0a91f9d15c615b84e3158e15c439945e98baa15a22dbc56f091a16dc2ecc1ab031d16de2b483c309861cf41df87e707760adc00380310ef6006c56385b70bab0eec00582d703f516de39e877b00361fbc00582b7017a1f840548ff314d515be24684c30ad2002c00383bf07860eec28b8f7f044a086c2358031017a15bc3f387ef0e7a1fac3f0877b057602a42f98a668adf001c01882b714b615bc6f685710e8206c43a2456f8ade1e1a2b8c2b71bda006c3c181b10efd15a601284c384d2130a019c46b063900960128505039630cc00280330ad23bfc1dd83c3077e1cec39a873105961d1c01884e48ad33bfc28281cb00120eec25387791dba028c28182d70da207ec3c08bbb1f9e1df2272c12909c5129e05f8005077e00c41dd82cb00121414253851705ae07ec272801b148913960fd84bf14fe354c0518fc70fbd129e05f8005077e00c400483bb09d2140c05e856f0be607346a987df03c629fa246c5031db90c3e6ff84be85370eec1224033804a00cc76e41cb83560552019c0330a060912032c505008b0a0c0fa40339866141400484f703de403428d8517008a0e8c16b84b503f6407c29880650e9a1cec39f87570e6a1ce41fe84d904a2061c0198661140e28840df89fa80670b2c619848d08f612ac25381ad035611ac0194065823e07ec1658c3300ca212c3d888030fda1f3412882050146061c18781e70c52072a032c11f03f630cc246856901521e8c3e287df101e09440c3827b0416028c2c183fd053601942f0880109ca11ac7bc81ab1fd515a608f81fb18a215a43d187c50fbe203c128818704f6082c051858320b515a629c80a30ff21f0426c81311906325c80e8c8c8a733fc45cc453183f620d43f287fd0e8e20a405180a909b22e9a271c4e3158e0b641698d1889cb0ec434844e39502343c0a48cda898304a452380a50146224a25fca552262291a215c2a502150ffe51a8a3d027e28da032c34507da0192187c58304f63c32104c04d07da0d1452e869f114e19a42c183fd0c8107b648a88a5124207b443a41ef8786089c28d418f844a0552080c3ed075a1a4c335869e806700cc080818f041207bc00a830f158e3fcc54e8ac502620aec4a5812913150c3e00a83b1061e26244a4898f014609442c1827920b10c3e10782770262429454a8a9d152e02a4215901b1ead07be107811f061e21fc44188891122223c1288277015235ec31681ee861f006c5638ff3153a2b1409882bb11090826104887b110e)) (q (ReplayFast.packedGroup 6 0x1420783c707f20fa483686930cd60a540ae806308ee064c72f4295852a115c0b6855f054f1ee422e87bc852b0fa41a184950f7205ac021831306a60aec41741978046443c1ab802705460aa423d84050686103c28f871f0e4e065c386816d02d6115c72a84730e3a14cc39183f907d20a5436486ad1f361c3a14ac5050e520ea431583430b5e3bc414a87030432088c3c586c50e11065e28287290e4e0a8c23d8343081e05740cb872b0abe0d4423b419788be096480186c10dda151c25c81d30e25009e1aa8026832701347548196804f12d4011850503fe0a8c154910f08f641cc1a18009054e153c0b680270e3e1c9c394870d0752064c1af84250e12085c1118715017a1c0c1c4c0a910c50d7e7ed84fe804f008c153854f08261b4428284b5081e009c2208293843a132a013c02305460aa40b680090a0a443c23d90730a3e0d7c0138215043e087405e8fa9217601a414940278a3e11ec15182a902da0d7c09085050c5607fc83980270a920ea42158389101220743dc87f309ae0924138819122710e261af81ff0a0a15241d4862b0686066430584d709f61b7c371865d092e125421183890f3e19ec3f14389833204841c487a7049209c47aa43898712118440a83591021182e002877d0446055c1a9802c8a9318ac4058857103e1eec1c487f4885710ac404881d0f721fcc0d884d702523412013c2a3055205b410b82191f52009c3c987b90fe61d44094801514f9009e10c821705460aa40b6850503fe11ec2a4842b0fea207c3dd82490252009a215c3a9084a10ac27f45499f5213f63988cad06a2143a013c21704323ea428281ff08f6009c3988cad14f9009e0138753075600543058a7f150629ea013c3a9084a009c215cfd9209d0d7e09085050c560d0c4238845102e1ec40cc824b06be1fb41c48803042e08643c68fa90e9a1094094801515110e261258199024209c40d8823520110d7e282884703fe085410e88030f1a09c42128ec0854f008c282910f08f641cc2098009081e131c10a821f043a02f47d4878b217601a40a18293100621fc3c6874d002a40ca149c009017a05643ca877d0e62135c0548c6482b3219c3d9887510f6202c44188088287002405e871f0e2a1c2438180a90f65008e8878023065e40da011c351221e008c0a1828b093e0d5c002840f02b20a4c121855104d611cc030816e8527068c1a98a6c82b3443c011814306ae0014031815901da10ac153428f900220ec40a835f0fd105668878023028612d42b78158833f0d4c21f4143893e10141a9814282b30014033840f093e11dc06f8357084211ec83983430a3e21cc0cf828f02b21da4383875d17ae13f20acc94702b23a843788f430e4d0a3e06f851f030a0a3c149823d071207b484b85488adf0024368853301e9067e207847710b21cac41f819f0f7913f672f804d032d0e2641088150eca401c3d343638fee1fa43cf90070ec10d7e2c4820d84e208da011c28b03ee10140048005110e42ec05e802306c60d7c0e58029805e0372011c009051607dc44390bb017a101428d910f20e6008c1ab80291012215c39384d71f36101428d88570faa0d4c417820d0f2604c42148d76841b0d4441d840f10ae104c0aa8f59034642a426587b90fe6013425d851480530d5c202851b03ee11ec014880b0e523e6c3ec835106a6081c41880190f2a068c0aa4019833204c41018018840f1eec3948005081e20f40318477033f01342308e5f032f2cb41c18b2a8053101428d8413081e00a4212842306a634dc0aa81a30f5242a43f28351104a11dc26584610d2100a6202851b0c5607dc23d834300521c54090904f0d8619742d5835106a620043fe8197041a08443ef877d215205520cbc3a909fa0fb415d869307123882014c4d71ba9008e3158009217602f423d8803108e211410381970f1a055c0aa81a30052008c0c2819d0f6242a4414871f0f9a1fb42118121209e09dc1288ebe832f081c422847b068610940cb8497033e1f341a98357026220a438f8019803215ba0cfc6c10dda1b2c81b828b02f642c40cf87b10e3e222440b867b84e219ea444c51f0a6a03ac424876b08be1a72443c32f221d22160ef90828d8b084438a872709ae10940cb8a2d1aee1b1470a4883884a35dc69a813d02b521fe423878d108a1c7c3d984250026056a43dc1e31a0a04fc70a48779c060e147084875814e13041c588651a2e391c09f877c90e7211438f8849209e1dac36086ed02b110e62828439039521c6670814b1aed21be00c83fe90db103c1a8835508e521a643388650ffa103c1e18c7d10d231146438c7b05a23244222827d0272294a434c413081e0e0c1b28c77100e0db429984c519151c6e20983c309e60b2c38d8c9510d2320a435c2d30f0921a61b7827c90cf31444338d65070a35c2433c38707163582432c1e503d631f2431cc5119123192430c4b71e5d217e63881e5193120ae0d48152902732540f28c6e8fff14341bb45f1882617c427947b7800a455227cc2e109f11ece6a987b70f651fbe10a87eb8826103c3f3c4cb1db91ede09e8c548f67354c61e8149188d1ebe5e083690f57132c3d2c44509c711b43ca87790f0a296c50684bb185618c416c8c0a88db103c20984cb141a12fc20784130996138c3f2846d14b5138e2078413099633fc27181bf0fea) (ReplayFast.packedGroup 6 0x60429f853d0c7e19041a98061009e1edc14a815701ba1cc20c0c351004610140cf85050212108428e84130a3613d414181f502f641cc2a88181021a33141a041818046104c08c8f870302150a130c2371519088620784fd04423a12084c3510211088620984710a7e14f413f80f3070105a614e8e8a8213008c0cf817b0a0a1014209851f02d213d428d851909fa143c0b78109009e2c6c0b7804f04c20d0c299835316320dd442d88450e4e20bc41d880904421db42c183fd02420e9c23483f51e090dd6230884108fe1f2a130c41309ea1efc3d887a309b22cbc2998496809f0dd402787ac8213104c11b81090aa2098429f450f800a103c031806104d605b40d18353088505a60cf850500461014002840f050607d405a816906a600b447684430a3a13f40b7806104d608dc08344fd881e457211bc41301da03ac2a141698506008c0cf817b20e605a41a08cc5023105a6002819f0a0a0a0c0fa80b506a600b4207847703ee008c2098329021a081c733844302a60a940b44207800a0d4c016840f08ee018c0ab84030dce13f411b417b8a0a41cc2028413000a103c245832f064e0a1c1a8835306ae05ec858811b00c611dc0ce8443005e146c27a80b508061b9c11b820709fb2a2451e8f0315ad081e37382070c5220ba201c353000a0d5c01784fc840f1b9c21386f8833f008c8398413081e13bc0cf845d06fa143c245832f050e0d441a9835702f642c421f819d1baa34dc2018857040e211a287c023033e104c277845d06fa0d5c6f1907306a20d4c287853380ea05fa287c40f087e0df420984ef0a1e35dc6ae8d6505a220d4417847f0f91143e1be841309de14cc2878cf48a67103c21f837d082613bc6ea450f881e10fc002813f1a6e088c0aa81a300c611dc24b8e5f008e368224bc7bf0f7211fc3cd44639d7604aa22ec2831f250df622e873d108d067e1ab8005033e0df222ec7411096135440143e9850645421bec3531f52008c1be83e90883100c42b84271061100e2128429105d0fa60118fa906fa1b9c7a58aac86fb3d2c20984ef0f321e54384878d0e6234dc3c284d3002e2b6a189c2130bd508de5668a851531067e2078353087e0c4a06eccad0a1d00a679981968047008c01484e906aa103c0cf80dc83330024299853501e904763ae879f013e1cd206ec35301b903861538690809f0dd4027875c81bb0d5c011802909d241cc20280dd03a60014802802d02ae11b438487850ef21cc400b8a5a81bb008c01484e90826103c2658023005213a410a81cf0826103c046c551098901de1ab800506a20182014c02305161014209800909e6141403b85330a6a023407a903712060374145800900ee14cc29a808d01ea240c209802309e6130c2828355080a001428f80e104da090c1a9802881c341b4070835106f903863dc87a30eba1e9c386879f0f6a16240cc8271023a038411b437d881e11dc002805f001203d457b837516262c3458a83d1157d0dd61be804906e90df6383804d0ed1023603b853320da008c2b990730682104c01184f30a0a0a2c03b826f048614cc261853506aa147c0468a8d01be04340858ffb0636157c2b48351011a01a40c2850520e60d0c002806303460c4417581430c5a0484041828f0b8a16b42d8868706f61ecc0448a7f157e0fe41f483d7070a0df44f2840286f71e4c3be87810ef21624857431b800a0c6c0b38062811320dc34d882880ef01dc0cb903706f611040448104888300141a8806302090dee8078197882603b40cb4375809e1c7214ac139000a00bc2078443052a0a9c4b9886f0e390a9e23182a6852b2c2457e813d147d013e750804f0e19037604580dc80ef21b41ba853b00460d542b9851f06a201da014c1a3005101de8398343000a3c040338357052a1c7441d8837107e1da441c90670b12117c75083f91cbe2cac1bd8076852b0014033835720da41cc220834100d20a543ae87710322118c02682590a951106393872b0e0e1c8c386845d009e2c4c80383d116550dd6209854106aa008c2b99073000a147c1a8835710da01840b7837500d2110438e883b107e1da4833845f1d422c62220c00500c205bc22085470eba23943b8804d092d151e0b782959d42151c14a87bc8a8f05bc750825b092e1ee422e8b18892f0644231854a888305bc393872b0e0e1c3422e8e8088571c3400b873486eb40dc1ed834086bf06a470c419388522ab2013c7970eb208243bc402386aa0d5c01380230a0a41cc002840f03260d4c21f8359005e1e540e9846c8327064c36185ab06ae009c011850520e600142078353087e0d6401781d306be11b41d4878c86bf103c21f81d308da1de469b837486b300141af419781d615020c9c197221e0d5c013802305460aa423d8193108a413c24a842308ae20a40b6855f06b21ec423188368327065c8878357004e008c15182a908f610141d48193085611040b6816b08ae395424a883a88831ee43d6904f06b2108c3d4442b854611ec1a1842b209e1254801842308ae157c41f8359106510ae1a8883a86bf088c189c02d02ad064e0cb80230a0a18ac8878357004e0a8c154847b03260c4c18082a305520d7c24a845d08ae05b42af87bc86bf0a8c154840f0f7221347c0816c86270c04002840f02ba013403184770abe0a562318b1883270c0409090730686))))) (q (q (q (ReplayFast.packedGroup 6 0x7d4002807100be037c011824508260f64016819f1d92070c27a85f10672140c0cc8157198a074c191845706c6129c013419f87b2001406e84fb00e2017c0888023048a0e8c0618009051a108c18f80f5047608f40e781850926013c27c85ef06460fdc19a8457024e160428b85310842128c2f5834b09321b242f0819f04421dac3d880490e3d067e102819f1e9a14dc0f380c709822f2a249c005005a017c316849307ee067c7a681e715d10c7e002802301ba13ec03880c3051a0f64016805f078e0f6c18f804f0c5a124c2ba8b0507ef1d8c3d187fd0e2a0d3405083f1002e0fda2bacaf31d5a2bc227dc02300120cec1ed835c89f31cbc39a80490e05124e3168af514820304577442387b2008c14943d981ba008c12283c3071306040e1c0c308263b8c2ba81f509e506060118245081e104c1e18bc10996030c146814710ce1c6c0c0886901a5051e20784130996211c401876b0fda029425d888081bb008c12280c30826103c11b80eb032e16ac1458243030a03741e183c1039e0b2c265855f08ae051c0fa811b064213cc0348581038611ec19a848508ee17bc02181e106ee060438d88031052211430a8423092506060cf8181098214dc0e3c1c70c61051e086833b21ce042a06ec2370516030c2d58243030a03ac07680df004609141d180090a3e16c41df80dd2176178c05380bd057e439427c814703ee055c26885730a660cf417783890c560f64125827309f608e43ce88510c6a0fe431c43d9902e0f6440c44fb849609cc27d462b8f9a1f441ecc3f907ce0e3c1ec86890d0113ee1098587023e06141d18f550dc63bac27d43898ea61ce43a187310b0e09cc12582110db218ba06ec023048a16c41df82370516030c2d58243030a03ac07680df0826147c086807100ea07d42798581066e12140e1862b0c160e2406e874c8713084c31f83890f62205c12582710c5d18fe40187a30ff61f1440488070e2a092c13983f907ce0d3c7b140dd882613cc06e873e8c5b1d3439f85698ad2219a305c1210c1516c611b85ab032e03ac0768023048a0b2c2f1810d078a130c14580c303ea008c1228415078a042c0218fe50b62121401285f10b0116c614580c303ea01c40348243030a008c12285b102ae10842f8850d0b02157c23d845714ca17ac7d684930c17047c38145eb908a1d4405487fe892716242498fad0cba1c4c85787168bc7030c0118009067e42ec73c82908b6301c403a81ae8b5f049c0e945ab84de065a2b7c4131866069c11e853e8ad3219457a81e31649158e0f188768387104c27988471016037643388650efe319206ac41309e6035406e81c28a9305d40f0454787ce418a29dc7791fde1a4228acf4d01421cea288c4cb02b1034e26883c308ba0df2061c0230186034c287c3c10489135e0278b1e81a7030c01184d70a1e034c122450f8a0a103c11184450596087c23644d78186008c12282230f1a08643be85050f2a135c068871a89ff12a4263c6e70e12158c39844a9881e111452d87f50ef2064c3f244919bda29643c24461866a0f7a061c0c308bf049c76e43f59e9a14dc1ed83f50f1a0d943c844258fea1cec3bc879f0ec217cc12b86b888033d3425f87950e121d6425d804915d90fd60e68a0d0be604fc52d82e718550d8e39d872f04121d5214ac7310f1a1de42f1875885270f14122423f881e111400280310e621de43c28d370e12005c56c4159801202f420984f3038608fc3a9873b02b21cfa11fc22110161f7c25d80a3186d08860548c570a72144405087608387002405e884710061fb40acc4bb1e9a220206ec38910161f7c25d80a3182a2e941c58c3681ab002405e841309e61d343a9873b0e7e219c25d84d71c9e39a41c2885e81870aa401180c301aa12a4242826101b9035606182a301aa157c0cb810681ab035420784130a0a0a4a06ac4b501860a8c154816d0a0a0a7c01184130012088410a84f3017a041c11b80eb0b0242ec122833707460354398877d0f1a2eec43140d5853e104c28284f30b0218ac0ff902d02b2211c3a68803102e1ec406a84ff023e092c1388ef882b3002405e90bb00d20cdc23d841309e63d2c0028321005605640a140d5908e109442240c385461414209840f01aa085406180dd0213132c2af40c381aa085408482a90046147c11f80c3090a3da2061c2450546157c1d182a902da14140ff80c30f3e1fd43b087790fee1fcc12b84250385030e2828f4b0546157c154816d03fe00143488fef1e9a12fc009802b00e20c8404a9037014e010c06f82950186176c76180f90ede1db43b884b918d10a563a8873508be1d5212ac0711ee108fe06a821504431414209840f0995070e1f8886081ab042428282290826103c0e984c5021214140028009017a0a7c08d80710056240c20984f30ade0df406a4109853e002410b80bd04aa04220c0c401030233642608cfc830310043a2818109822ed20cfc7ed0fbe21944334181892210040e184c119bd04260028009043a085c05e84130a0a13cc09c82a3055205b4011805f0646013c084837d164a2c045858af515de078c65441098826103c28f848901be15bc1b184c70baa14547888afa80470d5401140dd85460a7c209853f0a7a03cc11f402386ae008c0cf8505080a104c00281090842146c28e84f5050607d405a822106a2) (q (ReplayFast.packedGroup 6 0x476128820b0ffa1d9c38c809f0322030e4f48bdd15ca077c377404b81be067c002802d0176147c1108261009602340ab81ab05460874210816b023a030c41887470ffa1d9c38c87e50092027c5ee831115c9030e05d819f0a3e037c110826100960014016808d043a055c21081ab054605ac08e80c30ea61ca43b782790fea06440fc40c38176067c002802d0a3e037c1108261009602340ff821d02ae10840d582a302d6047417e860b0b0e0ecc14a83130e0613e439d8191041a1d0c079874f061a1d5c0cc80c309721d52189c0170e0e1c4c04f8bdd03c20c460f181e506250bf639f87150ec61f7c04f86dc852b078455183b30b0e182c14787030e5e0d3412b428f83c60794610411d800a00b43d187bb0f5204743cf87350856291c5248a4d0382078c354404b800a00b430587950efa1e1439887090eb2161c1098017069a095c3b9804b02dd095e12b81910092021451b88851475012e22b8c3308de1e5c3c483f304b61a74025909284c308840cf8005005a104c20781390dce11141ff826104f210a43b38719009601244138e130f5109e6394876f0096012441e8e130f7509860cf8005005a103c09c84450dce2ab2110c19f000a00b405d840f087e08ec22b8221000a00b4207843f02ae1df43c287310e1234dc3c980170b222a7455e86c903c6178417e423b800a00b4207843f02ae05bc11d87850e621dcc3848d370eb2005c0248a3c8477103c21f8005005a088637381e988822ab20f3c005005a103c21f815708e613f423b855302d6162c11f8181097d067e1568022805300a408241819e9a14543b040d589ce1602061c755128e1cba05dc023055a008c05d81fb050607d410c8005042a085c82984eb204a009c122832d0735009e207844508260e44012c4cb09c5008e01180c3048a009c1e1802500bb0a0c24681f6804b017401284130012279c05e84890b3a0cd461340278186017480b828d004a008c1228009033e074c0c083c11ffa240c013829d020e03520cfc0c30826103c0cf85510387073c265419f8826103c262418180ba00942098181033e14fc2a08461206d067e0c081d30596030c02e9017051a0094011824508260024002840f04fe167487883810232240c067833500e20da41ef805f088a14f42f7846d090a11e429d4181804a2a340c0827f21ed06060e982cb0186017480b828d0046091420783c50302033c1b48445095211b4248877d0f0206c43bc41598e9238045fa8cfa828f084c2f4904281bb1dbc39487bb07e23cda046c40f02a6055c0d5843e8113004c00d80170ef220ac389405d818600240118245004a147c02e808901ba03e404687ea81f30a2c1e184e91205037628f80c30046091402e8089091a3b8a069c15714b612443a48a0d0be630ac16a878481130024207828d221e02f47fe86bd0786033c5e080d306d2111423687950efa1e343bc8799075e09e40f4846880bb008c12280250b3a104c244853f022e0a7415082830a86009c2e98d2d00ba13d4130800500c205ac26b405d8912104c27a800501a60df41df84c3020e40440b5804f0925009e2098025091216742a1811506660f7a012c023048a00940138237032e01741458cc501ba043404483390b020b2c1df81c28113009c11b828b0186037408681f500d2009413582430346066c0d28185032e30cc02e80eb01be008c1228005081e147c19b8ec901f20f0c1df84c30622182c221828f0286042c1a48043010216b41bd80890dce219c53f8a871f7903e60138237018600940cb8413081e03e483884ca81f30a2c135855f02ce042a06ec027032e009402e8cc5046e0a2c01182450186002485d8643067a1af42b981f6804f008c1228027081e104c1df80c3004a41c43f340278596009c0128023048a030c2098009078a0374087810d017a42c419f833b03ee33141ed85730a060f2c2378f7281bb030c0128005004e41c40118245078a0b2c06f841309f6044403881f5005a23b406e84f50be203e439d84a70ef103e67a68159097e2eec39840dd804a030c0138005059613ec038802d11da04440118245078a103c06e8517088615bc242858081bb00940618027000a0b2c27d8071005a23b408881f500d241c40118245078a037c209840f0a1a049c266814302de066413680430a62090c1a681850102171c2e48ec30bba03747a684bf01f21d6206ec73b0ec21de421e86ae804f00940619071004609141e082cb07860e2420784130786132c1e080cf06d21e92012c023048a104c20780dd004e04340a3833b07b600941e183c1019e0da45e08445099611b43c687590ef21e440528558804b03740048027021a008c0a3833b07b603d411d833f021e029c06f82450746030c20a8005017a07dc268901714121ad41df850709860094856868b005a1394305858902b21fb43f287f10e260d342a341599e9a12fc3ac83f10529051e013810d021e037406f8023048a030c2098009081e0b2c87286bd05c20f041df815703ee023480b84cb084a0fd419e402781ba037c01182450186104c207802705960b7c17083c1077e055c749808d0996051c21281591e9a14dc1c38376811b104c207808c804f037401182450186104c207802707820efc0cf808d83a602340e7419f818613ec08881f50826103c26580d4804f030c06e84fb0222) (ReplayFast.packedGroup 6 0x3160ce8153053e05f205dc1631bb1027e017905306ae297a044c40f02ae23b4282843e80df110469b40578f921f64214877680930e44122402983da06041b180c50bb63b0c33480fb0ece1a7c3b440238112015c12e80290046104c0028357048a0254024811500de046481b8393053a14fc0838d2d067e1c140334049800a008c014808906ae0254122805707b603b419e864307260c8402490eb091630cc019806680af0224014802308260024002840f013e037c1ab82ad048a0eec1de809501aa0d7405d8393012e0bb47a08057035242a421f84cb01a6109206ac005004600a40448357012a091404f823700aa0c8417f83930c8502ee0028023005202241ab8095011e02ec12283bd20a60eec04f84130012103c1ae80f50726098c11e833b043a424408440bb804600a41ab824508260eec05d4095848a0ef404a40bb881e131476e4095812a024c0d49052813f02242098119206e09fc2a1408980e200a6011819f005202dc32f8023077a0206002802f01ad01267f384130912167429f40298046104c014804907760474261824513ee0222024c005033e00b401480c302ae131c024824501020d540f44081848a02040ab80bb0f0a0eb41aa809e8103055c53f8abd06aa34da024c005033e00b401480c302ae131c04080491545030e20781b706d50126024802904ce067c05d80c3039d027e0ab87310efa1e5469b8213013d030e002802d02ae0e8c20282a903fe12b40f487310efa1e5469b809f851e2a72040c5af005301240cf8005005a02ec0118413081e020413780c3046e0a2c014809f0996157c87380d5048a03742b9890f02ae08a41218167093a3e6c0d740d5800a00b4207831b01aa08a40a7c43f06b10376887840507220ce206ac4a50942037412140c7800a00b4207843f02ae100c22082068187012454680818092067c0cb8080811314fc1459037065e0352040c005005a008c209840f099a041c87882a5054614fc0a98ee509fd01260cf8005005a02ec0118413081e0124021806100be020406384cd0112069c237835b02da3de412282a3077623b422240898302022406140c781020014024805f00c2010c0cf80bb186609b4238816d011306140d1840f088600140168181097e1cc43be87930f0a1c241d68205069619d2040c0050092017c030819f0102151426184712152341a025c413081e012a040c0230826103c1a882450776012e26281d2809301240e98049033e00140168089081e049c02584c3047611148548f848097008c025804913ee104c207853f051640dc26283bb0c8a0352024c081033e02ec011814f00920604061812715ce2fa40b18bb681870014016840f018e10fc06180dd82ae08a2063c40f0a0a0eec60d851c809302040ae80230826103c0c0804909962b9c1dd88a9009d0126024808102ba02ec0cf83f7040a00140c08bdd029e00b420980c7053a0a7c13f828b02a614fc2af846b009e17545e240c7830202040ae80c7048a0d6c0278ae6818f012c0118117014e02040ae80490176067c1fb8181000a00b420783bb018e04e4222830e818f060410283b1018e176c761815d01ba00145ee802d0332055c21083110d522f341b68bce83330014016840f088a10043bc414f800a012c0cf802d0046104c20782a1022e04640a781ab06aa3e0c12283bb0f55053e02582a51f0e008c150811905520014040815d033e00b41bc814f15ee08ec1dd8245065a397c0c08ae7006e292c5ef82d31839053e207812708ee008c209818101860eec77282450a860c541ef40c3800a00b4207808d088a12fc11f40818096067c002802d0046103c0a7816f0102030c15081a3034e045c08c84431f0606641dd812708da08fa0ccc24506a221b40f384fd04ad053e024819f000a00b43d4875d0856028452540c38092067c002802d0046104c0b7808102d63b5c151855302a614fc0938ee509521b9c3a540498096067c002802d0c1602ec28f873f0e8e1c0c39780490e6a05bc22b80810e76080412980c302d63b5c15185530e86054c3aa82710e62161434e81951f15030e0c281a30336069c3988fbd029e1d42040c265215205aa024c7470e060d343978005005a182c024808101121cc437382030185022610e90a902a50206381872f009206443a3834d000a00b4305873b03321b9c398808902a60a7c151850502323e1c3a980690e86161c04085ad215d02261528f8703921d0a025c19f000a00b405d80df0096141408e80890e7e1c0c397873b0402094c0fc81910092066437387310872054c0ce87510e72162413b81810ddd07e6044819f0096047401183bb0e6a07e40b78fe70a9e095a044c005033e012c08e8023077600b405d808903f23f9c10682570302088212bc505000a00b4207851d04ae30cc476844284af001401687a90f3e10ac52d42218a9e14040b78157061e1dca106c0230776141406f80bb0a32153c1d8816f073a1e8c3cf875d014e0814129843683f3008c04fc3bb09ce0a2c04f411d80460eec28284c3039e3f9c14e84e7013f0354195839881130eec12283430a0a0014016860b013e1f943ef87610e26022410280490187277c12b409f8a0a037c04f83bb048a05741a8804e813f09441058005005a047417e81990036005c384870702a6027c0c280c283332a8c51a81bf1465))) (q (q (ReplayFast.packedGroup 6 0xca423c4205814e109401181d507460e4c1ca83bb07720f8440f88111032135412b83e3040a334471f83d31c590f8e6698e5307a6392a102c20505a60b44147425784ae35741698d6487bf008c0ea87fb084a1ccc12e43258046075441180fb06520f8c40c861308fe0d5440e425d8046319c61d81d518be0f4c37540fb81f60452082c425004632dc1198dcc81f703ec00489e704ba041412ac32507bd041612e84a7086e03ec08c82a1053e0ab47cb90370046091412a833f0776122c1f08104886f03ec08c82a1053e0a741568413000a103c0a9802d06ae09140e783bb0fcd041612e82ff01f60014207802d02a6111426384ad212211ac082804b0302118212ecf9701f6002412e81e1086e279c1ef833a886f097481b843d084a078c21b846f100e07ec209833b009216dc277443d8946124a1eac2150fcd0e463638811002e1c5a193c4c703d9097607d8357000a0d4c0168355080a00242079037022a0464245829f05420a0c1a081530c66110c263851b03db01bc55640fb801240dc7cb811503da02dc35e825d095e03ec1a0425da06e104c08a80b703da13d47cb825d084a07845a38cc10722079419384a50f890e4621e824505fe0c041de83c1059632cc6588391019e40d4538425d84ba10dc1ea84af0046075440c835306a220b441c82bb1ddd12be122833b077a0f04165425d83c2109401184a7087a0bfc180825d04662d8c6e6803b048a0ef41e082cb07ee3bbc00f85950946033c813425d894e10f401181d51032091415786d903c2109401181d5077a0f041e182cb102e204440f83651b2e161c5ab8da700762b4416784cf0c463a5c12e44a780460f8483644a58a9232f2251c425004630ec1198c66894310940118cbd0466379224cd0b52155124e01181d508f30f94239c81908df008c1ea8eb319850f561ea80231d69118625f8a5514a221e4527445981461f8a1fac005022e00b41fa44418542045a055c329064e02aa212c425087b008c1f040dd800a103c21f8445090e031406e802c8857135463944258856109401181d505fe10f4230844108b220644218ce31b0a34ec1c18d8f08de0abc011841310aa13bc27a85270a46075c429900109861ed43f881291cf911be011842b08d30a2c81b83350afd11662128459195d1186011841306660cc416580ab02fe1bd43e887c71a3614a42bd87dc887b10ac836842500460754230844106660cc4024843c88c30de42128caf08b23a6c6c2445987a63612220c4250046075466383f71bfa0f4c40c443d8af602ac0bf87dd0fa214a43e3443780460f8a217ce651ddd10ae1578d7f084a14ac6578e0d1ace1aaa212c0231b21108e16a86211fad0ad62d282af856a0abc6cb4415846606d2201c3531dfd1006194824487ff350c0ba8b5687ef36046888cb287eb0a7c0a943f380463caa1f8c13f052d0f7e1c9824487b311347b743b3a176067a1c0d07307020b2a1d8c16316290e766e2844b1b990c5618a824487330e4401d8c39169e2d5c00f8b3e872332bc61d8cb7003e32921c4c149085d065e56e819716910e0616f824481ff1a7437980fe829b084c064407b834601ea07ec3b701fa3c7c2f6814d22410ace1c08b0e852b0acc14a43819a623e9458c436b807a3df21b1c0470b790cf61c18bd28657008c769431f801e37d2187cc171ec10c3605b8116860b0ee41cd42fd88323cf217cc2c119d50ac61de8fe4853700dc186409185fa0cac182833d056a0be4048829b1a120c7c187836320f20d6401d836a85370c3c1b1833d056a0a6c17c82b11a260c7c83c835918fe00ec1c042b1867a0cc4158831e8637079418d42b1861e0d8c15a82f9056200f41ac83711ae63352158c30f06c60a6c17c82b1027e41e40778c790bfa026c2d1803b19950d6609f83588703026c6664377889a3f3214dc29b06790d661ac80ee85370cac18f830f06c60be41b883771a7a112415a830f06c60be40ba89dd070235bc51c829a87030be409f8d3305350dde7158cd51ab205d409f86011f810da61b48d9c861f0c1419e8dad061e0ddc22682fd027e0c3c159831f06560dee6b180ee86ef0be418f837117650dae17c809118ee026c6644309889a0c242b8430f861e0ccc17c8d9486d311445d8436385f22d421adc0ad09050d6685985fc869700fc7b743438566168c306433d85f2365a195c2f91afd0c7e17c8bde863742647ad431383ca3d9a188c2b3089a1aaa187c2f90122364a186c16301ed0c1617c8d3c85fb0be46cb829b05f2106c88d42b19a260cc4685429b85f2366214ac03d0b4502b60568b5084630c1415e82cd046109e601182b71ca109c601d8b5684cf0644026854a84c3052c09640cb823e032a12ec3a50a8d095e10290a4828b0acc0a240c786a6031a129c355080508fe0f5887a847711347444237869a173a114c2b30b3d039601f80e484430ac46b6420d85723c92103c40d0d9d00ce1ad803283f312bc73341ed850611620d0c1a1193d050609e814083d312c426541e785622f6a0e4c501095e106c26282691ebd069e0b781a31ed9067e27a84f111c20a6a0cdc2c11b29066610282131015065e0b18b5a82b70b4c168815a823b04747a284b70fe905f62c2858710b9047625e8f448213001433040fb86aa122a063c35706a20d5406340dd80e605fa06ac54915b9) (ReplayFast.packedGroup 6 0x37404184bf0efa03240f040e3880a0cb41cf4083813e020c06ec505081e111405c829f0046104c2788f3b00de01c4051c4c71559020e0418505081e111405180c10ffa202c0c9877c81832b047e38a6081473fac0608782810714142078445053e104c04180dd09e2038c52c8feb01461e52071cac114fe1df206ec505081e111414f80230afe3cec19b806f09222af2051c083004615f45608799018210aa04fc0570a0a0a8c14f80230826103c0ab821d084210fc1aa8f3b048a13c41d184cb0ab607840518ac10192027c0608c5881933fc42d0853881470a8c011840f0a0a104c265855b00ae07fc40587fb0fbe203c40682490976148c1f78f2e813f008c22c80a30fbe1fe43fb81e303ca148c64d4083989e2a4c0608bca809307840248379000a2d3409c809f06f201245a68ea701ba1f2405c873900e2006c1da820300d21c3c1a68195010617242ee80c903c62a8a06ec04906f2008c2098005081e0a2403981e11d4e2d340eb8139005e02e43738ac109e20eec1228355088629fc0f187b2818f055c0ce80dd0a0a054a05cc0b90046104c1de905501b609145b7839f053e0cbc301404980920782061c3bd12dd015e011829f05460902024c40f0092030c0fd90b509d6022c07d805706520d541ab80c7087e022426380f880af03ec85a81fb09d6022c01184ed048a0e8c038805701c60a0406e84c7034203e202bc1fb09a200543e487d90e721c3c1098111069a005c0fa82db042e015a07dd0b503f613ac04580c5800a25ba045c005081e0ef405c8219048a022c1aa8f0f005d030e02480c3077a0e6a061c04918ba030c122832f06aa0d5c06281e31b010316002802d081e1f143fe873f0e2a031400b877d088618a456540c3809200141dd80c30f8a1ff439f807301ba00b438a901f02ae005c07cc06f1595030e0388413000a103c01680cb098e055c06180dd0f82132c0ac40cb9576078c5344049800a2dbc1968049077a07ec03a807112de1f2439c87c50e1e005c560401581960052071c41309de13c41ca8646802b005407d802301c60f843e8846f01f20ccc1fb40f981f6038c01183e10fa211bc20083a3020e005408281e1084a0d943e68ea7169a0ef41dd81d9027e04f439c828f0fb1038e00a80e301f601a40118273031a03e423d8337066a0fdc1f0810702ee11bc30d86170b9a1afc0388723069e413c24a8083128a058c2de40f9802a041407180230826128423f847d023a0f8407c86f51a3615ec39b40f980460f8400a810505963bbc07c83510672044c1b2846910a9041e00a84250046041a08ec37902270abc00a810501f6008c50a84091cf619dc1b3846f06660b1c1fb40f985fe11bc21640e381f21f5400a81130942008c1f0884d08de038c234885a81c7005401184810a52328c66180e3085d044e07d8023066a0f84237884c820f306464e404b84d2012a07cc01504ae128c07d8355048a03e40f084250046001403881131e76097419a833707ee041c1bc83bd07720e54163802d1dde0414328828b040a3a6c2fa81b11a3e189a083c01500460fdc07d80710826103c2778105020e03441e080cf178202343d5410783c20054212802308260024002840f0c1602f40eb828d07d20a8c10a802b0516131c1668e8f0586132c13986550cb2041c2ad8e8d0b5206040be811d036604d41248140851700542128023204e29cc53c818314ed097600a825709460d5407c825d0826008c68d8245002a0024207828b08ba03441e080cf17821af40468445099611b41fb8eef10d612a2145c0230826346c004840f017a0f54146425d802a03ec038825709460d5412280f9004600142078379077a0ee41ca839312de3bbc1fb810517a616a41b7825d088a0a2a12ec1e1084a04e47c48bee84af03ec1aa824501f20054011840f014e110412b83f7066e40fc16f8381088a0ef403883f484af005412b83850209095e0f0852d084908162128015020a008c002840f03c238e474d81392052189c2228031204e17ec53a40f9802a081421c83550046001412283bb07860efc07c82cb00623bbc08283e107ee09741c284a304ae12ac0d6828b898e21f212ec01500460b2c1fb84251086212c414852905a6409c53c42578a0a00241aa824507760f0c2838290840b10e407d832f002a10940118005048a0f0c1df803100e2131c8138a7081f30eec011800901f242f200ac01501f6008c0ea83e1066a11ca065c07501f5005610280230826005406584f5051615fa065c02303aa081440b80150ff615ec41184d90cad01962c381c1037a44e200ac06500460754102881701f61094004800500ea01c414182570f8e1c5c2bf80b50316208c363858304f6032c0fb91510a0a08543c0802b103e1dec3f180151e3a06f454740cb804607541028817000a002412b80b50d8e0eac07d80750f8e0a0c2bf882304f60ff4038871703160194034841309a2346c37a8811069a005c04185c501961bdc33f856d071a0f24375425783f6104c244828309de14140fa4065814e008c0ea842503c2078c3fd81fb040a104c0328d1a840b008c0ea82050a661f1a102d07d0409009e8298026840b008c0ea82050e860ef412b830d048a0a2c19242578046075410287430ff610940f180b704b9081601181d50ff609dc07d83df022615fc4118205048a)) (q (ReplayFast.packedGroup 6 0x27e76d841309ea088c1af82cb013e203c420872d0f7e01342b4409f9db6104c27a822306be0b2c04f83fd0b06005406f87fd0e2a20043d183a7068a04840268ee10ec603c408082ff1d51025e02480170446025a04fc86709b2158c6324083802e01241118083012f036403980170092088c1af8019004e008c1d183c306fa3eac5e0871b10521c7c42588470fda210c1a681210b060ebc1f383fb1f95020e0408017009200540758ecc810301cc00b804904460d7c00c80270046104c002840f010602048768063039e068c0d380d91ff6132c0aa845707460df42ad84210e36212442387ed07de19ba041c073002e0124111835f0032009c0118413081e0d4412283a307860df47d58bc10e36210c26588290e3e212c40b8615069a1b92040c0190826009c03984f5002e0124111835f05960204041809f012e1c6438a82bb09b2368204fc867101e20d443282bb1bf6078c64140978dfa104c27a82cb10ce025c3fe84d90e16078c632409787fa160c822865b0692104c27a82bb012e0df46d04097a0aa07bc009842105b9020e00c8413004e01cc27a82cb10ce1bf400b804904460d7c011840f104e200438e881510820d3426c81210dca1c6c41c824507ba1bfc3e58c6503c602aa040c0190826009c03984f5002e0124111835f1006212c40b871f10520d3441b8005002a037c37e83ed057602043d881a3034e3b540b586a504da115c3f6876b04122122040c5830242008c026819104962c9c5838b290aca0772039c0170032009c20981fb1ff613ba024c019004e005c03980d7004e005c00c804900e7104c20783c3088a13bc0fd837d0e361e344238829178210a426587ed1a6a071c6164019802e009c00c8073053a0a7c0e7808107861faa040c027002e0064039829f000a091433080da80e7008c20980730daa08640fa407387864154024c1090489006600b80270046104c11180191dfe0f0c02481f50da901260118413081e0a84142815509e6030c21f4019802e088c20280d8802f012400c80170352054c002807312de046a039c01706ae091401383c50102005c1ab8019004e0b2c21c808300e643aa041c0150916044419f40818642005e0248019004e008c2098005005a055c0a9808d054242d400b84f5010215fc197811a802f012400c8005005a054c1508023054a090485a81ab030a055c21080c7004e15f404190a9002d020e002802d0012020c0608391036207846c28d8f09823162041c60b0f8a1ff439f87fb101e1c54404834d041609cc124847f1d81005e002802d0fbe1f9439d8713002e0302024c0270a0a00641498505081e0d541ab814e803300640248027002a04440fa850501060a4a00cc04900e20062040c41309ea141c77f4019809200140188027081e131c00c844508860d5400a80230826044479d80ca8033131c02480050062009c00a80230826050c0408111012e13cc27a8f3b0afe11ec19782450a06074c52d87df0ef21f943e080190fe5025e263800500620304062877c810301d4024c0050062009c0118413081e0124263808102fe0a2424c848709ea110c06080e31559020600280310092131c013840f01020d5404f8097088a104c85d80cb848a13d428680c103a63daa04bc09f000a00c402484c7004e0b2c556809701821df431487fc813f02041aa80270596104c0fd8245067e121424684ee810300140188049004e103c22180cb0a0a0204202851b008a025e20990bb09e9020601382cb067e42ec245404986ae025a013c005004e01240408245077a00c406e8097813e025a06ec049000a020412283bd0062103c1dd8445098e2ab455181e114fa298c83c8a4a8197131c0028031081e11140f6408180920d5c002840506aa0d4404084c7005e2a942638005005e103c22180c50f0a0aec3c440c5955a078409f8a7c8093197c02440b9881e11dc15384dc8093009c2078005009209141aa8357005a055c21f850502a6027e150811a80930eec013804902360a740e787ea8117073c3f34049978e009e002804903f642d4275808b004e085c4b78152804f01240fd84eb216a022c0418245004e08544f981f4804f00140134083881e1114002803106aa0d5c1934049809200140418355013d020e0248083081e02e412283bb077a10fc3db40b98092020c002840506ae3efa024c0c501060124034840f000a005401180b901ba0eec273824516de0cbc1aa835106ae0444065815702a623b428082a508ee018c0e8855b0482377c0708713049e1fdc15387e30ff21e7c29182668197103c22184c7155a038c0f0840f08862ab40b9813101961e147d882d11591038e3fe877d084e202206ec0c50106104c20784f1011a111406e81ed00460d5424284ab05423cea06ec083011a02e403884c6818b020c07182450776031404683bd009201a403884c707420afc060877d03120372060cac101822a4a06ec7fd10161df411b87148193012c0e740c581c609141de80c4818712142bd4083800a0a7c28280830186038c04f40c38046104c00284f10afe0cbc04fc0c30489020e282829f0046104c207808309e2037479d843f02ad020e28280b901061d4c39f80570e860a7c02481730046104c207857d0eae135404f821d0e76132c0d884bb1c35027e20784451f7a1cc44388aa081071414207809f088a) (ReplayFast.packedGroup 6 0x12e01380250032141400b8015001205bc0b48029048a0eec165810d017a0cfc858828d09d2141c691848a8053012403b401b803621b4014401b8092009c01280190a0a005c00a80df001209141d183bb059602f414685070a061edc0ab80d303a61f9439d879f0fee1d843bc8181041e006c12c83ef1e3d00a6024800506aa0d441ab8063005101260258027004a00140248019077609141ab802d06a20d542828015081e0a94081826b04de054c23b80b90886009c012800506ae00b40ab84c704a62a7c545813f15ad012e0138025000a012400c83bb048a0d5c016835106aa103c2828017002a008c209810b039e018c04484430a3a043c26681670ab901260138019002a005c01280ed009241b412285050012017405e4049803214140138025002e005400480bd051a13a408682cb06760d041aa817a804f1bd400c402580320f0c12280250046104c002840f06aa0d441ab802f004e01242c681a700c6048c05c8b1900961334348404b8e261e7c02687e88093009c002802506ae00bc207835106aa005c00c801510da11dc137810f00f5009e002802506ae00bc1a88355081e0184013886d08ee09b43474027802e0094002835106ae0184017835500320054011800902de013c013855d053a0a94131818f01ea043405885d109162c6c58c80d5092e0dd43ea402782de009a014c04f004f02e458c40259ffe006600c8049004a0ef41658056804b015401281ad00920e8c2028019002e029c00a80df0046104c0048005081e009c00980310aaa012c1518217043a054405e84ad021a025422b86430996010c18c90910ab603b4014404b802e015401281ad002a104c207810f0486012c3f34027804a015403882ec804b012400c8413000a103c03783bd005a00940ab808d036e1f9a012c017009201bc1ca802300aa030c00c8005077a00b41c9840f0746029c222901f004a012c01384c7081e1114002802d0f0a1e5439887090eee1e6436d8ac7029a0d340c5827b0bbe3c742d680850086058474a8772804b103c2228413004901be02a80490746101400c8017014e00542098009000a0b2c02b802d021a02f419f81d7090a13bc1f4828d098e08542078445155a2a8c53e806f027e0782037c78d0f2a1cc43bc879919520704269814680af012400c80170826103c06787ae80ab00642098005081e10fc040806f00aa00bc04182cb00ae2f04265846d0ef230ac506405780aa006402b4083803200140408055005e01bc207843f00920ef405140558092005c011808300aa0e5485e40558106008c85e80190596008c0408049080a005c00a84130012001427981f300e2190c04b80311ee2024c15281a50482027c776805501e9027e00a800505fe03b40334097881e104c5e087e68107012400b841301060e54277408380e201242028019002e020c1de80cf0596172c7734083802e006402480810106103c21f840500121edc7b885cb0542122c0fb833f072602f2041c405055203447b84081881e006421f8049080a005c00a8023001200140ab80cf0aaa00b43db8fc5042e02f40868395067e42f424540498032005c00a80230826043c122835506ae015c05b80b505961b54279837d0102088c00b840f003200541228355087e0d5c02b8351016e0b2c20980b509e6043c01186d506fa02047ac804902aa068c26b4081881e10fc002806f005e34d46bb8e351c9a2b6c09e886a80af103c21f8005005a055c19340498032005c04681550f6e0a947ac810a80330d4c122801700123ff43f582150191005e00c81fb0826005c15686f509de0a143f781f4804f1e3c0f04019802e0ab420980190dea13ca00cc017055a008c00c8083077e42f41be4019802e1bd40138019002e0ab4024808300ae02041c082e1047e21c4060405798ae312c02b813f05ce325a041c54d002d0126013880b0422161c00c8017055a005406f802300921cfc08f90bd101e020c3fd8275012e201c7d580ed0df61d8c050824d01fa3a9204bc52906ca39aa041c0150046104c20780eb1d5e144202bcc57189604f45374049802e0d4c2874027802e0d4c1228017055a01243be805701060df4632880f0032202c1d483c1004e1cfc08f8199023601a403880750e2a1f140c5827b012e004c17382e110ce19b443b80650fbe06cc10e861f039639cc4048e9d1fa9025e0c5815708761084404847f069e3f72041c35300463bfc013857c8093006400b8353055a008c85e8245009231941e080a90e6202041c082e102ad02062b1886680e70abc4ee404986fa136402b8798804f0a7c15080268033005c15680230826006442586f509e642f2013c15305ce055200cc017055a158400c86f506f9006600b82ad004e1e3400c84130ac213d40248843002a008c00480f51d5e08ac3f6825f04c61ec442481290a4234e2013c0190826005c156856109ea009c02b837d0091015e2828f468093210c209856109ea200c0118049102e14a470e8d7d03c6326a024c0eb0029009e1a980150046002407a822b00ae0a940a9815505ce091200cc413002e0ab42b084f510060d4c37a824506fa0f043a680190ed602846008ff117b100660768014802f0054013801700320124039808101063b6c04b809f1052212c3d880f304460d7c38f8837009a160c1a4812105fe210c75483fb0201)))) (q (q (ReplayFast.packedGroup 6 0x46e7dd85fd01de04b40e0811a838f0dbc52541b7801e06b415c8bdf033a081c09141ad801e0b0407b41aba02a192a0d4cbdd034b0dbc6bf41a18d46382a0cec33d15220dbc5a8419995222cca0cbc1bf031b0794082406584ee1b645ee8be714960764032418997ce06345f4405180a22c540288161961e02ee1b78ae680a302ec0288d96817702ec00b8037031205840cacd991afe064e0908bde82c300dc83a833d057236842598160831300dc83a833d05720db40c48037018a0dbc5f3813f222a064622f8be883130dbc08d4051806e030c2df8be500a205be22f8dc480a300dc18583b100a1058606981e7066a38a208dcbef01462fb205dc11b017606245a78b5902422cca05dc11b0176005c0c4851f05de1b646bf8b0f14223664041816f027e17f407e812b199e0ad4830827703b2061c0b084550b75063e0a38da0831b04fc83041238656368208dc0bb16a202ec6bf8b0f01f6188c08d84b30962368486f8d9e82370ae41f980d31b3e046c6cd40c9954a2c3c09e80c901a617f48308d9a8177048c05d8017031a2c546c28dcb16ae370c0f2813f01f906365ab8dc3027e0624063816f028e371a091c0bb02460ae40518ba8824702ec00b81890572175c31180f187e603866c28dcb21be3722065cd851b96452c6e340bb802e038405d80cb0966062433185fd16b204fc0c78c228197062483a865916c219f45ac40bb81e2038400b8189018e048c05d80cb028d02ee33180bb1ba208846e7412381e2038400b8189018e0ae403b836d1ba6048c0c2c13f028d048e6e9816f1bc103c60708017031241d406280c7002e0db41b780f1024e048c6ea8ddd027e4452091c6590cfa2f9a078cdd31b1a19246f3408183ca0202070c2b907e64462065c13f17a9005e0c28331066603840c980e101e2061400b819700fa0ccc19882b902462d745ac8a4305b2436403b80cb16b5048e15c803b032a0644000818d1562193c03b8123205e376422d82b4832f0ccc19880230582064a070c1850666005c882833101e203840cb8b51007604c20cbc0f1030a005c882833301c2439415c83f30662037c1cc818d86da0632070d0e50046435c26482c106f22d446d080e118b5065601d816f0321064e6ce8b5102de3662098caa51b3a04c45a8418d95662d7c0988de0802f03c40c2818d06660cc415c81890cc618247e0813f023e005c05684b306da063c05d816f00ee37820c7c18f16d506360c68bd51b31063615c83f32245005e3318609026a063400b8b4e83232ab45ac81311ba102ee09f816f0cc62c6c05d8fb8831f0624331811f0bfa06e409587a1032d063609f816f0cc6378c6c586091f11062601b803b15b9024e0e08092830b1c0407841818892119a008c011001905be01d80e280df372c0378aaa81e303c415c83f302dd046e0e0811a82df3bac6e440f18302369c199816f01e206145bf8b8116ce04fc14b8b38830b03c415c809f096205d40c28fc10c1200ec04141859cc6382473081e522963a647ad416f86662d5c01d8175030a05bc0c48fc1019218220c4c03b159e04c609e81311f6d06160ba8dc31f82182407d8b14830339246d340e183d603820bec24b0c5d05ee169912b0b6619420b7c09121b505ae0e0811e82d332c40948cb682b30b447be4153807a0ad20a8c03d1cc9053e78380a8829b020c2fe41479ce639ec09a81d71eea3b22032c13f05aa0984010838908620edc0c680648287020c7114141807a1a32098c0830c1104a61b78baa82470abc1874121855e0d6208fc2af21c50476157837a82370abc14d4113855e3532002c0050bb1042e0028fec82130abc2974107800a0832082c2af195503f6157834681f70abc60840f9855e1a9a07bc0051be903c6002830281c70abc20540e1855e2df206ec2af13b5036e1578ad481b30abc07b40d7800a3c2a06ac0051d6d034e0028ed081970abc51340c9855e42ca063c2af0b2d0316157859281870abc2cd40c1855e288a05cc2af0d5502de1578a1681630abc35040ab855e1022054c2af142900061578000814f001477940a3800a3cb2050c0051dd10036002800c813f001420b409786da049c65f4095870630a2049c2af194d012e366804a811b0574044c513143a0bf2042c2d30289020e15785a2810339c409a8173027242540fe856109ee136a025cf91009501ee09f805480ef00147284071800a0adc795406f827a079402a405d827a015202bc4f7009501561578e7c80530014014404f855e04f41bd404d855e3f22025ce7b1ce60b1482f813480930b9424f84468053106c7f6402785b21aca012c00505723cb2011c005063d006e0028a12803342e4016401783ca2d8200ac1e503c6323a004d025217613ba003d1691b65001600a80230012005c00c8505004e009400d8005048a0eec02582cb021a02f42ad8557067e174414684e9212a001c2454005809a009c01280050092006400d84c30a0a008c207835506a20d5c0148477005a013c2ae82a50302054c2638a32809b009c01280050092006400d84c30a0a005c011840f186609b42ad8181009609141ab802d0112110c263851b213a1182025c019002e00241dd850305ad006e0248027004a00642828017002a002400d804b10da09141dd82cb021a02f4087828d20e2059c28381811e921edc0ab84c708c1) (q (ReplayFast.packedGroup 6 0x47c5b681b101d101be5aa803f20ea19e403780a1014e11442268ecf17160de45b9857306da07e45c640a7807e079a050c127166d01be5aa803f07a202545b040598706282a024c0c500762b4454880c1018e17f431186590cce179c024805914ae3e341b583d119e603941bc837f06ee0bd415d8da100de02840a3813f1c5d02861a2803b014e28bc080406f824e01bc05081471d9204fc0eb8f5b1c65028671890d51c7901be6fb81851be5016600b80590076031c0378dbb0142051a02cc51f0db236fc02c8d828093005c062803b0182179c54886670cb2012452b8f8d06d60f4467980e506fe0ddc17a82bb068a0c046d08a111b3a366c080849b0832010c14c83ca81031b4c30480808093037401d80c715221964568851f0db2360c6dc82211b7601646df81470272035420d8d9522562aa42809017088a0124164405995a21b4c311860900760e0c04a83cd00b1037609380d59b7a0db46ca40c5802e03148a080d5002e36d406bc3d91b89035600b80c5228203546d38d851b8604fc08f81c104f2372206ad1410832369c15b809787e60cac04b40c5802e031406a8b55002e43fc1a540d5818a2d4c5a88279218d03461b68b86818b117c062801701a200ec1ec803b1b9e362415a81211d95034601d8db91b6e360c15a81211679031600b80c501a200ec0008667056e0ddc6cd836d07e6376a068c0171b2a01c472140c59b4a00ec00086671b56107c6c940a7861200043338cf30cc617f470b8e6d027e03bc61840a1827e36da04bc0830c46038203ec13f1f1101be0718db680cb04fc0b5405b9ad619cc817405983ca452c7c48e971ef6137c09d8432804f11447324017802e009c675405380f20b540a4903b0189005e0138d97002e014c1998cc5004e016c6d34017804e365c013801700b232dc6c28cc5062e0c041ed90e7057201946d38fa1206a370c55580d518be078c80c838b1b960cac05190c9067d01966e282b9066202cc0118dc715560ffc30284830c6e01bc6e181c10146372202cc0271b2e009c02c8b571b0a2c5462f81e301f618243118e9d1fa2370c0e58dc880b3009c02c8053198a016e1808fa11b86072c5d44059804e2d5c6d38b150662371c02c80af1b85016601a80e280a7009c00b8cb6804f014c67282c1012e06b40138053198a0c0481a8064804f014c0d68027066604346848cfb003e310a013c05319ca014c0138ce3003e30fa013c05319ca0ae404b81ad01aa014c8738ce7169203740578175004d014e04b81ad21ce014c02c8335021a016c62d8d9b03e6367202dc2b9198a043418082c1206a035c02d4059998a0c0402c807d18b617946bf407d9f4207b202cd0e70572035402c8b51154a35fc09e807d014236640b0818881430ae40d083f31b420c6c6cf407d815a38a40394059998a0c0481a8fa105722ab41b683f31565014e0d68053066607446c94053812e06b402990e700b2364c5a88d7f066206dc714811280b3014c0d68cc507b6025c16081c706ba0164050405b9546007c5314053812e06b415c80d5032a055c0ca809b05720354662830107b6439c380807d06624414053839302fe40e402d805300b206bc07a823d01a202f40eb821b026a1824326819d1b32366c1ad8d9c833b0af416683c4832b1c04057d0e52209027665983311979025e04b809d033a338c672801f021a30fa04ec09d012e067466283011692339457c80351f4233b450581951ce9027604b80af013906760ce80971939027604b8b4915f2339406e8035013907ce2248b7483bb04f47d34097812e06b40ee81f31afe04342f28c5a83e707740d68cc50602025c7d0810d03db07b40e58edc83db361c00f8c6083bb025c1998d93035a025c0e8c333021a071a0e5c2b907e5071e62e801f1b0106b60ce81ad19610656662835105724174195416185aa108c161806b018740ec328409782c2025c0618cc48313101c168819481870d4422f8322812f030c0ce8cb1168e00d4000864f0572025c65d836d175e062465f41b798b611946ce418987e632e2061c18916a22c3c6c980350662030c05685c300d9062688880bb057203ec2fe836f1dba117c1f98188835b04a40cec01701e335d467240dd99ce0cc4678409d86de03740288bc280ef0b4c7dd402799da29f40138cee80cb008c53e4051824e283200bc07700a203c42008065002e365c0d682b901be035c04e8ff5019e0b346978fbb027206720d6caab027a0b4c7dd819d8bfa04c60778be481e301dc0328051002e03c4138811b97ca04846e140f1857209c404180c70c4639ec078832b0122365c8958023155501de6c28065802e01440d48131057e0ae408d819d02ae0bac03e81ad00ca2f7c6cc8aa5037e0b5419a891d023a38a403b81d280cb01f40e382d31f7617f430486b101de04cc09a8be700ca16e421a419d8572037c007808701ae0b045ef8d99027e047419a8e290632404208dc2b9033a06b408d8bdf1b42028c1b88d9e82370ae40db813d05a6046a0dbcab501462a6a0d6c33d1cee0794312813d0ce1067615c800f01ae081c160832b17be36840ccc1bf0b3104c60d48051002e04c40ce81ad038e01f41698fbb0bfa03bc0cc843517cd06765a88bdf1b3200ec0904131836e072c5a88bdf154a00ec0ce813d018e063c09841cb8572071c09e82d31cee) (ReplayFast.packedGroup 6 0x18342f381c502563f0409a8d79030e09dc1e88177014a186411a80e680e30b046f9406f837e050a036c0170336009a014c13f023e020c0dd81bd0bfa1824358860d02563f0409a818703be05dc30b8080804f009c044813f012e00a40d48b0f00da364c5ef811d052e03bc2288da10bee051c6ce406d809200145528bdf019601c409040278112025c013856700dd009e044809700520dbc01382d9028a0642014c0d5007206a40149075018e01b409f81590c3a19240c78d9c80db0354001807d1b3100a602480291b2601b419b8d9c80db035401c83428053012406a8089012a00a419b806c812b02241b78beb06de06040c84089800636640018bd4810b0a5c5f14071807e05a2032c00f010e441a014c44d08cd009e0628a4a8007012401380d101ae00a4038806502d2022404d809100062f946cb8c5f162a06fc04281e3010e3c9c09c80c91a5e441c06d8ffb043e07a46e4406580ca365a038c02901ae0344013809100160b040388169013602c462d4071807e0f4404a81228053009c06b80b3004e00a406b80d100920b0405682c10a3e1a146ce8a1100e22f7a014c02701a2035c01480b39b4e02cc6cb4029858200a488d40d781ae3612070c03f1af1035e050802681a3034406b40dd9742013206bc0171b69034600b819b004d02c61798b7480e31144058405785e240d2013c057004e01c46cb8085810a2aac0bd8be4810b005c555813d1b6a2f940df80ef062617f42fc864d0d32369c6e582b70966034c6e2844d04623b72038cd85004f015c013804900e20214552813d17be294c0f180d8819706fc7ce80d8810b35fc038c05700e203541b78191010a292a038d12506de0db40388bec80db0db4065405781aa0124013806d0112015c06f851f0db22f7c6cb8b0f1afe284405882f308a2316c6ce8f090c89015e01380d501be147c36c805717ca286c6c280c9016306fc05880b7009a17d474681df03b203bc09781b5027605f2064c44d02dd015e03680d5228a0dbc0c89119089a106c05880571d0e1adc1188bee811303246c28d9700722f940df814d0111032601c9075062201f422f8d9a80db035402480c900da0342064c0d50092009c06b80c506de032206bc03901ae35fc5ef81bf01f203660868c5a81af0dbc5f083371f662faa06ac0172116365203ec03900f9034658a80051b4d032658780051b2503165f0800515cd01b66cb8039060e369c19b915f05ed009e0138d97002e05a40138db500cb00fc06b803f1b0a01b403281c1024e3722036d15f1cc90196000864f01b2019408f4027835205a404b803f07a2009c83a8229012a0c441bc806d018a446c0938d5f1c75031601f90750cce19641e886e9058501b601f90750cce33cc03681271b3a00fc83a866719e63452036c03f20ea199c67983111c6e0dbc6184027812e06a40b48049004e00a403640ad866e364a036c3371805009e0148369007e01b40138ab101263782036cd1508a20db40368dae805312c425a80291b2619940654097802e365400b8e5680fb0f64037c36f0321012603e8017009205a4037809b012e2d9c59c8b7b168606fc61a80f8812f01bc1608b5100fb025c00b807d1b6a00f408d8d84812f005c037807d012e00f46da40978122002c04b407d802e01bc160807d007a365203ec04902d201bc05082c101362f7c03e8c5a81430b046bf4057870607940548057029d01be0378e1e813f44445ab406f802e023404f8d95007a01bc0c98d9880df005c046806f013e36545ef82950c4600f40df818d1b4200040d980f903ae316c0508d93015a295a050c4b3000a042c3198fff072d027e00b804900de023404f803d0086147c14a80010c4602840df83110321028600080d9023e04140da83110276077c12581650c2208e204fcfb5002e2f8a037c08d014201bc01e8121052a17f40df8017009203146cc8089013d031604680170092027c050808d037e01bc01e82950bfa022400086590c4606340d981d7018a364c16380ad86220de46d08d9b0966355476480d30a0205fc05681d30f8503160df80f9031a0adc6d08c5b0966427417180c8811304bc0b1836f02dd01be04680a1002e01240df809f01f601bc2fe8c231b6d01be6ca80350002193c07d85fd084206fc097812d02ba058c09c8db921ba022403784b302160d0204fcb0f1626031458b804716220adc09f803d023e0ad40e0844d163a0acc258809e818b2c5401e89eb13da147c0688b1114ae0dac1ec837f059e040406240d180e22e42065cdaf024e36aa062c6d9075a00043338a57059e0bd41fc836507ce0f5c50d8ebc81432b9c00b8be3006a00043338d27032102360d48d84810343ec31d407d837e03e2037cbe3032e36fa023c13f05a2011c23182c280db0b8c78b404980922d5c03780c5002e01248a0807d018e370c0c2806c80fb36d48a08a5706f203047468d8500da15cc76481f903ae3d6c6e4406d818e17046e3817500d901be00b80491b6a45040638e7300de370c6c2807d1b9501be8a0808300de36146e58d9701020aac6e2406f818e39cc065406582720232024c0c5002e01245aa803f018e01bc050806503ce11442268b8b030a2e0a032c03f018e079c228812700ca051c09f80d116e101965c28b6900ca2e3a050c03f0182179c331860907a202545c4813f1d3a))) (q (q (ReplayFast.packedGroup 6 0xd600e8011031d008600d8ca51a7a048c69f401d802e0162008c01b00260074010800721ce026c008402181b6006c01080350272052c09e8d450276001a01ac03502ba006c06d812b0bfa0074010833100a234fc03b8d3c80a30074010803502ba036c095833108f6001c0cc85f71cf6006c89580d71b4d008606d801b006a05748a48f610bee39ec0109161225604d2010c01b2292036c09e803502ba3d842fb85b500a2075c00e809b015e066c01080bf04aa02f2010c01b00420b6409a405183ba006a024c0170666035200ec049032e000c0368197003604f401a815d1ec217dc73985b51cf63e9c0eb85fd0006026c0f2807d0106007408690cc803b006c09e8133000601ac00e80bf0c66458c8958162806b006c03c8035000e012402d80b302c6014409e913f00e2458c15b836d010a046a038c01b027a01440b182d30c7a0db403e816300360b4c15f813d0102001c00980ad0236055c17e856b060206e4092405b8112016669e8d4301120484003404980e2022466b4035800e00d400b8047824e350a01ac035026a450c1b781a8806b01e419a80db0036078419880070026028c1808319006a016421080470091016619880350572001c02d8d971b32052420c80d3018e01646d0405ba06a006a01ac01b027a2d4c6c98b1100b603f401a81e5012605cc6d840a3866211ec0518da71b26035e1b7816e8147006c06d81e1000e0bf4061804702f62f9a03cc0d7014601e407c40c38332001a03cc0d7066a036c69d80e905de11ec0a2801b027a001c5a78d8f00f22c3418c82fd1afe0d8c6c3407985de11ec0a2801b00f235fc1698d8501863dda074c00701e23c8c6bf40d780da338c0018d3a81ab006c69e80d71a7d02ce0298d40800f02cc0748331000e064c69f4007800e04bc08f4007800e02cc08980a3802e34ea003c01b05a6001c05982b9026e0e740c080d5027a18f4051836d02b104de15c801707e604da074c0b3034e03a2003c19d0166058400381a7802e2b4a0cec0b302c2001c00b83311a7d001e05980e90662001a0b0c12f02c2047c0c080d506c6006a0c0cd4f0896351a097c0b3002e34f405980171a8e11246a4801b01ae329419a801b024730e408040b3824602cc6a08123983e000c091401b83c202240f0801b025d03be5f280ef1b0904be89f8ceb073a2f940978dcb0302370c1f88d84830344fc1ce9143025e372c5f28ceb1b0a0a5c09c813a825f03c476e401b81b6069c15c819d03c206b409786e1156e2acc551833108962a9c557801b156a07941c185fb155a060409d412f835e0dbc0974193a2d2064a0d7c36f17da06a415c801b06620b040118be115ce2fbc02c8035066a2cca0d6c36d033906a65f5844f17e1069e0ce81a186de05920cec16303c2047c09a81999b2e2f7c76e83311b26339415c801b1b4206646bf419b9ba2113c6eb41979a82350c029844d1a8e049e69e812186da049c6a540898006036a028c0890242000c028412180060482044c08908a62fc41b78dcc832b08bc0de81b48327339c0018db283233294626822d1a79063e1f082fe831b069c031417f82fe043419c8351202505fe043800f067210141a9801882bf04f4169901482af055c175878680ab02a402a8e7b0272057c16682c282170f3c0bf40a381460fcc085418996ce0dbc5b2418586de37ba0c0c1391c7103ee07d8b3282ff0f4c65a417d826a0b048a14147828e316a0bbce271b3105d60869106816302c46ca4025804a37220b9cdaf004a36a20b7cd2517c105ae5f2801f172d05965f8845317c5058e0448d9482c3373c2258dd6828b05146c041599bd2112c6ed414f8af242f20a6c50309950526587803516a1051e1608c5e809336645a88b0f00922a920a2cd830662362a048c03f0121050e0878242818f031c24d8f7d059a1b5c292817309c2425209dc1fd0dea144a09acd9d089e368a073c0e7197901f603e8dbe825f2fa42258bf08247048467440d581aa33da090c44d19dd047e6cd844b1b45026604c8b5c823b00ec65b411b9b7e006c6de41139b22112c6c4410b9bd6112c6ee41059642113c58d40118572004207cc0f91b1503a675580e88197032c5f1403980722c32080c2d31ef901be777803f00de2f7a036c06d1b0503e62278d908103020489e402b810e003c01540f18572006a074ce911bb1039e2278cc281cb33ac1b78ce481c700dc00040e185f2339206dc0f119d5035e6628301206903562258cee81a333dc2278cf0819700e457340c980723992062cd7f05823612013c027227d030689a881318a502ce2268d46804f02cc0138cdc8167000c6a140b180722c3a038c07119d102b62c78dbc814300d4581407382ea113c0394099889e2d8a04bc1bf0829025674680b6812300ec5aa408988a6368a040c45108a6379203ec4531bd501c62298cf680db114c6c8405388a6353a024c03500a500a61ab8098804f33ac001c00300da005c0138db50092009c014807100fa05a40868c5e80fb00fc0904071805241e4036c02717c9000e01380031b8500a66c28027805201b40138003058201f483c8bde80db0284013402980da009c024806900e2022409f8081007e1a1401440818122002c5d182970656456a03ec2c11b3101c60248003004e01b403880690a3e2f7409f80e10106030408f85fd0c12) (ReplayFast.packedGroup 6 0x103415c831d08ae1aec3eb8033093a419412140378052037c015801b0572003c0218037065e0f74076851f0ebe017c030831d08ae11c407f87da806f00a400082b70572003c7769047005e0f74023818c806300ac007801b01be0adc15c8043005209fc07980eb0e22017c03087d30ebe097c1a883eb04820cec034803109161f5c29a8fe304b61f6a018c41105724084019853c8057003c15b82b9050e00a403a90b1004f3d4419d400980920154004401b856e0ae40bf83408013104420684cb0399000604680890002002415c83dd021a05a40ea802b0076006c013881a80570024000810d057205a401580511b6900ae15b8da6802b002c0158fe5209202f4022828c800300540008031000e00dc055829503122cd201bc00701b600dc0f282b5009a00f434a4037800e02ac14a8b608063001c15c80a9006236fc15b840d057207946d280371b6900c615c8bf7030a3812000c0150012003c018800100b60334025405b856e2eb41b040018012002c208840d0002033405e821b07a9000600480150016000405e804b83de012a000c00103ed012e02581cf00ca074a025c411081a1f9a018c009002a002c208840d006201140aa82a1054a07dc0e780bd03de1f9a022c00b019a085c05e403180620a7c1548225209a3b72018c015082210340aa900d054a022a00ac0150012000600382b901720004048810f02d1005600a80310ad63b72018c015008a00c412181c903a500c6004800b001e07c4066821d20a602f200ac0450012010c025811901be0054066824302aa091c081800701b602a405c8e730d2e17fc0bb813f00f63f0487d87750eb609dc0c3812d0402029437740158012011400582b7001e00c405e839506c2055402d80151db900c6004804b0232011406d82b7001e075c0f8824302aa040c018836100ce0b341df830100ca01ac00382b7057236045a786531b0501ae00380dc80cb104420684cb04d21312025cedd008a002420882b7001e012c12181f1019a016c2798395002a0d82025c411081a099413684cc808b0224208840d054a0aa476e804502ce073c81840459dba0aa415280450822103428181c2808b003c047806300be3b7415482a50112104420681cf099a39542c6401585524132004c015008a012c20882b70766003c00a804500b6012c208800880b70adc11282270a1614241b0404b88220adc02a804b09e60e6c18282b080ab0894113802a808b0adc1d081fb008a019402281fb18be001c15b83a100aa31ac62181e5100a01340df827c80ab0e0c035880500063f4a022c07103f60adc1d08015008a01dc7018d1d03c6000c402805b0092396c3f04045800e0adc15c8e4b1cb238447168d2b03c6399402a803d1701005600382b7008a0e840fd801500da01c403c8e4b1c22078c02a4079856e36c403bc385100a078c6c74071990632541b78ba680db011404481fb056e0e84032806d00d631ac63b81e506de09f4402406b85720e0c40281e500d631b2036c007002a011415b8c8710260152032c2b703d620141c583871b4d0056022808903f60adc1d080db002a201400382b70572016c0328c5f07060ad4642803d1681019600382b705720e2c1c38e4102a62dda02dc0070572016c0328b811cb205447164065800e0adc15c83851c4a2de40a88e4480b70ae45a28c9b192a050464740158572016c03281e5002a078c0608b4505f6326a032c2b7057201940f5881318da31ac035c18318e9019615c8e111c3a2db40a08e0680b70adc15c886500b600540f180c1168a050464d405b856e21dc6394045808a036a02bc00b001e016c02b404580b2002c20882b7001e000c022811103ea016c0cf805780ae15fc1978f3b0822103415c824300ca073c0d18eff1ea60c7423a814d0ab501160228411056e0eca02dc2b907b9016620882b7022e0a0c244819e80af040c75c8ac28077075415c83e507a2206c01d8eee80a7001c7324051800e029a025c219042e00aa024c21f043a00aa01dc007173500de1c1804a806b001c5e44021800e02a200ec0070155004615a8007803a0044010800700a634fc13c81cc803b004400e8034804f042c6e0401b84663702008c011004e0084003801b0662350c09391488037008469f801b0042040469e4035804234f2008c0211a8200840088007006e34ec01a90e70322350a01ac037004200d201bc02122920cc40088c4d1a7e00dc0508335169500de010800721220f1c8118d42806b02845818b4b006e012465240279a8200860108027000605940108011172e008401a8be117ca17945ee4035804e000c01083310351009e5db802181ca00440138021003604f40038c5f06e2318c20e810718ca0a5c62c4027804e06946c240279f3e006a010c003227e0dbc0b1401d803a015c00d401d8202006a008c011000e0074008802100b60682010c011004d007622f81628023004469e801d0186004600e8011066a0cc423d80db0042027c01d812902390086010803500360dbc0bd8da6806b006c080816e803b007400880070036014404c805922c204d4073803b0002193c01a8301062a40bc872819a80b3007409a801d0022063c00d82d3003a0044003830106320af432780e7180e0412028c01d026a006c0be80f7006a0c048a480d1027a0144199916080a3006c16981ab0579)) (q (ReplayFast.packedGroup 5 0x145258bdd03c6006200dc01f03c2006c011401f86de000600080090bfe078409e80ee80030004555401581f62b9a007c129001e002460380ba801f005400780031cfd005602180211cf600242d485ff0db20bbc4fe801714e23d8400c8ca11a3e061c1288277040218ec00a804100a5005609e912b1f6e0272007c017001b00347518171074a0f4c1b780090b5217fc01086d913e2292c09e8f610032328468f8bdd030e094413b8201003e3e240d8816b1e1a0054007868307fa057c1c7402b801207840158cb101c62c3c00b8aa500362f7a015c1e1005600a45ef801d0106006c552801706660522015c1e100222f7c015801b002e2a9200dc01b1afd00ae0a4801301b100a66c9848f17c1001e58a80071b69008e0008aa48017079401440058016001200bc00b0045003e00580f680030004005c00f13fe002c4fc800e8017031400581e300520382007cd8517ca002c00781e3005233aa007ccdd179e36146a181bf0016078c007400b8016051c04d8cb700162f940058d85001633ac00b800d1d1a002c00180971b99005e6a1800b93fe0b046bf801701b6000c015802d17c6002c6e0402d828e036c001802b0582026c03740178582339400b802b05822f7c6bf800b1b4500ae160910c805306fc007400b8016025a013c0391b05001e00380c88037001c0274019800e017200ac0070211004e0038b74801f001c026400d800e02da005c0070129002600380b88003003c0068009002a004c00480010016033c322801a8003004c004802b00360004021801900d2021c1978029004e0e541224029857205a423d82b7204215cc1f281d50c0e206c392884f1dde076c1fb86bb02b63544706823a804f021c20882b7001e122c27a84ef016a3cfc3078fe48033002400ac2b70572003c19d835706a24042009c00900b20024015801b08f6000415b804300260e840fd88670f9e045403480870059002e00580152096279a004c0290032006c23d800108220adc0218013004e01a40868111001207d4016819f0ae6015a016c2b70742219c3908805031601fc13b81790b89009e015801b004e00b42bb814e805b0adc15c848b06aa0cea013c2b70572190c015801b001e00c415482a3004e05b4016835308064254174402d805e088c0164027856e0ae40134031856e0ae4321800f0062059c72a806280630adc15c833b001e0d441a9818d005d006600582b70572003c0188029006e03d408180330c860cec8238351005e00b400c80630446068c0a14033801600c401b80f50206006c01580290e220004007804300d20cbc08881cd0066018c0048243034605d2019c47b0822) (ReplayFast.packedGroup 3 0xa000c0008d74800b0004675400399ca00060088005000600040158005228a000a000c001004d0016001800100220014058836f0195001600181e1000a001c5ef816b021a003a003c00306de00aa002c011000600040a4801d06de0052001cd8503c200242ff80031b8604fc09840039b0a07846cb800317ca002c1b980251b95000e6cb80070003006c5ef80050002010c0f080030db2002401085ff0b52189473d8bf113e22e5c5ee819500260bbc00b8053001a292c09e80191ec232840ec81df030e16ec2d3912b00e605ba009c01d17c60a545998035007e04340b44005803600040f080130052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27260 : (runProg 6 (evenMask 217) (s27260,get4 s27260 0) p27260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h42 h50 h51 h57 h67 h69 h74 h79 h82 h83 h85 h89 h98 h103 h105 h110 h115 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u32 := Z1625
  have u96 := Z1626
  have u39 := (R u103 Z1977 103)
  have u106 := (R u42 Z2136 42)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have u111 := (R u112 (R u103 (R u79 Z2436 79) 103) 112)
  have good : Claims4 f s27260 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4478,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1414 32),(R (R Z6357 u82 82) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2469 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3498,(R Z7702 u89 89),Z3498,Z3498⟩⟩,⟨⟨Z377,Z4808,Z377,Z377⟩,⟨(R u96 Z1603 96),(R (R Z6796 u82 82) u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2802,(R Z7359 u98 98),Z2802,Z2802⟩,Z3718⟩,⟨⟨Z697,Z5138,Z697,Z697⟩,⟨Z1924,(R Z6957 u82 82),Z1924,Z1924⟩,⟨Z3080,(R (R Z7517 u82 82) u89 89),Z3080,Z3080⟩,Z3886⟩,⟨⟨(R Z1198 u85 85),Z5494,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2202,(R Z7156 u105 105),Z2202,Z2202⟩,⟨(R Z3262 u111 111),(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z3262 u111 111),(R Z3262 u111 111)⟩,Z4270⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4546,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1452 96),(R Z6525 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2628,(R (R Z7273 u74 74) u105 105),Z2628,Z2628⟩,⟨Z3559,(R Z7735 u98 98),Z3559,Z3559⟩⟩,⟨⟨(R u42 Z472 42),Z4942,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u96 Z1645 96),(R Z6816 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2878,(R (R Z7404 u82 82) u105 105),Z2878,Z2878⟩,Z3765⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5346,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1974 u110 110),(R (R Z6981 u21 21) u85 85),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3108,(R Z7545 u82 82),Z3108,Z3108⟩,Z4028⟩,⟨⟨(R u96 Z1236 96),Z5606,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2241 u105 105) u111 111),(R Z7182 u74 74),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨Z3324,(R (R (R Z7650 u21 21) u85 85) u98 98),Z3324,Z3324⟩,Z4320⟩⟩,⟨⟨⟨(R Z218 u21 21),Z4618,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6729,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2676 u115 115),(R (R Z7309 u82 82) u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3617,(R Z7769 u105 105),Z3617,Z3617⟩⟩,⟨⟨Z567,Z4985,Z567,Z567⟩,⟨(R (R Z1786 u39 39) u51 51),(R Z6837 u89 89),(R (R Z1786 u39 39) u51 51),(R (R Z1786 u39 39) u51 51)⟩,⟨Z2983,(R (R Z7432 u21 21) u85 85),Z2983,Z2983⟩,Z3827⟩,⟨⟨Z995,Z5407,Z995,Z995⟩,⟨(R (R u103 Z2029 103) u111 111),Z7059,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z3156 u117 117),(R (R (R Z7570 u21 21) u83 83) u85 85),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4076⟩,⟨⟨Z1316,Z5671,Z1316,Z1316⟩,⟨(R u112 Z2286 112),(R (R Z7209 u74 74) u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3384,(R (R Z7666 u21 21) u85 85),Z3384,Z3384⟩,Z4370⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4735,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1548 96),(R Z6766 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2750,(R (R Z7337 u21 21) u85 85),Z2750,Z2750⟩,⟨Z3661,(R Z7820 u105 105),Z3661,Z3661⟩⟩,⟨⟨Z628,Z5089,Z628,Z628⟩,⟨Z1853,(R Z6902 u74 74),Z1853,Z1853⟩,⟨Z3026,(R (R Z7499 u82 82) u83 83),Z3026,Z3026⟩,Z3863⟩,⟨⟨Z1112,Z5444,Z1112,Z1112⟩,⟨(R u112 Z2074 112),(R (R Z7116 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3211,(R (R Z7598 u83 83) u105 105),Z3211,Z3211⟩,Z4138⟩,⟨⟨Z1372,(R Z5963 u74 74),Z1372,Z1372⟩,⟨(R (R (R Z2344 u105 105) u110 110) u111 111),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R (R Z2344 u105 105) u110 110) u111 111),(R (R (R Z2344 u105 105) u110 110) u111 111)⟩,⟨Z3437,(R (R Z7682 u21 21) u85 85),Z3437,Z3437⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1424 32),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7253 u74 74) u98 98),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3505,(R (R Z7712 u89 89) u105 105),Z3505,Z3505⟩⟩,⟨⟨Z383,Z4828,Z383,Z383⟩,⟨(R u96 Z1607 96),(R Z6800 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u103 Z2833 103),Z7364,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3735⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5160,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1934,(R Z6966 u83 83),Z1934,Z1934⟩,⟨Z3087,(R (R Z7522 u82 82) u98 98),Z3087,Z3087⟩,Z3986⟩,⟨⟨(R u32 Z1206 32),Z5511,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2206,Z7161,Z2206,Z2206⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4278⟩⟩,⟨⟨⟨Z187,Z4566,Z187,Z187⟩,⟨Z1463,(R Z6561 u98 98),Z1463,Z1463⟩,⟨Z2648,(R Z7279 u74 74),Z2648,Z2648⟩,⟨Z3566,(R (R Z7749 u98 98) u105 105),Z3566,Z3566⟩⟩,⟨⟨Z522,Z4953,Z522,Z522⟩,⟨(R u96 Z1652 96),(R (R Z6821 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2890,(R (R Z7416 u83 83) u105 105),Z2890,Z2890⟩,Z3773⟩,⟨⟨Z894,Z5353,Z894,Z894⟩,⟨(R u103 Z2007 103),(R Z7000 u98 98),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z3121,(R (R Z7549 u82 82) u105 105),Z3121,Z3121⟩,Z4038⟩,⟨⟨(R u96 Z1244 96),Z5619,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2248 48),(R Z7187 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3328,(R (R Z7654 u21 21) u85 85),Z3328,Z3328⟩,Z4330⟩⟩,⟨⟨⟨Z261,Z4686,Z261,Z261⟩,⟨(R u32 Z1520 32),(R (R Z6751 u74 74) u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u49 Z2682 49),(R Z7317 u82 82),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3632,(R Z7779 u105 105),Z3632,Z3632⟩⟩,⟨⟨Z590,Z4993,Z590,Z590⟩,⟨(R u103 Z1796 103),(R Z6844 u98 98),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2995 u106 106),(R Z7444 u98 98),(R Z2995 u106 106),(R Z2995 u106 106)⟩,Z3831⟩,⟨⟨Z999,Z5421,Z999,Z999⟩,⟨(R u48 Z2045 48),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3181,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3181,Z3181⟩,Z4084⟩,⟨⟨Z1328,Z5697,Z1328,Z1328⟩,⟨Z2301,(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),Z2301,Z2301⟩,⟨Z3394,(R (R (R Z7670 u21 21) u85 85) u105 105),Z3394,Z3394⟩,Z4382⟩⟩,⟨⟨⟨Z300,Z4739,Z300,Z300⟩,⟨(R u96 Z1558 96),Z6770,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2771,(R (R Z7343 u89 89) u98 98),Z2771,Z2771⟩,⟨Z3672,(R Z7830 u105 105),Z3672,Z3672⟩⟩,⟨⟨(R (R Z644 u9 9) u15 15),Z5093,(R (R Z644 u9 9) u15 15),(R (R Z644 u9 9) u15 15)⟩,⟨(R Z1865 u98 98),(R (R Z6906 u74 74) u89 89),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z3032,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3032,Z3032⟩,Z3870⟩,⟨⟨Z1141,Z5454,Z1141,Z1141⟩,⟨(R u42 Z2138 42),(R Z7124 u89 89),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3229,(R Z7608 u83 83),Z3229,Z3229⟩,Z4154⟩,⟨⟨Z1378,(R Z6035 u74 74),Z1378,Z1378⟩,⟨(R u48 Z2350 48),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3451,(R (R Z7686 u21 21) u85 85),Z3451,Z3451⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4514,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u32 Z1431 32),(R (R (R Z6455 u21 21) u85 85) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u113 Z2518 113),(R (R Z7258 u74 74) u105 105),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3531,(R (R Z7716 u89 89) u105 105),Z3531,Z3531⟩⟩,⟨⟨Z392,Z4867,Z392,Z392⟩,⟨(R u32 Z1632 32),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2861,(R Z7377 u105 105),Z2861,Z2861⟩,Z3756⟩,⟨⟨(R u79 Z764 79),Z5315,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z1948,(R (R Z6973 u21 21) u85 85),Z1948,Z1948⟩,⟨Z3094,(R (R Z7526 u82 82) u98 98),Z3094,Z3094⟩,Z3996⟩,⟨⟨(R u32 Z1215 32),Z5554,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2223,(R Z7173 u74 74),Z2223,Z2223⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4294⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4578,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1478,Z6701,Z1478,Z1478⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7283 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3591,(R Z7755 u98 98),Z3591,Z3591⟩⟩,⟨⟨Z541,Z4960,Z541,Z541⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6825 u21 21) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2924 113),(R (R (R Z7424 u21 21) u85 85) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3799⟩,⟨⟨Z941,Z5373,Z941,Z941⟩,⟨(R u103 Z2015 103),(R (R Z7040 u74 74) u83 83),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3132,(R Z7553 u82 82),Z3132,Z3132⟩,Z4058⟩,⟨⟨Z1255,Z5646,Z1255,Z1255⟩,⟨(R u48 (R u42 Z2255 42) 48),(R Z7196 u74 74),(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨Z3339,(R (R Z7658 u21 21) u85 85),Z3339,Z3339⟩,Z4346⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4698,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1530 32),(R Z6755 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u49 Z2693 49),(R Z7323 u83 83),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3642,Z7795,Z3642,Z3642⟩⟩,⟨⟨Z601,Z5003,Z601,Z601⟩,⟨Z1821,(R Z6864 u105 105),Z1821,Z1821⟩,⟨Z2999,(R Z7451 u98 98),Z2999,Z2999⟩,Z3855⟩,⟨⟨Z1035,Z5433,Z1035,Z1035⟩,⟨(R u112 (R u103 Z2058 103) 112),(R (R (R Z7108 u21 21) u85 85) u98 98),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨Z3191,(R (R Z7580 u83 83) u89 89),Z3191,Z3191⟩,Z4106⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5719,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2313,(R (R Z7221 u74 74) u83 83),Z2313,Z2313⟩,⟨Z3424,(R (R Z7674 u21 21) u85 85),Z3424,Z3424⟩,Z4402⟩⟩,⟨⟨⟨(R u103 (R u79 Z335 79) 103),Z4789,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u32 Z1573 32),(R (R Z6781 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2780,(R Z7350 u89 89),Z2780,Z2780⟩,Z3699⟩,⟨⟨Z654,Z5117,Z654,Z654⟩,⟨Z1881,Z6923,Z1881,Z1881⟩,⟨(R Z3047 u115 115),(R (R (R Z7508 u21 21) u82 82) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3877⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5463,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u42 Z2146 42),(R Z7131 u98 98),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3236,(R (R Z7616 u83 83) u105 105),Z3236,Z3236⟩,Z4182⟩,⟨⟨Z1396,(R (R (R Z6187 u21 21) u74 74) u85 85),Z1396,Z1396⟩,⟨(R u48 (R u42 Z2361 42) 48),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨Z3456,(R (R (R Z7690 u89 89) u98 98) u105 105),Z3456,Z3456⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨Z160,Z4534,Z160,Z160⟩,⟨(R u96 Z1445 96),(R (R (R Z6465 u21 21) u85 85) u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2549 113),(R (R Z7265 u74 74) u105 105),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3538,(R Z7724 u89 89),Z3538,Z3538⟩⟩,⟨⟨(R Z405 u80 80),Z4920,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u32 Z1638 32),(R Z6810 u83 83),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2866,Z7395,Z2866,Z2866⟩,Z3761⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z5331,(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z1960,(R (R Z6977 u21 21) u85 85),Z1960,Z1960⟩,⟨Z3101,(R Z7533 u82 82),Z3101,Z3101⟩,Z4010⟩,⟨⟨(R u32 Z1221 32),Z5589,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2236 u105 105) u111 111),(R (R Z7177 u74 74) u89 89),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3320,(R (R (R Z7646 u21 21) u85 85) u98 98),Z3320,Z3320⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4602,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1490 u21 21),(R (R Z6719 u21 21) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2672,(R Z7291 u74 74),Z2672,Z2672⟩,⟨Z3613,(R Z7760 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z548,Z4979,Z548,Z548⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6829 u89 89) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2959,(R (R Z7428 u21 21) u85 85),Z2959,Z2959⟩,Z3813⟩,⟨⟨Z989,Z5384,Z989,Z989⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z7046 u74 74) u105 105),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z3138,(R Z7566 u82 82),Z3138,Z3138⟩,Z4066⟩,⟨⟨Z1307,Z5658,Z1307,Z1307⟩,⟨(R u112 Z2273 112),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3359,(R (R Z7662 u21 21) u85 85),Z3359,Z3359⟩,Z4354⟩⟩,⟨⟨⟨Z291,Z4714,Z291,Z291⟩,⟨(R u32 Z1534 32),(R Z6760 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2737,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2737,Z2737⟩,⟨Z3651,(R Z7801 u105 105),Z3651,Z3651⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z5015,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨Z1834,Z6871,Z1834,Z1834⟩,⟨Z3018,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3018,Z3018⟩,Z3859⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5439,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u112 Z2067 112),(R (R Z7112 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3206,(R (R Z7592 u83 83) u98 98),Z3206,Z3206⟩,Z4126⟩,⟨⟨Z1362,Z5746,Z1362,Z1362⟩,⟨Z2319,(R (R Z7225 u74 74) u83 83),Z2319,Z2319⟩,⟨Z3432,(R (R Z7678 u21 21) u85 85),Z3432,Z3432⟩,Z4410⟩⟩,⟨⟨⟨Z354,Z4800,Z354,Z354⟩,⟨(R u32 Z1579 32),Z6792,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2785 u117 117),(R Z7354 u98 98),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3706⟩,⟨⟨Z692,Z5127,Z692,Z692⟩,⟨Z1896,(R (R (R Z6947 u21 21) u82 82) u85 85),Z1896,Z1896⟩,⟨Z3073,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3073,Z3073⟩,Z3881⟩,⟨⟨Z1173,Z5472,Z1173,Z1173⟩,⟨Z2189,Z7143,Z2189,Z2189⟩,⟨Z3255,(R Z7627 u83 83),Z3255,Z3255⟩,Z4262⟩,⟨⟨(R Z1409 u89 89),(R Z6221 u74 74),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2402 48),(R (R (R Z7241 u74 74) u89 89) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3491,(R (R Z7694 u89 89) u98 98),Z3491,Z3491⟩,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4490,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1418 32),(R (R Z6359 u82 82) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2471 48),(R (R Z7248 u74 74) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3500,(R Z7703 u89 89),Z3500,Z3500⟩⟩,⟨⟨Z378,Z4816,Z378,Z378⟩,⟨(R u96 (R u79 Z1604 79) 96),(R Z6797 u82 82),(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,⟨(R (R Z2810 u39 39) u51 51),(R Z7360 u98 98),(R (R Z2810 u39 39) u51 51),(R (R Z2810 u39 39) u51 51)⟩,Z3719⟩,⟨⟨Z705,Z5146,Z705,Z705⟩,⟨Z1925,(R (R (R Z6959 u21 21) u83 83) u85 85),Z1925,Z1925⟩,⟨Z3081,(R (R Z7519 u82 82) u89 89),Z3081,Z3081⟩,Z3974⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5498,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2203,Z7158,Z2203,Z2203⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4272⟩⟩,⟨⟨⟨Z184,Z4550,Z184,Z184⟩,⟨(R u96 Z1456 96),(R (R Z6541 u98 98) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2645,(R (R Z7274 u74 74) u105 105),Z2645,Z2645⟩,⟨Z3560,(R Z7738 u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u42 Z475 42),Z4943,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u96 Z1648 96),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2879,(R Z7410 u82 82),Z2879,Z2879⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5347,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z6989 u89 89),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z3109,(R (R Z7546 u82 82) u105 105),Z3109,Z3109⟩,Z4030⟩,⟨⟨(R u96 Z1238 96),Z5607,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2242,(R Z7183 u74 74),Z2242,Z2242⟩,⟨Z3325,(R (R (R Z7651 u21 21) u85 85) u98 98),Z3325,Z3325⟩,Z4322⟩⟩,⟨⟨⟨Z247,Z4674,Z247,Z247⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6736 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2677 u115 115),(R Z7311 u82 82),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3618,Z7773,Z3618,Z3618⟩⟩,⟨⟨Z586,Z4990,Z586,Z586⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R Z6841 u98 98) u105 105),(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,⟨Z2985,(R (R Z7433 u21 21) u85 85),Z2985,Z2985⟩,Z3828⟩,⟨⟨Z996,Z5411,Z996,Z996⟩,⟨Z2030,(R Z7061 u105 105),Z2030,Z2030⟩,⟨(R Z3157 u117 117),(R (R (R (R Z7571 u21 21) u83 83) u85 85) u105 105),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4078⟩,⟨⟨Z1317,Z5674,Z1317,Z1317⟩,⟨(R u112 Z2287 112),(R (R Z7210 u74 74) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3385,(R (R (R Z7667 u21 21) u85 85) u105 105),Z3385,Z3385⟩,Z4372⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4736,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1549 96),(R (R Z6767 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2754,(R (R Z7340 u21 21) u85 85),Z2754,Z2754⟩,⟨Z3663,(R Z7821 u105 105),Z3663,Z3663⟩⟩,⟨⟨Z638,Z5090,Z638,Z638⟩,⟨Z1854,(R (R Z6903 u74 74) u82 82),Z1854,Z1854⟩,⟨Z3028,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3028,Z3028⟩,Z3864⟩,⟨⟨Z1114,Z5445,Z1114,Z1114⟩,⟨(R u112 Z2076 112),(R (R Z7117 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3222,(R Z7602 u83 83),Z3222,Z3222⟩,Z4142⟩,⟨⟨Z1374,(R Z5977 u83 83),Z1374,Z1374⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R (R Z7230 u21 21) u74 74) u85 85),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3439,(R (R Z7683 u21 21) u85 85),Z3439,Z3439⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4502,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1425 32),(R (R (R Z6403 u21 21) u83 83) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2508 113),(R (R Z7254 u74 74) u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R (R Z7713 u89 89) u105 105),Z3506,Z3506⟩⟩,⟨⟨Z386,Z4839,Z386,Z386⟩,⟨(R u96 (R u79 Z1608 79) 96),(R Z6801 u82 82),(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7367,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3737⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z5163,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1943,(R Z6969 u83 83),Z1943,Z1943⟩,⟨Z3088,(R (R Z7523 u82 82) u98 98),Z3088,Z3088⟩,Z3988⟩,⟨⟨(R u32 Z1209 32),Z5512,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2209,Z7163,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4280⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4568,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1466,(R Z6641 u105 105),Z1466,Z1466⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7280 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3572,(R (R Z7750 u98 98) u105 105),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u15 15),Z4954,(R (R (R Z533 u3 3) u9 9) u15 15),(R (R (R Z533 u3 3) u9 9) u15 15)⟩,⟨(R u96 Z1654 96),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2891,(R Z7419 u83 83),Z2891,Z2891⟩,Z3774⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5354,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u103 Z2009 103),(R Z7017 u105 105),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z3125,(R (R Z7550 u82 82) u105 105),Z3125,Z3125⟩,Z4042⟩,⟨⟨(R u96 Z1245 96),Z5624,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3333,(R (R Z7655 u21 21) u85 85),Z3333,Z3333⟩,Z4332⟩⟩,⟨⟨⟨Z262,Z4690,Z262,Z262⟩,⟨(R u32 Z1521 32),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u49 Z2686 49),(R Z7318 u82 82),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3633,(R Z7780 u105 105),Z3633,Z3633⟩⟩,⟨⟨Z591,Z4996,Z591,Z591⟩,⟨(R (R Z1815 u67 67) u115 115),Z6850,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R Z2996 u106 106),(R Z7445 u98 98),(R Z2996 u106 106),(R Z2996 u106 106)⟩,Z3832⟩,⟨⟨Z1005,Z5422,Z1005,Z1005⟩,⟨(R u48 Z2047 48),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3182,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3182,Z3182⟩,Z4086⟩,⟨⟨Z1330,Z5701,Z1330,Z1330⟩,⟨Z2306,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2306,Z2306⟩,⟨Z3395,(R (R (R Z7671 u21 21) u85 85) u105 105),Z3395,Z3395⟩,Z4386⟩⟩,⟨⟨⟨Z303,Z4741,Z303,Z303⟩,⟨(R u96 Z1559 96),Z6773,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2774,(R Z7344 u89 89),Z2774,Z2774⟩,⟨Z3675,(R Z7832 u105 105),Z3675,Z3675⟩⟩,⟨⟨(R u79 Z647 79),Z5096,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1867 u98 98),(R (R Z6907 u74 74) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z3035,(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),Z3035,Z3035⟩,Z3872⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5455,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u42 Z2141 42),(R Z7125 u89 89),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3233,(R Z7609 u83 83),Z3233,Z3233⟩,Z4166⟩,⟨⟨Z1380,(R (R Z6053 u21 21) u85 85),Z1380,Z1380⟩,⟨(R u48 Z2352 48),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3452,(R (R Z7687 u21 21) u85 85),Z3452,Z3452⟩,Z4436⟩⟩⟩,⟨⟨⟨⟨Z141,Z4516,Z141,Z141⟩,⟨(R u32 Z1432 32),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u113 Z2519 113),(R Z7259 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3533,(R Z7720 u89 89),Z3533,Z3533⟩⟩,⟨⟨(R Z401 u80 80),Z4911,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u32 Z1633 32),(R (R Z6807 u83 83) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2862,(R Z7380 u105 105),Z2862,Z2862⟩,Z3758⟩,⟨⟨(R u79 Z767 79),Z5317,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1950,(R (R Z6974 u21 21) u85 85),Z1950,Z1950⟩,⟨Z3098,(R (R Z7527 u82 82) u98 98),Z3098,Z3098⟩,Z3998⟩,⟨⟨(R u32 Z1216 32),Z5583,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2224,(R (R Z7174 u74 74) u82 82),Z2224,Z2224⟩,⟨Z3317,(R (R (R Z7643 u21 21) u85 85) u98 98),Z3317,Z3317⟩,Z4298⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4582,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1485,(R Z6714 u74 74),Z1485,Z1485⟩,⟨Z2665,(R Z7284 u74 74),Z2665,Z2665⟩,⟨Z3594,(R Z7756 u98 98),Z3594,Z3594⟩⟩,⟨⟨Z542,Z4967,Z542,Z542⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6826 u21 21) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2930 113),(R (R Z7425 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3800⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5376,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u103 Z2016 103),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3134,(R Z7554 u82 82),Z3134,Z3134⟩,Z4060⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5653,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2259 48),(R Z7197 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3351,(R (R Z7659 u21 21) u85 85),Z3351,Z3351⟩,Z4348⟩⟩,⟨⟨⟨Z286,Z4702,Z286,Z286⟩,⟨(R u32 Z1531 32),(R (R Z6757 u74 74) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 Z2698 49),(R (R Z7325 u83 83) u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3644,Z7796,Z3644,Z3644⟩⟩,⟨⟨Z611,Z5006,Z611,Z611⟩,⟨Z1822,(R Z6865 u105 105),Z1822,Z1822⟩,⟨Z3005,Z7459,Z3005,Z3005⟩,Z3856⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5434,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u112 (R u103 Z2061 103) 112),(R (R Z7109 u21 21) u85 85),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z3193,(R (R Z7582 u83 83) u89 89),Z3193,Z3193⟩,Z4110⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5724,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2314,(R (R Z7222 u74 74) u83 83),Z2314,Z2314⟩,⟨Z3427,(R (R Z7675 u21 21) u85 85),Z3427,Z3427⟩,Z4404⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4790,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u32 Z1574 32),Z6785,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2781 u117 117),(R Z7351 u89 89),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3701⟩,⟨⟨(R u79 Z660 79),Z5118,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1891,(R Z6925 u105 105),Z1891,Z1891⟩,⟨(R Z3049 u115 115),(R (R (R Z7509 u21 21) u82 82) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3878⟩,⟨⟨Z1148,Z5464,Z1148,Z1148⟩,⟨(R u42 Z2156 42),(R Z7132 u98 98),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3248,(R (R Z7617 u83 83) u105 105),Z3248,Z3248⟩,Z4254⟩,⟨⟨Z1405,(R (R Z6193 u74 74) u98 98),Z1405,Z1405⟩,⟨(R u48 Z2362 48),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3458,(R (R Z7691 u89 89) u98 98),Z3458,Z3458⟩,Z4454⟩⟩⟩,⟨⟨⟨⟨Z161,Z4536,Z161,Z161⟩,⟨(R u96 Z1446 96),(R (R (R Z6467 u21 21) u85 85) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2550 113),(R Z7268 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3542,(R Z7730 u89 89),Z3542,Z3542⟩⟩,⟨⟨(R u65 Z443 65),Z4937,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1642 32),(R (R Z6811 u83 83) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2867,Z7397,Z2867,Z2867⟩,Z3762⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z5340,(R (R (R u79 Z775 79) u80 80) u111 111),(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1966,(R (R Z6978 u21 21) u85 85),Z1966,Z1966⟩,⟨Z3103,(R Z7536 u82 82),Z3103,Z3103⟩,Z4012⟩,⟨⟨(R u96 Z1229 96),Z5597,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2237 u105 105) u111 111),(R (R Z7178 u74 74) u98 98),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3321,(R (R (R Z7647 u21 21) u85 85) u98 98),Z3321,Z3321⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4606,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1502,(R Z6720 u89 89),Z1502,Z1502⟩,⟨Z2673,(R (R Z7295 u21 21) u85 85),Z2673,Z2673⟩,⟨Z3614,(R Z7761 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z557 79),Z4980,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u42 Z1723 42),(R Z6830 u89 89),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u42 Z2962 42),(R (R Z7429 u21 21) u85 85),(R u42 Z2962 42),(R u42 Z2962 42)⟩,Z3821⟩,⟨⟨Z990,Z5385,Z990,Z990⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7047 u74 74),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z3147,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3147,Z3147⟩,Z4070⟩,⟨⟨Z1309,Z5663,Z1309,Z1309⟩,⟨(R u112 Z2274 112),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3361,(R (R Z7663 u21 21) u85 85),Z3361,Z3361⟩,Z4358⟩⟩,⟨⟨⟨Z292,Z4718,Z292,Z292⟩,⟨(R u32 Z1535 32),(R Z6761 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2744,(R (R (R Z7333 u21 21) u85 85) u98 98),Z2744,Z2744⟩,⟨Z3654,Z7816,Z3654,Z3654⟩⟩,⟨⟨(R Z616 u80 80),Z5016,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1843,Z6872,Z1843,Z1843⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7491 u82 82) u83 83) u98 98),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3860⟩,⟨⟨(R Z1041 u82 82),Z5440,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u112 Z2070 112),(R (R Z7113 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3207 u110 110),(R (R Z7594 u83 83) u98 98),(R Z3207 u110 110),(R Z3207 u110 110)⟩,Z4128⟩,⟨⟨Z1363,Z5757,Z1363,Z1363⟩,⟨Z2341,(R (R Z7226 u74 74) u83 83),Z2341,Z2341⟩,⟨Z3433,(R (R Z7679 u21 21) u85 85),Z3433,Z3433⟩,Z4416⟩⟩,⟨⟨⟨Z365,Z4801,Z365,Z365⟩,⟨(R u32 Z1581 32),(R (R Z6793 u82 82) u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2787,(R (R Z7355 u98 98) u105 105),Z2787,Z2787⟩,Z3708⟩,⟨⟨Z693,Z5128,Z693,Z693⟩,⟨(R Z1897 u39 39),(R (R Z6948 u82 82) u89 89),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z3075,(R (R Z7513 u82 82) u89 89),Z3075,Z3075⟩,Z3882⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5475,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2191,(R Z7145 u105 105),Z2191,Z2191⟩,⟨(R Z3258 u111 111),(R Z7629 u83 83),(R Z3258 u111 111),(R Z3258 u111 111)⟩,Z4264⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R Z6225 u74 74),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2404 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3493,(R (R Z7695 u89 89) u98 98),Z3493,Z3493⟩,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4492,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1419 32),(R (R Z6373 u82 82) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2481 112),(R (R (R Z7250 u74 74) u98 98) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3501,(R (R Z7705 u89 89) u105 105),Z3501,Z3501⟩⟩,⟨⟨Z379,Z4817,Z379,Z379⟩,⟨(R u96 Z1605 96),(R Z6798 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u103 Z2821 103),Z7362,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3722⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z5147,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨Z1930,(R (R Z6960 u83 83) u89 89),Z1930,Z1930⟩,⟨Z3082,(R (R Z7520 u82 82) u89 89),Z3082,Z3082⟩,Z3976⟩,⟨⟨Z1201,Z5499,Z1201,Z1201⟩,⟨Z2204,Z7159,Z2204,Z2204⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4274⟩⟩,⟨⟨⟨Z185,Z4554,Z185,Z185⟩,⟨(R u96 Z1457 96),(R (R Z6543 u98 98) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2646,(R (R Z7275 u74 74) u105 105),Z2646,Z2646⟩,⟨Z3561,(R Z7739 u98 98),Z3561,Z3561⟩⟩,⟨⟨(R u42 Z478 42),Z4946,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u96 Z1649 96),(R (R (R Z6819 u21 21) u85 85) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2882,(R (R (R Z7411 u21 21) u83 83) u85 85),Z2882,Z2882⟩,Z3769⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5351,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2004 103),(R Z6990 u89 89),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3119,(R (R Z7547 u82 82) u105 105),Z3119,Z3119⟩,Z4032⟩,⟨⟨(R u96 Z1241 96),Z5611,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 (R u42 Z2243 42) 48),(R Z7185 u74 74),(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨Z3326,(R (R Z7652 u21 21) u85 85),Z3326,Z3326⟩,Z4324⟩⟩,⟨⟨⟨Z256,Z4678,Z256,Z256⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6748 u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2678 u115 115),(R (R Z7313 u82 82) u105 105),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3619,Z7774,Z3619,Z3619⟩⟩,⟨⟨Z587,Z4991,Z587,Z587⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6842 u98 98),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2993 u106 106),(R (R Z7434 u89 89) u98 98),(R Z2993 u106 106),(R Z2993 u106 106)⟩,Z3829⟩,⟨⟨Z997,Z5416,Z997,Z997⟩,⟨(R u48 Z2041 48),Z7066,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3158,(R (R (R Z7572 u21 21) u83 83) u85 85),Z3158,Z3158⟩,Z4080⟩,⟨⟨Z1324,Z5679,Z1324,Z1324⟩,⟨(R Z2292 u106 106),(R (R Z7211 u74 74) u82 82),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3392,(R (R (R Z7668 u21 21) u85 85) u105 105),Z3392,Z3392⟩,Z4374⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4737,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1556 96),(R Z6768 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2755 u50 50),(R (R Z7341 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3665,(R Z7824 u105 105),Z3665,Z3665⟩⟩,⟨⟨(R (R Z640 u9 9) u15 15),Z5091,(R (R Z640 u9 9) u15 15),(R (R Z640 u9 9) u15 15)⟩,⟨Z1863,(R (R Z6904 u74 74) u83 83),Z1863,Z1863⟩,⟨Z3029,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z3029,Z3029⟩,Z3866⟩,⟨⟨(R Z1119 u21 21),Z5449,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u42 Z2084 42),(R (R Z7118 u89 89) u98 98),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3223,(R Z7603 u83 83),Z3223,Z3223⟩,Z4146⟩,⟨⟨Z1375,Z5995,Z1375,Z1375⟩,⟨(R (R Z2346 u105 105) u110 110),(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3445,(R (R Z7684 u21 21) u85 85),Z3445,Z3445⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4506,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u32 Z1426 32),(R Z6425 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u113 Z2509 113),(R (R Z7255 u74 74) u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3510,(R (R Z7714 u89 89) u105 105),Z3510,Z3510⟩⟩,⟨⟨Z389,Z4840,Z389,Z389⟩,⟨(R u32 Z1628 32),(R Z6803 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2840,Z7368,Z2840,Z2840⟩,Z3739⟩,⟨⟨(R u79 Z761 79),Z5164,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨Z1945,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1945,Z1945⟩,⟨Z3092,(R (R (R Z7524 u82 82) u98 98) u105 105),Z3092,Z3092⟩,Z3990⟩,⟨⟨(R u32 Z1210 32),Z5522,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2212,Z7164,Z2212,Z2212⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4290⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4570,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1472,Z6665,Z1472,Z1472⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7281 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3575,(R (R Z7752 u98 98) u105 105),Z3575,Z3575⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4956,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R (R Z6823 u21 21) u85 85),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2892,(R Z7422 u83 83),Z2892,Z2892⟩,Z3793⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5357,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u103 Z2010 103),Z7029,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z3130 u57 57),(R (R Z7551 u82 82) u105 105),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4046⟩,⟨⟨(R u96 Z1247 96),Z5638,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 (R u42 Z2253 42) 48),(R (R Z7191 u74 74) u89 89),(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨Z3335,(R (R Z7656 u21 21) u85 85),Z3335,Z3335⟩,Z4334⟩⟩,⟨⟨⟨Z263,Z4694,Z263,Z263⟩,⟨(R u32 Z1522 32),(R (R Z6753 u74 74) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u49 Z2687 49),(R (R (R Z7320 u21 21) u83 83) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3639,Z7785,Z3639,Z3639⟩⟩,⟨⟨Z599,Z4997,Z599,Z599⟩,⟨Z1818,Z6857,Z1818,Z1818⟩,⟨(R Z2997 u106 106),(R Z7449 u98 98),(R Z2997 u106 106),(R Z2997 u106 106)⟩,Z3852⟩,⟨⟨Z1008,Z5431,Z1008,Z1008⟩,⟨(R u48 Z2048 48),(R Z7104 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3184,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3184,Z3184⟩,Z4098⟩,⟨⟨Z1333,Z5711,Z1333,Z1333⟩,⟨Z2308,(R (R (R Z7217 u74 74) u83 83) u98 98),Z2308,Z2308⟩,⟨Z3397,(R (R (R Z7672 u21 21) u85 85) u105 105),Z3397,Z3397⟩,Z4398⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u15 15) u39 39),Z4742,(R (R (R Z326 u3 3) u15 15) u39 39),(R (R (R Z326 u3 3) u15 15) u39 39)⟩,⟨(R u96 Z1560 96),Z6776,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2775,(R Z7345 u89 89),Z2775,Z2775⟩,⟨Z3677,Z7833,Z3677,Z3677⟩⟩,⟨⟨(R u79 Z648 79),Z5100,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1868 u98 98),(R Z6914 u74 74),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z3044,(R (R (R Z7506 u21 21) u82 82) u85 85),Z3044,Z3044⟩,Z3874⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5458,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u42 Z2144 42),(R Z7126 u89 89),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3234,(R Z7611 u83 83),Z3234,Z3234⟩,Z4174⟩,⟨⟨Z1383,(R (R Z6055 u21 21) u85 85),Z1383,Z1383⟩,⟨(R u48 (R u42 Z2359 42) 48),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨Z3454,(R (R Z7688 u89 89) u98 98),Z3454,Z3454⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨Z158,Z4518,Z158,Z158⟩,⟨(R u96 Z1440 96),(R (R Z6457 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2520 113),(R Z7262 u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3534,(R Z7721 u89 89),Z3534,Z3534⟩⟩,⟨⟨(R Z403 u80 80),Z4912,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u32 Z1634 32),(R (R Z6808 u83 83) u98 98),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2864,(R Z7381 u105 105),Z2864,Z2864⟩,Z3759⟩,⟨⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z5321,(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1953,(R (R (R Z6975 u21 21) u85 85) u105 105),Z1953,Z1953⟩,⟨Z3099,(R (R Z7528 u82 82) u98 98),Z3099,Z3099⟩,Z4002⟩,⟨⟨(R u32 Z1218 32),Z5587,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2225,(R (R Z7175 u74 74) u83 83),Z2225,Z2225⟩,⟨Z3318,(R (R (R Z7644 u21 21) u85 85) u98 98),Z3318,Z3318⟩,Z4302⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4586,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1488 u21 21),(R Z6717 u82 82),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2670,(R Z7287 u74 74),Z2670,Z2670⟩,⟨Z3595,(R Z7757 u98 98),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z544 79),Z4969,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6827 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2946,(R (R Z7426 u21 21) u85 85),Z2946,Z2946⟩,Z3806⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5377,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u103 Z2019 103),(R (R Z7042 u74 74) u89 89),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3135,(R Z7555 u82 82),Z3135,Z3135⟩,Z4062⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5654,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2260 48),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3352,(R (R (R Z7660 u21 21) u85 85) u105 105),Z3352,Z3352⟩,Z4350⟩⟩,⟨⟨⟨Z288,Z4706,Z288,Z288⟩,⟨(R u32 Z1532 32),(R Z6758 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2705 u21 21),(R Z7326 u83 83),(R Z2705 u21 21),(R Z2705 u21 21)⟩,⟨Z3647,(R Z7797 u105 105),Z3647,Z3647⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5011,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1828,(R Z6866 u105 105),Z1828,Z1828⟩,⟨Z3006,(R Z7471 u105 105),Z3006,Z3006⟩,Z3857⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5437,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u112 (R u103 Z2064 103) 112),(R (R Z7110 u21 21) u85 85),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨Z3202,(R (R (R Z7590 u83 83) u98 98) u105 105),Z3202,Z3202⟩,Z4114⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5738,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2315,(R (R Z7223 u74 74) u83 83),Z2315,Z2315⟩,⟨Z3428,(R (R Z7676 u21 21) u85 85),Z3428,Z3428⟩,Z4406⟩⟩,⟨⟨⟨(R u103 (R u79 Z346 79) 103),Z4793,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u32 Z1576 32),Z6787,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2782 u117 117),(R Z7352 u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3703⟩,⟨⟨(R Z669 u69 69),Z5121,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1893 u39 39),Z6930,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R Z3051 u115 115),(R (R (R Z7510 u21 21) u82 82) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3879⟩,⟨⟨Z1167,Z5467,Z1167,Z1167⟩,⟨(R u42 Z2158 42),(R Z7134 u98 98),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z3250,(R Z7620 u83 83),Z3250,Z3250⟩,Z4256⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R (R Z6205 u74 74) u105 105),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2363 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3488,(R (R Z7692 u89 89) u98 98),Z3488,Z3488⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4538,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1450 96),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2553 113),(R Z7269 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3553,(R Z7732 u89 89),Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4939,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u96 Z1643 96),(R Z6812 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2870,(R (R (R Z7399 u21 21) u82 82) u85 85),Z2870,Z2870⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5342,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z6979 u21 21) u85 85),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z3104,(R Z7537 u82 82),Z3104,Z3104⟩,Z4014⟩,⟨⟨(R u96 Z1232 96),Z5598,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2238 u105 105) u111 111),(R Z7179 u74 74),(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3322,(R (R (R Z7648 u21 21) u85 85) u98 98),Z3322,Z3322⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4610,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1508,Z6725,Z1508,Z1508⟩,⟨Z2674,(R (R Z7307 u82 82) u83 83),Z2674,Z2674⟩,⟨Z3615,(R Z7763 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R Z562 u67 67),Z4981,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6833 u89 89),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u42 Z2965 42),(R (R Z7430 u21 21) u85 85),(R u42 Z2965 42),(R u42 Z2965 42)⟩,Z3823⟩,⟨⟨Z992,Z5389,Z992,Z992⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z7050 u74 74),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z3152 u117 117),(R (R (R (R Z7568 u21 21) u83 83) u85 85) u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4072⟩,⟨⟨Z1312,Z5666,Z1312,Z1312⟩,⟨(R u112 Z2275 112),(R (R Z7206 u74 74) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3366,(R (R Z7664 u21 21) u85 85),Z3366,Z3366⟩,Z4362⟩⟩,⟨⟨⟨Z293,Z4722,Z293,Z293⟩,⟨(R u96 Z1546 96),(R Z6762 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2748,(R (R Z7334 u21 21) u85 85),Z2748,Z2748⟩,⟨Z3656,(R Z7818 u105 105),Z3656,Z3656⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z5020,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨Z1844,(R (R Z6889 u21 21) u85 85),Z1844,Z1844⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7494 u82 82) u83 83) u105 105),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3861⟩,⟨⟨Z1095,Z5441,Z1095,Z1095⟩,⟨(R u112 Z2071 112),(R (R Z7114 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3208 u110 110),(R (R Z7595 u83 83) u98 98),(R Z3208 u110 110),(R Z3208 u110 110)⟩,Z4130⟩,⟨⟨Z1369,Z5759,Z1369,Z1369⟩,⟨(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R (R Z2342 u105 105) u110 110) u111 111)⟩,⟨Z3434,(R (R Z7680 u21 21) u85 85),Z3434,Z3434⟩,Z4418⟩⟩,⟨⟨⟨Z366,Z4802,Z366,Z366⟩,⟨(R u96 Z1599 96),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2791,(R Z7356 u98 98),Z2791,Z2791⟩,Z3710⟩,⟨⟨Z694,Z5129,Z694,Z694⟩,⟨(R u103 Z1899 103),(R Z6954 u82 82),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z3077,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3077,Z3077⟩,Z3883⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5476,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2193,Z7149,Z2193,Z2193⟩,⟨(R Z3260 u111 111),(R Z7632 u83 83),(R Z3260 u111 111),(R Z3260 u111 111)⟩,Z4266⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R (R Z6303 u21 21) u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2407 48),(R (R Z7243 u74 74) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3495,(R (R Z7698 u89 89) u105 105),Z3495,Z3495⟩,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4494,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1420 32),(R Z6393 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112),(R (R Z7252 u74 74) u98 98),(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112)⟩,⟨Z3503,(R Z7710 u89 89),Z3503,Z3503⟩⟩,⟨⟨Z380,Z4826,Z380,Z380⟩,⟨(R u96 (R u79 Z1606 79) 96),(R (R Z6799 u82 82) u105 105),(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,⟨(R u103 Z2823 103),(R Z7363 u105 105),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3733⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z5156,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨Z1931,(R (R Z6961 u83 83) u98 98),Z1931,Z1931⟩,⟨Z3086,(R (R Z7521 u82 82) u89 89),Z3086,Z3086⟩,Z3978⟩,⟨⟨(R u32 Z1203 32),Z5502,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2205,Z7160,Z2205,Z2205⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4276⟩⟩,⟨⟨⟨Z186,Z4556,Z186,Z186⟩,⟨(R u96 Z1458 96),(R Z6557 u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2647,(R Z7278 u74 74),Z2647,Z2647⟩,⟨Z3564,(R (R Z7748 u98 98) u105 105),Z3564,Z3564⟩⟩,⟨⟨Z512,Z4951,Z512,Z512⟩,⟨(R u96 Z1651 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2887,(R Z7415 u83 83),Z2887,Z2887⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5352,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2006 103),(R Z6999 u98 98),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z3120,(R (R Z7548 u82 82) u105 105),Z3120,Z3120⟩,Z4034⟩,⟨⟨(R u96 Z1242 96),Z5616,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2247 48),(R Z7186 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3327,(R (R (R Z7653 u21 21) u85 85) u105 105),Z3327,Z3327⟩,Z4326⟩⟩,⟨⟨⟨Z257,Z4682,Z257,Z257⟩,⟨Z1519,(R (R Z6750 u74 74) u82 82),Z1519,Z1519⟩,⟨(R Z2679 u115 115),(R Z7314 u82 82),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3620,(R Z7776 u105 105),Z3620,Z3620⟩⟩,⟨⟨Z588,Z4992,Z588,Z588⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),(R Z6843 u98 98),(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,⟨Z2994,(R Z7435 u89 89),Z2994,Z2994⟩,Z3830⟩,⟨⟨Z998,Z5418,Z998,Z998⟩,⟨(R u48 Z2044 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3180,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3180,Z3180⟩,Z4082⟩,⟨⟨Z1327,Z5693,Z1327,Z1327⟩,⟨Z2295,(R (R Z7212 u74 74) u82 82),Z2295,Z2295⟩,⟨Z3393,(R (R (R Z7669 u21 21) u85 85) u105 105),Z3393,Z3393⟩,Z4378⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4738,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1557 96),(R Z6769 u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2757 u50 50),(R (R Z7342 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3670,(R Z7827 u105 105),Z3670,Z3670⟩⟩,⟨⟨(R Z643 u9 9),Z5092,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1864,(R (R (R Z6905 u21 21) u74 74) u85 85),Z1864,Z1864⟩,⟨Z3031,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3031,Z3031⟩,Z3868⟩,⟨⟨Z1137,Z5453,Z1137,Z1137⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7121 u89 89) u105 105),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3225,(R (R Z7605 u83 83) u105 105),Z3225,Z3225⟩,Z4150⟩,⟨⟨Z1376,Z6005,Z1376,Z1376⟩,⟨(R u48 (R u42 Z2349 42) 48),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨Z3446,(R (R Z7685 u21 21) u85 85),Z3446,Z3446⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4510,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1430 32),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2510 113),(R (R Z7256 u74 74) u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3515,(R (R Z7715 u89 89) u105 105),Z3515,Z3515⟩⟩,⟨⟨Z391,Z4862,Z391,Z391⟩,⟨(R u32 Z1629 32),(R Z6804 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2841,Z7375,Z2841,Z2841⟩,Z3741⟩,⟨⟨(R u79 Z762 79),Z5314,(R u79 Z762 79),(R u79 Z762 79)⟩,⟨Z1946,(R (R (R Z6972 u21 21) u85 85) u98 98),Z1946,Z1946⟩,⟨Z3093,(R (R Z7525 u82 82) u98 98),Z3093,Z3093⟩,Z3994⟩,⟨⟨(R u32 Z1212 32),Z5550,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2214,Z7167,Z2214,Z2214⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4292⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4574,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1473,Z6675,Z1473,Z1473⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7282 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3589,(R Z7754 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u15 15),Z4957,(R (R (R Z538 u3 3) u9 9) u15 15),(R (R (R Z538 u3 3) u9 9) u15 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6824 u21 21) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2921 113),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3794⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5363,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u103 Z2013 103),Z7032,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z3131 u57 57),(R Z7552 u82 82),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4050⟩,⟨⟨Z1250,Z5642,Z1250,Z1250⟩,⟨(R u48 (R u42 Z2254 42) 48),(R (R Z7192 u74 74) u98 98),(R u48 (R u42 Z2254 42) 48),(R u48 (R u42 Z2254 42) 48)⟩,⟨Z3337,(R (R Z7657 u21 21) u85 85),Z3337,Z3337⟩,Z4336⟩⟩,⟨⟨⟨Z267,Z4696,Z267,Z267⟩,⟨(R u32 Z1523 32),(R (R Z6754 u74 74) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u49 Z2692 49),(R (R Z7321 u83 83) u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3641,Z7794,Z3641,Z3641⟩⟩,⟨⟨Z600,Z5001,Z600,Z600⟩,⟨Z1819,(R Z6863 u105 105),Z1819,Z1819⟩,⟨(R Z2998 u106 106),(R Z7450 u98 98),(R Z2998 u106 106),(R Z2998 u106 106)⟩,Z3854⟩,⟨⟨Z1014,Z5432,Z1014,Z1014⟩,⟨(R u48 Z2050 48),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3189,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3189,Z3189⟩,Z4102⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5716,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2312,(R (R (R Z7220 u74 74) u83 83) u105 105),Z2312,Z2312⟩,⟨Z3399,(R (R Z7673 u21 21) u85 85),Z3399,Z3399⟩,Z4400⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4786,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 Z1561 96),Z6777,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2776,(R (R Z7346 u89 89) u105 105),Z2776,Z2776⟩,Z3679⟩,⟨⟨Z651,Z5101,Z651,Z651⟩,⟨Z1871,(R Z6915 u74 74),Z1871,Z1871⟩,⟨(R Z3046 u115 115),(R (R (R Z7507 u21 21) u82 82) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3875⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5460,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u42 Z2145 42),(R (R Z7130 u98 98) u105 105),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3235,(R (R Z7615 u83 83) u105 105),Z3235,Z3235⟩,Z4178⟩,⟨⟨Z1385,(R (R (R Z6185 u21 21) u74 74) u85 85),Z1385,Z1385⟩,⟨(R u48 (R u42 Z2360 42) 48),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨Z3455,(R (R Z7689 u89 89) u98 98),Z3455,Z3455⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨Z159,Z4530,Z159,Z159⟩,⟨(R u96 Z1444 96),(R (R Z6459 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z7263 u74 74),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3536,(R Z7723 u89 89),Z3536,Z3536⟩⟩,⟨⟨(R Z404 u80 80),Z4915,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u32 Z1636 32),(R Z6809 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2865,Z7386,Z2865,Z2865⟩,Z3760⟩,⟨⟨(R (R (R u79 Z773 79) u80 80) u111 111),Z5326,(R (R (R u79 Z773 79) u80 80) u111 111),(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨Z1954,(R (R Z6976 u21 21) u85 85),Z1954,Z1954⟩,⟨Z3100,(R (R Z7532 u82 82) u105 105),Z3100,Z3100⟩,Z4006⟩,⟨⟨(R u32 Z1219 32),Z5588,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2235,(R (R (R Z7176 u21 21) u74 74) u85 85),Z2235,Z2235⟩,⟨Z3319,(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),Z3319,Z3319⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4598,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1489,(R Z6718 u83 83),Z1489,Z1489⟩,⟨Z2671,(R Z7290 u74 74),Z2671,Z2671⟩,⟨Z3596,(R Z7759 u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z545 79),Z4970,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6828 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u42 Z2958 42),(R (R (R Z7427 u21 21) u85 85) u105 105),(R u42 Z2958 42),(R u42 Z2958 42)⟩,Z3810⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5381,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u103 Z2022 103),(R (R Z7043 u74 74) u98 98),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3137,(R Z7558 u82 82),Z3137,Z3137⟩,Z4064⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5657,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2261 48),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3357,(R (R Z7661 u21 21) u85 85),Z3357,Z3357⟩,Z4352⟩⟩,⟨⟨⟨Z289,Z4710,Z289,Z289⟩,⟨(R u32 Z1533 32),(R Z6759 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2734,(R Z7330 u83 83),Z2734,Z2734⟩,⟨Z3649,(R Z7800 u105 105),Z3649,Z3649⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z5012,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1830,Z6869,Z1830,Z1830⟩,⟨Z3009,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z3009,Z3009⟩,Z3858⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5438,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u112 (R u103 Z2065 103) 112),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R Z3205 u110 110),(R (R Z7591 u83 83) u98 98),(R Z3205 u110 110),(R Z3205 u110 110)⟩,Z4118⟩,⟨⟨Z1360,Z5742,Z1360,Z1360⟩,⟨Z2318,(R (R Z7224 u74 74) u83 83),Z2318,Z2318⟩,⟨Z3430,(R (R Z7677 u21 21) u85 85),Z3430,Z3430⟩,Z4408⟩⟩,⟨⟨⟨Z353,Z4798,Z353,Z353⟩,⟨(R u32 Z1577 32),Z6791,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2783 u117 117),(R Z7353 u98 98),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3704⟩,⟨⟨Z676,Z5126,Z676,Z676⟩,⟨(R Z1894 u39 39),(R (R Z6934 u21 21) u85 85),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z3052,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3052,Z3052⟩,Z3880⟩,⟨⟨(R Z1172 u21 21),Z5468,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u42 Z2162 42),(R Z7138 u105 105),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3252,(R Z7621 u83 83),Z3252,Z3252⟩,Z4258⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z6207 u74 74) u105 105),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2364 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3489,(R (R Z7693 u89 89) u98 98),Z3489,Z3489⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4542,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1451 96),(R (R Z6484 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2574 u82 82) u98 98),(R (R Z7272 u74 74) u105 105),(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,⟨Z3555,(R (R Z7734 u98 98) u105 105),Z3555,Z3555⟩⟩,⟨⟨Z471,Z4940,Z471,Z471⟩,⟨(R u96 Z1644 96),(R Z6813 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2872,(R Z7403 u82 82),Z2872,Z2872⟩,Z3764⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5343,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z6980 u21 21) u85 85),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z3105,(R (R Z7539 u82 82) u105 105),Z3105,Z3105⟩,Z4026⟩,⟨⟨(R u96 Z1235 96),Z5602,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2240 u111 111),(R (R Z7181 u74 74) u105 105),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3323,(R (R (R Z7649 u21 21) u85 85) u98 98),Z3323,Z3323⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4614,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6726,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2675 u115 115),(R (R (R Z7308 u21 21) u82 82) u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3616,(R Z7768 u98 98),Z3616,Z3616⟩⟩,⟨⟨Z565,Z4982,Z565,Z565⟩,⟨Z1765,(R Z6836 u89 89),Z1765,Z1765⟩,⟨Z2973,(R (R Z7431 u21 21) u85 85),Z2973,Z2973⟩,Z3826⟩,⟨⟨Z993,Z5403,Z993,Z993⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z7056 u21 21) u85 85),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R Z3153 u117 117),(R (R (R Z7569 u21 21) u83 83) u85 85),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4074⟩,⟨⟨Z1315,Z5667,Z1315,Z1315⟩,⟨(R u112 Z2285 112),(R (R (R Z7208 u74 74) u82 82) u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3375,(R (R Z7665 u21 21) u85 85),Z3375,Z3375⟩,Z4366⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4726,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1547 96),(R Z6765 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2749,(R (R (R Z7336 u21 21) u85 85) u105 105),Z2749,Z2749⟩,⟨Z3660,(R Z7819 u105 105),Z3660,Z3660⟩⟩,⟨⟨Z618,Z5028,Z618,Z618⟩,⟨Z1852,(R Z6901 u74 74),Z1852,Z1852⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7498 u82 82) u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3862⟩,⟨⟨Z1107,Z5442,Z1107,Z1107⟩,⟨(R u112 Z2073 112),(R (R Z7115 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3210 u110 110),(R Z7597 u83 83),(R Z3210 u110 110),(R Z3210 u110 110)⟩,Z4136⟩,⟨⟨Z1371,Z5955,Z1371,Z1371⟩,⟨(R (R (R Z2343 u105 105) u110 110) u111 111),(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),(R (R (R Z2343 u105 105) u110 110) u111 111),(R (R (R Z2343 u105 105) u110 110) u111 111)⟩,⟨Z3436,(R (R Z7681 u21 21) u85 85),Z3436,Z3436⟩,Z4422⟩⟩,⟨⟨⟨Z374,Z4803,Z374,Z374⟩,⟨(R u96 (R u79 Z1601 79) 96),(R (R Z6795 u82 82) u89 89),(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,⟨Z2796,(R Z7358 u98 98),Z2796,Z2796⟩,Z3716⟩,⟨⟨Z695,Z5137,Z695,Z695⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6956 u82 82),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3078,(R (R Z7516 u82 82) u89 89),Z3078,Z3078⟩,Z3885⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5480,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2200,(R Z7152 u105 105),Z2200,Z2200⟩,⟨(R Z3261 u111 111),(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),(R Z3261 u111 111),(R Z3261 u111 111)⟩,Z4268⟩,⟨⟨Z1413,(R (R (R Z6355 u21 21) u82 82) u85 85),Z1413,Z1413⟩,⟨(R u48 Z2464 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3496,(R Z7699 u89 89),Z3496,Z3496⟩,Z4476⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27260 ok27260)
