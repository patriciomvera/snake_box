import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s21996 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8043708244528061857822) (lf 90119) (lf 90119)) (node (lf 3959840795) (lf 1157562559563251828) (lf 3959840795) (lf 3959840795)) (node (lf 6376087639) (lf 3355656212) (lf 6376087639) (lf 6376087639)) (node (lf 3326235) (lf 1126015363751673938) (lf 3326235) (lf 3326235))) (node (node (lf 114361021759633) (lf 9298086856935755857978) (lf 114361021759633) (lf 114361021759633)) (node (lf 178125984563269) (lf 108856349179912) (lf 178125984563269) (lf 178125984563269)) (node (lf 16846250187) (lf 9224119716864478986262) (lf 16846250187) (lf 16846250187)) (lf 3539285)) (node (node (lf 52228882915351) (lf 10805379080) (lf 52228882915351) (lf 52228882915351)) (node (lf 122609439694991) (lf 91262015455244) (lf 122609439694991) (lf 122609439694991)) (node (lf 69827109511255) (lf 1126029657402867738) (lf 69827109511255) (lf 69827109511255)) (lf 9371648630159615164432)) (node (node (lf 3288719377) (lf 135250735710234) (lf 3288719377) (lf 3288719377)) (node (lf 135804653068499) (lf 675618013994729486) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445872513899808129212) (lf 129749620686898) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 8043555121041219354652))) (node (node (node (lf 40133852274697) (lf 9297996775047603634216) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107765) (lf 747675606019325960) (lf 8389107765) (lf 8389107765)) (node (lf 17114587343) (lf 4563812372) (lf 17114587343) (lf 17114587343)) (lf 3260715)) (node (node (lf 47832446984199) (lf 9150503904843137646664) (lf 47832446984199) (lf 47832446984199)) (node (lf 44535120453701) (lf 108858631045128) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135039063399416012) (lf 8707754997987748134934) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3506535)) (node (node (lf 270353) (lf 137449758998540) (lf 270353) (lf 270353)) (node (lf 14027448465) (lf 4563812364) (lf 14027448465) (lf 14027448465)) (node (lf 140204310192311) (lf 7453376409769309945894) (lf 140204310192311) (lf 140204310192311)) (lf 9371765723749927010320)) (node (node (lf 93091568025198314593337364) (lf 141300532297778) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901657) (lf 747675608032788494) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 1107996566926999620) (lf 2105597) (lf 2105597)) (lf 8043618171436002656284))) (node (node (node (lf 42333143965709) (lf 9372026947921477763116) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523341871) (lf 6979485704) (lf 8523341871) (lf 8523341871)) (node (lf 1810649) (lf 1062958370958917652) (lf 1810649) (lf 1810649)) (lf 3375425)) (node (node (lf 101165808427158) (lf 9372081013107238862932) (lf 101165808427158) (lf 101165808427158)) (node (lf 1486230763086635018) (lf 129749620686856) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 139653681889454) (lf 91266444738586) (lf 139653681889454) (lf 139653681889454)) (lf 3408249)) (node (node (lf 100617059377319) (lf 10805084180) (lf 100617059377319) (lf 100617059377319)) (node (lf 1744981) (lf 1107994367903711244) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 9076743931454231822374) (lf 69827377979483) (lf 69827377979483)) (lf 7822131139562495524888)) (node (node (lf 135802505322663) (lf 141304022384708) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 1107963581577969678) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 909835983359918150) (lf 3547567) (lf 3547567)) (lf 9372080982320913285148))) (node (node (node (lf 95668115996815) (lf 9150422830154240180278) (lf 95668115996815) (lf 95668115996815)) (node (lf 96718788214909369626001440) (lf 3355656200) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 974887) (lf 1099008059235991572) (lf 974887) (lf 974887)) (lf 3244363)) (node (node (lf 10404369013426366930954) (lf 141303753916449) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 44535388872717) (lf 1744994316) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867061) (lf 909835981346619418) (lf 68727597867061) (lf 68727597867061)) (lf 3506557)) (node (node (lf 7315267629) (lf 1125988427595989014) (lf 7315267629) (lf 7315267629)) (node (lf 134155184283858) (lf 1126029657402867724) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372076526007534436538) (lf 909835981346619442) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 6420178592157042720796)) (node (node (lf 16711622839) (lf 1157560357721391178) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 9076707889463073259534) (lf 6241869909) (lf 6241869909)) (node (lf 3522833) (lf 9224471024023693590598) (lf 3522833) (lf 3522833)) (lf 8855256897381701435422)))) (node (node (node (node (lf 2617319431) (lf 8043744273325080887326) (lf 2617319431) (lf 2617319431)) (node (lf 12752224443) (lf 82464848576520) (lf 12752224443) (lf 12752224443)) (node (lf 8523604055) (lf 6979534868) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 1108015258624950376) (lf 3473693) (lf 3473693))) (node (node (lf 46732801187861) (lf 9371909862027747311674) (lf 46732801187861) (lf 46732801187861)) (node (lf 5839069255) (lf 134148203626504) (lf 5839069255) (lf 5839069255)) (node (lf 62129722466349) (lf 945838390623223830) (lf 62129722466349) (lf 62129722466349)) (lf 3359067)) (node (node (lf 86441664369572614550798358) (lf 17247141900) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13893165199) (lf 111055640674316) (lf 13893165199) (lf 13893165199)) (node (lf 8523800663) (lf 945847186716246054) (lf 8523800663) (lf 8523800663)) (lf 9150296708473952649232)) (node (node (lf 7583703057) (lf 91270270042150) (lf 7583703057) (lf 7583703057)) (node (lf 135804116164759) (lf 675618016410648590) (lf 135804116164759) (lf 135804116164759)) (node (lf 14093889002893577470014) (lf 1108015258624950322) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 8043564128240474112028))) (node (node (node (lf 9740205152083657170950) (lf 9371927866530652176424) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16980091067) (lf 909805195020582920) (lf 16980091067) (lf 16980091067)) (node (lf 778329) (lf 6979731476) (lf 778329) (lf 778329)) (lf 3457327)) (node (node (lf 118209782210711) (lf 9372026963314640552008) (lf 118209782210711) (lf 118209782210711)) (node (lf 57729259986953) (lf 1126008766681628680) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399170220) (lf 909809595080851478) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3342701)) (node (node (lf 1319057) (lf 141296773840910) (lf 1319057) (lf 1319057)) (node (lf 1728595) (lf 6979731468) (lf 1728595) (lf 1728595)) (node (lf 1144050661371592886) (lf 9002902911963730853926) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9150422809263519252496)) (node (node (lf 31339772796967) (lf 141303619682354) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 747675610448707598) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 1098993765584617540) (lf 3187075) (lf 3187075)) (lf 9371783744745506291740))) (node (node (node (lf 9887797121270329483274) (lf 8855274920576303972398) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819292319) (lf 82465117093896) (lf 12819292319) (lf 12819292319)) (node (lf 1777873) (lf 945866977925742612) (lf 1777873) (lf 1777873)) (lf 3506497)) (node (node (lf 118759605141657) (lf 9150666044325327929434) (lf 118759605141657) (lf 118759605141657)) (node (lf 129207314784459) (lf 1126035154961088520) (lf 129207314784459) (lf 129207314784459)) (node (lf 111225898279994892218925104) (lf 4563812378) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539321)) (node (node (lf 1384489) (lf 10805379092) (lf 1384489) (lf 1384489)) (node (lf 64327135158293) (lf 1062960569982205964) (lf 64327135158293) (lf 64327135158293)) (node (lf 1702429936701104186) (lf 1107976775717945382) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 7527046284777389129752)) (node (node (lf 1107989974287310998) (lf 108862456528966) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 67626072694811) (lf 78072305451022) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326217) (lf 9224281872839343685702) (lf 3326217) (lf 3326217)) (lf 6641611579735509680158))) (node (node (node (lf 113261375897743) (lf 7896125297933001785398) (lf 113261375897743) (lf 113261375897743)) (node (lf 2105535) (lf 115454224056328) (lf 2105535) (lf 2105535)) (node (lf 7584161865) (lf 82467935698966) (lf 7584161865) (lf 7584161865)) (lf 3359055)) (node (node (lf 51129237069845) (lf 17247076360) (lf 51129237069845) (lf 51129237069845)) (node (lf 129756332400842) (lf 111055640625164) (lf 129756332400842) (lf 129756332400842)) (node (lf 1675407238955171892) (lf 1107994367903711258) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3408255)) (node (node (lf 15906349229) (lf 17247387674) (lf 15906349229) (lf 15906349229)) (node (lf 48934106587159) (lf 78067070566414) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732019261) (lf 1098987168514752562) (lf 68727732019261) (lf 68727732019261)) (lf 7600770212876601507868)) (node (node (lf 12416524441) (lf 1157560358258262098) (lf 12416524441) (lf 12416524441)) (node (lf 8389369941) (lf 9002956941965119864846) (lf 8389369941) (lf 8389369941)) (node (lf 3326229) (lf 9002956974950468698186) (lf 3326229) (lf 3326229)) (lf 7600896314765679738910)))) (node (node (node (node (lf 4764852231) (lf 9371927861033094037534) (lf 4764852231) (lf 4764852231)) (node (lf 16778756283) (lf 111055640559624) (lf 16778756283) (lf 16778756283)) (node (lf 105785658223678075989245982) (lf 91262820859924) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3408159)) (node (node (lf 1237015) (lf 9371927876426256826426) (lf 1237015) (lf 1237015)) (node (lf 5839052807) (lf 115454224400392) (lf 5839052807) (lf 5839052807)) (node (lf 1639378441399271468) (lf 909809593067536406) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3342687)) (node (node (lf 999887088878010510) (lf 10804936716) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 5436465169) (lf 91264028819468) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672243) (lf 891803990382641190) (lf 140204444672243) (lf 140204444672243)) (lf 7527046280379342618640)) (node (node (lf 11879653521) (lf 945847192018108454) (lf 11879653521) (lf 11879653521)) (node (lf 8191327264458147414166) (lf 747675606019424270) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114816759) (lf 108858631045188) (lf 17114816759) (lf 17114816759)) (lf 6863008536317934354460))) (node (node (node (lf 5033271307) (lf 8043618180232095678508) (lf 5033271307) (lf 5033271307)) (node (lf 9298010295745849426076) (lf 1107963581577674760) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1056857) (lf 111055641018388) (lf 1056857) (lf 1056857)) (lf 3195187)) (node (node (lf 963870386419859607) (lf 9150666036628746534988) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 57729259970569) (lf 1098989367538040840) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114685647) (lf 9224317875248083648534) (lf 17114685647) (lf 17114685647)) (lf 3482023)) (node (node (lf 1482925) (lf 1157536164438687758) (lf 1482925) (lf 1482925)) (node (lf 185823505596499) (lf 108856349327372) (lf 185823505596499) (lf 185823505596499)) (node (lf 113643749955258445145505848) (lf 909818391173873702) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9371864802941729341456)) (node (node (lf 65425170161715) (lf 141304022384690) (lf 65425170161715) (lf 65425170161715)) (node (lf 16711885001) (lf 9224119712466432475150) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 135247849914436) (lf 3293443) (lf 3293443)) (lf 8043708243428550230044))) (node (node (node (lf 25839664226311) (lf 9372080992216517935150) (lf 25839664226311) (lf 25839664226311)) (node (lf 516153) (lf 891795194289242120) (lf 516153) (lf 516153)) (node (lf 1712289) (lf 1126010965704917012) (lf 1712289) (lf 1712289)) (lf 3227973)) (node (node (lf 50029725442059) (lf 9372063002007264231514) (lf 50029725442059) (lf 50029725442059)) (node (lf 128657491853515) (lf 747675606019325964) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846332147) (lf 108856349327386) (lf 16846332147) (lf 16846332147)) (lf 3277179)) (node (node (lf 101166882300070) (lf 88520752578582) (lf 101166882300070) (lf 101166882300070)) (node (lf 102762974726248130400632852) (lf 1098993765584617484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204713140459) (lf 108856349327410) (lf 140204713140459) (lf 140204713140459)) (lf 7527109335172172431384)) (node (node (lf 3825639449) (lf 1098987171535028294) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 7453376396575170412558) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 9224317901636362715206) (lf 3326221) (lf 3326221)) (lf 6862999530218191224862))) (node (node (node (lf 44531361882121) (lf 9372062982216054931510) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515681) (lf 91264028819464) (lf 1515681) (lf 1515681)) (node (lf 66528037642313) (lf 747680006079299606) (lf 66528037642313) (lf 66528037642313)) (lf 3195219)) (node (node (lf 85837127663781805736280076) (lf 88520752545800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1695823) (lf 134148203380748) (lf 1695823) (lf 1695823)) (node (lf 139104933028021) (lf 1062960569982205978) (lf 139104933028021) (lf 139104933028021)) (lf 6346364587667236257808)) (node (node (lf 3154436111) (lf 111061479538714) (lf 3154436111) (lf 3154436111)) (node (lf 47834326425623) (lf 909805195020632078) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658288700) (lf 111057654333490) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8855148809891132719132)) (node (node (lf 4094124083) (lf 135250735710312) (lf 4094124083) (lf 4094124083)) (node (lf 8389369885) (lf 1107963581578412046) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 1126010965705162826) (lf 3408153) (lf 3408153)) (lf 8855274911780210950174)))) (node (node (node (node (lf 13745036271623) (lf 9298275992726942973982) (lf 13745036271623) (lf 13745036271623)) (node (lf 4094124061) (lf 137447140851720) (lf 4094124061) (lf 4094124061)) (node (lf 14967070879) (lf 945847186716147732) (lf 14967070879) (lf 14967070879)) (lf 3424553)) (node (node (lf 47832447000599) (lf 9298276008120105762874) (lf 47832447000599) (lf 47832447000599)) (node (lf 13826064583) (lf 135247849619464) (lf 13826064583) (lf 13826064583)) (node (lf 139104396091597) (lf 1125982378402545686) (lf 139104396091597) (lf 139104396091597)) (lf 3473761)) (node (node (lf 1318945) (lf 10805379084) (lf 1318945) (lf 1318945)) (node (lf 7583965201) (lf 91266444738572) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 1062940778772856870) (lf 136905775308983) (lf 136905775308983)) (lf 9371720687753653223440)) (node (node (lf 168229171806259) (lf 1125991177113255974) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973401625) (lf 945833992576516110) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 1126008766681628740) (lf 1056893) (lf 1056893)) (lf 7527109337371195686940))) (node (node (node (lf 221195) (lf 8043699245025388494892) (lf 221195) (lf 221195)) (node (lf 8523341883) (lf 3355607048) (lf 8523341883) (lf 8523341883)) (node (lf 1827033) (lf 135247849619476) (lf 1827033) (lf 1827033)) (lf 3326259)) (node (node (lf 48929945329673) (lf 9298140911126400680014) (lf 48929945329673) (lf 48929945329673)) (node (lf 14497161414) (lf 1062964968028782600) (lf 14497161414) (lf 14497161414)) (node (lf 139654084772046) (lf 91264028819482) (lf 139654084772046) (lf 139654084772046)) (lf 3309941)) (node (node (lf 3691372583) (lf 1098966829294845966) (lf 3691372583) (lf 3691372583)) (node (lf 119861130461395) (lf 137447141310476) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445854497302812229816) (lf 9224281855247157641254) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 5829873772398985314328)) (node (node (lf 93694038668630720082395158) (lf 17247830084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 945833992576712718) (lf 51133398278219) (lf 51133398278219)) (node (lf 3416479) (lf 1108019656671526980) (lf 3416479) (lf 3416479)) (lf 9150566931048665137180))) (node (node (node (lf 43433863667727) (lf 7527172400960118521908) (lf 43433863667727) (lf 43433863667727)) (node (lf 499761) (lf 1062931982679457800) (lf 499761) (lf 499761)) (node (lf 974953) (lf 129749620686868) (lf 974953) (lf 974953)) (lf 3162439)) (node (node (lf 50031738740763) (lf 9372081032898448162936) (lf 50031738740763) (lf 50031738740763)) (node (lf 59928551710789) (lf 945833992576417804) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315731) (lf 129749620391962) (lf 16846315731) (lf 16846315731)) (lf 3391869)) (node (node (lf 163831125213194) (lf 891801246972297238) (lf 163831125213194) (lf 163831125213194)) (node (lf 1098999269854716114) (lf 134148204068876) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372081034555501134010) (lf 129749620391986) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 9372026936926361485336)) (node (node (lf 8120639513) (lf 1157562556476244038) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967399051474) (lf 9076689875064563744782) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3408145) (lf 1126008766681907270) (lf 3408145) (lf 3408145)) (lf 8855247890182446678046))) (node (node (node (lf 82209907429036952849055752) (lf 9371846811632964010042) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105505) (lf 91266444738568) (lf 2105505) (lf 2105505)) (node (lf 16846266603) (lf 747680008495218710) (lf 16846266603) (lf 16846266603)) (lf 3342675)) (node (node (lf 120958896832669) (lf 108856349040648) (lf 120958896832669) (lf 120958896832669)) (node (lf 14027448519) (lf 82467935666188) (lf 14027448519) (lf 14027448519)) (node (lf 1135043461982863540) (lf 1062964968028782618) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 6346382602065745772560)) (node (node (lf 12819226791) (lf 10805379098) (lf 12819226791) (lf 12819226791)) (node (lf 135804250415315) (lf 1125977980355641358) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067180221) (lf 115455700910130) (lf 139105067180221) (lf 139105067180221)) (lf 6862945485923151052828)) (node (node (lf 4228341811) (lf 1157560360003092588) (lf 4228341811) (lf 4228341811)) (node (lf 14832804045) (lf 747680004065902612) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 9224471026222716846154) (lf 3522841) (lf 3522841)) (lf 8043681222930297585694))))) (node (node (node (node (node (lf 17314168838) (lf 9150512888952648220702) (lf 17314168838) (lf 17314168838)) (node (lf 8254873651) (lf 1157562559697469558) (lf 8254873651) (lf 8254873651)) (node (lf 6376087631) (lf 4563615764) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 9003074072938827055186) (lf 3375389) (lf 3375389))) (node (node (lf 29139004497941) (lf 9371873833230728282170) (lf 29139004497941) (lf 29139004497941)) (node (lf 178126521434181) (lf 111055640870920) (lf 178126521434181) (lf 178126521434181)) (node (lf 1941613) (lf 82467935895574) (lf 1941613) (lf 1941613)) (lf 3359063)) (node (node (lf 34636696870927) (lf 17247830024) (lf 34636696870927) (lf 34636696870927)) (node (lf 13893197967) (lf 3355656204) (lf 13893197967) (lf 13893197967)) (node (lf 69827109511223) (lf 91264028917798) (lf 69827109511223) (lf 69827109511223)) (lf 6641539514444890226704)) (node (node (lf 7583703087) (lf 141303753916442) (lf 7583703087) (lf 7583703087)) (node (lf 122609976631447) (lf 7305586271203111387150) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445872510601273245884) (lf 134148204068914) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 9297933718055750565916))) (node (node (node (lf 40134926082057) (lf 9371783751342576058408) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009373) (lf 78068681129992) (lf 4094009373) (lf 4094009373)) (node (lf 14966972575) (lf 108856349179924) (lf 14966972575) (lf 14966972575)) (lf 3309867)) (node (node (lf 10256632915856673923078) (lf 9298077857433082495048) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 48933166964805) (lf 1062958370958917640) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135039063399415980) (lf 9002902903167637831702) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3178861)) (node (node (lf 1319071) (lf 141296773791758) (lf 1319071) (lf 1319071)) (node (lf 14027432137) (lf 108856349179916) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371822294) (lf 7748524314949199642662) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7822257235954015617040)) (node (node (lf 16443220149) (lf 141300800766002) (lf 16443220149) (lf 16443220149)) (node (lf 14564384981) (lf 7305658328797149446158) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 1126010965704917060) (lf 2105593) (lf 2105593)) (lf 8855274910680699322396))) (node (node (node (lf 42334217707533) (lf 9372080991117006307372) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341855) (lf 129749619998728) (lf 8523341855) (lf 8523341855)) (node (lf 1810641) (lf 1098987168514752532) (lf 1810641) (lf 1810641)) (lf 3408193)) (node (node (lf 118757994471574) (lf 9150666042126304673878) (lf 118757994471574) (lf 118757994471574)) (node (lf 1486237360156401674) (lf 135247849914376) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1974385) (lf 1062940778772611098) (lf 1974385) (lf 1974385)) (lf 3424633)) (node (node (lf 11678318759) (lf 108862456250388) (lf 11678318759) (lf 11678318759)) (node (lf 51132995625029) (lf 1126008766681628684) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979451) (lf 9224317884044176670758) (lf 69827377979451) (lf 69827377979451)) (lf 8043492068447412797464)) (node (node (lf 135801968320663) (lf 1157536168196784198) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626341195803) (lf 891790796243107854) (lf 67626341195803) (lf 67626341195803)) (node (lf 3383707) (lf 8707773038774536716358) (lf 3383707) (lf 3383707)) (lf 8043537107742221467678))) (node (node (node (lf 113260302041231) (lf 9371783759039157452854) (lf 113260302041231) (lf 113260302041231)) (node (lf 1564861) (lf 4563615752) (lf 1564861) (lf 1564861)) (node (lf 581671) (lf 1108019656671526932) (lf 581671) (lf 581671)) (lf 3260747)) (node (node (lf 10404369013426501148682) (lf 141304022384673) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 59928551661581) (lf 91262015406092) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528305913909) (lf 945864778902454298) (lf 66528305913909) (lf 66528305913909)) (lf 3539325)) (node (node (lf 7315365933) (lf 1157562553255018518) (lf 7315365933) (lf 7315365933)) (node (lf 134155184308437) (lf 1108019656671526924) (lf 134155184308437) (lf 134155184308437)) (node (lf 2072701) (lf 945864778902454322) (lf 2072701) (lf 2072701)) (lf 6641539521041959993372)) (node (node (lf 12416622761) (lf 1157562556744679498) (lf 12416622761) (lf 12416622761)) (node (lf 6241869901) (lf 9224281842053018107918) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 9224480031222948347974) (lf 3178773) (lf 3178773)) (lf 9297978755151535980574)))) (node (node (node (node (lf 4764803079) (lf 8855419026968287068190) (lf 4764803079) (lf 4764803079)) (node (lf 137451705696443) (lf 1744928776) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376054815) (lf 129749620047892) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 1126029657402867816) (lf 3490077) (lf 3490077))) (node (node (lf 1243039678521868309) (lf 8855419042361449857082) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4899528711) (lf 135247849472008) (lf 4899528711) (lf 4899528711)) (node (lf 68726792233005) (lf 82470351814678) (lf 68726792233005) (lf 68726792233005)) (lf 3391835)) (node (node (lf 86441664369572614550798350) (lf 88520752545804) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8191291231262545068174) (lf 6979534860) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800631) (lf 91266444836902) (lf 8523800631) (lf 8523800631)) (lf 9297870661063897497616)) (node (node (lf 11879702701) (lf 1157533967026012198) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068487) (lf 8707538820807587446798) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186634616894) (lf 1126029657402867762) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 6862999529118679597084))) (node (node (node (lf 1006739467) (lf 9372026945722454507560) (lf 1006739467) (lf 1006739467)) (node (lf 12685058221) (lf 945833992576417800) (lf 12685058221) (lf 12685058221)) (node (lf 778321) (lf 129749620244500) (lf 778321) (lf 778321)) (lf 3506479)) (node (node (lf 100066162573463) (lf 9372081006510169096264) (lf 100066162573463) (lf 100066162573463)) (node (lf 44535120437257) (lf 945866977925742600) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114734799) (lf 9076707893861119770646) (lf 17114734799) (lf 17114734799)) (lf 3285391)) (node (node (lf 12148121769) (lf 88520215904270) (lf 12148121769) (lf 12148121769)) (node (lf 50033618231379) (lf 134148203626508) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050111280234678) (lf 9076689888258703278118) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9297996761853464100880)) (node (node (lf 31339772796951) (lf 135250735710258) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564368585) (lf 8707610878401625505806) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 1108000964973576260) (lf 3195139) (lf 3195139)) (lf 8043681221830785957916))) (node (node (node (lf 9887797121271134789642) (lf 9150422825756193669166) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 17114325175) (lf 747680004065902600) (lf 17114325175) (lf 17114325175)) (node (lf 2105561) (lf 111057654333460) (lf 2105561) (lf 2105561)) (lf 3522881)) (node (node (lf 32437673631771) (lf 9298239996915272777818) (lf 32437673631771) (lf 32437673631771)) (node (lf 1053962173398221003) (lf 78066667864076) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16175177937) (lf 108856349179930) (lf 16175177937) (lf 16175177937)) (lf 3187075)) (node (node (lf 10920940896786848227336) (lf 134151224066068) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 48933972254741) (lf 1098989367538040844) (lf 48933972254741) (lf 48933972254741)) (node (lf 1702428837122097210) (lf 1125991174495862822) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 6862972505321892069400)) (node (node (lf 1107986675685179542) (lf 108860309045318) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 67626072629275) (lf 1098956382189158414) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178765) (lf 945864780378947654) (lf 3178765) (lf 3178765)) (lf 6862972508620426952734))) (node (node (node (lf 9346855575561) (lf 9371864823832450269238) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548473) (lf 6979534856) (lf 1548473) (lf 1548473)) (node (lf 7584161833) (lf 891795194289274902) (lf 7584161833) (lf 7584161833)) (lf 3457359)) (node (node (lf 33537051025421) (lf 88520215609352) (lf 33537051025421) (lf 33537051025421)) (node (lf 1062970472298815690) (lf 115454224007180) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104664576213) (lf 1126008766681628698) (lf 139104664576213) (lf 139104664576213)) (lf 3473791)) (node (node (lf 129754989985965) (lf 10805084186) (lf 129754989985965) (lf 129754989985965)) (node (lf 65427317907539) (lf 747675606019375118) (lf 65427317907539) (lf 65427317907539)) (node (lf 68727329366077) (lf 1107994367903711282) (lf 68727329366077) (lf 68727329366077)) (lf 7822131141761518780444)) (node (node (lf 16711622825) (lf 1157562557281550418) (lf 16711622825) (lf 16711622825)) (node (lf 6241820701) (lf 9076743918260092289038) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 9224317903835385970762) (lf 3211543) (lf 3211543)) (lf 7822257243650597011486)))) (node (node (node (node (lf 2617434119) (lf 9150666011339979096094) (lf 2617434119) (lf 2617434119)) (node (lf 16778772667) (lf 115454223941640) (lf 16778772667) (lf 16778772667)) (node (lf 14967070935) (lf 91264028819476) (lf 14967070935) (lf 14967070935)) (lf 3473695)) (node (node (lf 17044108140551) (lf 9150666026733141884986) (lf 17044108140551) (lf 17044108140551)) (node (lf 12027664488512367419398) (lf 6979878920) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 132507057873101) (lf 82470351962134) (lf 132507057873101) (lf 132507057873101)) (lf 3375457)) (node (node (lf 999903581619609750) (lf 10805084172) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 5436448841) (lf 891803990382395404) (lf 5436448841) (lf 5436448841)) (node (lf 136905775538359) (lf 909818389160558630) (lf 136905775538359) (lf 136905775538359)) (lf 7822194185559232315408)) (node (node (lf 16174686377) (lf 91266444738593) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571222) (lf 78068681228302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099733975230) (lf 1062958370958917700) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 8043600157037493141532))) (node (node (node (lf 1812062219) (lf 8855274919476792344620) (lf 1812062219) (lf 1812062219)) (node (lf 4228341815) (lf 1125977980355592200) (lf 4228341815) (lf 4228341815)) (node (lf 1056849) (lf 115454224400404) (lf 1056849) (lf 1056849)) (lf 3227955)) (node (node (lf 117659959279767) (lf 9372026965513663807564) (lf 117659959279767) (lf 117659959279767)) (node (lf 118761216090310) (lf 1107996566926999560) (lf 118761216090310) (lf 118761216090310)) (node (lf 17114685615) (lf 1107967979624923158) (lf 17114685615) (lf 17114685615)) (lf 3506545)) (node (node (lf 12081004712) (lf 945844441963970574) (lf 12081004712) (lf 12081004712)) (node (lf 120410953392339) (lf 111055641018380) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955257345633878072) (lf 8707773021182350671910) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9150566924451595370512)) (node (node (lf 30239992635415) (lf 108862456250436) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564270233) (lf 78069889384462) (lf 14564270233) (lf 14564270233)) (node (lf 3318163) (lf 137447141605444) (lf 3318163) (lf 3318163)) (lf 8043735265026314502172))) (node (node (node (lf 25840603766799) (lf 9371765743541136310324) (lf 25840603766799) (lf 25840603766799)) (node (lf 516145) (lf 909809593067159560) (lf 516145) (lf 516145)) (node (lf 9445732885817342951584) (lf 115455700910100) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260741)) (node (node (lf 50031738724379) (lf 9298276037806919712880) (lf 50031738724379) (lf 50031738724379)) (node (lf 128657491869899) (lf 78068681129996) (lf 128657491869899) (lf 128657491869899)) (node (lf 16443662547) (lf 111055641018394) (lf 16443662547) (lf 16443662547)) (lf 3309947)) (node (node (lf 1342104577880981514) (lf 141297310711830) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 102762974726248130400518164) (lf 1108000964973576204) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204578791643) (lf 111055641018418) (lf 140204578791643) (lf 140204578791643)) (lf 7822257240352062128152)) (node (node (lf 8120639541) (lf 1157559257941311558) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 7748524301755060109326) (lf 138003407855819) (lf 138003407855819)) (node (lf 3244303) (lf 1062958370959196230) (lf 3244303) (lf 3244303)) (lf 7600869293167915466782))) (node (node (node (lf 44533509398537) (lf 9372080996614564446262) (lf 44533509398537) (lf 44533509398537)) (node (lf 2105529) (lf 891803990382395400) (lf 2105529) (lf 2105529)) (node (lf 66528037642281) (lf 7305658333195195957270) (lf 66528037642281) (lf 66528037642281)) (lf 3227987)) (node (node (lf 85837127663781805736230924) (lf 10804740104) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 43435743043599) (lf 137447140917260) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641074869) (lf 1098989367538040858) (lf 136905641074869) (lf 136905641074869)) (lf 6862873421732043227152)) (node (node (lf 11142112670088899641358) (lf 141300800765978) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 65426781003799) (lf 945833992576466958) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672121417788) (lf 1062960569982206002) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9150296715071022415900)) (node (node (lf 4094124059) (lf 141303753916520) (lf 4094124059) (lf 4094124059)) (node (lf 14832853205) (lf 1125977980356329486) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 9076861044835752968266) (lf 3424537) (lf 3424537)) (lf 9150422816960100646942)))) (node (node (node (node (lf 40133315338247) (lf 9372080983420424912926) (lf 40133315338247) (lf 40133315338247)) (node (lf 8389107771) (lf 78066667864072) (lf 8389107771) (lf 8389107771)) (node (lf 14967038159) (lf 91266444738580) (lf 14967038159) (lf 14967038159)) (lf 3457321)) (node (node (lf 30238650327047) (lf 9372062984415078187066) (lf 30238650327047) (lf 30238650327047)) (node (lf 14362935495) (lf 137447141310472) (lf 14362935495) (lf 14362935495)) (node (lf 139104396091565) (lf 7453376400973216923670) (lf 139104396091565) (lf 139104396091565)) (lf 3490145)) (node (node (lf 270367) (lf 17247830028) (lf 270367) (lf 270367)) (node (lf 14027448525) (lf 1062940778772611084) (lf 14027448525) (lf 14027448525)) (node (lf 140204310421719) (lf 1098969576328691750) (lf 140204310421719) (lf 140204310421719)) (lf 6862999522521609830416)) (node (node (lf 1482805) (lf 1157562554328760358) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 78072305106958) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 945866977925742660) (lf 1056889) (lf 1056889)) (lf 7600896313666168111132))) (node (node (node (lf 5033385995) (lf 9150503889449974857772) (lf 5033385995) (lf 5033385995)) (node (lf 4228309023) (lf 108856348934152) (lf 4228309023) (lf 4228309023)) (node (lf 1827025) (lf 137447141310484) (lf 1827025) (lf 1827025)) (lf 3391797)) (node (node (lf 84628054252200188107210772) (lf 9371927887421373104206) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 118761216090310) (lf 1098993765584617480) (lf 118761216090310) (lf 118761216090310)) (node (lf 139654084772014) (lf 891803990382395418) (lf 139654084772014) (lf 139654084772014)) (lf 3211639)) (node (node (lf 3154436103) (lf 88520752545812) (lf 3154436103) (lf 3154436103)) (node (lf 133055269994707) (lf 909835981346619404) (lf 133055269994707) (lf 133055269994707)) (node (lf 1153058410315055288) (lf 945847188192903206) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 6862891440528599253016)) (node (node (lf 101717107859607) (lf 134151224066116) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978131) (lf 78072305303566) (lf 67626206978131) (lf 67626206978131)) (node (lf 3449251) (lf 1126034055449444420) (lf 3449251) (lf 3449251)) (lf 9298140883638609985564))) (node (node (node (lf 81605370723237347941498886) (lf 7822320306140008218676) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 466993) (lf 1098960780235292680) (lf 466993) (lf 466993)) (node (lf 860231) (lf 134148204068884) (lf 860231) (lf 860231)) (lf 3342663)) (node (node (lf 50031738707979) (lf 10805583884) (lf 50031738707979) (lf 50031738707979)) (node (lf 42336231399437) (lf 78072305008652) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126035163149394130) (lf 134148203773978) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3416479)) (node (node (lf 163831125229578) (lf 909815645481811990) (lf 163831125229578) (lf 163831125229578)) (node (lf 120960776315090) (lf 135247849914380) (lf 120960776315090) (lf 120960776315090)) (node (lf 9372081034555501002938) (lf 134148203774002) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 9372080980121890029592)) (node (node (lf 12416639157) (lf 1157540566511796298) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967399051466) (lf 9224263827654508593166) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3440913) (lf 9076861042636729712710) (lf 3440913) (lf 3440913)) (lf 9297969747952281223198))) (node (node (node (lf 96767761850510) (lf 8043699252721969889338) (lf 96767761850510) (lf 96767761850510)) (node (lf 9445588753034933305504) (lf 1098969576328445960) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15906726091) (lf 8707610882799672016918) (lf 15906726091) (lf 15906726091)) (lf 3391829)) (node (node (lf 1302559) (lf 108862456250376) (lf 1302559) (lf 1302559)) (node (lf 13893198023) (lf 891795194289242124) (lf 13893198023) (lf 13893198023)) (node (lf 1117027414004367540) (lf 129749620686874) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 6862891436130552741904)) (node (node (lf 11745419407) (lf 17247830042) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415303) (lf 675618011176157198) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104127525053) (lf 1062964968028782642) (lf 139104127525053) (lf 139104127525053)) (lf 8043537106642709839900)) (node (node (lf 4228341787) (lf 1126029660020228204) (lf 4228341787) (lf 4228341787)) (node (lf 16980353237) (lf 891795194289242132) (lf 16980353237) (lf 16980353237)) (node (lf 3244315) (lf 9224480033421971603530) (lf 3244315) (lf 3244315)) (lf 7822338308443889827870))))) (node (node (node (node (node (lf 1006706695) (lf 8043735266125826129950) (lf 1006706695) (lf 1006706695)) (node (lf 67623924949019) (lf 78066265194504) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523604059) (lf 108856348983316) (lf 8523604059) (lf 8523604059)) (node (lf 3391773) (lf 9076861049233799479378) (lf 3391773) (lf 3391773))) (node (node (lf 46731190542357) (lf 8043735281518988918842) (lf 46731190542357) (lf 46731190542357)) (node (lf 178126521466949) (lf 115454224252936) (lf 178126521466949) (lf 178126521466949)) (node (lf 68727060930637) (lf 891795194289471510) (lf 68727060930637) (lf 68727060930637)) (lf 3424599)) (node (node (lf 52228882915343) (lf 88520215609356) (lf 52228882915343) (lf 52228882915343)) (node (lf 14966972615) (lf 4563615756) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 891803990382493734) (lf 8121147479) (lf 8121147479)) (lf 6862900443329807499280)) (node (node (lf 3288702993) (lf 137449758998554) (lf 3288702993) (lf 3288702993)) (node (lf 135804116164807) (lf 7453160223793056235534) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 135247849914418) (lf 2089087) (lf 2089087)) (lf 9371720694350722990108))) (node (node (node (lf 9740205143287027277830) (lf 7527172394363048755240) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8389107757) (lf 78069889089544) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 111055640870932) (lf 17114587295) (lf 17114587295)) (lf 3326251)) (node (node (lf 10256777044238889312262) (lf 9150666034429723279432) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 57729259987013) (lf 1098987168514752520) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080994218401956012) (lf 9076689879462610255894) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3244397)) (node (node (lf 1319069) (lf 725162012908371982) (lf 1319069) (lf 1319069)) (node (lf 14027432081) (lf 111055640870924) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371822262) (lf 891803992664358950) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 7896044212248988041232)) (node (node (lf 134153036562613) (lf 10805379122) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384969) (lf 7453232281387094294542) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 115455700910148) (lf 2105585) (lf 2105585)) (lf 9150422815860589019164))) (node (node (node (lf 42334217805837) (lf 7600896323561772761134) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819325111) (lf 134148203380744) (lf 12819325111) (lf 12819325111)) (node (lf 2105565) (lf 1107994367903711252) (lf 2105565) (lf 2105565)) (lf 3440961)) (node (node (lf 972878685320454294) (lf 9372026971011221946454) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1486237360290619402) (lf 137447141605384) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 13577380161132188794928) (lf 1107976775717404698) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3449251)) (node (node (lf 12215189671) (lf 115459526115348) (lf 12215189671) (lf 12215189671)) (node (lf 64327135158341) (lf 945866977925742604) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727731871803) (lf 1062940778773151782) (lf 68727731871803) (lf 68727731871803)) (lf 8855148807692109463576)) (node (node (lf 855785096552431766) (lf 945864784204152902) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 67626072694859) (lf 909805195021025294) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178761) (lf 9002920943954426413126) (lf 3178761) (lf 3178761)) (lf 6862963501421172195358))) (node (node (node (lf 113261375783055) (lf 9371846809433940754486) (lf 113261375783055) (lf 113261375783055)) (node (lf 1564857) (lf 108856348983304) (lf 1564857) (lf 1564857)) (node (lf 1612353544764571686) (lf 1126034055449444372) (lf 1612353544764571686) (lf 1612353544764571686)) (lf 3293515)) (node (node (lf 15944730714125) (lf 137449759055994) (lf 15944730714125) (lf 15944730714125)) (node (lf 1062970472298815690) (lf 3355607052) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1675407239156768852) (lf 108858631045146) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3359103)) (node (node (lf 7315234829) (lf 91270269943834) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 1126034055449444364) (lf 1761367) (lf 1761367)) (node (lf 68727732084845) (lf 108858631045170) (lf 68727732084845) (lf 68727732084845)) (lf 6862900449926877265948)) (node (node (lf 12416622745) (lf 115459526295634) (lf 12416622745) (lf 12416622745)) (node (lf 8389369947) (lf 945833994053369870) (lf 8389369947) (lf 8389369947)) (node (lf 3277077) (lf 945866979402203210) (lf 3277077) (lf 3277077)) (lf 7379535385880762466334)))) (node (node (node (node (lf 1543626759) (lf 9150566932148176764958) (lf 1543626759) (lf 1543626759)) (node (lf 137451705696443) (lf 4563501064) (lf 137451705696443) (lf 137451705696443)) (node (lf 6375989279) (lf 135247849275412) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 1126034055449444456) (lf 3522845) (lf 3522845))) (node (node (lf 1243039680132481045) (lf 9150566947541339553850) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 5839118407) (lf 108856349327368) (lf 5839118407) (lf 5839118407)) (node (lf 1639378441600868396) (lf 1062931982679687190) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3539291)) (node (node (lf 86441664369572614550765582) (lf 10804740108) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5436465229) (lf 137447140966412) (lf 5436465229) (lf 5436465229)) (node (lf 7986667575) (lf 1062940778772709414) (lf 7986667575) (lf 7986667575)) (lf 6641602564839673528336)) (node (node (lf 11879702697) (lf 909818394999078950) (lf 11879702697) (lf 11879702697)) (node (lf 135804116066455) (lf 9002686725987477143566) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093889002893577273406) (lf 1126034055449444402) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 7822230220953321111580))) (node (node (node (lf 1812045835) (lf 7822230229749414133804) (lf 1812045835) (lf 1812045835)) (node (lf 16980091061) (lf 78072305008648) (lf 16980091061) (lf 16980091061)) (node (lf 761945) (lf 134148203626516) (lf 761945) (lf 761945)) (lf 3522863)) (node (node (lf 117658348617879) (lf 7896161338824648720460) (lf 117658348617879) (lf 117658348617879)) (node (lf 57730333745221) (lf 111057654333448) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114734767) (lf 8707809041183276679190) (lf 17114734767) (lf 17114734767)) (lf 3375473)) (node (node (lf 1417385) (lf 88520216051726) (lf 1417385) (lf 1417385)) (node (lf 185823237144659) (lf 135247849472012) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528440393833) (lf 9224263840848648126502) (lf 66528440393833) (lf 66528440393833)) (lf 9371783738148436525072)) (node (node (lf 65424767508531) (lf 141303753916466) (lf 65424767508531) (lf 65424767508531)) (node (lf 16711885013) (lf 9002758783581515202574) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 1126015363751493700) (lf 3227907) (lf 3227907)) (lf 8043699236229295472668))) (node (node (node (lf 1171471) (lf 9297996778346138517550) (lf 1171471) (lf 1171471)) (node (lf 12819226783) (lf 82466727706632) (lf 12819226783) (lf 12819226783)) (node (lf 1777825) (lf 1098989367538040852) (lf 1777825) (lf 1777825)) (lf 3547567)) (node (node (lf 50029859676187) (lf 9372026973210245202010) (lf 50029859676187) (lf 50029859676187)) (node (lf 119860593524939) (lf 675618010907656204) (lf 119860593524939) (lf 119860593524939)) (node (lf 1153054011597390000) (lf 6979731482) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3219847)) (node (node (lf 11879653543) (lf 135250735710228) (lf 11879653543) (lf 11879653543)) (node (lf 64327672045637) (lf 1126010965704917004) (lf 64327672045637) (lf 64327672045637)) (node (lf 1702429936633724986) (lf 9076897053841562697766) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 9371765728147973521432)) (node (node (lf 1107989974220062870) (lf 141300532576326) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357895706) (lf 1107963581578117134) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 9002956972751445442630) (lf 3244301) (lf 3244301)) (lf 8043564129339985739806))) (node (node (node (lf 26939175854089) (lf 9371900852629469298742) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548449) (lf 129749620047880) (lf 1548449) (lf 1548449)) (node (lf 8121032777) (lf 909809593067192342) (lf 8121032777) (lf 8121032777)) (lf 3539279)) (node (node (lf 51129237069837) (lf 10804690952) (lf 51129237069837) (lf 51129237069837)) (node (lf 129757137707210) (lf 6979485708) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104664576181) (lf 945866977925742618) (lf 139104664576181) (lf 139104664576181)) (lf 3506559)) (node (node (lf 1433647) (lf 108862456250394) (lf 1433647) (lf 1433647)) (node (lf 52232641470487) (lf 78068681179150) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792889672658419804) (lf 1126008766681628722) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 7895918118056491204636)) (node (node (lf 16711622809) (lf 141303082745960) (lf 16711622809) (lf 16711622809)) (node (lf 8389369933) (lf 1062927584633618446) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 1062960569982451786) (lf 3277079) (lf 3277079)) (lf 7896044219945569435678)))) (node (node (node (node (lf 4764917767) (lf 9298239963929923944478) (lf 4764917767) (lf 4764917767)) (node (lf 4094124085) (lf 6979420168) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 891803990382395412) (lf 14967070927) (lf 14967070927)) (lf 3490079)) (node (node (lf 30238650343447) (lf 9298239979323086733370) (lf 30238650343447) (lf 30238650343447)) (node (lf 118211393167559) (lf 129749620391944) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104127639757) (lf 1062931982679834646) (lf 139104127639757) (lf 139104127639757)) (lf 3408225)) (node (node (lf 999903581619609742) (lf 141300532297740) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5436448785) (lf 909818389160312844) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672215) (lf 945847186716393510) (lf 140204444672215) (lf 140204444672215)) (lf 8043555114444149587984)) (node (node (lf 168228903354419) (lf 91268123000870) (lf 168228903354419) (lf 168228903354419)) (node (lf 9076798002144061472918) (lf 891790796242763790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105473) (lf 1098987168514752580) (lf 2105473) (lf 2105473)) (lf 9371765730346996776988))) (node (node (node (lf 122891) (lf 9371783753541599313964) (lf 122891) (lf 122891)) (node (lf 4228341807) (lf 82464848642056) (lf 4228341807) (lf 4228341807)) (node (lf 106390194915959185433296928) (lf 6979878932) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3277107)) (node (node (lf 1253401) (lf 9298276018015710412876) (lf 1253401) (lf 1253401)) (node (lf 118761216090310) (lf 1126010965704917000) (lf 118761216090310) (lf 118761216090310)) (node (lf 15772278959) (lf 9224434968838395494422) (lf 15772278959) (lf 15772278959)) (lf 3539313)) (node (node (lf 1368103) (lf 88520216346638) (lf 1368103) (lf 1368103)) (node (lf 133605361377491) (lf 6979878924) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554777) (lf 9002920926362240368678) (lf 136905775554777) (lf 136905775554777)) (lf 9372026932528314974224)) (node (node (lf 65424633258023) (lf 141300532297796) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711884953) (lf 891790796242960398) (lf 16711884953) (lf 16711884953)) (node (lf 3326211) (lf 1099008059235991620) (lf 3326211) (lf 3326211)) (lf 8043744272225569259548))) (node (node (node (lf 43432789811215) (lf 7822257255745224917044) (lf 43432789811215) (lf 43432789811215)) (node (lf 1056831) (lf 945838390622994440) (lf 1056831) (lf 1056831)) (node (lf 1990891) (lf 1062964968028782612) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 32437673615371) (lf 9372063014101892137072) (lf 32437673615371) (lf 32437673615371)) (node (lf 1679437) (lf 78069889089548) (lf 1679437) (lf 1679437)) (node (lf 16846348531) (lf 115454224400410) (lf 16846348531) (lf 16846348531)) (lf 3342715)) (node (node (lf 163831125229612) (lf 747686058896179222) (lf 163831125229612) (lf 163831125229612)) (node (lf 134704738771155) (lf 1126015363751493644) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204578660539) (lf 115454224400434) (lf 140204578660539) (lf 140204578660539)) (lf 8043618169236979400728)) (node (node (lf 3825541145) (lf 1107994370789785670) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675210) (lf 891790798524825614) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 1098987168515031110) (lf 3293455) (lf 3293455)) (lf 7822230222052832739358))) (node (node (node (lf 82209907429036952849072140) (lf 8043681238323460374586) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1450145) (lf 909818389160312840) (lf 1450145) (lf 1450145)) (node (lf 66527500509225) (lf 7453232285785140805654) (lf 66527500509225) (lf 66527500509225)) (lf 3277139)) (node (node (lf 14765260957) (lf 17247191048) (lf 14765260957) (lf 14765260957)) (node (lf 100948774286038799349235726) (lf 82465117093900) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664330421) (lf 1107996566926999578) (lf 139104664330421) (lf 139104664330421)) (lf 7822104113566684741648)) (node (node (lf 11879702695) (lf 115459526115354) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 78072305057806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792886373586534460) (lf 1107996566926999602) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9297870667660967264284)) (node (node (lf 8254890043) (lf 137449758998632) (lf 8254890043) (lf 8254890043)) (node (lf 14832853197) (lf 9076897040647423164430) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 9224434997425697816650) (lf 3473689) (lf 3473689)) (lf 9297996769550045495326)))) (node (node (node (node (lf 40133852209159) (lf 9371765736944066543656) (lf 40133852209159) (lf 40133852209159)) (node (lf 4094074925) (lf 675618010907656200) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1098969576328445972) (lf 17114587351) (lf 17114587351)) (lf 3162411)) (node (node (lf 47830836371463) (lf 9372080998813587701818) (lf 47830836371463) (lf 47830836371463)) (node (lf 14362984647) (lf 909835981346619400) (lf 14362984647) (lf 14362984647)) (node (lf 132507057627309) (lf 7748524306153106620438) (lf 132507057627309) (lf 132507057627309)) (lf 3514795)) (node (node (lf 270365) (lf 141303082745868) (lf 270365) (lf 270365)) (node (lf 14027448521) (lf 1107976775717404684) (lf 14027448521) (lf 14027448521)) (node (lf 140204310421687) (lf 1107976775717650470) (lf 140204310421687) (lf 140204310421687)) (lf 7822230214356251344912)) (node (node (lf 33538661834773) (lf 10805084210) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973385241) (lf 1098956382188814350) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 111057654333508) (lf 1056881) (lf 1056881)) (lf 7822257242551085383708))) (node (node (node (lf 614411) (lf 9298077842039919706156) (lf 614411) (lf 614411)) (node (lf 8523341879) (lf 111055640625160) (lf 8523341879) (lf 8523341879)) (node (lf 2105567) (lf 909835981346619412) (lf 2105567) (lf 2105567)) (lf 3359031)) (node (node (lf 84628054252200188107210760) (lf 9372026966613175435342) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14497218761) (lf 1108000964973576200) (lf 14497218761) (lf 14497218761)) (node (lf 131957100495022) (lf 909818389160312858) (lf 131957100495022) (lf 131957100495022)) (lf 3252619)) (node (node (lf 3691307015) (lf 10804740116) (lf 3691307015) (lf 3691307015)) (node (lf 133055538430163) (lf 945864778902454284) (lf 133055538430163) (lf 133055538430163)) (node (lf 1153058410180837560) (lf 8707809049979369701414) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 8043483061248158040088)) (node (node (lf 135802102669479) (lf 141303753916484) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978075) (lf 1062927584633176078) (lf 67626206978075) (lf 67626206978075)) (node (lf 3482023) (lf 1126035154961088580) (lf 3482023) (lf 3482023)) (lf 9371927859933582409756))) (node (node (node (lf 81605370723245044522893318) (lf 9372026952319524274228) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1056825) (lf 1107967979624251400) (lf 1056825) (lf 1056825)) (node (lf 860199) (lf 135247849914388) (lf 860199) (lf 860199)) (lf 3162443)) (node (node (lf 10404224882845128286218) (lf 88520216551438) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 59929625469003) (lf 1107963581577674764) (lf 59929625469003) (lf 59929625469003)) (node (lf 2007157) (lf 135247849619482) (lf 2007157) (lf 2007157)) (lf 3441021)) (node (node (lf 1417261) (lf 1062938032812687382) (lf 1417261) (lf 1417261)) (node (lf 1098999269854716114) (lf 137447141605388) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372081034554964132026) (lf 135247849619506) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 6198817663272125448220)) (node (node (lf 12416639145) (lf 111061479784522) (lf 12416639145) (lf 12416639145)) (node (lf 1126020867820241098) (lf 7748542316153569624078) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3457297) (lf 9224434995226674561094) (lf 3457297) (lf 3457297)) (lf 6863008537417445982238))) (node (node (node (lf 936845490254913678) (lf 7896134307331279798330) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1459212463857270853) (lf 1107976775717404680) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2056427) (lf 9002758787979561713686) (lf 2056427) (lf 2056427)) (lf 3424597)) (node (node (lf 17044242358287) (lf 108860308766728) (lf 17044242358287) (lf 17044242358287)) (node (lf 113813078204559) (lf 945838390622994444) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 134148204068890) (lf 2023543) (lf 2023543)) (lf 7822122127965194256400)) (node (node (lf 855780697969049742) (lf 129753177489434) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119311441649815) (lf 6124994650483552600078) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131228) (lf 1098993765584617522) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 6862963500321660567580)) (node (node (lf 8254906427) (lf 1157562559026380908) (lf 8254906427) (lf 8254906427)) (node (lf 16980353229) (lf 909809593067159572) (lf 16980353229) (lf 16980353229)) (node (lf 3277083) (lf 1062964968028962898) (lf 3277083) (lf 3277083)) (lf 8043699237328807100446))))) (node (node (node (node (node (lf 1543577607) (lf 9298113863140357341214) (lf 1543577607) (lf 1543577607)) (node (lf 8254873627) (lf 1342275592) (lf 8254873627) (lf 8254873627)) (node (lf 6376087583) (lf 115454224056340) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 9076897078030818508882) (lf 3440925) (lf 3440925))) (node (node (lf 46732801155093) (lf 8043744288718243676218) (lf 46732801155093) (lf 46732801155093)) (node (lf 1630279) (lf 6979731464) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 909809593067388950) (lf 68727060930605) (lf 68727060930605)) (lf 3539287)) (node (node (lf 52231030431771) (lf 10804690956) (lf 52231030431771) (lf 52231030431771)) (node (lf 122609439662223) (lf 108856348983308) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121147447) (lf 909818389160411174) (lf 8121147447) (lf 8121147447)) (lf 8043492064049366286352)) (node (node (lf 3288670225) (lf 141304022384666) (lf 3288670225) (lf 3288670225)) (node (lf 118211661586583) (lf 7748308128972945932302) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093889002893577470046) (lf 137447141605426) (lf 14093889002893577470046) (lf 14093889002893577470046)) (lf 6862972507520915324956))) (node (node (node (lf 9740205152083120300038) (lf 9298140890235679752232) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8389107741) (lf 891790796242665480) (lf 8389107741) (lf 8389107741)) (node (lf 778333) (lf 115454224252948) (lf 778333) (lf 778333)) (lf 3359023)) (node (node (lf 10256777044239291965446) (lf 9298239987019668127816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 40136939708425) (lf 1107994367903711240) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930401964) (lf 9224263832052555104278) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3309933)) (node (node (lf 1319065) (lf 88520215707662) (lf 1319065) (lf 1319065)) (node (lf 16174948553) (lf 115454224252940) (lf 16174948553) (lf 16174948553)) (node (lf 1117028513516011702) (lf 8707755006783841157158) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8043618164838932889616)) (node (node (lf 1499191) (lf 17247830066) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 7748380186566983991310) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 1062964968028782660) (lf 3162371) (lf 3162371)) (lf 9297996768450533867548))) (node (node (node (lf 9887797112474236461066) (lf 8043618181331607306286) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12819292335) (lf 135247849226248) (lf 12819292335) (lf 12819292335)) (node (lf 1810593) (lf 1126008766681628692) (lf 1810593) (lf 1810593)) (lf 3473729)) (node (node (lf 972878685320454294) (lf 9298276023513268551766) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 120410416455883) (lf 1099008059235991560) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161131920359472) (lf 1125991174495322138) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506553)) (node (node (lf 12215238823) (lf 141301337702420) (lf 12215238823) (lf 12215238823)) (node (lf 46734814781461) (lf 111057654333452) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243499579) (lf 1098969576328986662) (lf 69827243499579) (lf 69827243499579)) (lf 9297870665461944008728)) (node (node (lf 1107989974287311014) (lf 108858631045153) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 50033349713947) (lf 945833992576860174) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 9076707920249398837318) (lf 3211529) (lf 3211529)) (lf 8043555122140730982430))) (node (node (node (lf 927837191354318991) (lf 7822338321638029361206) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564833) (lf 111055640674312) (lf 1564833) (lf 1564833)) (node (lf 8121098345) (lf 1126035154961088532) (lf 8121098345) (lf 8121098345)) (lf 3342667)) (node (node (lf 33537051025429) (lf 10804625416) (lf 33537051025429) (lf 33537051025429)) (node (lf 120960239378634) (lf 4563566604) (lf 120960239378634) (lf 120960239378634)) (node (lf 1675405039931916340) (lf 1098987168514752538) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3383707)) (node (node (lf 15906250925) (lf 10804936730) (lf 15906250925) (lf 15906250925)) (node (lf 65426915254355) (lf 1126035154961088524) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732084797) (lf 1062958370958917682) (lf 68727732084797) (lf 68727732084797)) (lf 7526983236581629083676)) (node (node (lf 16711622837) (lf 1108000967859552338) (lf 16711622837) (lf 16711622837)) (node (lf 6241869853) (lf 8707809036785230168078) (lf 6241869853) (lf 6241869853)) (node (lf 3293461) (lf 8707809069770579001418) (lf 3293461) (lf 3293461)) (lf 7527109338470707314718)))) (node (node (node (node (lf 2617368583) (lf 9298140884738121613342) (lf 2617368583) (lf 2617368583)) (node (lf 137451705696443) (lf 108856348868616) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523603999) (lf 137447140966420) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 1126035154961088616) (lf 3359007) (lf 3359007))) (node (node (lf 1243039680132513813) (lf 9298140900131284402234) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 5302181895) (lf 111055641018376) (lf 5302181895) (lf 5302181895)) (node (lf 1639371844329504812) (lf 891795194289618966) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3318163)) (node (node (lf 122606218043535) (lf 17247191052) (lf 122606218043535) (lf 122606218043535)) (node (lf 7583965263) (lf 91262820859916) (lf 7583965263) (lf 7583965263)) (node (lf 13798732086666477617206) (lf 1107976775717503014) (lf 13798732086666477617206) (lf 13798732086666477617206)) (lf 6862963493724590800912)) (node (node (lf 11879702673) (lf 1157536166049300518) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 9076473702282449567758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093889002893308837950) (lf 909835981346619460) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 8043591149838238384156))) (node (node (node (lf 106507) (lf 7527109346167288709164) (lf 106507) (lf 106507)) (node (lf 16980091053) (lf 1062927584632881160) (lf 16980091053) (lf 16980091053)) (node (lf 761937) (lf 137447141163028) (lf 761937) (lf 761937)) (lf 3162419)) (node (node (lf 117659959230615) (lf 8043735291414593568844) (lf 117659959230615) (lf 117659959230615)) (node (lf 48933166948361) (lf 1062960569982205960) (lf 48933166948361) (lf 48933166948361)) (node (lf 16174932143) (lf 9002956946363166375958) (lf 16174932143) (lf 16174932143)) (lf 3457393)) (node (node (lf 1482921) (lf 891801246435426318) (lf 1482921) (lf 1482921)) (node (lf 185823505580115) (lf 137447141163020) (lf 185823505580115) (lf 185823505580115)) (node (lf 113643749955258445950812216) (lf 7748542329347709157414) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8855355968876922372112)) (node (node (lf 34638307680295) (lf 137449758998578) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 9076545759876487626766) (lf 14564368537) (lf 14564368537)) (node (lf 3260675) (lf 129749620686916) (lf 3260675) (lf 3260675)) (lf 9371864809538799108124))) (node (node (node (lf 17043571204103) (lf 9371783754641110941742) (lf 17043571204103) (lf 17043571204103)) (node (lf 17114325151) (lf 82467935666184) (lf 17114325151) (lf 17114325151)) (node (lf 2105553) (lf 1107996566926999572) (lf 2105553) (lf 2105553)) (lf 3178821)) (node (node (lf 32437539397643) (lf 9298276025712291807322) (lf 32437539397643) (lf 32437539397643)) (node (lf 128656686547147) (lf 78067070517260) (lf 128656686547147) (lf 128656686547147)) (node (lf 16577896691) (lf 129749620244506) (lf 16577896691) (lf 16577896691)) (lf 3244411)) (node (node (lf 12416524455) (lf 137449758998548) (lf 12416524455) (lf 12416524455)) (node (lf 64327135043605) (lf 115455700910092) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204713140467) (lf 9224480013630762303526) (lf 140204713140467) (lf 140204713140467)) (lf 7379535382582227583000)) (node (node (lf 3825655833) (lf 1157554859894734918) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 1125977980356034574) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 9076743949046417866822) (lf 3293453) (lf 3293453)) (lf 9150368773764572102686))) (node (node (node (lf 26939175837705) (lf 9372026953419035902006) (lf 26939175837705) (lf 26939175837705)) (node (lf 2105533) (lf 135247849275400) (lf 2105533) (lf 2105533)) (node (lf 8121032745) (lf 82470351618070) (lf 8121032745) (lf 8121032745)) (lf 3162451)) (node (node (lf 85837127663781805736280084) (lf 17247141896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129757137731789) (lf 129749619998732) (lf 129757137731789) (lf 129757137731789)) (node (lf 139104933028053) (lf 111057654333466) (lf 139104933028053) (lf 139104933028053)) (lf 3539327)) (node (node (lf 3288719375) (lf 108860308766746) (lf 3288719375) (lf 3288719375)) (node (lf 65426781003847) (lf 891790796242714638) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658419772) (lf 945866977925742642) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 8043492070646436053020)) (node (node (lf 1531963) (lf 134148204068897) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 1098956382189453326) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 1107996566927245386) (lf 3375385) (lf 3375385)) (lf 8043618172535514284062)))) (node (node (node (node (lf 4765048839) (lf 9372026940224896368670) (lf 4765048839) (lf 4765048839)) (node (lf 4094124077) (lf 135247849160712) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 909818389160312852) (lf 17114587355) (lf 17114587355)) (lf 3309863)) (node (node (lf 47830836387863) (lf 9372026955618059157562) (lf 47830836387863) (lf 47830836387863)) (node (lf 117661570236615) (lf 134148203773960) (lf 117661570236615) (lf 117661570236615)) (node (lf 139104127639725) (lf 1107967979624628246) (lf 139104127639725) (lf 139104127639725)) (lf 3440993)) (node (node (lf 8191210140627843072142) (lf 141301337702412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5436416017) (lf 945847186716147724) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 91266444984358) (lf 140204444672183) (lf 140204444672183)) (lf 9297933711458680799248)) (node (node (lf 168229171789875) (lf 141298385092646) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973401685) (lf 909805195020681230) (lf 5973401685) (lf 5973401685)) (node (lf 1056895) (lf 1107994367903711300) (lf 1056895) (lf 1056895)) (lf 7379535384781250838556))) (node (node (node (lf 5033287691) (lf 7527172396562072010796) (lf 5033287691) (lf 5033287691)) (node (lf 4228341791) (lf 1744994312) (lf 4228341791) (lf 4228341791)) (node (lf 1827037) (lf 129749620391956) (lf 1827037) (lf 1827037)) (lf 3309875)) (node (node (lf 13745439023113) (lf 9372081008709192351820) (lf 13745439023113) (lf 13745439023113)) (node (lf 13960290502) (lf 115455700910088) (lf 13960290502) (lf 13960290502)) (node (lf 17114456239) (lf 9224480004834669281302) (lf 17114456239) (lf 17114456239)) (lf 3178869)) (node (node (lf 30239724216359) (lf 141296774479886) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089990970954121427) (lf 135247849619468) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1153058410315284696) (lf 9076707902657212792870) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 9372080975723843518480)) (node (node (lf 65424633258007) (lf 115459526115396) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 909805195020877838) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 1126029657402867780) (lf 3350935) (lf 3350935)) (lf 8855419025868775440412))) (node (node (node (lf 43433863553039) (lf 8043618184630142189620) (lf 43433863553039) (lf 43433863553039)) (node (lf 499769) (lf 82470351585288) (lf 499769) (lf 499769)) (node (lf 1982698) (lf 1108000964973576212) (lf 1982698) (lf 1982698)) (lf 3342661)) (node (node (lf 50029859659787) (lf 9372081028500401651824) (lf 50029859659787) (lf 50029859659787)) (node (lf 59928820162635) (lf 891790796242665484) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577880275) (lf 6979878938) (lf 16577880275) (lf 16577880275)) (lf 3375485)) (node (node (lf 163830319906826) (lf 88520752922646) (lf 163830319906826) (lf 163830319906826)) (node (lf 134705007206611) (lf 129749620686860) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372081034555501134042) (lf 6979878962) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 9371783742546483036184)) (node (node (lf 8120639529) (lf 1157560357452955718) (lf 8120639529) (lf 8120639529)) (node (lf 999920078253867210) (lf 9002902898769591320590) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375377) (lf 1107994367903989830) (lf 3375377) (lf 3375377)) (lf 8043591150937750011934))) (node (node (node (lf 82209907429036952849072136) (lf 9298059835337991585850) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105521) (lf 945847186716147720) (lf 2105521) (lf 2105521)) (node (lf 1941739) (lf 7748380190965030502422) (lf 1941739) (lf 1941739)) (lf 3293523)) (node (node (lf 120958896832669) (lf 17247535112) (lf 120958896832669) (lf 120958896832669)) (node (lf 12322848423588720590862) (lf 747680004065902604) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135043461982863572) (lf 115455700910106) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 5829873768000938803216)) (node (node (lf 105015105872015) (lf 141301337702426) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215052822) (lf 1098956382188765198) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067245805) (lf 1126010965704917042) (lf 139105067245805) (lf 139105067245805)) (lf 9371657643955939688476)) (node (node (lf 67624059232283) (lf 141304022384744) (lf 67624059232283) (lf 67624059232283)) (node (lf 16980353243) (lf 9224480000436622770190) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 9076897073632771997770) (lf 3490073) (lf 3490073)) (lf 9371783745845017919518)))) (node (node (node (node (lf 22541666230281) (lf 8043618178033072422952) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094074909) (lf 78067070517256) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1107976775717404692) (lf 14967038111) (lf 14967038111)) (lf 3244331)) (node (node (lf 47832447049751) (lf 8855355999663247949896) (lf 47832447049751) (lf 47832447049751)) (node (lf 1646665) (lf 945864778902454280) (lf 1646665) (lf 1646665)) (node (lf 139104127393965) (lf 891795196571336726) (lf 139104127393965) (lf 139104127393965)) (lf 3539297)) (node (node (lf 270361) (lf 134151224066060) (lf 270361) (lf 270361)) (node (lf 16174948559) (lf 1125991174495322124) (lf 16174948559) (lf 16174948559)) (node (lf 135805995245751) (lf 1125991174495567910) (lf 135805995245751) (lf 135805995245751)) (lf 6863008529720864587792)) (node (node (lf 64324987412501) (lf 108862456250418) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973286937) (lf 1107963581577773070) (lf 5973286937) (lf 5973286937)) (node (lf 2105599) (lf 1098989367538040900) (lf 2105599) (lf 2105599)) (lf 7896044218846057807900))) (node (node (node (lf 24740957921293) (lf 9371864818334892130348) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243487) (lf 115454224007176) (lf 4228243487) (lf 4228243487)) (node (lf 1826977) (lf 108858631045140) (lf 1826977) (lf 1826977)) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 9372026969911710318676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1663051) (lf 1126015363751493640) (lf 1663051) (lf 1663051)) (node (lf 139654084542638) (lf 945847186716147738) (lf 139654084542638) (lf 139654084542638)) (lf 3277175)) (node (node (lf 10846928735012546469894) (lf 10804936724) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 133055538446547) (lf 108858631045132) (lf 133055538446547) (lf 133055538446547)) (node (lf 2056315) (lf 9002956955159259398182) (lf 2056315) (lf 2056315)) (lf 6862900447727854010392)) (node (node (lf 105015642742935) (lf 137449758998596) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 1098956382189010958) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 7748542346939895201862) (lf 3514795) (lf 3514795)) (lf 9372026939125384740892))) (node (node (node (lf 113811198828687) (lf 8043618185729653817398) (lf 113811198828687) (lf 113811198828687)) (node (lf 1056817) (lf 1125982378402168840) (lf 1056817) (lf 1056817)) (node (lf 974919) (lf 137447141605396) (lf 974919) (lf 974919)) (lf 3195211)) (node (node (lf 10404368998033204142090) (lf 10805583898) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 59928551710733) (lf 82464848642060) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867093) (lf 137447141310490) (lf 68727597867093) (lf 68727597867093)) (lf 3473789)) (node (node (lf 3288702989) (lf 1098966829831716886) (lf 3288702989) (lf 3288702989)) (node (lf 134154915848402) (lf 1108015258624950284) (lf 134154915848402) (lf 134154915848402)) (node (lf 9298289549712696230074) (lf 137447141310514) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 6346391615862070296604)) (node (node (lf 12416639129) (lf 141300801011786) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967331868874) (lf 909805197034340366) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3490065) (lf 9076897071433748742214) (lf 3490065) (lf 3490065)) (lf 8043600158137004769310))) (node (node (node (lf 936845490254913678) (lf 8043708259921224646714) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1459212463857270853) (lf 4563812360) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925323) (lf 9076545764274534137878) (lf 1925323) (lf 1925323)) (lf 3473749)) (node (node (lf 34636696870935) (lf 141300532297736) (lf 34636696870935) (lf 34636696870935)) (node (lf 14966972619) (lf 1062931982679457804) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 135247849914394) (lf 8523817079) (lf 8523817079)) (lf 8043483056850111528976)) (node (node (lf 3288719405) (lf 134151224066074) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415255) (lf 675618012786769934) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345000124) (lf 1108000964973576242) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 7527046286976412385308)) (node (node (lf 67624193450011) (lf 1157560360539963508) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832738461) (lf 91262015455252) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 1098993765584797778) (lf 3293467) (lf 3293467)) (lf 8855355976573503766558))))))
set_option maxRecDepth 524288 in
private def p21996 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168c46a844b088a025c04a88c50e4216e417088bf06660f641c984810a3e1562170c1d90742089c1f8811d0b2a09cc13484df010a03bc30282e1039116e6011859f0b4a09a421e809104f2044c40b8095012e168c46a83a1058e0edc2d088d7044e0fc408e81ef108216e445f84df010a03bc30389690b7638ac33e8350858f167c2d28269087a008c04882790226205c13781010196225c36c88bf0e9a1d6404282c68e9b008c0488ea2858f1d3416346d98b3e1694134843d0046024413c8113102e032c44b8841089609cc2dc85bf818a1d622dcc59f0b4a09a421e8023012209e408988170896025c04a88c50e420ccc1c9851f08ad0b862dc84fd0d8214ba163c5a10b3e169446b822707e204742d188d50b2a113c13c827709be0e6c2b886d90dba1b842dc85bb0b7e1a5433e860b086a0d4c43782e10e620b1c45e83111d49210613782690902083a011cea10b72008c26e85a50b3e3a9c43288be804716942cf8ea10b72113c36c86050b42235c11383f10b2a112c2ba84831d560af42cf85a504f209cc22580c90eb2020c42e844f04ee020439a88a900463aa4095803f10813aae2cf85a5089e09dc13c80810e6a168446b83f1023a11147554ea78b3e1694227827704f2020439a86d90c0a168446b822707e204742d188d50b2a111426f857509063a9c755c86f00820bbc3984ea78b4a167c225827904e602147534ea98b3e1694227827704f2020439a844b04e623a40108ea781921d62750c59f0b4a04742d188d5089e112c13c82770be23a843ac83a103b202f4040873500420af44544ea581021cd2751c44b04f209cc0624ea1889609e413980c89d3b047c1f8808310dd186e358861a9d2b0e140e4464584c202f432285f38d8a17ca747c64504c127e608f80bf00f2274e2f986c50bb526f60be84ba9353083c44b463d8dce18f22fbc69d0bed240e2d2859f02f612ea437c22701e51e56270879488eb11d443789b5055226e247fc45b13a523de3078692916710d42eec5f30d8a1a5a2dec5bd0bb9183e373860e90e711dc25d487188b6273a35dc6cd0d75218e1968e2903291ebe74789f888eb21bc15884748bc316942d0859f0bc21ebc46b483f878a3a5a415c9bd05b227823d7c489108517862d2859f0bc111d615389cc804716942d1859f11aa1d6441588a908ea008c48145e1890a122c42045c18b821782398ce9504ee09bc0b5859f0b4a22cc43187311d2a168445b844504f209bc41f8487123a00fc07c87ae8d5f16f4357486f91fe23dc152890290db024421e827904d2044a435c44505dd2196225844506c51c862cf85a510de168c438886d10ca11c439085a110e6113c22289ed090a0bbc435486d889e112c15e474d8a7e083a390c59f0b4621c422584450e421d341cd835b10d9214e1e589da8993062418c84c88f2b08842ba474d8e42167c222827904de26a43ca8e9d0906167c2d188710b4221cc2ca844b04f209cc42981d90e9926a62cf85a310e21684439844b088a137426f835d10d9214e11383f10a6615d4360881d8db61b62390c59f10a6207474e844b04f209cc48188630e42007c3a6c0c90e99218e227827904ee020232ac68f0ca9214e2d285a108ee128c2cf85a310e221cc13782691d3e115c26c812b10a613844d488629d3f134c22b45f98b8217e23cac0f90f293a762cf85a310e21694233886e90c7082c43149a99402080c4d44e9b88fa157274cc03705813a5e1018e2a9d2b16942d0847709413a4e1988675800619d435585ae9c9716942cf8e4a9d23000c01485a70b8b1b2c2e24e8f88b227b2746c38705393a2e1e2832e8f07080c0cb4225844a086c10b8782844b1df411287a69d130c8c15a4e8784d210f408a4e85828205f2741c18d02820542740c4d108ad39fe22e8aec9cc316947304e7d89aa072273dc3f905cd25364a68459129113362d284cc9cf313547264e77858e0c2a321c64304c139d619c833b09b20f6a736ce6d04c1044609181109ce713542914e7184060662737c5c10d3d07160a081c48d8716ec361467b8db619ea34dc5bf0d3610d2736c6410dcb1b9c37245eb8d9a17aa31dc6db0c7539ae1d8853a9cd30cbc733c0e31ccb19cc2fdc6bd0bf5398e103873e9cc30c9c26640c7824e031c225827a9cbf135422b40c1824e030272ec47908ad396e124824d028d39660a78144848b09141044e578d56188272ac2c11c37386c0ac40c7824e031a729c2c31ca319843394e4f8d7a174a726c47d08ad392e23e84b88b1f165c2c74e498b320fc413080f30c86391e36d86049c8b167426382610d5e1ac43234e438ce61b3e35e86ce8d071b9c3414e418d5a38fe37386689c7b1874351c6cb0d4516a630e85a90d4612422f6c6ab0bd938ee71182c48b5b16b40014e39806a05c40ad46259c4217ea2dbc5b70c4916ce31185b1800616cc2d84e37858a386c70946618d7a1982327c64f0d9618ba71ace170cdd38ce01680e50095178e36585e29c6300b407280e09c5f065c714832e8cef1a3c33b4e2d8d5619d2715c331033238a633b868f0c6d27fe4ff83451379172e36585ca9c4f1aac31a4e258586388e00186611c431af42d64e1f807a0b0a70ece190501386e31186658d1e199270cc65d1c2f1b2c3274e158b46167c1c285229c2700e40ad461f8d7a187a708c387067d) (ReplayFast.packedGroup 6 0x19cc0d881ad0bf6187c33080e301c205640ad82c51c3e088c0b0840d00b20b5c42e866d05ed1a9622c886e82df055c0b78643103a15c424846a188b2117c69283650a1a0a741788d0b007a330434fc3c704020b140cc86390ccd1a761e383308d331314349c6af0d251a3e1fa83d889d70c5c2754279823e09e21dfc11d077d193608e8e488c7f0e7436c46078b32181a2c6c59b0f2907160ee81c48a67166c29945318b3614c2078c11d01e103be08e80ee81e70474079458b8b2e162a2c4c5970b19161e2cb85868adf165c2c4452f8b3614ba090c5990add01e6090807880eb048403a40bf823e02fa05dc11f017502f608f80bc8ae316642b845758b3215d22b6c5990ad915ce2cc8572898b1674262462d8c9a18b2306c64d0c19185634e86148b6b18fc2da46398c7e18e2300c63f0c0117a631f85e88ba318fc2e845c98c7e17222ffc68f0bfd179e34785e68b9f1a3c2e7466b8d6219aa314c6b10c511a1636286848d171b6c34546898dce1a222fec6ab0bf9179635585e48d2f1af435245cd8d7a17322e3c6cd0b8d1a5636586b688cb1a8423244358d3e10d2349c69908691a4634b84348c931a5421a46478d2610d2208c6910821098632482608b4f191c13040038b4e000a2dac5b5000516ae2d580028213046c084410b8236042a03bc12100ed043608d810c8cfb105433e46258b421892441c5a31cd5128e09084a289931674264488187563a2243ec3231cf50206094808080f704a403d407f825201fa07ac12501e9045e09181168227048c08940c9824e0322061c1270185160e2d085828a7b168c29e453b8b4614ea29cc5a30a7114de2d18536822b048c08a45938b3e164a2c0c5a10b0115fe2d0857e8afb16842be46198d8a1862437c201198118d60cc863502b1219626182f10979192e13084351cde192a320c64104c12176130864d0c95214e0cc815b0c6b395c31a455d86120a72246c47d0aba158c24684c30975174e01985d290871ab4313c6e70c4d21060d381988e6b1fb443e80550e4916be2d7800283af16842cf81d68e431c843a685a10b3e1cd202dc06b00b5175634785d49053118c4e646bf8d561afa368c6ab0da1208e411885312ed208e1e483c512e5205e2d1859f0046234423988288f83111421e83da8f7f16942d080231196150c44547bd866200ec33a478580760f2c1624777807a38da3acc54d1c860cc23a6c5470a8a01f239ac7211176150c45c47218b42167c43f88830a82220238cc03d1ca91c0602a80570f99174e07e800d00ba000c71085d28db3047404281d5017d13ae0108185007e27e215cc4eb08ad0ade15b8449057119f618d8e768cd30c8c1fa8452898f1674263462589ea0fec2bf460b8b42079c27885388c0f089c2b9460588ee13022efc11b061a01642eec43511ee04322e1c12100820fbc0794559823a088c01f80f28593000c31280dc84f307641d084350bba02ea0ebc4d50ab101f62d0859f0b46236401185a504f2113c225827704de020439b807d116e075c0b582bd094222ac23d8471056b277c4dc82db1235075e2cf85a1116e210c02182c880fb113c03e844505ce0bbc23d81d705fa0b1a0ebc59f0b42113c0eb407d8b42167c13c844f04ee01f403f873681f3135c70a407d8b3e168413c8273089603243ad807d088a09bc07c82b50f8202141b188c083af112c0eb42b5921223bc035892283af0ad423a88aa8297075c0a545bb8d66156e34e85de8947062418c807480fb167c2d0844f08960af4455807d08e90efe1f8886f026215d2170c38701590b262d285a105c21cc2098c6e101ef1a7430540c7899e115a03ec07d04de09a410440c5818a1ef43d480d90eed03162dd87f7019a224203ec44504de09e407b85a30b42113c21e827700fa0b241ed83d909a613e409880c5018d0b26222826f04f203dc2d0859f089e09dc2688559090211e4175816b018f020406340c5889e111416484a305dd01f603e85a10b3e13442ad407d888a09bc13c80f70b3e113c13b860509522244062807d1d0e1cb43fb80cd121e24a403588f4818b167c2548891088a09bc13c80f70c0a112c21e827304d20efc4c385c312e60f144bb85e1018a044c4a987570fee025404b87211d2a22222e1c44f088a0bf416682d308f60bba1dfc04d0b3e168444e822707e2224426e82870046165421e827904d203343fb81130bc2181c4f58571078e0efc36b89e30b860bf43348883061e0bd2303c3c9122e03944a345e189a63842254c4a9040e1782302c5a10b3e1f043de87a90a8a12a42f0c201136112a64c3820312d1128e2d285a10945031e2d285a10e6212a42f080c68b7f008c2d1859f113611cc41145bb81a6032c40845b9840a38aa199c20702b10b1e2d2859f0971031e2cf827704de24740b580c70e02011438c40c78082010c3c240238b4a167c222827904de008c07b87be8047167c2d2844f04f209dc139826f04d2008c0488081018e1cd43ac82c70e62010447480b712110b8625485e112390b1e22782c7088a0b9a163c023012216942d0859f087a09e413982690226205c16388cd019a1d343ac80950e420b844c384811cfa155a170c5a10b3e169446b826f04d214fc2a289a8858f008c048859f0b4a112c13c82730b7e0b1c2cf85a504d210f4011809104f2044c40b85a111ae)) (q (ReplayFast.packedGroup 6 0x22561b283308f7f1efc4fb44a188ee1282413c2811c2e1872410c4d708ad205e22e898e8d8300f436047bf88b2280a360c6c105811d363df8467119d16fe41085bf0e9a205a410c5a50b461684413874d0a82225444c84731041209e2d087bf119e11cc4138543103d233e2d185a1114b233c2a1888c90e709bc134820e88df0a0470c8e5488d716942d1846f08d62292250c8730b4a1684227844505ce128243cc47708ad21de3a685a10b3e21e42a088769343116422d89d69127385c14146eb8dd61312439c47b1d0e21cc0ebc26f04d2224c4e689f708be075c4f9489384de09a422c845b13ae27640ebc20903ad21ce23d85a50b4212847438e8908f621cc0b685a50b3e0b5444989cd123612e4181802f126e00444d38203122b16cc0ad48938a7e16942d1826f04d2116c48a802f04162684101815b0c461954140846d08d2224a744ce87136a116c4dc4e8788f639f62d2859f05f612e273dc6d10c4139de23d84569cdf20743244e6b8d5e182272bc3c50661395601e82c0915700ac455465f8056197a724c38d0a511bae35786ea9c8711e47404e37805e055a711c02f040618d2439c5a50b3e21ca710c1e10a7538561f983da849b093408a418f80d2018c0c7808099fb002454f4ccd82da225a614c2bd08760e4a5acc3a901912c4640e864293df0b6414282c306820edc19e49b18b6605624d4c5cd0b59016602c891788fa08ae26c845681bf16bc2fe80de831708ac0c5827a91df2bac1a78b5080b30164241803d08be11644778dcb1b4a0b6455b891717ca25de00288c0922f05ec48b497592ee25d413d4995840233da4c9c4d109ea157a4b9c5b302ad0166230805892d30e3c056495385be0b6459048d5868a3072337c2df05b22c4213ec27d0ca2198416082f10cde0a7203fc0031c2e235202cc48300fe01624a3c2a714d50c7e18f8298925300242da49239cda162245bc2b1116d247633082c2922f11f41848299053a12f41d28327057922fe23088be91531414454490f869e235213ec27d053e0a6c337c3650cdd24260b2804891ef0cb447ac29f06ca0a6a477c45908c2016469d46c18d82199a420c841028d23a614283410679235e00385ac91ab0b6414248c18b5a22ec33088c0919b0664421ce270b5d09960db8198839b0a64421829a8397073413281ca91970edc19e8341118b141414248c18d760b0245fc45f08b2349245ec46108b2345a337c32d0ce619bc3308e1705821aec13e48bb8a0a0a0245cc0070b5d220e16288639ca20cba421c30507251e560028b808e670d241964729878e218a2eac5d50c451b9e33a832c8d8b174432b46c18b6e055a2efc1d90c95155642181728a9f17ac053450f8c2a0982283c50709cd141670b800289cb05c40ab407f88b201fa271c2b114c9123605b8007014b02942f685ae877316c431b819486cf16d433382c083f307740e441f18d5e131a0b7c19f032901fe22f807f1aca117c4e5803d19ca0f1c10086bd0a1a0d9c1b9836b03321a7c42986370bfe199407185df058501fe0ba847d007a01fc0b781f903e20bc414c8e61097a05ec3ca8679150e2eec00285b482df05bc03f86bd02ca2c2a1cdc54f08ad05be03f803d02de069c0a3816d02f6055c311861f0cee1a745358b9b000a16b20b7c07f02ea11f401e816f03f207c417882991cc212f40b681570c4619dc3ca41f98cc638b43ca41f1858a0f1c666416f80fe05d401e863503e21ac423e853f02de0a6473084bd0a1e05b40ab86230c3a188433b86a31c4e0cb4198819509c60e6c1dc81d316b214cc35086c1103a15c20b7c30902dd05d60ba814d028505be01e863503e207e40f786b108fa14fc17884e505821b1432e8667091a18cc33986a30b6e166c0ca832d0662074c27183b913de05bc5f744e585be0b6459a407f89fa0d9428683730a0a0a74178807f19161a7c637432b8d2a18ba03fc6e702ca0d9414e830905f20bc414d86b108fa00f4272832b199a0f1c16287770cc605b42fe81470286038c0dd814d1776220c03f84cd00a612ec39985550e510cae01e869f03320cac67e44e5853a0bc4358803d09ca33341e382c50cc638b445d44e584022c2a195c6370c5e199434a82c505820cac24584e48dcf0d9414e82f10dce00f40ac86230cca0b141e3863519991b9e1b2829d05e200f445c88bd199a19cc1e386e6917b0a7435888b9199a0f1c45dc32f1b060d2461448b9861200f410088bb117229aa45dc2f105820b7c58548b99736001471148b785b20a02455c06b0091064e18f8193099922a616c83470509225e0d3814691130b141b2886f85e20a72432c3c705320a6c178836510c70b14728869c8f2b1a7466646e78cc20b1236dc0070b611b662e786228d9b05ec0a146cb86120a62362c03d0c3e198434b81570582123c0b688648d7f0d240cf88628d7b00f41e3869d040219cc715861f034e056c0b681468d770a7c17882988d6f0d1c0d8450f897a12e40b6858502ae143c35f86208cbf001403585ad0b9a0122246c65f0cba198c33386bb0d4638b42db850f0662055c2c283b702da123234fc03d0d3d1ac623e8e808bbf0b7411f85de8d571a6c37646a582e618a42d346a182ca0b7c248405988b2016468541b1865a06b671a828480b3116422f8d450d4226544c9803d0d4a33041e3869d1c56) (q (ReplayFast.packedGroup 6 0xcb22d2c5e90cad168e15e829a8b4304bc0a1459f854a0a022cac34507a9161e74d856109a2160a210c4210496164a109c299053a104c1094513883e0932281c3c511051406737857089ef174435444ed85620a0225cc6010ccd12a60358026894305ec0a342ed9aca0a9c6ab42e985da110c17444898b92195a242c2a7050111d605b802884270e94109446d9ca20cc2235ce210a26115a229c6510cc23a6208bc2490152107c08b444f88461094260444b87961532222c34f05050f561ea8284887b19e4196441d806a16d21eace35065d0ed6231898885bb107c0884193897613040c98142858f0b6472a42b389020b420f0c1e10a7909ee1d3853a84ef0e2426b833a83d707ac29e41d383a613842974047883a092c29085928003000400c804683db0ed40f680c884df0e3414e426382ca242436c8e36845b13b4116845708fa16020c5c3d305a1008e011818a8427008c33442118046114a0ebc02304f501f610882630425008e011807d090214fc0eb42698a0a0a0a03ec4a905ba11540118e7d094201f44e7845b13d9055616a83d480fb09dc13784a102aa05ac03e415580460b7422a8e7d089e112c1598475091210f4412407d85ba11542d2859f097605b401182c7060639f403e826f04d2055430e86210d461b4422282d50cfa124410588350a8220c2222c2dd08aa008c03e85a504de09a416883b70a96082c25c8832887b113c250886a87ab0edc1684359916a203a172c0cd0f4d0b7601182d788fe115a15ac84d109e1504423407d80fa2764011847f1cf901f622d89f680471ebc01189f700fa258c15a87bf08ba23240e1899a848b059471b407d848a0b942d185a101220b5c03e82dd118d0b9616b807d0e320b9412280910b4a168c24288c305bb0d6472642d785ca008c451407d85ca008c451871900fa016423640f98486162203ec36500460ad403e836905ae03e448b8a0285af27ac1ea89e880fb008c1b2843d0e320b9403e840908da0b7416b85950d361bb42c3443d91c623841eac5a30b3e39ca1acc44b087a13644c742e5848a113c22284a105ca1c642d285a3116220ec13b826f02d509ce1a281b0848b11ac04880230942113c2258445087a09cc1348731048a0b941ac84cf09a20e4c0e48a03114614021acc5a30b42112c222835b09ed0916281873106b2168c2cf84d5048a14921acc02308da1284227844b088a10f450089eb07aa0b941ac89c111460d144c388ae8a0709a4139809103921cc4436846b0e321284227844505ca140c27f882a8a0711142258359012210f41c9850113d227fc3fd88ad013e219a280c5010a0621a2398c46b00460ad407c87c709b21cc23e3c2b501f211ac0118e4d0e611f1637285888f831eb43fe80cb10f51d7e3af87c701a61f123d7c5a10b3e111421e826f04d2393426c820907ae3a6a3a6c05500a61b02398c4ff140511ae250844f088a1c64175846a8e4305b4420471989421ebc01184a11cf227f2235c07d0e61008e011882308d61164236802307960ad407c8982804714fc222843d07b6008a2dfc2c505e2225414e4023804611ac29f826f04d2083c3a6402388d6168c2cf802308ce2342245c6cf0c3e0564245854a88d711ac25089ed08da14fc2278445087a09bc13482e513720b644bd820f07b6081c43d446b88da0f2c4bd42b588d620a415a430b840e056a15ac5bf08d612844cb89ed056a059448d42b588d6113c21e830b120611f44fb846d05e20ad438c820712f516fe23589970b7e392c23589f70f8221cc39045bf88d6273423685a50b3e0bcc25f817b126d11b6236846b13bd11b64ef85a50b3e16fc25d847d13c6115440b8147034e12fc2d1826f04d211b422c89e101f2148c4ed89a304160d9414a88771d2d16fe40b817b126200d44ef846d02da168c2cf8445087a09bc134845913c203e44ed89a31cf2278c1ea820b040616fc0ad81410c4614a4292867706ca115419882c7052a21da464c5a30b3e392245ac88f01961eea453c20310a5205e40b89de9147128446989fc9077168c2d088b5090e20ea450c3c7065d227e01d82c490e31b0c34846979c36387a0ebce7d03ad16e61e485b88bab1a5c247407d8046121403e405d8baa017242cc7ed0fba026439f48378a821fda25cc485105d11ae2368871089e111425082e508960acc235898b11fe12e416c845b136912262d285a1091112e62d285a30b42227c45188a1104a1384239883709722162438c4a110e111ae250887108da12842d285a1089e112c222846b05ca0acc41284898912122c45348258b4a168444f8487114511ae23584cf134111ae4c5846d0942168c2d0844f0896111427c82e50566116c23589b505b220940958836897304ac412446d8b4a167c227843d08da232423e84b90616240c467498b88b6270a467c45b08ba262a464c46d119e116c4ec446d919e26b423680f90f7d11b646789ad13d6111421e83d513c611b42d285a308d223244c3c3c7130d26b614f89171c9a13544de829b06ca11644f089e9135a1af44c14865807621924dec5a50b3e11f425c85a50b3e09dc134830908fa26f24d3c4fd0b15263e26a8392848b16842cf8445087a09bc1eb82451d35234e4f182d91381233e29f84690046233c2a0846d0b4a168c222843d07b62322467c4690b4a168c2d0846d11a5) (ReplayFast.packedGroup 6 0x1aac0ea81290246032c3838187003e086408c85970472102c42e826101ca1bbc2ad807908561622067c12306ea032c09487070d5607fc08c812504da111c34280cf04a2073c0ec81d10fbe20343eb88e110160c6428b80c50ade13f428c88090812162c376869b0e86221e27885828adf1134138853a8a2f113413885170a75033e1ba80cb024607fc09280cf046a08cc11c87cd0fbe03140a084ad101615bc414c27104ce071a2b7c1230b22145c406846713e9033e1ba80cb0252048c38380cf0ad306242b740cf86ea032c3428123043207fc226811910ba1b8c2b487d7019e20340f584dd09e21d0c2e1c571101d033e1ba80cb024615a43eb86ab02521c1c08c868504323a3c2f982610ab61eec470880b01ee217434086e3019e09b422388290b06137427a880507d60d4a2b4c11906ea032c34282191d1e17cc35580830ad202fa1a9c085017e170c1a98019117520a61ba8219019607fc09181250e86203c303857109c2121c3eb812b0ebd1eee01083170f7302fc343c0e500f11a16091859d0adf2384405456986ea048c06586ab02521c1c01087f90a5f113422882bc8817007c0c38829017d0dd6223826d024a0dd43dd85810b061344205855108ad102e09283750f76111c13685810b06134423e8560878713fc2c54375824604943b782370d56086c1ba87b903b2049409486ff0232114413a84cd0f6e062418c8e45024a09d422884cd08ce1eda1bac21b0b32048c092876f046e04a437f86ab03fe1134138811908a209d41ba80c5099a14ec29e87b709fa13740c4856f0dd21bbc40e885d0ae207441f4878f072f13cc3d943758ac6113421f827104ce0dd42c9853908fa13442af4375824604943b786ab03fe049c28b85150f2602c404a859112c107fe21f82670a7e0e5c2c981ff0a2e14541ba82070246049c223826d0a7e16040948119024a114413a87ef0e4e223c3d08755110e217c2cc83f1044e0e6420581cf0476133444581890632192a1bac53f087e099c2c984fd088e09b42c081230232049c1de83c90786095447f82e50b3214bc066893110b21fb41cc86910d0a0dd2297c5990246049c0588129023204943b286fb0f221e7c04a81cf04760e641ba895d0d0e1a0c2b485f90c82191c03980bc84ab048c092852e83ff0e5c223826d0a7e1604091812503fe0954297c0d901a615143ba42558a7e10fc133859309fa04a409287a504aa14bc49880cd0df60c6418887a309561e6a297c8ff07420764223826d0a7e1604172859907860ef40948119024a114413a869b0d8e133429785670c9624dc06686fb03121e8a49bc12902461c140c487f084ab111c136853f0b020b9447f843f04ce164c27e893704a91e9609181250fe603343d242e58246049417249378252049449880cd047e1bec3c38319095a1e8a498c12902461c1418c83110fe212ac3f448ff82460494093873b019a1cfa12ac25304a209541e183bd02460464092845104ea0e8434d86c70d6613342978565098a1fc406687a283ff14fc21f8267072e164c27e844704da160409481230232114413a8127099a246c0ff87ef0e4e223c3aa888d1116166411381d90742062418c88ff0b8217e442e810301fe240e25180e5017507fe0948123023207dc0ff86ab0196203440787071206202a48dc1290232049409387a10f761ee437f873d0f6e07dc0ff89038b3207641d081890632217447fc6c90d6a14bc2b284c490e31ee4065880c8e87032c1f8880e8d57048c09281270e86032c39e45318b3607641d088710a610e5e223826d0a7e16040948123024a114413a80c51192231c39383970312238a1cbc1250f42111c136853f0b02223c1f8822702461fbc20782430b2e04642288275072e2174377858f09fa1aac471c4cd11151aae08c81270eaa04a4393844d04e20c6432583a10a7622321cbc1230fde103c12181270eaa04a43938597089a09c408c81cf03b2074442f888d10ae238444583190a76079c27e8519110a163c44383970d55238622882750999234e03b85bd0b4d233e04a81cf0a1e0432464c123024a151c2a18358918f048c092854105cb0b943fa48c392e222c648682df12f922be14c829d053e0d9438c45a3863a168a272c03509c9079e0f384f30a7922b601985b4914700e42da489583861282394c03b0e510c7614d831d0539224e26a84790ac1196632c829280bb01740ad4877902e0f24733431b85a20c6c1694873807a01fa2bbc47909a215dc2af4697805e059416f869690db199c16240018002022a435ce2d10d11096212859290d30d1c1974867870a0a72426c47f05a521064268840909f0dcc715484d805a00ac4934841920a00cc48640638252048c031483b8252048c17e8062906b00e4017890c85c3048c09382e0906700f401c89709057264423189c4905317cc747420f84da099c1074825844e15c232cc8930cb1208e1c481c683c70ac415288fa83b7078c0ed8144803b179c32a85b1011a0074141481787920cc23fdc1890632131a3e3c1d9074202f44e9807683bb077474147bf83b214ba3d7c3c9065d0e8e1d583a305351cc60b4816703ad1c6619686d99c6a0a0a25fc2fd059d12f614e84bd097e11f4023431f9cc20c7c26646d185320a741d282bc8cfb120472f466988fe180618182ce8ba306fc0a345c986e2)))) (q (q (ReplayFast.packedGroup 6 0x261474d859108fa157c4c084d10a7225fc3b980d18a5a25e2067c44d04e204a40918119024a09b4223812703fe033c06880d901a61ce437b88e10ee2167418c81070282031421482390b0216243ba86e90dca0f9410d881d0c8e15c41d084dd0a7a1dca0a0c107024a033c06880d90252048c06986f711c21dc418c859d023209b4223814103a61fec359869b07ca0f843ba876b0b02160c2a882b883a7033c06880d901a6050408381250252048c37b88e10ee20c642ce81ff089a09c408c826d088e088427e85910b0227ec3ba83e50436121c32486910ebe2074361857109ba14f43b9847303a61d74095876284430494091844d04e214ec23387728283049409181270e720e641d0876d04a21dca083c125019e034406980d9024609b42238107043608543ba8763045a160a083c0d1019e03640698123024a101406284030ed212dc3b08235024e1ce4200876d04a21dcc0ec81290dee23843b88319031204642338e4481a304a4091845104ea041c382835311c2033c47f80d10f4a0e8408c8123024a041c3b283e70282088406284050d361acc09487050fe21fec0918107019e03443d284670fe108862288275099a048c0838141019e23fc06887a5074204943b283e70232088434d86b30fe224dc23384c684a717e42e087b88443033c06887a50246041c21f826708020f0420187ed0fd212ac3f884b1047a08842c9851b08ad08862c88220847b048c14a82fb0fca11c44ee4221889a10fc1368447071e13642af8253067903460a08123020e033c09283750442034420084050fda094406241418246041c22882750b3a0502110c123020e04943b280cf11fe1134138839d07321fac3f68251018a238449b84a30a7614f40f3851909de1f443ee82e50442020c0e8823d0c99128e09181290e0a04943b28451088e010417787e686eb048c094870508a209d41a9c319028103460678123024a041c3b283e70232114413a869b0c9210d43708e470cf617042fc80d1028313343f840d1819e048c09281070eca03441f381290e0a23fc0ff844d04e206240a084dd0a79050609181290e0a04943b2826d088e20943fa858309de13c43f587d103a2087c3dd8352820f04a409280cf019a1bec47087a30632048c0a080c50b2e041c20388ff03fe1134138811904da111c2c486ed0852160417283e50d360e843d283750a7910a6136844708fa161a1bac4dd0dd220743768119024a0f942b8869b04420e743c584f30f39050609280cf019a114413a8141099a1e8a0a0c107024a033c06688ff03fe11341388123024e05041ba87a50a2e09443c880b1012a25842c8853a86eb04a409280cd0df61e1c02983190312167420388ff02320e841ba869b0c561acc0b9845d098d0dd6092826d088e0f943d383750b0105060838141019d0dd62a88374828304a409280cd0df60c642ce840711fe046425984b70f3601541ba81410f4a145c12887910f3e02541cc85dc82830e840a04375824a09b422383e507c21e9c3ce82538572160a0a0c129024a1bec18c81890b3a113408c84510d36191c3598e3f098e0bdc238828705761e5a083c129024a033c06686fb01ae23fc0ff812304a6090c08180ff047e08ec06287870f2212b428b87a30f4a0c643e38019003e16c43bc8617028204fc4cc85911051033e067845104ea041c471414b90fe12bc42340f9881e03e2083c127019e1d540a5888d074207641ba81250f4204a439381230fde04640c48319020e02ec10f822301ce03ac42b883113f2102e00f812b103d041e093875502521c9c09187ef020603fc11f823b0f8e211c42f80e9803e077440f40bb820e0c640c4864b04c203a4076855b0bee128c07e80ba820f062408341d583120e840ec822703aa041e0838105020209842ad85f71205075611383f1063206241d081d90c9610d408180ff0b82128c072827882970dd406781270eaa0494094872702461fbc0ff844d0852052c0ea81cf03a2207c42f885711c2145c44580c50632103c0f581270eaa04943d081230fde046426e84f309e2221445a83eb073a14021bac0cf08a209d42ce88e28297033c28a84290296049c3aa81250f4204a439381230fde07fc22682710232098432185f7103a102c40f801f0c7e22141ba853c8817033c28a8429029604a439381ff11c2102c18c888a8a2b048c3f78125048608ec062851710bd10a609280cf0f42048c3f7826d088e087c1138857110e22d2205c1270eaa04943d081230fde113408c82610c8617dc40e81eb06ea22141f5839d010a192c08080ba873f17dc2ad839f0f750dd626e84ef116a0fc42b8414b82521c9c0c488e11115033e0ff81290246046409286ab06ea032c10c8707019e10a4218842d073a0e641d08805101220340a58251018a102c28a856910b91456226812303aa07443e187d709e607aa205c44d04e2048c37786e30b1613f429c84dd09de170a128c44d04e2145429d414b8246049411982390fbe145c06240cf82460dd406581290e0e086435581ff0232049406787c3003e061c0ea8251018a1a14405859d0632102c11987df0a2e203423985f500f2176c30c814a8beb07540c3801f01ca02fc2fa861b0295102e0ea8187003e0984205855b0d0d1a1609481230e0e046425584ad1002019c3e683110e0208d446e88d284a3) (q (ReplayFast.packedGroup 6 0x19c05882b881a316442b040cf88f20e6a058c5911125019e05c843f04ce11dc03380b101e1019e0338985089a10fc138826d088e099c2bf897f019e26042c9853912f214b445288d0819f13f44bf826d088e15fc03389850212237c226827101a2042c08381810a7a033c0918119024e1fbc3aa888f11222234121840f0ace163c0ec8e6c8217048c094858512ce080c3f7854d0e4e014c36981d3124e199443f830312e220cc16240d1819e211a033c26d088e03442bf806681a302e423b843f04ce05ac058c0c70b25019e0918985017211dc21f812904ce049c03381070b26259c101870508ae146c28e80b10e4a1c7c04f895080cf04244c280b9087e099c0688593021607d4033892683eb237c241844d04e214f406781230232049409387cb0e961e1c203805507ce2114255835a821702e423b810b08ad019e09189790252019c18483748217048c093851b0a3a259c058820312a221641608053124d0346068897f11be113413882510a7a06040918119024e0e3c0fe81f50a8a1d6c40d88d9080e014c15a810a871f06040918119024e1fdc3ab889d1136101c029823f0216159c15ac1d90a1d0346091897f089a09c42c28547080a150415a87f50482014c08586150dda163c27e853901a1094615a854510a105f6181884c81a3034444c4109930a259c101810901e2041c05c847712ce25fc0b6827504ce09440be838f0c66187c0ad883307330c0c169438f832e067c49e425182f6249c486806b11e504260918985087e09c4094826d04ea099c0938593096612dc084892712ce080c22b84d70a3614744ba829d01621cd44b6837112a104260bd896508ba25e2078c1070246261405c8483024e13740b5838f08aa259c10187ef0eaa22440788243081e222c18c813109761ab40b6860f0216042401a809510a504c60c484c481e304943d080b9090604c4418849b093a223c43d83f1044e01040784131824a1e8405c848304a2088c01f8499111e0fc4078c575026203c21c7c87901710d6e424884b07420d4e0c483190d3105ae0b5896685d70e842ef416b930a041c0b580b904e209b413a826704060bac486802f02b2188c30f8e7712e20f144ba85ad11e61b6c00589510bc225b2175c9850406041c486812504a205ac05c803f0f5215043d3849508ad0946092890d008600fc3cc416b84e209b413a826708aa133c269896712ea080c1e2897102d6099c136827104ea25d42268125088e24344b5803f06b624f41a3879c82d7048c4c0844d087e049c169890d1c46069c0db895101620bec1c74107930a041c4b38129024a049c10186f30df6094438d410784da04944c28129020e05ac093862512ce080c37986fb0e46021449e4107820e26120b5c16b0a8a1504396416b8e56151c39b410782521c9c067c20312cd02e605c80cf12fa04a41368451088e09d4486816b02ca041c17588c30e21041e09280cf017209d4136816b12fa24340b281290e1e1c541a9853f0df208641f38107080e049c3788271057e12041e6868d0c1a03bc04180850e1a1c4c4c981a486a704a413684470b0226142a287168173033c05c88b106a625c21bac45b12d90d4e16a847f05a102e6067897d0172059448640b988a2111c05c82eb019e041c486835300c70c0c0314353805e249c029804f0b6638da160c1290246050205cc0cf024a041c4be826d04ea049c486816b005e1dfc3a48839105e0f9c2038237043202e44b882b304da111c2c089850a8a20f205cc8df02321d3408586110c26183c72385bd01de0b0418881d30c8e055c05c861d00ee1a8c0c4848e85830b04360865d0cce060435185b5091e006418c8076844311b416141078442041c06785910573260422c8978845b39ac07742218852041a0ffc1ff0a8a150c40841ff906e1fba083c123019e26144be81070aca25fc21f826703fe08b43f787cb0a8208843fb422d887e048c13385450a861f3440882218b2612cc06341ff8246033c4c2897d020e15944bf843f0252099c11085450a861c1c40881d30b2607fc40042218246033c4c2897d020e15944bf843f0252099c3f787050a82074c3fb87e90b2607fe25880c6820f048c0678985088e09b42c081ff020e237c40787f507ce151c10c881b044207f409181290e160c640c481270e8e113408c8e4504c203dc07780850106201c3ed81e708ce2062110c12702461d1c0e781d90fc6145c40c41d382da04a409182f103a507fe13a84510246111c13681ff0b02033c4c284cd0fe2202c2a2881483ff10a40ff8107019e048c1368447024e08844708745102a08b42c1422188fa1644091844d04e209b42b1855f09a214e44bf82210956200c27081a50fa507fe08380cf03fe114413a84cd0571074e03381d28573111c1368123102a160c0938745045b08b43ec8251810624f20ffc5631d360bc40678123089a09c4094859108fa26042af84d112ce14e40ff892700ce12b40bd8965105206d43f041ff819e25fc138812304da07fc11084ad0f9e13840d287c8844309c4091826d102613840d287d883ff09c4094812304da015c38484e1034a1c0a0a0c16d00c1041e0928123019e041c0a0877483a7015c4934141888e09b42c0847d0b06049409181270e7208b415c87630ed6021c49e4107824604943b78765019e113413885630a8a) (ReplayFast.packedGroup 6 0x3b408180770bae03dc37289a68207049c092873d02521bfc010801901f322ec4df40f781d2049401f87a10212086c2cc81230ede08dc093873d0172120c2268271023217642ad881d04c204840ec84dd0a7203c2076c03f024a048c3b781290dfe01543d880530f12019c07580c501d202ec3d080b9090612bc07c86eb03e903ae0928123007e1dbc09486ff01d61ec40768053096e1e22076c03f024a03ac3d8810901ce0fa43d9812300ce0fb43e084270f42086c2cc80bb0ede08dc093873d02521bfc08c88cf0f26145c07881d90b4e09842de861500ee043401080970f561ed414a888081d7049401f810901ce0fa43d9812300ce0fb43e084270f42086c2cc80bb0ede08dc093873d02521bfc08c8055119e1e4c28b80f103b2169c2de866b00ee00843d5887d11020afc14382f481d3049401f87a1040e019a073c125007e1e84084821b0b3202ec091876f046e049c39e81290dfe019c08c80e70a86031403a87b100aa103446782eb0f26145c07840758a7e10fc1338123024a019c084803f0f42150c062859309fa113413880750962031c29e891a81cf049401f87a10436166405d81230ede08dc093873d00ce02e4241844d04e204642b986d70dc21b8c372885d039e07640e8879301e21e3c28b80c5081e162c34d84fd073a0e5c29c40bb824a00fc3d081230ede08dc093873d02521bfc03380b90906113408c8433085e0c5418c83110f8207d43d8849d09261264084822500ea15cc371885d039e07643c9846b01e101d60338123024a150c020c4ab018900fe033803f017601040fd8074808304a40918067007e032c38380b90b3a16640fa880f09321ff402088da817704a40918067007e032c383818103121f340fa84ad0252048c033803f01961c1c0c481f5017204940c2875f0936042474d81ff040226ba03ac12300ce00fc06586ab0172120c0928075039e07640e887df01e21f5c28b80c5010a04243a188c90c0e1b5c37280bb0812202428c856e8177162c27e856e810b02e4226826d088e182c27888930afd01d6094812300ce00fc065870704321aac226811908a209841cf82bd0ff100fe03380b904e204a40918119024a099c09387ef0eaa1c9c073808503aa03c42cd83a1007e15dc0b580c50486103c05d888b08ee01d443f84af108e031c0c080530b4e233c31480b102e604d40e340758232019c09187ef02521c9c093875503aa03c42cd83a1010a039c09280b9007e15dc0b580c5048602ec445840f01ee120c188805500ea0614418849b02120fc434d86e10ae901d62d3864b0b7a03b403a403f824e1d540ea80f10742166c04280e702521c9c09187ef00ce046401f888b03120c6405d810301fe08fc11d87c7108e03a4058403f81ee04a439380eb029620c401f891e81d7049c3aa81d501e20e842cd80f701ce04a439381230fde019c05c8483023204940c281811062211c075849d095a042443d80c507e215d418a840f1cdd075622682710a7a074e0e980b8810b03dc07381290e4e049c3aa81230fde019c05c84830232049412e81cf03b2074405880f110ae145c062840f03aa13c42798109110a0fc41ce80850aea0efc370803f00821a6c41887c10632127444541d5824e1d540ec80f1039e02c422681e081ef049c3aa844d09ba03dc0e781d90162078407840f7817209b422384dd044e223c2bf8479024e1d5422680f7010a2214115835c81ef04a439381d51062061407381270eaa019c08c82c5086210b41d0855901e203dc28a8260858b04a439381d51062049c3aa844d08a213ac15e8874858311342238362844f13742268271044e1374226844709be0d8c44241d589ba04a4393844d04e203ac084814b030e207c29e80f109c204ac42b414b81d60424094872702461fbc05c81d51116127443d831500820b042de807500a601540a542c182521c9c05c80eb02120754445849d10f60104093875504e209b43048e9d034a215a0eac59902521c9c093875502461fbc033844d04e204640ea82278a7a03c2075c0e702521c9c09387550172126c24f888b10f601041f780eb0c1203cc0f3808310ad079e138826d034903ae09487270632062405c84830d5e1312073c0670172095c12c822301d6087c07382271062215c447849b11160b0409487270632049c3aa844d13f20e741d0888503ce03c2160c83110ae04a4393812708161d5215cc575062a39ba15ac12502521bfc3d08067017206140c48781093607d2128c499118d02fe18c8693099101c6033825111fe02e42bb84dd090604a40918119024a1bec3b2816b080e03142cb82b509de13c43ce878b07c20e740e88087129e0f241a886810cf6241c2fc864900e202fa15ac123024a1d94121840705ca231c1f282b50ad9094605c857709ba019c2418123024a034c06c816b018a151c202823904a21dd410d8121056b1f1436b42518246049c092873909de13c43b5876303fb021c4a741a18246049403380b90aee05ac062876f046e1aac26e811903ee232410284ef09e21ecc3c781d1010e190c31d81a083eb048c09287b70196202a0e9c10b0add05ae21f82670b26042e23b80c681e3019c078888c8213019c091812506b1041e226827104da111c0428083034a0d7442a40f18246049443840b180ce048c092885f0fba03343c840678172))) (q (ReplayFast.packedGroup 6 0x2e4020857702d6031401f8765080e04a437d84dd00aa23fc0ec83a10b36120c08c8071012a1e8c0428259030a1df424e849b0f320ae41724085824a046447f81290df6048c3b28407012a1e8c1218085062a039c1288798812b062418c808480e3048c092876500ce02e4020857702d60314121803f02521bec47f80550b3604641f283e307c20ef407582e50f321e743d1849f09ea06243be878b137e087414280ed0cae024c451404180ce00fc0208071019a04941f082c10f3901060948125007e019c03880cd0df601043d1840700aa23fc1d0859b0172120c08c8467017d01e6092803f00ce033409486fb01ae015447f81d904e209d400c815103ba16c409a80b10c6e02540cb81b8808304a4092803f00ce01c406686fb080e015447f81d90742166c05c8123023203ac0208779017610d434d85c10dc203a43be818500f21e6424c80bd05ca08942a0864b018a08fc256878681d303ac092848309360b942c6812b0f1501e609481250df611342288185008601e401082bd0f2d02f60758483024a127424c82250ae60b9205dc03f00ce01c4066812502521bec02a88ff03b2166c05c8123062a0c443cc879b093a1df42558185018a090c05d80e6808302e4033803f019a03ac09481250df6101c02a88ff03b20e842cd8123023203a418a83110f321e6c24c82e5017a150402040bd819a049409486fb023223fc20380eb01d20c543cc849905ca1274112801f030e120c073857301fe1b742f980bc81d704941f283e305ca12643cc40e9803e061c042c085086a170403b40e78252049437d8483023210bc18a8799093a126411282e510ba1b8c2b94071824604a43828067017204940388937030a06043af87cb093a1f9c18a84ad01cd01c601f8123024a1d941f381290e0a015403388ff03b2166c05c8483023201c406280bb01ce0c5418c83110fce1fc43f4849d093212bc3af82e50f96088c2b982411621039e033803f0246049406280bb080a1d941f3805511fe0e842cd80b90906113421f8271023209b42238267024e1a6c370860705ca15fc23c88930ac213640838279012207241c98858817709b4223853f0afe231a04bc021062e01d6129843480e300fc09181250eca0f9c02a806711fe07641d0859b017201d409181250eca04a4382844d0232114404b87f1095624c425687e90c8e10d43e58e3f0b8217e402b82f70f760a1c0384097890604641a940758246019c01f88ff00aa02e4241842b0782100c20087e90fda12ac3f88123024a1d94094870503b21134228823d02621acc1cf807185761f9202ac03f00ce1134138812300aa033406987f30a7a0154033803f01a6033409181d30fe5015601f8067089a09c402a80710a7901b61c6829a80ab048c09287a501b21dca01fc0b9089a09c401f80f10a7a042c29d403f807e015409281290dfe01b40c3877b03021e2412d81230ede049c39e8267074201d405e8091012a07143c94075807e015415a8109024a04a437f81850f0202e403387a1031207d424e87ad07da0c5412c825f02461dbc24181190be217cc40e86910ae6103403a87b0810b03f408288b3017901b609281290dfe061c3bd81810f1209c413a806f00da05440bd890480ab048c092803f0ede049c39e81290dfe1e8403380e7012e03f402980550f121ec425b80bb04ae085c10a87810f1e021407883a101d202f400f812b0ef503a6092803f012e048c3b781290dfe014c3c480550f6212dc3d08067018a03ac08282370f8a17ba05dc123024a019c01f80e7012e1dbc09486ff00a61e2402a87b1096e03142cb80eb020a03f43d08237024e1cf42268271023202ec07680f101d2190474786e50be6162c05e84fd073a14e427787b281db0e840ec8644817703ac092803f02461dbc09486ff012e019c08280e70f4208dc093873d0172046400f877b017603c42cd81d90c823a3c37286c301ee11e42c4839b018903ae092803f02461dbc03380e70f4208dc093873d01720464136844701d5025e0738125007e1e8403381230ede08dc093873d017204641368447012e03ae29f81f70afe13740b580c50b2e068407883a103b23a3c36180ec812f049401f87a100ce07cc0938125007e1cf407381290dfe025c00f877b017603c40ec859b0f42048c3b78237017204641308e8f0c2a1b0c07b8479073602e4092803f0f42048c3b78237024e1cf403382710232099c0628893081e0434467809101d503de0938125007e1cf43bd80bb01e207641d0826d088e15fc26e80ed8f7e116429940bb824e049401f873d017211340f5857709e213bc3c781fd0f65025e07380bb024a00fc3d081230ede08dc09486ff01721134138811900ee156c04b80ed01e214e4074860b0aee1e3c472821504c103b60928129007e1bfc05d81230ede049c39e827104ce1f1c048809501d707243c94097824a04a401f86ff017601dc2eb86e50ab61e84091876f046e049c39e806709fa03ac07887c7012a025c08087930f6a162c29080c481d7039c092803f0f42048c3b782370172046407480eb04c2085c10a87810f1e125c042851108ad03ae09280670172048c2cb88e5019e0312074c127024a00fc39e81cf03a21e4c3c785170109039e05d8125007e1e8403381230ede035411b81290dfe0424073842707da03a407580c51d36) (q (ReplayFast.packedGroup 6 0x17f407144338562216a0cac6b7050a195c2f48639032910c622e8cbc885f001c516415582aa0a12069c83b01a510b620e842b8cf2195c0ff4099811a0264196415582aa0cba214c00d1159109e006841c81a712fc17e80d2884b113c089440f88b63602098c03b0261102e22c8e0488130d241974407869e231215cc03b05e60ae44364405833e07521fdc45b19810fde22d8c7887e3116c6a243ed8406056a14ac03905290fa622d8cee87cf00e410089b087cb00ec1e38e5307c30d1445043df88b634c21eec45b168d0f5601888c48787116c58543c182ca012a1dfc16502b10ef6362804a8743116c594438f868e0e3a1cfc347005e0e3e1c785b502110e761a285c887370b8c4624397805a16d21c9c19f10590e3e148828b0e310dd60bd819286c30d1c1a28c6086bf0d1c1a28c5a86b70d1c1a28af086b30b8c2cf4353805a16c2195c02b11750c5601c820103a9073e0cf81ce8623118c22d8d4685f3171c01442638016098a17ac72102b50bae31184e485cb337c1008d5e858b118c22d8d168583153c31842bb840a21da15cc01111590ad6008841c852b08040ac4279868a2312131c0151499098604d8e2a81ab19c471585eb01aa029a12fc1c30289097622d8d5684b7067c04642598c721b5212bc2a70889095622d8cd684a70d1c1414251802a0dc4083424f869e380a121c45b192508fe22d8ca8847b116c52b410580760f1c082886c847317543284237840e00e44d8422f800e02dc1588071091200a2113c071000e1412112c2d3059e0edc16a83d4843b005433a85c884372474328421788b22fda10acbe508b22faa109c6550cee07fe47b82828203118408041fd870e0a6a075c0eb17c907ee004887283f30b4c16784130d1d07de00a85b083eb15942a540c5817603145d141f39c520cb20f5c2010c72228c0eec0a103310766437889e83ab210c0cb41d3854e22ea0e8c179028d03b60a381f9028503a607480ec839f08040cb4195832a026404641c9886e10e41b141c7883204420e2c45917dd06e617c84cb097906865dd84591781063614585b083172ed40c3c45b177506161fb857c8307060c5ec845917a9060e22f845b17e105ae22d82a71459054619584e882970f1c1008e2e82630f1c161412196de116c5ba410d88b62fba084c6790cae0cb41448282820f041433c869c820b00ec2da41038206118422c8ba882072ebc080c45d17e103e65d6845d17dd03de1b0844106bd02ee23180ba81e30f6400c40ed96e60d3c5f440eb868a2fba074c345068e2dda073c2fb059e034e10982d2819f00541b888a30879031622e8bd4817f02ec5d140bd8cea0cba05dc45b175102e608f80ec80bb00d402e40b1805e098a04bc11f0a6102560178908810b0fc441240798902062a03ac24f084901ce1d881ea80e30ac41414067845e0fec2c04055834604ca020c3df086e0f7201fc1c3028d00860c184c6803f06341238e848033048c09280b90906019c01f801901a6036401080c500aa007c213842b08061da40208775043615cc36f86af024a04a409186f7095604c43b84041824604940338021018a02e4067826d088e010202ac26d088e14fc12a804182d615fa00fc067003207ec091812500ce015401f801901a6049c06c8739074204a437b859b0172120c02086b500e21d7c10b8185003e10bc1f283e30eea1d9c24c84c50ee1007e37184830246046409284350ae6007c3ba4071824a04a409186f7023201c421a831506321d9c24e877080e3048c092807280830154033803f0032034c0918127024a036439c81d902521bdc2cd80b9023201c43af804100e70f941f18775093e1d9a020c067024a048c01f801901b2046402a859b01a604a437b81270e720764038875f074202e424180410eea126c1a9877080e3085c0c2885c80830154033803f0032034c0918127024a036439c81d9074204a437b859b0172120c08c821b0ae621743708189030a1a6c3b8875f062a12743b3402180aa019c01f801901a6048c093812501b21ce40ec83a102521bdc2cd80b9090604642a38405047200843ba83e5043615cc37086e30d36217418a8319030a1d9c3b8849d0ebd008600c8239007e10142a3805500ce034c0918127024a036439c81d902521bdc2cd80b9023200841f187670932127c3b8875f0312085c49140218172019c01f801901a6036400f8239080a151c02a8123024e049439c83a10b36046432386e50785007e092812902461bdc18a83190ece12643b8401980aa166c01f80670172120c09481230232049447f83a103b2010426e8577003203341f3870502d60314202801f00420c5c04b80710d3609640c286e10aea1d7c24d82e4803f00fc0338019019a007a038c12302521c1408c87f1126e0c6403a401f824614bc3f24019817201042bb8067007e23fc0948123024a1bec3b280d700e2008400c801f07c60ef407c401f807e019c09181250eca04a437d88ff017201042bb816b018a090c20384dd00aa07641d0859b0232007c03986c70d921a6c42e831506321e643d1849d09320892039c3a109fe1efa00fc12502521bec033803f11fe01c400f877902461d9405c80410aee05ac0628243080e01541d0859b090604640c48185030201cc3d1877d0f0e191c34d849b0c7a1b84172858d00f101c6091812500ce) (ReplayFast.packedGroup 6 0x371a019c0a101a60364019800d0b5e389c221808b01220ca46e484d5040210d40cc83b7034e11f42c885610aae14ac2928229074e08241c881790836130206cc0a101a6022c5e88039040212840d38a9d01b20662069c08b01a6028610080a081a712cc69040a1878e00ec05081070b5a157c2d740a1878e00ec06980e30bf618cc339819901421a72069c09d04c1022e0a9808b01a610a4264842b068a03ac2408e81006600340538c6281d700cc00680a70886319a069c32901a600e407581b106e6029c04d80071466120422c8e8117e506c623f81dc81d70ca406981b108b20ca407585a683630ca4069803917ea0d1423f81b081a7034c17e852d09020a641d282c883bb3a042b1408b811607740f5c4811d010776100815303d6077433c83470f5e07cc6f1408b82a617041a2808b08b2128c553408b8072022a0eec2010072054c0fc813503ba029c2d685af1bc617ec71383c9086e026a0eecc47040200e4111809b0c6e07720f5c201007218e40f582650136378a0a9c15308fe031c23f82cb0852132421583450886397c63242cb88fe00e4063832905960ca407481b1885606c42da42cb81a60bf4296848105320dec164c2cd0579054e01c847f064614bc0a98347068a0cc20a9c5af1c4e08040cc81a70b5a187c2da867903f22314197832d05aa0edc04f82cb05920bc40a3816d0ba6054c0228ad68a5f00340038a26884b0d1c11741b1840206c416a82d1076e0cbc734852f04c1022e61f8aa1167e0d1c45c80b701ca17940454331818e310a191c47f03f2046c048817b0606109403441f983f212cc2ec85db06620dcc0db832302050cc62ed8baf085219e41988347183d176e41d80e68bb312cc0fc8d2508b234aa2ebc45d1c1d16e622e8dd683f316e4048832903f116e62598201007219f423f80c71a5a34a41e4809b068a14bc3d7409b879216e404d8e928b8317046ef45d5801a029a2e4c201032e18cc30f82948b87137c451855b1bed158e5fb8a31079208142b1802d15b913162598d38872f004c26241558cf2195c0aa41b1850a06c40f5865686630bec19783b710990b060168501072d036e22f845b16b5035e33b82f481ab00541b881b7014e035406d80d70582099206ac01506e2035419845c180722a9400380a68b4f08040f9459788c2371a0cac45b1b0d05de2678de0823f047408f808a823707040bb81468147046c08f80a2812f0d1c0cf86bf032a05bc1b686370c5e179c32a8695011e023414184e707de0c4c04b45498b2e16642a4459d99d21164672453188b6352a286c45d1bb1142623f80c6889f0c0c0d643439ad611646b24223879219dc1978343102e00e42ff80e301c214c407e80ff013e0d4c429863502fe088c0b9844f01e50966286850904b206622cdc1b7109d0cce01c83328a5f19cc33c85fb0a5e228a2c7c45917bd14ce1a285328b1b042c0d041b986121574250817b05320e940dc82bc8b1711646b8425984b215322c4c0370b61036636d8636814f0dcc0db85af1d2617b471380a701b2099215dc1b706e616e204dc09b0575161e101800d006a210c13242f580720bd22c1c64f02dd16067328e30835b0d1c16782d305aa0edc0d688688aff1164698457d85b62c6a2bac45d0ae915de22c8d368aeb118467f457387ae00622b8c5b5099115be6fe845d1a7915b631c85008ad316c417a4131878e218c09844af802612ba259c01309650bd631b862305e9158e00388d70b5e3a4c2afc5fb1c4e10da299c533115d156e1a2842a84fb0b6c13e45598b6a3a4c33388888aa30d140ff454f807a080c46643778d060dda2a3c2031c5d133626a8e5c8933126410643e1801e080c01a84cc841b0d1436c83e081e3099c223826d041a03c22a0c19f0f0514f616d8afe8a7321e4661451b868e146c299c3c505e2220a185c039061514c601c83c9040e205c297c09d01c514b617e829c864700cc00680fd064616ba175c03505d5110e1e48205086b00cc00680fd086a16ba191c5ed014d0b36221843b06460f6416641f386e607cc132443d85b20d1c21e4195868e0652290c47d1a71147621384c88a370d1c457451982ca388a0fcc2fb08fe039c14e845703f210fc226898e8a2f0c245f1451586122f82288c45d189506560cf819489f30f2c161406789f6019c27c450f8406331a280c0e301360662011c1db00450ff61fe82ee89eb0c240bd84bd094111d6003847481cf11fc07344f3800e02dc1588e9089e3116467a44ef890208aa275c3c7007613a616c821a89cb0e342ae44e188b235fa175c00f05d502e62cd80b889bf08041e386bd06ca0a74178869f199a1dda266c5b31c710bd610082f489930d1c21544c788ba32a2262c1b3077112fe22e8c3e8977117462c44b380720804257c1b3119912b668584591a1d12ae15880071175128e01c8226893f0804671449d870a157223ac2b108e9126e17d829c860f0e2c183829c869711746e542ad855a0d2c1414499853e219210dc21b050907661e381d8892f0f1c01d85b503b319e4333869d06ca076224ac5b508550c161c58305053910b61a2842c892700bc5844489805e2c92243c347085911e622e8d7088e711746e042eb8b620baa238c239050911b616c827c88d70b6421e446786ca1572227c6290c1110f601e827c886f038c04f8198886b))))) (q (q (q (ReplayFast.packedGroup 6 0x120416782fb0456000409183710cd224ba091c22b0106120416883b7009e00b400081191d26001c47d4119802a3a4a027c22b0232013c13d83b70591037607e80dd052e024a08cc669120903c61e5843481bf25ac10389be8127003407e80de80b7016c2d64083889a09c4136844704ce082c0788123034a0d8c08c8129024a049c041809312fe252c072879d0e76021c3c540938106024c0f3893c81270494049894f01ca0d3c3ce4129824a26ec4b58941033e020c072878a8233244c078844d088e0d8c1368271034a048c133820b120e247c19189208127000400c8835095e0edc09382cb059a0b8421a85990ace057c2a681190bfe0d4c07080e3012601143a841198002046431186371c2639c412081ab0d49048e1368267041600641db80010252048c4d7820f12ce24441038435125620ec4cf801506a6188c0a08e128647080c0f3c34f033e2152078c1e701e10bf66668e70859b000400c8835076e0ccc31186210bfe389c16642e18da61b542ff8639059b14042d842cb8a961b4c36a85ff0ada0d4a0f3c20f09a60b5a041c20104062612000c22b009e00044af808309a613440784083809e242c041895705c639dc4ae4083809e020c4ad847f009e242c0f389250596197c47842cb809e242c0b2895d009e00044af8e431d3e03c215dc0110b61079e09481230576013c041895b10760b2a041c2bf0455000600084dd03cd0006027890b009e24ec17084dd089a111c1b180830002249403588f08003013c4ab82e1059a0bf414286570bd219442e6893b12a200b40728407000223c217ec04f12ae0b3416a82db05c6256c4ae847b0c010b860278957069e24ea166c04f1215020e0948125024e1c7437e80830de90b2e17e8954819b135429340cb809e25ac496843512ad009e1838026817b0d1c46240898b5e17f4718404f81960334027899f011202f41da40cd809e0da419140cb809e0b844cf8123024e02b41c48366809f033402782e10246049c06580ab03860c9a065c04f04e2048c1338127019602b2066c04f0246049c056838901990b0e1798658819b116c22f89f08197208c05540bd8246049c0e180aa809f013c143808901e219f409181270156070c21f844707ae00640f78127024602b41b280ab034e013c1c88463059a38aa044c44d087e048c0938968809f013c07882c303d60df2027c04f12860da44a6404f84da09c40d28447089a0d741988129024602244b6897f033e0d2438e87d504da099c1658209107600644208927076e013c05e4089888e11341ae8331024609b41338127019a067c4e883a5010602243a080cb04121d4a1d2c19f088e11341ae826d04ce0e941d38251876e09421d3c12502461dac09486fd087e111c3d9832f106a0f5c33c883b0b6a013c49c43a5868e26ea066c26d04e20694223844d06ba03341a383491375033609181250f1a1f5406680cb1c5d0cc64e28369066103c621f80f08723048c09380ab015a070c1c6882a86fb10fc223857286e70b6c20343698246049c1c680ac8457083c23e822b05950d9e22f89aa8663279c22c89e4864f275422c89c8864726ac22c89a4860f171c2d542fd88c62562169c4d91cb90b364c68991078e2592165c43f088e0f5c13d420f887e111c1ed820e85932444485890d040210d2161c26d04ce0822107c20f0031078e0f18901054e272215dc17b00c10a5e1db81ef0031074e00581d284f709b4133825084c300f41b3425184120062124c6770cca16fa114c2db0435089629d827b075a0cea111c3a9075e0cea0fcc1910101044612480af022107ce324868b0799077617b81730c5a19b20dcc02f0b5506c60bc85d0835b06b40d883c70792368a0d8cdad0796366a0d6ccdf19aa0f1466941719a66344c1718b1482a704fc68a8d1b0692304a09fc13f11aa306209fc34f068e34fa06ac3b10a6d023605b808c814f0df4051c0c90155027e01882db0585016e727805a812f1174231847f0366026c00982bf013e029c1a28461012e16d42d784af118a19e432b85ed04060cbc196828301460f8c1b6836906260f34344896f0c8d025e04b8345006a08941818b6e814f027c04d80a7095e080c230845701aa134467340d59bc2031c6f140cf82e20bac09f815d029204ca053c035013e11845ea8303035a0cc4622409f8026027a050c30f0041027e17d82d3059e0edc16a809f106a039a04fce9311760d9414f8296813b11845a040338066116c04d803304a2033c1a38c4a813700cc22d803301aa0dc401c80cf01360d1c62e867d18bd022e0b888528067022c01980a109be027c23e8e81013a06c401c81b90142054c00680a70b8506e66f78bdf007217520d8c0a101d706e406cc4f502ea0c7a04fc09d0072027c07580d8813f028404e82010072013404f83c90136166c1b285150539027673c809d0852110c2648c50813b01f41948041012206c45f18039013a0c1408841b1814201f4194804101220c1c08d8113013e00e404e409f8a2e0a64368832709e902761e4820501361fbc04e809f1199054e22c8be081d7003422180a71bf503665f082bb17c5028605080eb01b212cc2bb410788ba37ba075c0eb088639e426240eb820e03ac26a853f0a42115a083c4c501d62e9401c8467013503ae22e80d9896634c2019c0a10066022c069cdc108b2) (ReplayFast.packedGroup 6 0x39ec0fa433789ae110421c83db066d078620b81e087d300f433a8e8a87630024454438d88ba118c672401985b20062050c48f08060282149c38705263842195c2db11890c1601e837883f302ac28980ae80470fa46698485065633cc1a28023076233bc0758305172e07e46368035044e299a195c3e90046334c1d88a6719de0ac4075810b172e33c4002832b161107e61c681f8890b12141f4c3e919c111162c184448927135c13b81c3066214ac22b84170aa63852248c50500e11216676848507570a6c2d1844108720eac73a408d8b4a0232242ccef19da0e1427843fd85a20c6c1fe4451807a15621e6c3cd1a251136100850e822321ac2d740ad822202b2224c05f1229088e7288e8a8187088c06141e18a46078429543f9840a065a1c1c383021e018a19cc19f02a10c9655680b7189506461fa83f9067102060c883250101111e6208c470aca310a1c5c38b0402081c6b6438b9996080c67541c9867e0ce426981c881970e2c0654443955601ac5ee443f89a621e210dc27707120d0410d8330886f059411c442f85c610ba11cc2e3047110d601a88a6847308e4140443182ca0a52172c2e5040e080c664408b8406022a1dec3bd0501093e22c8da483af075c1278da7069236d2127c347049d10be4138244875f0ebc6ab442988ba36c2210c45d1b49106e311861d0b9e1a8c024822b091d05360a6814f013509661e2820304b2080c1e2883f0a161d6220cccdd08b2335a20ac29d099e031c25885230a6a168a1f9c66902fa0c0c1fa8069021e0f621e6cd1f078a34521b1c363079902761f9846301390fce58e845f16250d8e22c836287db116c59a43d7808e108414e43cd963211845ad43c1868e05521bcc5ad0b6a198432b89ee86ab0ac425440e585be03941e0433786aa0de419b43a3807a09261e282490c4618dc17e83a2876b0f3400983b4879b0f345be800914390f36007800d07990f4e2178b88879b001452543b5801a001c51043b189e233ba0dec1bd02890ebe22e8d02875b11646ae43a9912e39c21d3c3b701a102660068035083a16bc1dc86790bca02621d2c8b90bca02321d1c03d07d90cae171832a814f029c059439b838602ca0a8c2030aca05421ccc03105b612aa17bc00705ed0d9e26e8366872300ec27c4051862e0142120c4d904810a5e26b829685ef02dc17b4381805e0e6a1bec035005e2b2a1bdc2df00620f147124377854e0a94115436984022452058c2e30161022e0d9808a81970dec065436780ee0d241a78d5485cf0b9c253436388ba2c721b0cd2b08b635221aecc7f08b231e2045c03501150d4e1bb864685cf110422482e683830594455415182a2065a0dec1c1037a026a199c6550cee1542198c4d7067d0c9e1e485810f5d0c8e1fb8c7286430b6c2ca430f89ae21e2183c4631b2101de6138c2d068a3082028c01b0302014403b42fb8386149c0f680ae811300b404442f7860e0092176c5b50ab50b861e28546859f2ab453584df150d0b3622c8aa68597117c561424b82f2064c1258146859328ac50e8a230066287a159caa708b22a82154c2d9078a165202fc03d0072124a020c419049a0f64020805f07ea0b3a126c41904990a5e1c2833f05270cec14e831d082a0fcc1d180ca84f70b8c0b2849084eb0b8c24241f9838600fc12680b280c301840fc806884e309c4152894684e3138c672426d85b214f210dc3b70435099e1db88e884a3376422c8de2848f091c65583871b8d091e1c28389193509061e9833c81430c3c0508e4105ed06d60da83b884571fec2dd81268423080c6cc420f88320452093c319024d082e26b8381067d0006123800083f30c840fc42098a9a056c2c2816d0c09079e0f38a7f15020a9454341e785da0aa41588d5083c7323c64f82b114a1077e22e8d848223044408a41d7986e0d8462a41ab8282362c1038cce8283080c1008d00825304a45978201161904a610382031605049e0c48076824b141c0b74063815a02cc1d78062824700f40178b148233070c1c680e7853a0a6c0a385a3076212dc29440d189aa11f40684023886233ba000c0010045037e00080e681bb000439840cb8002084204dc00103ad024e1e2822080c7077c064404f8b6a196c149401985e63a62000c09b0456018c41d88350002246449a809301ca2522000c0010136006402782d5106a12ac11580631076239c475809301ca23b204dc8f30032000402782d5106a12ac4bc4063809e018c000883500320b5447d84ab1391018e41a8001002a013c00c82d51176078c00cc12900c6026c4db844708a2013c17382ef08f60f4c00c81ef0732032a031c44708a2013c17380df00c6032a04dc91312d600b404d892d012603944a0409b888e114402782e7000220ec08c89b2809f09b41338251009e2674027809b12d60804065409b8cd208aa049c001001a16bc2fe80dc81070114070404f800209b4133822b009e048c01581250106082400c83b701260394000893f01362512041c4ef01050496041822b00f208ac0008123001a013c015827104da09d41338975024e0494094c3b704f5049e000836506e2126c4b6412584ce09b413882751d2625d2091c04f010608ac000827104da09d41338123124e20ec159802f00f225b41db897502330dc408c4123810608ac03c81230cd224ca091c22b0106)) (q (ReplayFast.packedGroup 6 0xafc283852a80b3016466e45619cf213e22afc0091551003e00780091451134600784d08abb118c2cb455788c2118c6ed4553878a387a062c0df01891546101838689a3005c268454d80120dea286c4630a19041e08380df099d141622e8504845300c41144355800a0d520e6c013039914be00a852e8a9724a433c84088a8f38f4350453d8026060a29dc45f196d14de22f845b1b610e7622d839d1b05130615d82f485e739e4561403785e600dc260452b80622b520d0c2f3054e0682291c45b17bd142e0058a1c8a032b141538db2890b121473844c7806a0e5a015c0050056131a197c3c701ae0cba27fc2db1b2512460028490898f01ac01344b9833e0d2404c44b588be12c2104c03b07960822259c0071539034e1eb80d28963116c70444ad9c8635a224ec00b14b1124e1a1846f88be116c6c2428d88be3622082c28d0209114e16c81d2889b00b422642098a6e0822226c2e303a5112e10183a888770b8c01788ba872f16b430f83968843116464f43d988be29721ebc45f08b637ba181c3470f5d0c0622d8dae80cb0c0c0bd80650cd1020615282a71559019603280810285063e1ec843b0602063a1dfc00506d10ece1a4825a87570f2c04f84b91c61016e002805a8737001c1d443898872032202dc02b00b509361c4803f066209341cd42fb89ae0e2417d433187120cc2130c2df04c10ea601785b3070d0e5e101815b075216ba1c3c02f077d0e1601785b304890dae50d800d14690d76512800d0a510cde1a2827c863b00dc4bb4309800a1622078c459157901b6078806c85fb390c70042c196a2390c5aa42bd82162af214bc0131962390c657408b840200142c4808a84df03ac5e340f181e209ba0f9c36b03e50a4e1a38212849f0d1c13e4247878a027a10bc031078a0b6c07288f5012507f61a381df840a0c9a09ec13d0276214a0e5c0131a2a004c21041b790ca0a7c07240d5849e36aa009c0d5070e157400941b38cde15f206ac013093a0352080c45d18b903661e582070d2d035606a80d9095a077c06c80d508c212b206ac0d50a0207f406ac917036603640e5807d06ba113406f80130d9603540db8cc51a9e34dc1e580df1a6e33140808d1c836f113406f81b704ca15fc43086330d9e113422c84ff1982112c6a541b381b2245c0d9850103fb12cc2ba41b389a621e41ae844d01be06cc6628d1d1a9e34dc1e5810182022c720d9c44d01be099431b866508b222f46608d4b1a62351416c839081b3004c18484a101b2245c0bd83d70c09040604f86630cce17f471382c081cb0b6c70e809e81170da431b872080e726a4072401381be01cc009808b052e2f82045c21700e7004c04580730202135c14984c682030af4039408b922e01cc0098479011606ca039c013020201cc14b8d3680e7245c0398013020237ec14381fd048e0eaa0fecd751566003401a82030db6245431b82fc8203245c0fe801302020e1c1d541fd8026162c009858703f90af60098106842f004c2c741fd88b237c20d9c45d1be1040622c8ca8819f11842eb40ad9592116456240138202135c1498013019e142c05640f185e20a7c2374013922e03c405680cf0202004c0d9803b172506ce26b887903f903c605681b30026033c07841fd819e2ecc1bc8bbc820302b408080cf922e0a5c06780ad006e003c2da866708c211742808e8d05e2383c3c28cfe819f07f40678d5f0a4a33220fec1fd09ae02b401b8879042e003c1bc8d8b0a4a333a10bc1fd09ae21e40568037001e0de40d584ae83fb07f4067c0ad036600dc1cb819b015a003c2c48617001e033a0fec4f90159068616c845281e311742a78bf2815b245c07882bf015a01ce1c2831d053601cc19b82bc80e7135c22b83850536219c25884b50a4601cc0a140ad81e207f41d981a1042e11642498a31000e02b45c743b383fa03c45dd80ad17e60f4c24941fd8a7607f40068459015a14aa0fec005001a295c056c38703fa168c21c83b3015914ee29d853d075b0eb46ab453d8a7603c429e849308b236f229ec53b01e2124c6d9453b81e200dc29d853d11820b6c22c8b2c8a7b14ec01b88c105b62ca229dc0370a76230416d845909262d9a29dc03711820b6c2498b5c81e30a5c0818297122e12b4078800514f2001422c8a7c88a7114c14040f18a7603c422c8d1c8a7700dc46082db06c503c601b85b50cce33046a58785040a0bc474680f08a6f0bc43c2437380620dca072c02d01c9133e23184ce87ab0b6c1ea436980720da229ac03b079638ea296cc931526123461a43a982da389c1d440f198f22ea40788d4a8a5729740028b8e8a531e545274525840e03c2290c521144600345264521800a001c5bf450188ba140203bc07706ce0d1c6be45179cf2329228ac5b50cce0b6c465809e86df0dbc1b88c968a272a5402c8a988a1f00240098a528a1711745c4447388c611ca283c03700562cca282c4631ac9018e031833a8a03118465944f988ba11846c2442988c210a2083c461020d13d61e382b889e30d1c1a28c4c895316d4254434b88c60d2a277c02f159d138e22e8b3e89a3002451344cf88c216e2262c0070ab1095612a8cd0898300441e28e3a896f005452444ab88fa16441ba44a98cce027a251c005006e156224dc34700e1124e101803d0a9e1216666891488070e24249415982b2) (q (ReplayFast.packedGroup 6 0x3852007caf91932036464a40098012037c004800f0a12133a004c0170012003c0858100802f0024288807f001212ec0098e7f08ba00a46298a410a9a317a004c00f0d6201fc004801708ba004c5a38aad1bca37c40138d9c802f11e4004c009011e04f400b408f801e390c08580ce802f003c08584f8801301fc047803d0026118422e8097013a0024494855909920f1400b8db2813b117409a856f01422d3a04bc2f3027a2b12047c45d165236040508a86811310041a9407f88e601fc73c84ce808b07a40994041806209f2007c00f01be0f240478089060e141404e800f011e11ec020804507d2113c2684045805e118c02285b507823732020c3070a0a0274231800f167a2d0c04b83e115f6010456b408f801e037c1e4800f011e0274231845d057e041c6e58dd51ba619f40cf834902a2143204ec00f057e15f4083408f801e118c22e852a805339e408040179cf210a2007c01700521174230800f099a37ba007c57708ba35c45a38c4b08c2027404780090a1e003c2728ab2811f00bc0dc80451bd237e40138ab0808b00bc00185e30b6218dc311819f069e101c0b7808f0272011471b409d88c6157459d8dc5187a36fc54e8575005e067c2a581d5076e07bc10180d11b9100a600b803d013a004c230811f099a158409b8029148e30e4631832b18ad00a6266845d08c2004c01e84830052093c230803d0ac606d454c402980262af46d28327005104de0098b53035e285c5b1800905d9047e0098287007a047c0fd813d026e04ec6328337187504ee09e803d049e004c01e8dbb031e2a6a09bcaf316722d9450c83490012125208fc013007a04dc08f8c2f185a30840be8c26823f004c01e8137023e2a146be83731aa9027600b807f079211742318b3f060e0b4c16d834b08120e32044c4cd099d01fe22e84631aca04f4286401788ba118400b808900fe2d1c09d809d189504ee73c8df2813b0594230845d04fe02740cf85c9004502765418d57001201dc1c0407f8112005c01e809d027601fc0af8c3718aa075c13e415f85be00f422e8a41186a314c62d800904f101fe5758a0715ce2bbc004835b00fd04ee01e845d08c204d40af819d0276075c2b7827d1b5d04ee01e845d05be059405082eb0836091409d81390772067c0d68aba833b00f40ce8d5700ee09f20afc03d02be39e45af41af9cf22cda0afca15169e0ec459a409d8792118c00b81af013a1414111803d08c611740b280a105d6106c122813b0272057c1dc40a1807a118c22e80091252199c35480a0844739e42ab40a1807a000c2e582df02ca0e1413081c10142387a0d7c46309c5057e0cf8dd4813b0b7c27f4089922e005e04e846308c2005c0af81af04460aa4017836704060f8404484af189e2dc42728bfc86cf37e455a8da31bea0d1400483808113088c154802f0112008a154cb3315d22d345a58b4909e20ce2111cd9b1bd237ac6f38c49033e0d3c0a841af82be118c00b803d03f604f411181af04fa0d1c1a28c64835f36dc54d8165035e0bac5e7422395e628645b083b1167107ee23181fb027a15cc6d641fb827a2d520afc463002e06a40fd8a83164a35bc6128d531ae600240af41fb833a047c6178c21185a0aa4615411f826e047c6c68d5f06ce09f208fc11f0446356a0cecd7d1af62a146aa836703f504de5938b2f165614cc5904017833a005c6e48dbf167630f454e80271b1d02760098463013a04dc00b8dc91b862cec2ba844a802f0fcc00b8447188e151c6204017827a37846ee80171b320d3c1c043f3827a2d0a09bc01303522a046b08d6d164604dc6a8419d95022c8c004819c813b118c23081351ad6378c2ab809d0aba377c1bdc5650a8d0c8601a837a835b2b1c4548a96831f06b42a5417d878a0c8200bc0170abd010623f817d0cd20fcc1fa8041031d0fa600b8cfc844711741a4822307d219cc09d861f0616335a1e4c463097d0dce0048372864f0b6c0048406811313bc10383c9064e02241a480091561040623081008413081c30f86610d9e0822277cb45169a2d2c5088ae90792152a105c02f167507860f0820a891303646cc4409868e04c2202c0d915f50eee705830f1c1d0e9e3588a5a835f004c00485b10c6e06bc0dc8559002600242d88637035e16d433c81b9078a30ec6dd84670e650dee01c84ee84ff39e46fb41b5801216c431b819f039e07540da8cd503de33741d3854a84470f1420441b99b3e368c6188203080906be6d68da90a8230ca0d4c03d091106766b68d631ace0dec6b0415f85c602f209bc2db0436321446b86610722332a08fc2db00870d1c11185528053004c7028e431c0d009e004802f0b6a19e44348347065a100400185e3023e195c2d886d30c6e080c73880270776065c4d88549035e06a415582af033a057c3254027805e080c0ea802f0b6218dc0dc85c7040639c448a89b1026e00a40138087008609fa2bec47f1041151e2a385508aef004c187855c887300f40178b328827004c652830f1941078621c841303c115d600b8009153908a61e282288ae700f42b9813d807a080c09e8203007a153c09c89148ae70b6c6e888c100122afa24ac495168515b610080228acf00c416d88c084cf195433282668ac739e46dc451580621452133c2db04ce027a295c0df1ac90cae1a2800906550c1e22e83068a0f) (ReplayFast.packedGroup 6 0x2c82061c04d058a0134061801500be10fc00484d308b60de46a240c382a2013606180bf009a0024009843f122e017c07e8cd118d62994583839919c903f607e8ca1080a329a07ec0ff040e03f207fcd991bb22aa41cc8b4281fb03f40038a3b151a0eac50740fd879611242d785ad0a6a26c42fe866102fe038c1c8840d01fe0c340ee40c38026008c64d811f087e081c6e18a9d07362cea05fc4d3002606b40a080bf00462f4464d811f122e03f4103807d153a030c0d08c3c817f050426981ad002600f405f843f122e040c0868013038e0e2c03e81bd037e332a0dec4d30186004c0e281bc838f134c0098c8f06f232820e2c4d3002603f439f80b7151a0c1455141bd97f6149462340bf8282002400980bf197631cc00485250d6203020d0c0b70e7d0506004805f034204340088141014a15a401141418022134c0de843f122e06fc1728379028106fe2d78e270e4224520dec011001206f400482b9079606ea0dec4d319720de429c41a1837a008c21f810d199e33240d08a60837b134c0d681bd122e01f454180c3021a321c6bb8c25016e03f473141bd89a6004c21f89170206043415c83cb1abe0c146c541bb922e03020dcc013176906de08a820f083e07220dac00b000e32720d7c01314222a0c51e8a8f156a07f455541ad85ba071c19f41a58ca20a040cec28b0b5904161e381050e520a3c3de4105852204120c7c34709d632ea0c3c21b01e505f610283aa82e3004c079c8bf06c103060798d1f1a8614c46968cc702e20482014c029018101ce016807282f300240524171963e0f1c0b8809d1a5905c658f83c7036d05ae25c8bc482870d2419c412b80ca2f92000c12b028a00040a14167955e137c536415f83822c8a098cccb026235820a8c00907ed04f6211841f053904e623180a48207040c09c413b8aca05942d48550826f32240098c848243037c0524103809a0044297800514a104060268005001a14841b58a5f141229240fe8a5481cb00440028a8c8063004c60c80e500622b8a072cae301ca0f1c5ff40f980260402051c0a3072903ce00985311a59038622d845f1a91031668d80c5062234a453d80e11a7e00f46a382b1183a032c22c8d4d000a001c03684e518f9031606280a481cf0a2c2da40e585b6039447a8220818b037c06240e1802603161888d28814b344c1ef8d21018a305a043c21d0772021c05240cb868e09a2037c16508e20a1432885cd0c3e02544558157070e01bc3fd82350aa9031668380131a5e032c0cf8d35018a34cc58a8e431a7207f401140cb802634bc0918a751a0e0d1c00e86370ada065a062cd13090629d41ef8d21018a05c423386b6818b01b460b8005083a344c32b849b1a6102360468070817734bc16c8d3c8157089c5c5846d1709027e2d18c290399023e04f8477011e031c0c1408f8156027c15b80f903060c3c07b80bb17aa023c5e440bb88b62f4c5da8a2716de2f0c1a4819f086502ae09784770156031c05d80ab018a059c0de40c58266076c0d240bb8156097c187809f02d20154099819b028a069c09c8321026e16bc1dc8e2d176a2ecc1ce8b7e8157060c04fc0df0026027c5f28a2b17ba08545e38119170e0e6456c409f81be027c0558bf317be02ec5f88259007a163407c8533179102ee23b80c701762eea055c45901be03142c680f91766288c5db80ab1725031606f809f08ee02ec0638bf717c22f3410b8adc817711dc22b80df0026027c07c84db023202ec1a2842b0c7203140d3851f02de0a741788b7916e20df428140c588ee05140a3814f02f2039c0a680dd06ca09cc16a84a7094a15ec26580ca81772f3c5128bc517020f1428384c4813f245c05d8e4301be133407c8215013e11645188bcd17c20ac41068b9e813f02ec2668917042a037c5e48bdf013e010456d40bb899a060a04fc3451c8603e2036cba100da03140708ba480db027c5d88e4300d9027e5d080c5013e2e92036cba1175603145d282d9175202ec5d18a21116e385c081803d000601b41da40e1944203e405f8ba717520ac41068b90813f02fc5d383c515a2027c3318e2d10d22daa01dc03b0a4611fc0098821030500ee0c3803b02420f2c1028009021a03e40fa86d30daa17fc33285b70c72038c070839103320fe411d83ef043e0b7c0cf80f30c06189c185829502c205ca090c91708b62fca086c10d122e134c00980c3056e04845e18bdb16de2ed45ea8b83172a289c158813a8243134c48b810d00260adc061845b0242061c5e48b8917e62e6c516816b027702dc102807d0e9d043600480bf049a14f207cc0f9006700cc0e28bf4806704345eb8bcb00262fa408c8b8d177e00cc5ce41398a5e142c5c140bf802602fa09bcbb9062a2e6208fc013122e3722083c389022902ae158820c808b02ac0598b5903ca011204dc1750362026c0dd810681a306ec0684107836205340a241019a16116c68240d1837e0372064c19f0771010e63980c918e231cc0098c77057e00f4068804318fa0d1413e8af68087010c7218c808087004c63b804305b62bda021c04317f103466398c7518e231ec0098c7708d60d1c5fc40cf80260c8a064c0df18e90286691845b1a75027601880e5051612a204bc47f089d023e5ba8adb073e2f9203fc35b11dd00a606481ed06fe149a013c03d0415005e13b83310706)))) (q (q (ReplayFast.packedGroup 6 0x16641f5811d00ae014c3fd86b30d360ad4144841080e7062432886570c3e09141c382350012116c3fd86ad0c4e0ad40b9406f82ca00bc171828508e2194432b85cd012a002422d806f056a08aa016c45f00e6020401682fb009a12c2039c44d05c6020401682fb009a01cc31186550b3e030a039c431151500b6016802700e60652016c027005a013404e801508b6360426c8381060a0d041208d70813b323417181d31499020600481bb00e701cc1e5809c80e700b4194820700e6059417183870c4618742e786550d4601240258e3306b20a04142827b091e0c5c1f582a30aca06241a881f10cfd01ce039804d0102002468682fb05190206040807305f60f5c016801300ca13040c14081809a00241f84073804e01341038073191a0e1c311865506b2322a039c04d002a08dc22d81651b010136009804d061e018a026c081009a01ca040c04d05a6004c01382fb04a2004c026802705f60b4c040838b00be034c04d81690b3a0f2c17a82090bfe18cc071819901f6069c02240cf800a06fa056c0790406094203cc03500f206fa040c04d05a6004c1c58065011e009c17d8079011e00d40df4079800a0aca026c0790102013401382fb0a6d01360268083807200bc1e1404d88b601e4040804d072e002c01382fb0595013601382fb05a6033c032804d0106002c056408388b616d404140cf811e0ad422d80838cae0b4c21f8e0d18be095c562408180120c3c070407990f2135c2374073802611dc410834280cf004c031c4cf01e50136017803d169900ee17a8022804f01e40268027007602040fb862300e6018c22d843119ad018e1808026809b01e4033802700760054040845b0006385c039845f0186135c0268aad04ea37b2026c02700c6245c0264079804e020422f8063004e00ec00a845b00f2245c1cb8e0e80f3018c01384830076005422d84cd072e0eea033c0730102009c01d801508b607dc311801300ce01e4560843b086209c203cc027007600540018e1704ea0a9c22d845f0186135c2d685fb0506074c1a082d5067a01e41db81ab19f6020c4d840c39c1209d45614067804e00ec00a808108b6018c033887909b20e5c22f8e0e810300bc039c07307da009a039c03b004e005403980031c2e020422d80c3054e117c5ae8b5b09b213345ab8281060a0b5403c8b468187009c22d8a14810301cc0318027007607dc31b8203002a1212039c03d006a018c01383dd08b6019456d402780c6009c032801300e62b5c01a803b001a0202013c0c30026009a061c0730026283c01d80070103245c0318013018501ce48b80130076020403980cf005e16c431b80fd1bba0e2c13280671bc503f6009816507ce33aa067c007155102fe5468aa5017e2a8a039c01300c600bc01d80fd00c6004c01d808108b201cc2be8aa6817f0b8c09d4081810202fc01780630076004c06784d701fa0b34039c02f00e503f60398aa0819f00ec00980cf1b2214540038aa0819f004c0078879019e36541bd8d92819f21e401d80130732099c3118551154502fe01d801301fd02060098dc90026018c01d802f09660e5a039c007072d018e004806308fe20840b8406788f62082031c03b0026018c00480a51976004c5898073000e019a039c01314e5019e100803d002616c431b82651a56135c28a8d1080c7118c22d8a79001e00ec09c8009018a005401e85b10c6e000c70b845f0012018c12b81cf1971018e0048c13183e2b8c26b8514807701cc031823f00e6020403380bf011e2e2c01d8b7a817f01cc01a80130102040c033845b0b620bd4637408180ca019a039c01300c6326c004804300ca2e0c081803515f601cc1698397194d01ce0098063193601940818ca10896245c65340678012018c00981790afa03ca031c07300ce018c01e808100160e5c48b853a810301cc1ec806280e701cc031803d0102245c1878a5f08a632d2040c53f00ce135c039806310f20132039c24300c5019e067846300c7018c009842080c7004c15f85170826003c6538ca306f62bea02ac05f00aa05e40398009001e004c0c3800903660b6c085836280ab01cc00784d3080610fc04d81b1122e09ac0d1822509f6019c1a0835700aa020408681b700c60d9402f8013017e0e2c08f8005092203f46b2411f953a283c51d8a6507562aa207ec01300be030e1cb856919d502fe02f8013002211bc2b4802304e20b0a040c17b09420e0c03080a907b60cfa039c009001e004c03980a51b1e100c29b407389a621e40098073010202fc0058b311b26334448b8488817f298c5068a95122e036454d40818102004c12a408180be16c4311800900260a5410081bf1a2234640b283ec80e7004c53f8d511ab230845908cc9001601ca026c03d009a020416c830503a6005411e40818102005424e408188b60e5c705404d84c60c14207400f801202fc026800f014a008c3668039029208fc00a80810b620bd46a940818102005422d83250b560be4556400f809a02fc004805f001e0fec269843f09421b3448b81a70292030c07e8ae114162c2c2798af481fb0b6c28a81d3096d030e6648b0519b2146466f400f80be013405f80c3087e128448b81a701fa003c13681d3149a28d452f817d141103f6269801501fa0de422d8d810a9e382a07ec2e501fa153c59c83a91b6d03f66af8d5901b2) (q (ReplayFast.packedGroup 6 0x142454e8a0f001600741a382291cf22aa2016c00100162a7c000800b005a00440da849f037d00b6000800b0022225401f8bd302da2a7c002836919c500ae008800b1cf2084454681bf01ca00aa00ec001003a004401880eb005a312451e8c3116e200d400282ed189a1ac41cb8c50805b0004008801d01d600b451f8b730116301a016c03d0022007407584df18062da451b8c090562128c002845911760f1460682d9181e1334605401d8062002c61e8011007a00b45b78a3b187e1164622889517f6001c00e40318022002c06f806516de00b6016800b000a28ea016c00b006a004400ec5b105ea301200ac005072d0046004800f8002003c00a80c1003a072c06f83cd014a09645388d1d0022114200ec001003a0054060800f01be0294091851b162e05f465f401d801e00c40904015801e0054052801d005a010c020846b16360054052800f003a00b402180411c86031424c8b00808722f473c8d1c805b00043588152803b000468a801d0d6204fa00ec001001e00540918a771a2a00746a084cd01760044462401d8002306400a812314ee345435880c5033e007431b86b90249005606f800f801632ec000800b182a348c6888347001e03040ef8b12801f00040058d111a463054007819f018a07ac052818f1c86349a007c0010016080460a8d231a220d1c0a58197014a18e424081548017003c22d84630016306c01682c48017116c021847f008e031c0258d57002a002c04185b5001e116c1af81088097003c00a845b008e010c041800b0cfa0e5c2808c5f019636ca023c45f08b63174041800f071e14da021c00f008e010c25081a70106003c22d838f0a6e225464983710a59010e041804b001f0004231845b050e003c021803d006a04ac6f2404380020054005845b08c60a1c0078d79132a06fa00ac00108b62adc021845b08be29045618a87009a28b4032889509422ab452b81a7007a00541b88086809b116c5208035071e2a4a025c45b008e0e3c66b8bc909ea3672023c45b18960414604404388c6116c53c402d88c60e3c01e8035014a025c036402b800e2f0c44a8c8e802f005c1ae4027804e137c5f080051565009e5cf800514dd00862908119178200145454019828a05240a3816d00b61aec0154017800e14a2009c3a714bd00461438005000e01b42728042801f0284000c01300020b1400880130002002422d8c1b001e0004004806d014a004c22d8055018a013400b8d44802315f400840138002003c004806d006a01340098d271a2230540088d05004e0cc413b83b7068213a4052847f1cf23a7c06083390189005e00c8e19121d003e004800f004e00040098063122e15f400b40118002019a007c0f900030044010800105f6019400784d703c200b41b2806e805b00440bd802d00020bec032800f09ae078408d8113004e06a400981e704c601a4178804e805b004400082fb00ca009c02680131ace2c8c6b080211ada03646654021800201342554011922e000417d802700420974010800105f6009c026840f0042000417d802700220e82010c00105f6009c016804d002635b45918a811ad2359c0dc8d5105c615940e084f704f5000648b8000803f195417a859c80030134025801f00ca11fc0a3824b02da0b5c00083d1066a0454059806080030084025804d08fe0ff4000824b003e05140a6812d05a20c6c17783ff046207bc023814f0882004c42682ff0322028c07d82f1028e05b4032805100e601740178ad680a301740dc40478096019402b401f809a012c23f824b00ca000400981a7008e064c0b6801f00a20b4416a81330642057401081570716188c42985cf03162a040af8d6680a30134025847f0496011c0c9816d00a2018602580650642004c081891500420e2a028c04b00ca0c84026847f0496011c03e83cf01ea00b40c283b7032605b40d380010026026c118815d00420e2c42982511ad205646b34047808e01442c9404b809a012c36684a102f6018403a8e5b06ea03b422a80a9021e01be19d8e15067d015e016801300420d0c02680130306094400280bf141d012e0098021068602b40c140018096128402b81b1028e00040ed804580de0112039c917002600841cb825080df041c0fc4057804e004c2494051882e0722025c1a70b4205b40bd89170042004c1a1801304a210d40c1402181b614dc010846e805b134c16b80548043009c17d8011009a12d2008c011005a116c037834d069e012c1228021070d012e0b2802f05c6188c30e85cf0d460254025827b091e1fec2b5822c804300bc1718073046a0044037834f069a116c2318165005e0b8c01680950096060410c80ef0c06182431385bd0d5e05cc3fd81c100a208e2008c2e3005e059400883bd009617340ce401180de00bc171801104f61a9c32a818d050100460b2802f05c6015c04286df03a616f40108281047210ec32880110b9a049c04a4021810a1b7c35785bd005e0b8c0e9816505420a9402880b1012a173c3538021091d01460b2802f00a2188c30e82bb0d46049c247405182ca00bc12280510b621a9c3fd848e80af059401782e30102025402b8239091e039c3544081805e0b8c039c5cd0349015e01782e300e60a0402b8081070d015e1718073050200bc02b8081831a188a02bc5430a8a0b8c039828105460d6412283770632) (ReplayFast.packedGroup 6 0x53c00d802b0012001c00781450292005c0a3816d001600440098019002a0d1c00e401580022f9c515801515b10066000801917ca2dcc515822f170d00660008013059200641e983691735006622c80710ca60074716822f065a2e3c1b28414802700045118b6d17722eec2128b7e80230004004814702da0a1c003800f028a052400b80350022148400f85ab0b8e004c0148ae5068e35e409b84751509004e003841d0cae19e40ff8030802305140a4801300320042009c001002e051400584dd005a0524009814702da007c55c81650021004e01a814702da084c2158623083a109c0ad80050406004a016c017028a051c0b68035005a25cc0148149002100b6000800d000a0dac1a38a54802300d400885b5084e00145044029800200640b28ab9068e290a008c0010cae00a4016801105622bf41298ade805b000450384c9142500a60008aed09922d3a008c4f30039002e0008017005200b4019800b03ae059403f400b806a051c0b6803700220014248842d00150046000803500722ae40b28010807300d4176855b0666109c1b585e90b6e18e435c8a59033e05bc12d815b02c2058c2738233017100de000803714b6291428e8aba806f000401a8005092210742158dfe8067000401a80770a42107432b803105da30b46c1849b151100c600080351af21244542402d800200a400b803301d200b40188a231776089c5bf4031803a067c01b8165006100de51783a5171500c650283a5159900b6017837d140a2b3456d802d15a500a6000814501ee051c0b6801f006603a4014802f025e04b41be839315a500a6000897302ae0f4c3118655042601c4515401f800200d44b98157001a00141b586230526295200dc02b014e04f472d8114802f396443c81d1028a05340a380dd011e0114000814702da115401580df002e13542bc82e7013d005e000802b006a040400b8915003204a200bc001005600d408089150252159c0d78022802b10bc058801b0709003e00780088023000457e8a13044e2d3a005c00119ee2adc1df8be4800f00040048007001600a41378001002a2a446aa830905ea3352003c007003a3082003c0090022001c01c801f0072005426f83a30232337c02c8039002a137c66c40078012005401880171906002c0148007092e332200bc0310012005401e801f09be0e8c07580170b5e179463480b70766337c3588cda806300240088031002a29fc54a8037152e007c1d180c708fa2a6a01bc1431cf22a6a018c00900220054018836f005229fc1d18513153500c60048011002a144c54d80090022005401e80931cae19cc00a83c5007a00c41d182030052122c180403192a6356200ac03f002a00fc018803719222a3c003801f0d6203ac6d184c7178900fe0188d530a120eb2018c031007d00e600583ad023200a2018c015006200de6ce801f08b204646d04031800200546cd8d9f1922007c00e80eb02d5005606f801e80230024008802b002a037c547401581be10e46a98023040206fc00280eb011d00460048011099a00541d6841909be007a00ac0010022133406a4011801e0b9401e808f002200546af80cf1535005601e8037078a00a412484a314fd00460008d551b5a0054548400f81d600aa004c00900220eba004c03100720024020800f18210106004803d068e0e3c0148041001e2c3a018c03102f100e60008009007100fe0188d528073003c684403181be00ae00580298052007c5914029803e000401f80311ac635846a882db005600a432e8e1709da3592015c001006235846b1802b19960f94256402b807200ac00f8d5112a600046b1803100860d1c098402b806200aa01cc01f1acd00c6018801f199500c60008031003e358a018c031007200fe00f8a80807300e401f8679003e07ac61183031ad9010e00f8c22807f228c002801f007e2ed201cc001006200e400f8077150200fc5da84911ac900fe004801f00ca3412018c01f1aa100ae00f8d60805335841238d6c804b02dc24688f50049007e00f8039006a00f40148011003a002c0158b94805b067c046402b80021b3444a80650292363c54e8dbf1b82109464d4029803e004401e803501a601940c1401f800200a40158011003a002c01684591b9e365c1a3801f00e100b60058d910002002c0148dcb002200741a38b3f005a060c032859d065e3702016c0010016372c00e8347002200a40158dd71396271c03c8005040608040658111017a1b9c1ea82ab055e0f8c0f9402b80160aca014c01d0022002c27e802b005a0d1c018809100520a0c1428043062623e447e8aa1055a00fc06b8a64808700ac00e802d068e00a41428283002200c404884fd0016126c4e389cb05560abc01f80d719c900fe00e8347001621a419683e3011100a60088031007e05b412f814f038600ac00e802d068e002c32886570ca6187c2f48e2d02b60cb41018365015e02d40f6802904b603340bb4031806200ac00e802d068e13f400881350016010c08180cb022202f42d782b103c60aac15783e31c5a271c4e58465065a0db434d4043808618dc018802b003a00b41a380110016128473c81a71ce237641138ca6808700c4015801d005a0d1c00586550db6078c14140318056007401683470022002c5288031154a067c04c8a2700ca39e454e82e1155100c6005802d0056))) (q (ReplayFast.packedGroup 4 0xd4002856919f1000e0008013002200bc00a800317ce31540358dfd05620bdc65681c30815000e00180110002007461340038022004c00a808f00d6001401781a70006032400b40038022004c00a808f000601ac0178017850e00046bc82b105ee04dc0e184e0800700040358005005e069c1cb83b90006066c2e28025052e0344099814906aa0bf46ff40158002069c55c8a3f002a2adc00b8abb08b20af200bc001088a2a1200ac001053e0a6c55b800110f2147c0784013800200442418013053e0a6c14c811705e2005c00a816505c6197c55b80df02ea2aac174807b063e1b04234872f00a61ffa00bc00114560ac45f240158022004c0008a1305622d3a009c0110026005c00c80df0029006600080110026005c16c82810caa0c7453482f51509005e0008ad8802b004400080351556001401185691add004e000802f085e10dc0b282e302da130c14086510b9a198402480df097a0bc416384428023037c008808f00262fb45ba843d17bd004e008808f00be00541a3857108b200840098027038602aa00ac01d16d90046008801d006a28e460080050b6a076406f8c248023005406f8010802b037c243800d000a0b3c14982f508b229240e18a6e80270d1c0b3829308d600ea008c0350ae200140108459059d002e0078009028a) (q (ReplayFast.packedGroup 1 0x23c00a800d000a295455b81c301e100560008aeb034e000401a8b27000216c431b816f072e0b02009c0010012001c007800b002600445f38ab91af6) (ReplayFast.packedGroup 0 0x5600040048007001e002c00180110026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21996 : (runProg 6 (evenMask 217) (s21996,get4 s21996 0) p21996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h77 h82 h85 h89 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s21996 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5287,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u21 Z1483 21),Z6708,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2402 48),(R (R (R Z7191 u74 74) u77 77) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3449,(R Z7822 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R (R Z405 u68 68) u70 70),Z5730,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6830 u68 68) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2724 113),Z7331,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3715⟩,⟨⟨Z737,(R (R Z6006 u68 68) u116 116),Z737,Z737⟩,⟨Z2018,(R (R Z6933 u70 70) u77 77),Z2018,Z2018⟩,⟨Z3005,(R Z7482 u77 77),Z3005,Z3005⟩,Z4767⟩,⟨⟨(R u32 Z1209 32),(R Z6342 u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2227,(R Z7058 u98 98),Z2227,Z2227⟩,⟨Z3208,(R (R Z7718 u89 89) u116 116),Z3208,Z3208⟩,Z5097⟩⟩,⟨⟨⟨Z159,Z5371,Z159,Z159⟩,⟨(R u32 Z1532 32),(R Z6735 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3522⟩,⟨⟨Z532,Z5758,Z532,Z532⟩,⟨Z1819,(R (R Z6850 u68 68) u116 116),Z1819,Z1819⟩,⟨(R Z2781 u114 114),Z7365,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3791⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6098 u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u112 Z2065 112),(R (R (R Z6982 u70 70) u89 89) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3044,Z7597,Z3044,Z3044⟩,Z4848⟩,⟨⟨Z1330,(R Z6500 u89 89),Z1330,Z1330⟩,⟨(R u48 Z2261 48),(R Z7097 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7746 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5143⟩⟩,⟨⟨⟨Z262,Z5505,Z262,Z262⟩,⟨(R u32 Z1581 32),(R (R (R Z6758 u68 68) u74 74) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2477 112),(R Z7260 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3614⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5852,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6869 u68 68) u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7417 u77 77) u116 116),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3859⟩,⟨⟨Z967,(R (R Z6194 u74 74) u98 98),Z967,Z967⟩,⟨Z2136,(R Z7007 u70 70),Z2136,Z2136⟩,⟨Z3108,Z7616,Z3108,Z3108⟩,Z4930⟩,⟨⟨Z1404,(R Z6568 u98 98),Z1404,Z1404⟩,⟨Z2310,(R Z7126 u89 89),Z2310,Z2310⟩,⟨Z3339,(R Z7770 u116 116),Z3339,Z3339⟩,Z5192⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5660,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1642 32),(R (R (R Z6782 u68 68) u77 77) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7284 u74 74),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3665⟩,⟨⟨(R Z643 u9 9),Z5946,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1937,(R (R (R Z6902 u70 70) u74 74) u77 77),Z1937,Z1937⟩,⟨Z2959,(R Z7453 u77 77),Z2959,Z2959⟩,Z3878⟩,⟨⟨(R u21 Z1099 21),Z6290,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7030 u70 70),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3157,(R Z7697 u89 89),Z3157,Z3157⟩,Z5059⟩,⟨⟨(R u96 Z1446 96),Z6624,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2349 48),Z7150,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3399,Z7795,Z3399,Z3399⟩,Z5254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5298,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z6715 u68 68) u70 70),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2407 48),(R (R (R Z7196 u74 74) u77 77) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3455,(R Z7835 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z478,Z5742,Z478,Z478⟩,⟨(R u51 Z1773 51),(R (R Z6836 u68 68) u89 89),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2750,(R Z7346 u89 89),Z2750,Z2750⟩,Z3733⟩,⟨⟨Z747,(R (R Z6036 u70 70) u74 74),Z747,Z747⟩,⟨(R u119 Z2022 119),(R (R Z6938 u70 70) u77 77),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u51 Z3016 51),(R Z7581 u89 89),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4781⟩,⟨⟨(R u32 Z1221 32),(R Z6406 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2231,(R Z7062 u116 116),Z2231,Z2231⟩,⟨(R Z3233 u55 55),(R Z7725 u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩,Z5110⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5411,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u96 Z1549 96),(R Z6740 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z7242 u74 74) u89 89) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3540⟩,⟨⟨Z557,Z5785,Z557,Z557⟩,⟨Z1828,(R Z6855 u68 68),Z1828,Z1828⟩,⟨(R Z2786 u114 114),(R Z7371 u116 116),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3817⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6112 u77 77),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2083,(R (R (R Z6986 u70 70) u89 89) u116 116),Z2083,Z2083⟩,⟨(R Z3050 u115 115),Z7602,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4856⟩,⟨⟨Z1362,(R Z6524 u89 89),Z1362,Z1362⟩,⟨(R u112 Z2275 112),(R Z7101 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3318,(R Z7751 u98 98),Z3318,Z3318⟩,Z5147⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5538,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1604 96),(R (R Z6764 u68 68) u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2481 112),(R Z7265 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3618⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5863,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1905,(R Z6883 u68 68),Z1905,Z1905⟩,⟨Z2866,(R (R (R Z7434 u77 77) u89 89) u98 98),Z2866,Z2866⟩,Z3864⟩,⟨⟨Z989,(R (R Z6210 u74 74) u116 116),Z989,Z989⟩,⟨Z2146,(R Z7011 u70 70),Z2146,Z2146⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7621 u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4957⟩,⟨⟨(R Z1409 u89 89),(R Z6578 u116 116),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2314,(R (R Z7131 u98 98) u116 116),Z2314,Z2314⟩,⟨Z3359,Z7775,Z3359,Z3359⟩,Z5222⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5674,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1647 96),(R (R Z6786 u68 68) u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u51 Z2634 51),(R (R Z7297 u77 77) u98 98),(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3680⟩,⟨⟨Z678,(R (R Z5956 u68 68) u70 70),Z678,Z678⟩,⟨(R (R Z1973 u70 70) u98 98),(R (R Z6909 u70 70) u74 74),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7459 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3882⟩,⟨⟨(R u82 Z1139 82),(R (R Z6308 u77 77) u89 89),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2193,(R (R Z7038 u74 74) u77 77),Z2193,Z2193⟩,⟨Z3167,(R Z7702 u89 89),Z3167,Z3167⟩,Z5065⟩,⟨⟨(R u96 Z1456 96),Z6648,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2360 48),Z7155,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3420,Z7800,Z3420,Z3420⟩,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5306,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z6723 u68 68) u70 70),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2427,(R (R Z7216 u74 74) u89 89),Z2427,Z2427⟩,Z3462⟩,⟨⟨Z512,Z5746,Z512,Z512⟩,⟨(R u51 Z1785 51),(R (R Z6841 u68 68) u98 98),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7354 u98 98),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3757⟩,⟨⟨(R Z772 u77 77),(R (R Z6058 u70 70) u89 89),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u48 Z2039 48),(R (R Z6961 u70 70) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3026,(R Z7588 u98 98),Z3026,Z3026⟩,Z4804⟩,⟨⟨(R u96 Z1244 96),Z6422,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2237,(R Z7069 u77 77),Z2237,Z2237⟩,⟨(R u119 Z3248 119),(R (R Z7735 u98 98) u116 116),(R u119 Z3248 119),(R u119 Z3248 119)⟩,Z5127⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5459,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1570,(R Z6746 u68 68),Z1570,Z1570⟩,⟨(R u48 Z2466 48),(R (R Z7249 u74 74) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3555⟩,⟨⟨(R Z563 u67 67),Z5811,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1834,(R Z6860 u68 68),Z1834,Z1834⟩,⟨(R u119 Z2827 119),Z7382,(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3830⟩,⟨⟨(R u82 (R u66 Z926 66) 82),Z6140,(R u82 (R u66 Z926 66) 82),(R u82 (R u66 Z926 66) 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6992 u70 70) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3077,(R Z7606 u116 116),Z3077,Z3077⟩,Z4875⟩,⟨⟨Z1373,(R Z6532 u89 89),Z1373,Z1373⟩,⟨(R u112 Z2285 112),Z7106,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3325,(R (R Z7757 u98 98) u116 116),Z3325,Z3325⟩,Z5167⟩⟩,⟨⟨⟨Z306,Z5586,Z306,Z306⟩,⟨(R u32 Z1628 32),(R Z6770 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2485 112),(R Z7271 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3635⟩,⟨⟨Z627,Z5867,Z627,Z627⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6888 u70 70),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2924 113),(R (R Z7444 u77 77) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3870⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R Z6234 u77 77),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z2159,(R Z7019 u70 70),Z2159,Z2159⟩,⟨Z3133,(R (R Z7688 u89 89) u98 98),Z3133,Z3133⟩,Z5003⟩,⟨⟨(R u32 Z1425 32),Z6590,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2332,Z7137,Z2332,Z2332⟩,⟨Z3380,Z7781,Z3380,Z3380⟩,Z5236⟩⟩,⟨⟨⟨Z366,Z5706,Z366,Z366⟩,⟨(R u96 Z1653 96),(R (R Z6808 u68 68) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2645,(R Z7322 u98 98),Z2645,Z2645⟩,Z3699⟩,⟨⟨Z695,(R Z5966 u68 68),Z695,Z695⟩,⟨Z1977,(R (R Z6914 u70 70) u74 74),Z1977,Z1977⟩,⟨Z2985,(R Z7463 u77 77),Z2985,Z2985⟩,Z4736⟩,⟨⟨(R u21 Z1160 21),(R Z6318 u77 77),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2204,(R Z7045 u74 74),Z2204,Z2204⟩,⟨Z3181,(R (R Z7706 u89 89) u116 116),Z3181,Z3181⟩,Z5069⟩,⟨⟨(R u21 Z1471 21),(R Z6666 u116 116),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2364 48),(R Z7161 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,(R Z7807 u116 116),Z3433,Z3433⟩,Z5264⟩⟩⟩,⟨⟨⟨⟨Z146,Z5310,Z146,Z146⟩,⟨(R u32 Z1522 32),(R (R Z6730 u68 68) u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2431 112),(R Z7220 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3510⟩,⟨⟨Z522,Z5750,Z522,Z522⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6846 u68 68) u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2774,(R Z7361 u98 98),Z2774,Z2774⟩,Z3761⟩,⟨⟨Z777,(R (R Z6078 u70 70) u116 116),Z777,Z777⟩,⟨(R u48 Z2050 48),(R (R Z6965 u70 70) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R Z7592 u98 98),Z3035,Z3035⟩,Z4812⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6446,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2249 48),(R Z7075 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7740 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5139⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5476,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1576 32),(R (R (R Z6753 u68 68) u74 74) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2473 112),(R (R Z7255 u74 74) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3561⟩,⟨⟨Z580,Z5830,Z580,Z580⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R Z6864 u68 68),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7413 u77 77) u98 98),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3848⟩,⟨⟨(R u51 Z954 51),Z6158,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7000 u70 70) u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3101,Z7611,Z3101,Z3101⟩,Z4904⟩,⟨⟨Z1381,(R (R Z6548 u98 98) u116 116),Z1381,Z1381⟩,⟨Z2300,(R Z7121 u89 89),Z2300,Z2300⟩,⟨Z3331,(R Z7766 u98 98),Z3331,Z3331⟩,Z5184⟩⟩,⟨⟨⟨Z320,Z5608,Z320,Z320⟩,⟨(R u32 Z1633 32),(R Z6774 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z7278 u74 74) u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3642⟩,⟨⟨Z634,Z5872,Z634,Z634⟩,⟨Z1930,(R Z6894 u70 70),Z1930,Z1930⟩,⟨(R u113 Z2936 113),(R (R Z7448 u77 77) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3874⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z6258,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z2183 u98 98),(R (R Z7024 u70 70) u116 116),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3153,(R (R Z7692 u89 89) u98 98),Z3153,Z3153⟩,Z5053⟩,⟨⟨(R u32 Z1432 32),Z6600,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2344 u77 77),Z7143,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3393,(R Z7786 u116 116),Z3393,Z3393⟩,Z5243⟩⟩,⟨⟨⟨Z379,Z5716,Z379,Z379⟩,⟨(R u96 Z1657 96),(R (R Z6812 u68 68) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2712 113),(R Z7326 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3706⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z5993 u68 68),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u119 Z2009 119),(R (R Z6922 u70 70) u98 98),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2994 u114 114),(R Z7469 u77 77),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4753⟩,⟨⟨(R u119 Z1192 119),(R (R Z6326 u77 77) u116 116),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2218,(R Z7052 u74 74),Z2218,Z2218⟩,⟨Z3193,(R (R Z7712 u89 89) u116 116),Z3193,Z3193⟩,Z5077⟩,⟨⟨(R u21 Z1477 21),Z6684,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2385 112),(R Z7175 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3439,Z7816,Z3439,Z3439⟩,Z5272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z5289,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1484 21),Z6712,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2403 48),(R (R (R Z7192 u74 74) u77 77) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3451,Z7824,Z3451,Z3451⟩⟩,⟨⟨Z471,Z5731,Z471,Z471⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6831 u68 68) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2734,(R (R Z7343 u89 89) u98 98),Z2734,Z2734⟩,Z3716⟩,⟨⟨Z738,(R (R Z6008 u68 68) u116 116),Z738,Z738⟩,⟨(R u119 Z2019 119),(R (R (R Z6935 u70 70) u77 77) u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3006,(R (R Z7578 u89 89) u98 98),Z3006,Z3006⟩,Z4771⟩,⟨⟨(R u32 Z1210 32),(R Z6344 u77 77),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2228,Z7059,Z2228,Z2228⟩,⟨Z3210,(R (R Z7720 u89 89) u116 116),Z3210,Z3210⟩,Z5100⟩⟩,⟨⟨⟨Z161,Z5372,Z161,Z161⟩,⟨(R u32 Z1533 32),(R (R Z6737 u68 68) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2436 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3524⟩,⟨⟨(R Z533 u9 9),Z5759,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1820,(R Z6851 u68 68),Z1820,Z1820⟩,⟨(R Z2782 u114 114),Z7367,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3810⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6104 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2067 112),(R (R Z6983 u70 70) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3046 u115 115),Z7598,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4852⟩,⟨⟨(R u82 Z1351 82),(R Z6504 u89 89),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2269 112),Z7098,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7747 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5144⟩⟩,⟨⟨⟨Z263,Z5508,Z263,Z263⟩,⟨(R u32 Z1582 32),(R (R Z6759 u68 68) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2478 112),(R Z7262 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3615⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5857,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6872 u68 68) u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2840,(R Z7418 u77 77),Z2840,Z2840⟩,Z3860⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6198 u74 74),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2141,(R Z7008 u70 70),Z2141,Z2141⟩,⟨Z3109,Z7617,Z3109,Z3109⟩,Z4932⟩,⟨⟨Z1406,Z6572,Z1406,Z1406⟩,⟨Z2311,(R Z7128 u98 98),Z2311,Z2311⟩,⟨Z3341,Z7771,Z3341,Z3341⟩,Z5203⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5662,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1643 96),(R (R (R Z6783 u68 68) u77 77) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7290 u74 74),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3666⟩,⟨⟨(R Z644 u9 9),Z5950,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1943,(R (R Z6904 u70 70) u74 74),Z1943,Z1943⟩,⟨Z2962,(R Z7454 u77 77),Z2962,Z2962⟩,Z3879⟩,⟨⟨(R u21 Z1104 21),Z6292,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z7034 u70 70),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3158,(R Z7698 u89 89),Z3158,Z3158⟩,Z5060⟩,⟨⟨(R u96 Z1450 96),Z6628,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2350 48),Z7151,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3412,Z7796,Z3412,Z3412⟩,Z5256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5303,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z6716 u68 68) u70 70) u77 77),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2408 48),(R (R Z7197 u74 74) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3456,(R Z7836 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5743,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u51 Z1775 51),(R (R Z6837 u68 68) u89 89),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z2754,(R (R Z7347 u89 89) u116 116),Z2754,Z2754⟩,Z3735⟩,⟨⟨Z748,(R Z6038 u70 70),Z748,Z748⟩,⟨Z2025,(R (R (R Z6940 u70 70) u77 77) u116 116),Z2025,Z2025⟩,⟨(R u51 Z3017 51),(R (R Z7582 u89 89) u116 116),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4782⟩,⟨⟨(R u96 Z1229 96),Z6416,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2232,Z7063,Z2232,Z2232⟩,⟨Z3234,(R Z7726 u89 89),Z3234,Z3234⟩,Z5116⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5414,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1556 96),(R Z6741 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2458 48),(R (R Z7243 u74 74) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3542⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5788,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1831,(R Z6856 u68 68),Z1831,Z1831⟩,⟨(R u119 Z2821 119),Z7375,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3823⟩,⟨⟨(R u82 Z920 82),(R Z6126 u89 89),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z2084,(R (R Z6989 u70 70) u89 89),Z2084,Z2084⟩,⟨(R Z3051 u115 115),Z7603,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4857⟩,⟨⟨Z1363,(R Z6526 u89 89),Z1363,Z1363⟩,⟨(R u112 Z2279 112),Z7102,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3319,(R Z7752 u98 98),Z3319,Z3319⟩,Z5152⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5539,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1605 96),(R Z6766 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2482 112),(R (R Z7266 u74 74) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3619⟩,⟨⟨Z621,Z5864,Z621,Z621⟩,⟨(R Z1918 u97 97),(R (R Z6884 u70 70) u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u119 Z2869 119),(R (R Z7435 u77 77) u89 89),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3866⟩,⟨⟨(R Z1015 u18 18),(R Z6222 u74 74),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z2151,(R Z7013 u70 70),Z2151,Z2151⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7622 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4968⟩,⟨⟨(R Z1410 u89 89),(R Z6579 u116 116),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2315,(R Z7134 u98 98),Z2315,Z2315⟩,⟨Z3372,(R Z7776 u116 116),Z3372,Z3372⟩,Z5224⟩⟩,⟨⟨⟨Z354,Z5679,Z354,Z354⟩,⟨(R u96 Z1648 96),(R (R (R Z6787 u68 68) u77 77) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u51 Z2635 51),(R Z7298 u77 77),(R u51 Z2635 51),(R u51 Z2635 51)⟩,Z3684⟩,⟨⟨Z679,(R Z5958 u68 68),Z679,Z679⟩,⟨(R Z1974 u70 70),(R (R Z6910 u70 70) u74 74),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2978,(R Z7460 u77 77),Z2978,Z2978⟩,Z3884⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z6310 u77 77) u98 98),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2201,(R Z7040 u74 74),Z2201,Z2201⟩,⟨Z3176,(R Z7703 u89 89),Z3176,Z3176⟩,Z5066⟩,⟨⟨(R u96 Z1457 96),Z6652,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2361 48),Z7156,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,Z7802,Z3424,Z3424⟩,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5307,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R Z6724 u68 68) u70 70),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2428 112),(R (R Z7217 u74 74) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3464⟩,⟨⟨Z517,Z5747,Z517,Z517⟩,⟨(R Z1787 u33 33),(R (R (R Z6842 u68 68) u98 98) u116 116),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2763,(R (R Z7356 u98 98) u116 116),Z2763,Z2763⟩,Z3758⟩,⟨⟨(R Z773 u77 77),(R (R Z6062 u70 70) u98 98),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u48 Z2041 48),(R Z6962 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3029,(R Z7589 u98 98),Z3029,Z3029⟩,Z4806⟩,⟨⟨(R u96 Z1245 96),(R Z6425 u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2238,(R (R Z7071 u77 77) u89 89),Z2238,Z2238⟩,⟨Z3260,(R Z7736 u98 98),Z3260,Z3260⟩,Z5133⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5460,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1573 32),(R Z6747 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2468 48),(R (R Z7250 u74 74) u98 98),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3557⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5813,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6861 u68 68),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u119 Z2828 119),(R Z7386 u116 116),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3831⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z6142,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z2110,(R (R Z6993 u70 70) u98 98),Z2110,Z2110⟩,⟨Z3078,Z7607,Z3078,Z3078⟩,Z4895⟩,⟨⟨Z1374,(R Z6534 u98 98),Z1374,Z1374⟩,⟨(R u112 Z2286 112),(R (R Z7118 u89 89) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3326,(R (R Z7758 u98 98) u116 116),Z3326,Z3326⟩,Z5173⟩⟩,⟨⟨⟨Z308,Z5597,Z308,Z308⟩,⟨(R u32 Z1629 32),(R Z6771 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2487 112),(R (R Z7272 u74 74) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3637⟩,⟨⟨Z628,Z5869,Z628,Z628⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6890 u70 70) u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2927 113),(R (R Z7445 u77 77) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3871⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z6236 u77 77),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2162,(R Z7020 u70 70),Z2162,Z2162⟩,⟨Z3145,(R (R Z7689 u89 89) u98 98),Z3145,Z3145⟩,Z5005⟩,⟨⟨(R u32 Z1426 32),Z6592,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2338,Z7138,Z2338,Z2338⟩,⟨Z3385,(R Z7782 u116 116),Z3385,Z3385⟩,Z5239⟩⟩,⟨⟨⟨Z372,Z5707,Z372,Z372⟩,⟨(R u96 Z1654 96),(R Z6809 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2646,Z7323,Z2646,Z2646⟩,Z3701⟩,⟨⟨Z697,(R (R Z5970 u68 68) u77 77),Z697,Z697⟩,⟨Z1990,(R (R Z6916 u70 70) u74 74),Z1990,Z1990⟩,⟨Z2988,(R Z7465 u77 77),Z2988,Z2988⟩,Z4740⟩,⟨⟨(R Z1173 u55 55),(R Z6320 u77 77),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2205,(R Z7046 u74 74),Z2205,Z2205⟩,⟨Z3182,(R Z7707 u89 89),Z3182,Z3182⟩,Z5070⟩,⟨⟨(R u21 Z1474 21),(R Z6668 u116 116),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2375 112),(R Z7162 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,Z7810,Z3434,Z3434⟩,Z5265⟩⟩⟩,⟨⟨⟨⟨Z148,Z5312,Z148,Z148⟩,⟨(R u32 Z1523 32),(R (R Z6731 u68 68) u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2432 112),(R (R Z7221 u74 74) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3512⟩,⟨⟨Z529,Z5751,Z529,Z529⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6847 u68 68) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2775,Z7362,Z2775,Z2775⟩,Z3762⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6080 u70 70) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u112 Z2058 112),(R Z6966 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3037,(R Z7594 u98 98),Z3037,Z3037⟩,Z4827⟩,⟨⟨Z1307,Z6448,Z1307,Z1307⟩,⟨(R u48 Z2254 48),(R (R Z7076 u77 77) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7741 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5140⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5478,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1578 32),(R (R Z6755 u68 68) u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2474 112),(R (R Z7256 u74 74) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3564⟩,⟨⟨Z588,Z5831,Z588,Z588⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z6866 u68 68),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7414 u77 77),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3852⟩,⟨⟨(R u51 Z955 51),(R Z6170 u74 74),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7001 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z3103 u116 116),(R Z7612 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4910⟩,⟨⟨Z1394,(R Z6558 u98 98),Z1394,Z1394⟩,⟨Z2301,(R (R Z7122 u89 89) u116 116),Z2301,Z2301⟩,⟨Z3333,(R Z7767 u98 98),Z3333,Z3333⟩,Z5185⟩⟩,⟨⟨⟨Z323,Z5610,Z323,Z323⟩,⟨(R u32 Z1636 32),(R Z6776 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z7280 u74 74) u116 116),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3651⟩,⟨⟨Z638,(R Z5879 u70 70),Z638,Z638⟩,⟨Z1931,(R (R Z6895 u70 70) u116 116),Z1931,Z1931⟩,⟨(R Z2942 u89 89),(R (R Z7450 u77 77) u98 98),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3875⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z6262,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z7025 u70 70) u116 116),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3154,(R (R Z7694 u89 89) u98 98),Z3154,Z3154⟩,Z5056⟩,⟨⟨(R u96 Z1440 96),Z6604,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2345 u77 77),Z7144,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3394,Z7789,Z3394,Z3394⟩,Z5245⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z5720,(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R u96 Z1658 96),(R Z6815 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2713 113),Z7327,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3708⟩,⟨⟨Z724,(R Z5994 u68 68),Z724,Z724⟩,⟨(R u119 Z2015 119),(R Z6923 u70 70),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2996 u114 114),(R (R Z7474 u77 77) u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4757⟩,⟨⟨(R u119 Z1193 119),(R (R Z6328 u77 77) u116 116),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2223,(R Z7053 u77 77),Z2223,Z2223⟩,⟨Z3204,(R Z7713 u89 89),Z3204,Z3204⟩,Z5083⟩,⟨⟨(R u21 Z1480 21),Z6686,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2386 112),(R Z7179 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3445,Z7817,Z3445,Z3445⟩,Z5278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z5293,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1485,(R (R Z6713 u68 68) u70 70),Z1485,Z1485⟩,⟨(R u48 Z2404 48),(R (R Z7193 u74 74) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3452,Z7825,Z3452,Z3452⟩⟩,⟨⟨Z472,Z5733,Z472,Z472⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6832 u68 68) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2748,(R Z7344 u89 89),Z2748,Z2748⟩,Z3719⟩,⟨⟨Z739,(R Z6030 u70 70),Z739,Z739⟩,⟨(R u119 Z2020 119),(R (R (R Z6936 u70 70) u77 77) u98 98),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u51 Z3007 51),(R Z7579 u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4773⟩,⟨⟨(R u32 Z1215 32),(R Z6346 u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2229,Z7060,Z2229,Z2229⟩,⟨Z3211,(R (R Z7721 u89 89) u116 116),Z3211,Z3211⟩,Z5101⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5373,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u32 Z1534 32),(R (R Z6738 u68 68) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2437 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3525⟩,⟨⟨(R Z536 u9 9),Z5783,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1821,(R Z6853 u68 68),Z1821,Z1821⟩,⟨(R Z2783 u114 114),Z7368,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3813⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6106,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2071 112),(R (R Z6984 u70 70) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3047 u115 115),(R Z7599 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4853⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z6510 u89 89) u116 116),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),Z7099,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7748 u98 98) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5145⟩⟩,⟨⟨⟨Z267,Z5534,Z267,Z267⟩,⟨(R u96 Z1599 96),(R (R Z6761 u68 68) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2479 112),(R Z7263 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3616⟩,⟨⟨(R Z614 u74 74),Z5859,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6873 u68 68) u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z2864 u55 55),(R Z7421 u77 77),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3861⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6206 u74 74),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2144,(R Z7009 u70 70),Z2144,Z2144⟩,⟨Z3115,(R Z7618 u116 116),Z3115,Z3115⟩,Z4933⟩,⟨⟨(R Z1407 u89 89),Z6574,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2312,(R Z7129 u98 98),Z2312,Z2312⟩,⟨Z3351,Z7773,Z3351,Z3351⟩,Z5211⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5671,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1644 96),(R (R Z6784 u68 68) u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u51 Z2600 51) u55 55),(R Z7291 u74 74),(R (R u51 Z2600 51) u55 55),(R (R u51 Z2600 51) u55 55)⟩,Z3668⟩,⟨⟨Z676,Z5951,Z676,Z676⟩,⟨(R Z1971 u98 98),(R (R (R Z6906 u70 70) u74 74) u89 89),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7455 u77 77) u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3880⟩,⟨⟨(R u21 Z1105 21),(R Z6298 u77 77),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2189,(R Z7035 u70 70),Z2189,Z2189⟩,⟨Z3163,(R (R Z7699 u89 89) u116 116),Z3163,Z3163⟩,Z5062⟩,⟨⟨(R u96 Z1451 96),(R Z6630 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2351 48),(R Z7152 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3417,(R Z7797 u116 116),Z3417,Z3417⟩,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5304,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R (R Z6721 u68 68) u70 70) u98 98),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2410 48),(R (R Z7200 u74 74) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3458,(R Z7841 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5744,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u51 Z1782 51),(R (R Z6839 u68 68) u98 98),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7348 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3741⟩,⟨⟨Z749,(R (R Z6042 u70 70) u77 77),Z749,Z749⟩,⟨(R u48 Z2032 48),(R (R Z6945 u70 70) u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u51 Z3019 51),(R Z7583 u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4800⟩,⟨⟨(R u96 Z1232 96),Z6418,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2235,Z7065,Z2235,Z2235⟩,⟨(R Z3235 u55 55),(R Z7731 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z5120⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5436,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1558 96),(R (R Z6742 u68 68) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2461 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3543⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5796,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1832,(R (R Z6857 u68 68) u116 116),Z1832,Z1832⟩,⟨(R u119 Z2822 119),Z7378,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3826⟩,⟨⟨(R u82 (R u66 Z921 66) 82),(R Z6130 u98 98),(R u82 (R u66 Z921 66) 82),(R u82 (R u66 Z921 66) 82)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6990 u70 70) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3054,Z7604,Z3054,Z3054⟩,Z4858⟩,⟨⟨Z1364,(R Z6528 u89 89),Z1364,Z1364⟩,⟨(R u112 Z2280 112),Z7104,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3321,(R Z7753 u98 98),Z3321,Z3321⟩,Z5160⟩⟩,⟨⟨⟨Z300,Z5540,Z300,Z300⟩,⟨(R u96 Z1606 96),(R (R Z6768 u68 68) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2483 112),(R Z7269 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3620⟩,⟨⟨Z622,Z5865,Z622,Z622⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6885 u70 70),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2892 u116 116),(R (R (R Z7438 u77 77) u89 89) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3868⟩,⟨⟨(R u82 Z1016 82),(R Z6226 u74 74),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2153,(R Z7015 u70 70),Z2153,Z2153⟩,⟨(R (R Z3131 u53 53) u57 57),Z7630,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5001⟩,⟨⟨(R Z1412 u89 89),(R Z6580 u116 116),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2319,(R Z7135 u98 98),Z2319,Z2319⟩,⟨Z3375,Z7779,Z3375,Z3375⟩,Z5230⟩⟩,⟨⟨⟨Z359,Z5692,Z359,Z359⟩,⟨(R u96 Z1650 96),(R (R Z6788 u68 68) u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u51 Z2636 51),(R Z7299 u77 77),(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3688⟩,⟨⟨Z680,(R (R Z5962 u68 68) u74 74),Z680,Z680⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R (R Z6911 u70 70) u74 74) u116 116),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2979,(R Z7461 u77 77),Z2979,Z2979⟩,Z3885⟩,⟨⟨Z1148,(R Z6314 u77 77),Z1148,Z1148⟩,⟨Z2202,(R (R Z7042 u74 74) u89 89),Z2202,Z2202⟩,⟨Z3179,(R Z7704 u89 89),Z3179,Z3179⟩,Z5067⟩,⟨⟨(R u96 Z1458 96),(R Z6656 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2362 48),(R Z7158 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3427,(R Z7803 u116 116),Z3427,Z3427⟩,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5308,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1520 32),(R (R (R Z6725 u68 68) u70 70) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2429 112),(R Z7218 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3465⟩,⟨⟨Z518,Z5748,Z518,Z518⟩,⟨Z1796,(R (R Z6843 u68 68) u98 98),Z1796,Z1796⟩,⟨Z2768,(R Z7357 u98 98),Z2768,Z2768⟩,Z3759⟩,⟨⟨(R Z774 u77 77),(R Z6068 u70 70),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u48 Z2045 48),(R Z6963 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3031,(R Z7590 u98 98),Z3031,Z3031⟩,Z4808⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6427 u116 116),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2240,(R Z7073 u77 77),Z2240,Z2240⟩,⟨Z3264,(R Z7738 u98 98),Z3264,Z3264⟩,Z5137⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5463,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1574 32),(R (R Z6748 u68 68) u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7251 u74 74) u98 98) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3559⟩,⟨⟨Z565,Z5814,Z565,Z565⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6862 u68 68),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u119 Z2829 119),Z7391,(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3832⟩,⟨⟨Z936,(R Z6146 u116 116),Z936,Z936⟩,⟨Z2121,(R (R (R Z6995 u70 70) u98 98) u116 116),Z2121,Z2121⟩,⟨Z3081,Z7609,Z3081,Z3081⟩,Z4900⟩,⟨⟨Z1375,(R Z6536 u98 98),Z1375,Z1375⟩,⟨(R u112 Z2287 112),(R Z7119 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3327,(R Z7760 u98 98),Z3327,Z3327⟩,Z5178⟩⟩,⟨⟨⟨Z309,Z5601,Z309,Z309⟩,⟨(R u32 Z1631 32),(R Z6772 u68 68),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2515 113),(R Z7273 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3639⟩,⟨⟨Z632,Z5870,Z632,Z632⟩,⟨Z1924,(R (R Z6891 u70 70) u98 98),Z1924,Z1924⟩,⟨(R u113 Z2930 113),(R (R Z7446 u77 77) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3872⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6242,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2165,(R Z7021 u70 70),Z2165,Z2165⟩,⟨Z3147,(R (R Z7690 u89 89) u98 98),Z3147,Z3147⟩,Z5007⟩,⟨⟨(R u32 Z1430 32),Z6594,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2342,(R Z7139 u116 116),Z2342,Z2342⟩,⟨Z3388,(R Z7784 u116 116),Z3388,Z3388⟩,Z5240⟩⟩,⟨⟨⟨Z377,Z5712,Z377,Z377⟩,⟨(R u96 Z1655 96),(R Z6810 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2648,Z7324,Z2648,Z2648⟩,Z3703⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),(R (R Z5972 u68 68) u77 77),(R (R (R Z719 u70 70) u74 74) u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨Z1999,(R (R Z6917 u70 70) u77 77),Z1999,Z1999⟩,⟨Z2991,(R Z7466 u77 77),Z2991,Z2991⟩,Z4744⟩,⟨⟨(R u119 Z1181 119),(R Z6322 u77 77),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2212,(R (R Z7047 u74 74) u116 116),Z2212,Z2212⟩,⟨Z3184,(R Z7710 u89 89),Z3184,Z3184⟩,Z5071⟩,⟨⟨(R u21 Z1475 21),(R Z6670 u116 116),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2376 112),Z7170,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,Z7811,Z3436,Z3436⟩,Z5266⟩⟩⟩,⟨⟨⟨⟨Z150,Z5362,Z150,Z150⟩,⟨(R u32 Z1530 32),(R Z6732 u68 68),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2433 112),(R Z7224 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3517⟩,⟨⟨Z530,Z5752,Z530,Z530⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6848 u68 68),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2776,Z7363,Z2776,Z2776⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6084 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u112 Z2061 112),(R Z6969 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3038,(R Z7595 u98 98),Z3038,Z3038⟩,Z4831⟩,⟨⟨Z1313,(R (R Z6494 u89 89) u98 98),Z1313,Z1313⟩,⟨(R u48 Z2255 48),(R Z7079 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7742 u98 98) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5141⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5479,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1579 32),(R (R Z6756 u68 68) u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2475 112),(R Z7257 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3572⟩,⟨⟨Z590,Z5834,Z590,Z590⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R Z6867 u68 68),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7415 u77 77),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3854⟩,⟨⟨(R u51 Z956 51),(R (R Z6174 u74 74) u77 77),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7002 u70 70),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z3104 u116 116),Z7613,(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4916⟩,⟨⟨Z1395,(R Z6564 u98 98),Z1395,Z1395⟩,⟨Z2305,(R Z7123 u89 89),Z2305,Z2305⟩,⟨Z3335,(R Z7768 u98 98),Z3335,Z3335⟩,Z5186⟩⟩,⟨⟨⟨Z326,Z5649,Z326,Z326⟩,⟨(R u32 Z1638 32),(R Z6777 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z7281 u74 74) u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3661⟩,⟨⟨(R Z639 u9 9),Z5883,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1932,(R Z6899 u70 70),Z1932,Z1932⟩,⟨Z2946,(R (R Z7451 u77 77) u98 98),Z2946,Z2946⟩,Z3876⟩,⟨⟨Z1095,Z6274,Z1095,Z1095⟩,⟨(R Z2185 u74 74),(R (R Z7026 u70 70) u116 116),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3155,(R (R Z7695 u89 89) u98 98),Z3155,Z3155⟩,Z5057⟩,⟨⟨(R u96 Z1444 96),(R Z6606 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2346 u77 77),Z7145,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3395,Z7790,Z3395,Z3395⟩,Z5247⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5726,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6816 u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7329,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3710⟩,⟨⟨Z735,(R Z5995 u68 68),Z735,Z735⟩,⟨Z2016,(R Z6925 u70 70),Z2016,Z2016⟩,⟨Z2999,(R (R Z7476 u77 77) u116 116),Z2999,Z2999⟩,Z4761⟩,⟨⟨(R Z1195 u85 85),(R Z6330 u77 77),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2224,Z7055,Z2224,Z2224⟩,⟨Z3205,(R Z7715 u89 89),Z3205,Z3205⟩,Z5091⟩,⟨⟨(R u21 Z1481 21),Z6688,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2388 112),(R Z7180 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3446,(R Z7818 u116 116),Z3446,Z3446⟩,Z5280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z5296,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1486 21),(R (R (R Z6714 u68 68) u70 70) u74 74),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2405 48),(R (R Z7195 u74 74) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3454,Z7830,Z3454,Z3454⟩⟩,⟨⟨Z475,Z5738,Z475,Z475⟩,⟨Z1765,(R (R (R Z6833 u68 68) u89 89) u116 116),Z1765,Z1765⟩,⟨Z2749,(R Z7345 u89 89),Z2749,Z2749⟩,Z3724⟩,⟨⟨Z740,(R (R Z6034 u70 70) u74 74),Z740,Z740⟩,⟨Z2021,(R (R Z6937 u70 70) u77 77),Z2021,Z2021⟩,⟨(R u51 Z3008 51),(R Z7580 u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4779⟩,⟨⟨(R u32 Z1218 32),(R Z6348 u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2230,Z7061,Z2230,Z2230⟩,⟨(R Z3232 u55 55),(R (R Z7722 u89 89) u116 116),(R Z3232 u55 55),(R Z3232 u55 55)⟩,Z5104⟩⟩,⟨⟨⟨(R Z164 u2 2),Z5410,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u32 Z1535 32),(R Z6739 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2456 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3536⟩,⟨⟨(R Z538 u9 9),Z5784,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1822,(R Z6854 u68 68),Z1822,Z1822⟩,⟨(R Z2785 u114 114),Z7369,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3816⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6110 u77 77),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2073 112),(R (R Z6985 u70 70) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3049 u115 115),Z7600,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4854⟩,⟨⟨Z1360,(R (R Z6512 u89 89) u116 116),Z1360,Z1360⟩,⟨(R u112 Z2274 112),Z7100,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3317,(R Z7749 u98 98),Z3317,Z3317⟩,Z5146⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5537,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1603 96),(R (R Z6762 u68 68) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2480 112),(R Z7264 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3617⟩,⟨⟨(R Z616 u68 68),Z5860,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1899,(R Z6875 u68 68),Z1899,Z1899⟩,⟨(R Z2865 u55 55),(R Z7422 u77 77),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3863⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6208 u74 74),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2145,(R (R Z7010 u70 70) u116 116),Z2145,Z2145⟩,⟨Z3121,(R Z7620 u116 116),Z3121,Z3121⟩,Z4935⟩,⟨⟨(R Z1408 u89 89),(R Z6577 u116 116),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2313,(R Z7130 u98 98),Z2313,Z2313⟩,⟨Z3352,Z7774,Z3352,Z3352⟩,Z5217⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5673,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1646 96),(R (R Z6785 u68 68) u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u51 Z2633 51),(R Z7292 u74 74),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3670⟩,⟨⟨Z677,(R (R Z5954 u68 68) u70 70),Z677,Z677⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R (R Z6907 u70 70) u74 74) u98 98),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7458 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3881⟩,⟨⟨(R u82 Z1134 82),(R (R Z6306 u77 77) u89 89),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2192,(R Z7036 u70 70),Z2192,Z2192⟩,⟨Z3165,(R Z7700 u89 89),Z3165,Z3165⟩,Z5064⟩,⟨⟨(R u96 Z1452 96),Z6646,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2352 48),Z7153,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3418,Z7798,Z3418,Z3418⟩,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5305,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z6722 u68 68) u70 70),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2411 48),(R (R Z7201 u74 74) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,(R Z7842 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5745,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u51 Z1784 51),(R (R Z6840 u68 68) u98 98),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7353 u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3756⟩,⟨⟨Z768,(R (R Z6044 u70 70) u77 77),Z768,Z768⟩,⟨(R u48 Z2038 48),(R (R Z6960 u70 70) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3022 u57 57),(R Z7586 u89 89),(R Z3022 u57 57),(R Z3022 u57 57)⟩,Z4802⟩,⟨⟨(R u96 Z1235 96),Z6420,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2236,Z7066,Z2236,Z2236⟩,⟨(R Z3236 u55 55),(R Z7733 u98 98),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z5122⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5455,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1560 96),(R Z6743 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2462 48),(R (R Z7247 u74 74) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3553⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5797,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1833,(R Z6858 u68 68),Z1833,Z1833⟩,⟨(R u119 Z2823 119),Z7380,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3829⟩,⟨⟨(R u82 (R u66 Z923 66) 82),Z6134,(R u82 (R u66 Z923 66) 82),(R u82 (R u66 Z923 66) 82)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6991 u70 70) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3075,Z7605,Z3075,Z3075⟩,Z4872⟩,⟨⟨Z1371,(R Z6530 u89 89),Z1371,Z1371⟩,⟨(R u112 Z2281 112),Z7105,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3323,(R (R Z7754 u98 98) u116 116),Z3323,Z3323⟩,Z5164⟩⟩,⟨⟨⟨Z305,Z5541,Z305,Z305⟩,⟨(R u96 Z1608 96),(R (R Z6769 u68 68) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2484 112),(R Z7270 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3632⟩,⟨⟨Z626,Z5866,Z626,Z626⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6886 u70 70) u77 77),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2921 113),(R (R Z7439 u77 77) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3869⟩,⟨⟨(R u82 Z1017 82),(R Z6230 u74 74),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2156,(R (R Z7016 u70 70) u116 116),Z2156,Z2156⟩,⟨Z3132,Z7632,Z3132,Z3132⟩,Z5002⟩,⟨⟨(R u32 Z1419 32),Z6584,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2326,(R Z7136 u98 98),Z2326,Z2326⟩,⟨Z3378,Z7780,Z3378,Z3378⟩,Z5232⟩⟩,⟨⟨⟨Z365,Z5704,Z365,Z365⟩,⟨(R u96 Z1651 96),(R (R Z6791 u68 68) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u51 Z2637 51),(R (R Z7301 u77 77) u116 116),(R u51 Z2637 51),(R u51 Z2637 51)⟩,Z3697⟩,⟨⟨Z694,(R (R Z5964 u68 68) u74 74),Z694,Z694⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R Z6912 u70 70) u74 74),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨Z2984,(R (R Z7462 u77 77) u116 116),Z2984,Z2984⟩,Z3886⟩,⟨⟨(R u21 Z1151 21),(R Z6315 u77 77),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2203,(R Z7044 u74 74),Z2203,Z2203⟩,⟨Z3180,(R Z7705 u89 89),Z3180,Z3180⟩,Z5068⟩,⟨⟨Z1466,(R Z6661 u116 116),Z1466,Z1466⟩,⟨(R u48 Z2363 48),(R Z7160 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,(R Z7806 u116 116),Z3432,Z3432⟩,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5309,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1521 32),(R (R Z6729 u68 68) u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2430 112),(R Z7219 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3505⟩,⟨⟨Z519,Z5749,Z519,Z519⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6845 u68 68) u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2769,(R Z7360 u98 98),Z2769,Z2769⟩,Z3760⟩,⟨⟨Z775,(R Z6076 u70 70),Z775,Z775⟩,⟨(R u48 Z2048 48),(R Z6964 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,(R (R Z7591 u98 98) u116 116),Z3032,Z3032⟩,Z4811⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6428 u116 116),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2243 48),(R Z7074 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7739 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5138⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5464,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1575 32),(R (R (R Z6749 u68 68) u74 74) u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2472 112),(R (R Z7252 u74 74) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3560⟩,⟨⟨Z567,Z5816,Z567,Z567⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R Z6863 u68 68) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨(R u119 Z2833 119),Z7397,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3842⟩,⟨⟨Z941,(R Z6148 u116 116),Z941,Z941⟩,⟨(R Z2130 u97 97),(R (R Z6999 u70 70) u98 98),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3099 u116 116),Z7610,(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4903⟩,⟨⟨Z1376,(R Z6542 u98 98),Z1376,Z1376⟩,⟨Z2295,(R Z7120 u89 89),Z2295,Z2295⟩,⟨Z3328,(R Z7762 u98 98),Z3328,Z3328⟩,Z5183⟩⟩,⟨⟨⟨Z310,Z5603,Z310,Z310⟩,⟨(R u32 Z1632 32),(R (R Z6773 u68 68) u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z7276 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3641⟩,⟨⟨Z633,Z5871,Z633,Z633⟩,⟨Z1927,(R Z6892 u70 70),Z1927,Z1927⟩,⟨(R u113 Z2933 113),(R (R (R Z7447 u77 77) u98 98) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3873⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z6254 u98 98),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2168,(R (R Z7022 u70 70) u116 116),Z2168,Z2168⟩,⟨Z3152,(R (R (R Z7691 u89 89) u98 98) u116 116),Z3152,Z3152⟩,Z5011⟩,⟨⟨(R u32 Z1431 32),Z6596,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2343 u77 77),Z7142,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3392,(R Z7785 u116 116),Z3392,Z3392⟩,Z5242⟩⟩,⟨⟨⟨Z378,Z5715,Z378,Z378⟩,⟨(R u96 Z1656 96),(R Z6811 u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7325,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3704⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R Z5992 u68 68) u98 98),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R Z2002 u55 55),(R Z6919 u70 70),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2993 u114 114),(R (R Z7468 u77 77) u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4751⟩,⟨⟨Z1191,(R Z6324 u77 77),Z1191,Z1191⟩,⟨Z2214,(R Z7050 u74 74),Z2214,Z2214⟩,⟨Z3189,(R Z7711 u89 89),Z3189,Z3189⟩,Z5072⟩,⟨⟨Z1476,(R Z6672 u116 116),Z1476,Z1476⟩,⟨(R u112 Z2377 112),Z7172,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z7815,Z3437,Z3437⟩,Z5267⟩⟩⟩,⟨⟨⟨⟨Z158,Z5368,Z158,Z158⟩,⟨(R u32 Z1531 32),(R (R Z6733 u68 68) u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2434 112),(R Z7225 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3521⟩,⟨⟨Z531,Z5757,Z531,Z531⟩,⟨Z1818,(R Z6849 u68 68),Z1818,Z1818⟩,⟨Z2780,(R Z7364 u116 116),Z2780,Z2780⟩,Z3764⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6090 u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u112 Z2064 112),(R Z6970 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3041,(R Z7596 u98 98),Z3041,Z3041⟩,Z4838⟩,⟨⟨Z1317,(R Z6498 u89 89),Z1317,Z1317⟩,⟨(R u48 Z2260 48),(R Z7080 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7745 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5142⟩⟩,⟨⟨⟨Z261,Z5480,Z261,Z261⟩,⟨(R u32 Z1580 32),(R (R Z6757 u68 68) u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2476 112),(R (R Z7259 u74 74) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3613⟩,⟨⟨Z591,Z5849,Z591,Z591⟩,⟨Z1871,(R Z6868 u68 68),Z1871,Z1871⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7416 u77 77),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3855⟩,⟨⟨(R Z957 u17 17),(R (R Z6190 u74 74) u89 89),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7003 u70 70) u116 116),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3105,Z7615,Z3105,Z3105⟩,Z4926⟩,⟨⟨Z1403,(R Z6566 u98 98),Z1403,Z1403⟩,⟨Z2308,(R Z7125 u89 89),Z2308,Z2308⟩,⟨Z3337,Z7769,Z3337,Z3337⟩,Z5189⟩⟩,⟨⟨⟨Z346,Z5658,Z346,Z346⟩,⟨(R u32 Z1640 32),(R Z6778 u68 68),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7282 u74 74) u116 116),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3663⟩,⟨⟨(R Z640 u9 9),(R Z5895 u77 77),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1934,(R (R Z6901 u70 70) u74 74),Z1934,Z1934⟩,⟨Z2958,(R (R Z7452 u77 77) u98 98),Z2958,Z2958⟩,Z3877⟩,⟨⟨(R u21 Z1098 21),Z6282,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z7029 u70 70),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3156,(R (R Z7696 u89 89) u98 98),Z3156,Z3156⟩,Z5058⟩,⟨⟨(R u96 Z1445 96),(R Z6608 u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2347 u77 77),(R Z7146 u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3397,Z7794,Z3397,Z3397⟩,Z5253⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5727,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R (R Z6829 u68 68) u89 89) u98 98),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7330,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3712⟩,⟨⟨Z736,(R Z5996 u68 68),Z736,Z736⟩,⟨(R u119 Z2017 119),(R Z6927 u70 70),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u51 Z3004 51),(R (R Z7477 u77 77) u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4763⟩,⟨⟨(R u32 Z1203 32),(R Z6338 u77 77),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2225,(R Z7057 u89 89),Z2225,Z2225⟩,⟨Z3207,(R Z7716 u89 89),Z3207,Z3207⟩,Z5093⟩,⟨⟨Z1482,Z6704,Z1482,Z1482⟩,⟨(R u112 Z2389 112),(R (R Z7189 u74 74) u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3447,(R Z7820 u116 116),Z3447,Z3447⟩,Z5281⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21996 ok21996)
