import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s26352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737552788455440) (lf 57349) (lf 57349)) (node (lf 846773498580074636) (lf 6862972516317008347180) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8707854109071898083468) (lf 1071934784021938190) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9372026984762097385646)) (node (node (lf 112711552966797) (lf 981877088682983464) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655861) (lf 88520216494094) (lf 3825655861) (lf 3825655861)) (node (lf 48933972254741) (lf 1071938082557018132) (lf 48933972254741) (lf 48933972254741)) (lf 115457138711704186634616894)) (node (node (lf 47832447000599) (lf 981894680869027912) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 8707493781512778776584) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 127550328553498) (lf 8389369941) (lf 8389369941)) (lf 3408159)) (node (node (lf 999903581619609750) (lf 9297870667660967264284) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 114912455614661) (lf 8781695088973470040072) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 8188248102) (lf 66528037642313) (lf 66528037642313)) (lf 3424597))) (node (node (node (lf 1006706695) (lf 783715955561054232) (lf 1006706695) (lf 1006706695)) (node (lf 130854635831471) (lf 8043708259921224646714) (lf 130854635831471) (lf 130854635831471)) (node (lf 114912858300559) (lf 909805195020877838) (lf 114912858300559) (lf 114912858300559)) (lf 1007735)) (node (node (lf 113811198713999) (lf 1135001675037114412) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622837) (lf 90170758299674) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 82471291142166) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 84628054252200188107194376) (lf 1117010366271782998) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564833) (lf 666607519560531976) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 130850071887898) (lf 6376087631) (lf 6376087631)) (lf 3162411)) (node (node (lf 29140078338053) (lf 8043618171436002656284) (lf 29140078338053) (lf 29140078338053)) (node (lf 8560262142083443769540) (lf 738667307118837772) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 1071967769371164722) (lf 16040960235) (lf 16040960235)) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 783715955829489692) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686289) (lf 891801246032773128) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 1071934784827932686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826975031351)) (node (node (lf 97316511015049) (lf 900818892459933748) (lf 97316511015049) (lf 97316511015049)) (node (lf 1540283) (lf 8657453094) (lf 1540283) (lf 1540283)) (node (lf 5973385289) (lf 891795194289471510) (lf 5973385289) (lf 5973385289)) (lf 3244301)) (node (node (lf 1270064576834273307) (lf 7895918111459421437968) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 117111747322053) (lf 738665108229881864) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 8707745998485074772004) (lf 14967038111) (lf 14967038111)) (lf 3227961)) (node (node (lf 57727112241189) (lf 6862963501421172195358) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173263995018) (lf 891789696731332620) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 139104127639725) (lf 1044942873877610564) (lf 139104127639725) (lf 139104127639725)) (lf 3408241))) (node (node (node (lf 13624270987) (lf 837759151492251678) (lf 13624270987) (lf 13624270987)) (node (lf 12685058213) (lf 891801246301208588) (lf 12685058213) (lf 12685058213)) (node (lf 14027448465) (lf 8560027921910960783380) (lf 14027448465) (lf 14027448465)) (lf 8523833435)) (node (node (lf 46731190509573) (lf 1080963977066709046) (lf 46731190509573) (lf 46731190509573)) (node (lf 16980091053) (lf 1044943976006484038) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 1044917584841736214) (lf 1794139) (lf 1794139)) (lf 3408153)) (node (node (lf 990895282853224588) (lf 7896026202248525037592) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127008023060679) (lf 74774978281480) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810649) (lf 129749620244518) (lf 1810649) (lf 1810649)) (lf 3162439)) (node (node (lf 3959808045) (lf 8043618172535514284062) (lf 3959808045) (lf 3959808045)) (node (lf 112713566560397) (lf 666610813532012558) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648379043718479918) (lf 1071986461874438252) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 918823943845543952) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 6863008546213539004462) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197556295) (lf 8560027918612425900046) (lf 61028197556295) (lf 61028197556295)) (lf 111225898279995991998988336)) (node (node (lf 918828892453707914) (lf 1144006675268616232) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825639465) (lf 141297176592404) (lf 3825639465) (lf 3825639465)) (node (lf 14564368581) (lf 882786898744475668) (lf 14564368581) (lf 14564368581)) (lf 140754603065566)) (node (node (lf 100615985504407) (lf 1144024267454660680) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325167) (lf 8559928836122088685576) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 8187691034) (lf 8389369885) (lf 8389369885)) (lf 3522847)) (node (node (lf 270367) (lf 6862963500321660567580) (lf 270367) (lf 270367)) (node (lf 128107132035271) (lf 74774978936840) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621357445551554600) (lf 1062957271447273522) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3490135))) (node (node (node (lf 1543626759) (lf 900809545872900120) (lf 1543626759) (lf 1543626759)) (node (lf 3288719377) (lf 9298140900131284402234) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 78073244827662) (lf 122609439695047) (lf 122609439695047)) (lf 16980582581)) (node (node (lf 927837190414786698) (lf 900815593925050414) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1531963) (lf 127554154201114) (lf 1531963) (lf 1531963)) (node (lf 14564384967) (lf 7453223278585886048278) (lf 14564384967) (lf 14564384967)) (lf 3260675)) (node (node (lf 119307280507017) (lf 1117024659922944112) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515697) (lf 675614713446580232) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 1071946878649942052) (lf 8523604055) (lf 8523604055)) (lf 3309867)) (node (node (lf 99517413531813) (lf 9371783744745506291740) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 76974001438732) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1071984262045827122) (lf 1941613) (lf 1941613)) (lf 3211625))) (node (node (node (lf 79791760605869319544422404) (lf 900809546141335580) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16174686353) (lf 88519813808136) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 675621311321653268) (lf 5436465229) (lf 5436465229)) (lf 13872528070710259286072)) (node (node (lf 7674638256168252850316) (lf 963869287243235380) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124061) (lf 130852689133606) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 1071939182068645910) (lf 5973286937) (lf 5973286937)) (lf 3211535)) (node (node (lf 33537051025429) (lf 8043618164838932889616) (lf 33537051025429) (lf 33537051025429)) (node (lf 14228750533) (lf 8560027915313891016712) (lf 14228750533) (lf 14228750533)) (node (lf 778333) (lf 891802894360690724) (lf 778333) (lf 778333)) (lf 3375425)) (node (node (lf 97318121808009) (lf 8043564129339985739806) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710789) (lf 1071933684510507020) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057627309) (lf 909835984299442246) (lf 132507057627309) (lf 132507057627309)) (lf 3252619))) (node (node (node (lf 42333143965709) (lf 981874339568369694) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 725160913396727822) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 738671710936793108) (lf 16174948553) (lf 16174948553)) (lf 2072701)) (node (node (lf 117108525703317) (lf 900822190994817082) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228341807) (lf 111061479931978) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 82471560331286) (lf 67626072629275) (lf 67626072629275)) (lf 3522841)) (node (node (lf 52228882915351) (lf 6420178592157042720796) (lf 52228882915351) (lf 52228882915351)) (node (lf 126458200178887) (lf 1044909887320375304) (lf 126458200178887) (lf 126458200178887)) (node (lf 1777825) (lf 1044942872669356070) (lf 1777825) (lf 1777825)) (lf 3342663)) (node (node (lf 1417261) (lf 9371783745845017919518) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 675618011981463566) (lf 130306155323589) (lf 130306155323589)) (lf 132507192058031) (lf 3359103)))) (node (node (node (node (lf 2483101701) (lf 981874338628845584) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 8043618181331607306286) (lf 7449468967) (lf 7449468967)) (node (lf 61029271330887) (lf 78068681326606) (lf 61029271330887) (lf 61029271330887)) (lf 132507192074449)) (node (node (lf 25840603766799) (lf 837764099630121004) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639513) (lf 88520619114516) (lf 8120639513) (lf 8120639513)) (node (lf 1810645) (lf 8781559987581718446100) (lf 1810645) (lf 1810645)) (lf 1056895)) (node (node (lf 819742003801809042) (lf 1144026466477916236) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 499769) (lf 6051198663690790535176) (lf 499769) (lf 499769)) (node (lf 14832853149) (lf 108859570569242) (lf 14832853149) (lf 14832853149)) (lf 3326245)) (node (node (lf 1319071) (lf 6862999529118679597084) (lf 1319071) (lf 1319071)) (node (lf 128106595147913) (lf 666609713215078412) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 909835981346619442) (lf 136905372803241) (lf 136905372803241)) (lf 3162463))) (node (node (node (lf 4764917767) (lf 963859940656201752) (lf 4764917767) (lf 4764917767)) (node (lf 3288670225) (lf 725156514947497992) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 882783600478027790) (lf 122609439694991) (lf 122609439694991)) (lf 16913465524)) (node (node (lf 9346855575561) (lf 963865988708352046) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341787) (lf 90170758316068) (lf 4228341787) (lf 4228341787)) (node (lf 14967038103) (lf 882787994900414486) (lf 14967038103) (lf 14967038103)) (lf 3350935)) (node (node (lf 7969822190145161576584) (lf 7895891089861657165840) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1613893) (lf 8559964864919107715080) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 891802890870865956) (lf 8523603999) (lf 8523603999)) (lf 3457327)) (node (node (lf 98967590576290) (lf 8043708243428550230044) (lf 98967590576290) (lf 98967590576290)) (node (lf 181425459019851) (lf 738667312621846540) (lf 181425459019851) (lf 181425459019851)) (node (lf 68726792233005) (lf 129750291808306) (lf 68726792233005) (lf 68726792233005)) (lf 3244397))) (node (node (node (lf 110512261243017) (lf 963859940924637212) (lf 110512261243017) (lf 110512261243017)) (node (lf 3959873587) (lf 666609719321985036) (lf 3959873587) (lf 3959873587)) (node (lf 7583965261) (lf 675621316153491476) (lf 7583965261) (lf 7583965261)) (lf 16711884985)) (node (node (lf 1220755) (lf 1144013272338382900) (lf 1220755) (lf 1220755)) (node (lf 8389107765) (lf 10805493810) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 7453367393773962166294) (lf 16711885015) (lf 16711885015)) (lf 3408145)) (node (node (lf 85837127663781805736280084) (lf 7895909108658213191704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47833655336967) (lf 74770146443272) (lf 47833655336967) (lf 47833655336967)) (node (lf 1056857) (lf 1044925281423130660) (lf 1056857) (lf 1056857)) (lf 3506497)) (node (node (lf 128104447385737) (lf 8043591150937750011934) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 882782500966400012) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 1071965571153510470) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3449251))) (node (node (node (lf 9887797121270329483268) (lf 810740302842593320) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 65424633159703) (lf 738678859104550926) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150803) (lf 1062930883167961108) (lf 14430150803) (lf 14430150803)) (lf 114852675792889672121417788)) (node (node (lf 954848893111279762) (lf 963872585778118714) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228309023) (lf 10805526646) (lf 4228309023) (lf 4228309023)) (node (lf 14967070923) (lf 90168141053978) (lf 14967070923) (lf 14967070923)) (lf 3326235)) (node (node (lf 86441664369572614550798358) (lf 7379409283991684235292) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259987013) (lf 74774978379784) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 108859839004710) (lf 1892515) (lf 1892515)) (lf 3293515)) (node (node (lf 7315234853) (lf 8043708244528061857822) (lf 7315234853) (lf 7315234853)) (node (lf 121509793800333) (lf 7453160223793056235534) (lf 121509793800333) (lf 121509793800333)) (lf 140203773485263) (lf 3473791)))) (node (node (node (node (lf 4630618117) (lf 734172511369134104) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 8043618184630142189620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 78073244729358) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9445818464107210014896)) (node (node (lf 9961593105863934074886) (lf 954857689941966892) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416639129) (lf 88520753332246) (lf 12416639129) (lf 12416639129)) (node (lf 1745045) (lf 81372048703508) (lf 1745045) (lf 1745045)) (lf 2105599)) (node (node (lf 1253401) (lf 1135020366734786638) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 7305577260705321746440) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 127551268519962) (lf 16980353229) (lf 16980353229)) (lf 3260711)) (node (node (lf 1351843) (lf 7379535384781250838556) (lf 1351843) (lf 1351843)) (node (lf 119310502109321) (lf 666609718583787532) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621465768) (lf 108859570569266) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3375457))) (node (node (node (lf 40133315338247) (lf 1144003925751349272) (lf 40133315338247) (lf 40133315338247)) (node (lf 11879702697) (lf 88519813054472) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 1044913187063660558) (lf 131405532684431) (lf 131405532684431)) (lf 69827109511255)) (node (node (lf 82209907429036952849055752) (lf 1135002774548742190) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 94905178124558541550665754) (lf 1071946882073083940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 1071939182068547606) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 50031738724379) (lf 6198817656675055681552) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953868503918762827780) (lf 74770146344968) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114587355) (lf 1071946878650040356) (lf 17114587355) (lf 17114587355)) (lf 3277107)) (node (node (lf 1324087979945549830) (lf 9298140883638609985564) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 129207314800843) (lf 1062926485121449996) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441399271468) (lf 8188248114) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3244399))) (node (node (node (lf 109962438312073) (lf 774708756708950046) (lf 109962438312073) (lf 109962438312073)) (node (lf 29140480991253) (lf 88520081588236) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965201) (lf 738671705299648532) (lf 7583965201) (lf 7583965201)) (lf 69827377979451)) (node (node (lf 29139004497941) (lf 927841589735833654) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058221) (lf 909834887673495620) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 891795197510860822) (lf 14564368537) (lf 14564368537)) (lf 3522833)) (node (node (lf 121506572181645) (lf 7600770210677578252312) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468220762355195910) (lf 1044909887320277000) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1827037) (lf 90168141725732) (lf 1827037) (lf 1827037)) (lf 3195205)) (node (node (lf 1044931881915941000) (lf 7379535385880762466334) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306155323595) (lf 1062926485793112076) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574767) (lf 111058862653514) (lf 69826572574767) (lf 69826572574767)) (lf 3219847))) (node (node (node (lf 112711552835723) (lf 918826693899681832) (lf 112711552835723) (lf 112711552835723)) (node (lf 12349530262) (lf 78073983025166) (lf 12349530262) (lf 12349530262)) (node (lf 14363033746) (lf 891794094777843732) (lf 14363033746) (lf 14363033746)) (lf 1153060608667254972)) (node (node (lf 1237015) (lf 1135009371618508858) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 630578717172793352) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 8187592730) (lf 6241869901) (lf 6241869901)) (lf 3473693)) (node (node (lf 122606218043535) (lf 7895918118056491204636) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259986953) (lf 8560181037701221892104) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 127551268519974) (lf 15638257863) (lf 15638257863)) (lf 3457357)) (node (node (lf 90673421238059478307602444) (lf 9150566932148176764958) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 78067875921934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9372026984762366017742) (lf 734173610343907344))))) (node (node (node (node (node (lf 17314136068) (lf 819744752043212816) (lf 17314136068) (lf 17314136068)) (node (lf 1062952877965025444) (lf 6862999537914772619308) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695823) (lf 78073244631054) (lf 1695823) (lf 1695823)) (lf 9372022478413690945710)) (node (node (lf 774704907479523466) (lf 1080956280485314600) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825655849) (lf 725162013311025172) (lf 3825655849) (lf 3825655849)) (node (lf 51132995510293) (lf 81371779710996) (lf 51132995510293) (lf 51132995510293)) (lf 115457138711704186097745982)) (node (node (lf 47832447049751) (lf 1080973872671359048) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 630578722541502472) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 129749620244506) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 999903581619609742) (lf 9371657643955939688476) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502125765) (lf 1044909888260341768) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 891820483057057842) (lf 66528037642281) (lf 66528037642281)) (lf 3473749))) (node (node (node (lf 1543577607) (lf 810737553325326360) (lf 1543577607) (lf 1543577607)) (node (lf 130853696299150) (lf 8043735281518988918842) (lf 130853696299150) (lf 130853696299150)) (node (lf 131405666967751) (lf 1044913185855258638) (lf 131405666967751) (lf 131405666967751)) (lf 974899)) (node (node (lf 113811198828687) (lf 1144008874291871788) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524441) (lf 10804838426) (lf 12416524441) (lf 12416524441)) (node (lf 65426780905495) (lf 82471559577622) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 84122774184073) (lf 1144031964036055126) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548473) (lf 666607519828967432) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 8188248090) (lf 8523604059) (lf 8523604059)) (lf 3195179)) (node (node (lf 1315075283132653572) (lf 8855274910680699322396) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 7969930299079227113608) (lf 76968364294156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 111058593857586) (lf 15906726091) (lf 15906726091)) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 810737553593761820) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686381) (lf 909815644542287880) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 78073513820174) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13798732086666477617206)) (node (node (lf 114908697059465) (lf 918833290969448500) (lf 114908697059465) (lf 114908697059465)) (node (lf 1556667) (lf 108862456250406) (lf 1556667) (lf 1556667)) (node (lf 8120901717) (lf 909809593067388950) (lf 8120901717) (lf 8120901717)) (lf 3260685)) (node (node (lf 1270064576834289691) (lf 8043492064049366286352) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 116561924391109) (lf 738665109035188232) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587343) (lf 882795694837497892) (lf 17114587343) (lf 17114587343)) (lf 3359035)) (node (node (lf 57727112241161) (lf 8043555122140730982430) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173398212746) (lf 909804095509250060) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 130307900154029) (lf 1062957272118689860) (lf 130307900154029) (lf 130307900154029)) (lf 3457393))) (node (node (node (lf 1155085) (lf 918823944785068062) (lf 1155085) (lf 1155085)) (node (lf 12148056213) (lf 1044923633632083980) (lf 12148056213) (lf 12148056213)) (node (lf 14027432137) (lf 8707601874500905631764) (lf 14027432137) (lf 14027432137)) (lf 8523833403)) (node (node (lf 46732801187861) (lf 1116992774085738550) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091037) (lf 108862456643654) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978123) (lf 1062931983351250966) (lf 67626206978123) (lf 67626206978123)) (lf 3424537)) (node (node (lf 8117414157133615890572) (lf 8043618169236979400728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117661570236615) (lf 882780298319118344) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810641) (lf 130849266090022) (lf 1810641) (lf 1810641)) (lf 3211591)) (node (node (lf 19998818348) (lf 8855274911780210950174) (lf 19998818348) (lf 19998818348)) (node (lf 130306960629963) (lf 7305577264003856629774) (lf 130306960629963) (lf 130306960629963)) (node (lf 1648386740299874350) (lf 129750560325740) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3473789)))) (node (node (node (node (lf 10872832138) (lf 927831143100301328) (lf 10872832138) (lf 10872832138)) (node (lf 1433647) (lf 7600878309163263246382) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 8707601871202370748430) (lf 43435743043599) (lf 43435743043599)) (lf 111225898279995991730552880)) (node (node (lf 918828892453732493) (lf 783720904101576748) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639449) (lf 88520618557460) (lf 3825639449) (lf 3825639449)) (node (lf 1777877) (lf 7453376399873705295892) (lf 1777877) (lf 1777877)) (lf 140754603065534)) (node (node (lf 118208171548823) (lf 981896879892283468) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325151) (lf 639585921796259848) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 107760058925082) (lf 14832853205) (lf 14832853205)) (lf 3178789)) (node (node (lf 270365) (lf 8043555121041219354652) (lf 270365) (lf 270365)) (node (lf 114912455614601) (lf 6051171644292049518604) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 1071964470836232242) (lf 136904835915977) (lf 136904835915977)) (lf 3539287))) (node (node (node (lf 2617368583) (lf 918823944382414872) (lf 2617368583) (lf 2617368583)) (node (lf 7583703087) (lf 9371927876426256826426) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717255) (lf 78073513263118) (lf 131405532717255) (lf 131405532717255)) (lf 16711852213)) (node (node (lf 927837191354318991) (lf 918829992434565166) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124059) (lf 130852689133594) (lf 4094124059) (lf 4094124059)) (node (lf 14564384919) (lf 738672810179985430) (lf 14564384919) (lf 14564384919)) (lf 3293443)) (node (node (lf 119309428007063) (lf 1144046257687216240) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515681) (lf 675614714251886600) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 90167872634916) (lf 6376054815) (lf 6376054815)) (lf 3326251)) (node (node (lf 810742502202319010) (lf 8043681221830785957916) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 50033081294923) (lf 738667308058443788) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 127551268519986) (lf 68727060930637) (lf 68727060930637)) (lf 3342697))) (node (node (node (lf 92919001391241) (lf 918823944650850332) (lf 92919001391241) (lf 92919001391241)) (node (lf 32439284441139) (lf 88519813840904) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 7453160227091591118868) (lf 5436465225) (lf 5436465225)) (lf 113643749955258445145505848)) (node (node (lf 7674638256168252850312) (lf 981883685752750132) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107771) (lf 10805526566) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 82471291338774) (lf 8120901657) (lf 8120901657)) (lf 3244303)) (node (node (lf 51129237069845) (lf 8043681215233716191248) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 8781388844198808289288) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 8707773020082839044132) (lf 778321) (lf 778321)) (lf 3408193)) (node (node (lf 128104984289445) (lf 6715425577628246376478) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 76973733199884) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 1062958371630317638) (lf 139104127393965) (lf 139104127393965)) (lf 3342711))) (node (node (node (lf 42334217707533) (lf 1134996726899245086) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239992635415) (lf 725162012908371982) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 81367216209940) (lf 14027399313) (lf 14027399313)) (lf 14020102025499227553884)) (node (node (lf 117110136316053) (lf 918836589504331834) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341791) (lf 127554154348648) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185242) (lf 90163309215770) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3244315)) (node (node (lf 52228882915343) (lf 6641539521041959993372) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 1062924286098292744) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 1071964470836232230) (lf 1712289) (lf 1712289)) (lf 3162443)) (node (node (lf 3288703013) (lf 8043681222930297585694) (lf 3288703013) (lf 3288703013)) (node (lf 114912724033677) (lf 675618012786769934) (lf 114912724033677) (lf 114912724033677)) (lf 140203907735759) (lf 3383707)))) (node (node (node (node (lf 4630585349) (lf 1080953530431176720) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 9371783754641110941742) (lf 7449600047) (lf 7449600047)) (node (lf 61028197523471) (lf 882783596853903374) (lf 61028197523471) (lf 61028197523471)) (lf 132507192074417)) (node (node (lf 43432789811215) (lf 900814494413422636) (lf 43432789811215) (lf 43432789811215)) (node (lf 94300641405253634983526424) (lf 88520619147284) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832803989) (lf 909808496508747796) (lf 14832803989) (lf 14832803989)) (lf 1056893)) (node (node (lf 963857191877664914) (lf 963883580894396494) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 499761) (lf 666607514191822856) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 108859839004698) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 1319069) (lf 8043591149838238384156) (lf 1319069) (lf 1319069)) (node (lf 128107132035269) (lf 666609714020384780) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 1044943972181000242) (lf 132506789159081) (lf 132506789159081)) (lf 3293535))) (node (node (node (lf 4765048839) (lf 981874339165716504) (lf 4765048839) (lf 4765048839)) (node (lf 7583703081) (lf 725157614459142152) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 891790799464349710) (lf 131405532717199) (lf 131405532717199)) (lf 16644735156)) (node (node (lf 44531361882121) (lf 981880387217866798) (lf 44531361882121) (lf 44531361882121)) (node (lf 3959840795) (lf 90170758414372) (lf 3959840795) (lf 3959840795)) (node (lf 14430036119) (lf 891795194289373206) (lf 14430036119) (lf 14430036119)) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 5829873768000938803216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412161093) (lf 675614718815289352) (lf 46734412161093) (lf 46734412161093)) (node (lf 105785658223678075989245982) (lf 909817289648783396) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522863)) (node (node (lf 30239724216359) (lf 8043735265026314502172) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 738667312890281996) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441600868428) (lf 129750560243762) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3309933))) (node (node (node (lf 92369178460297) (lf 981874339434151964) (lf 92369178460297) (lf 92369178460297)) (node (lf 1378133375436881971) (lf 725162012774154252) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436448785) (lf 81367216111636) (lf 5436448785) (lf 5436448785)) (lf 1153058409375531192)) (node (node (lf 1237139) (lf 837769597188259894) (lf 1237139) (lf 1237139)) (node (lf 4094009373) (lf 17247944754) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 882787998256103446) (lf 14564384921) (lf 14564384921)) (lf 3440913)) (node (node (lf 85837127663781805736280076) (lf 8043483061248158040088) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 882780298319020040) (lf 47834057990151) (lf 47834057990151)) (node (lf 729121) (lf 1062939679932645412) (lf 729121) (lf 729121)) (lf 3522881)) (node (node (lf 128105521160329) (lf 6863008537417445982238) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947140) (lf 8707754992490189996044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135039063399170220) (lf 108859839397958) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3506553))) (node (node (node (lf 9887797121271134789636) (lf 819747502097350696) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 104465954168982) (lf 88520215805966) (lf 104465954168982) (lf 104465954168982)) (node (lf 14698602643) (lf 81371779612692) (lf 14698602643) (lf 14698602643)) (lf 14020102025498287898684)) (node (node (lf 954862087250813074) (lf 981886984287633466) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523341879) (lf 17247977590) (lf 8523341879) (lf 8523341879)) (node (lf 122060556427466) (lf 3355754522) (lf 122060556427466) (lf 122060556427466)) (lf 3375389)) (node (node (lf 86441664369572614550798350) (lf 7526983236581629083676) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 40136939708425) (lf 8560172030501967134728) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 1071967769371164710) (lf 1925283) (lf 1925283)) (lf 3342667)) (node (node (lf 7315365933) (lf 8043735266125826129950) (lf 7315365933) (lf 7315365933)) (node (lf 130305886822541) (lf 8781325797102559870990) (lf 130305886822541) (lf 130305886822541)) (lf 140203773485231) (lf 3506559)))) (node (node (node (node (lf 2483200005) (lf 734173610880778264) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221903) (lf 7527109351664846848054) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 78073513164814) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9445818464107209818288)) (node (node (lf 9961593105864873598982) (lf 963864889196724268) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711622839) (lf 82471559634966) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 82465922433046) (lf 14832804037) (lf 14832804037)) (lf 2105597)) (node (node (lf 13745439023113) (lf 1144027565989544014) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 7453151213295266594824) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 127551536955418) (lf 14832738461) (lf 14832738461)) (lf 3309863)) (node (node (lf 29140078370853) (lf 7527109337371195686940) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595131529) (lf 666609718852222988) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110232232) (lf 108859839004722) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408225))) (node (node (node (lf 13745036271621) (lf 734173611149213724) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879702673) (lf 88519813152776) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491791) (lf 1062927585304739854) (lf 131406606491791) (lf 131406606491791)) (lf 69827109511223)) (node (node (lf 79724190736521) (lf 1144009973803499566) (lf 79724190736521) (lf 79724190736521)) (node (lf 12752224443) (lf 90170758971428) (lf 12752224443) (lf 12752224443)) (node (lf 5973401673) (lf 82471291240470) (lf 5973401673) (lf 5973401673)) (lf 3178761)) (node (node (lf 50031738740763) (lf 6715326490739862650896) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459208065542299652) (lf 891787497707880456) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070879) (lf 90167872733220) (lf 14967070879) (lf 14967070879)) (lf 3309875)) (node (node (lf 1324087980348203014) (lf 9371927859933582409756) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1053962173398221003) (lf 76973733101580) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132507057873101) (lf 891820486546735172) (lf 132507057873101) (lf 132507057873101)) (lf 3285391))) (node (node (node (lf 900812294652559497) (lf 783715955963707422) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11363464596172608667668) (lf 88520081686540) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027448525) (lf 738671706104954900) (lf 14027448525) (lf 14027448525)) (lf 8389615707)) (node (node (lf 46731190542357) (lf 954863187500105782) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058205) (lf 107762945015876) (lf 12685058205) (lf 12685058205)) (node (lf 16711885001) (lf 891795197779296278) (lf 16711885001) (lf 16711885001)) (lf 3277077)) (node (node (lf 846764701413179532) (lf 8043492068447412797464) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1468220762757849094) (lf 1062924286098194440) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1827033) (lf 107756703334438) (lf 1827033) (lf 1827033)) (lf 3227973)) (node (node (lf 1044936279962452104) (lf 7527109338470707314718) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912724082829) (lf 1062926486061547532) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 1062977063327989864) (lf 62129856700463) (lf 62129856700463)) (lf 3375485))) (node (node (node (lf 95118293082253) (lf 927833893154439208) (lf 95118293082253) (lf 95118293082253)) (node (lf 104465954168982) (lf 1044923633766301710) (lf 104465954168982) (lf 104465954168982)) (node (lf 14631469202) (lf 909808493555761172) (lf 14631469202) (lf 14631469202)) (lf 2089087)) (node (node (lf 17044108140551) (lf 1144016570873266234) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819325103) (lf 630578717978099720) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 107756703334426) (lf 8389369947) (lf 8389369947)) (lf 3490077)) (node (node (lf 122608365592727) (lf 8043492070646436053020) (lf 122608365592727) (lf 122608365592727)) (node (lf 57729796874309) (lf 8707754990291166740488) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 129750291808294) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 97318390243469) (lf 9298140884738121613342) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 78068681228302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9372026984762366017710) (lf 756694357259911184))))) (node (node (node (node (node (lf 1204363) (lf 837759150552727568) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 8043618180232095678508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523139655) (lf 78073513066510) (lf 44535523139655) (lf 44535523139655)) (lf 1974385)) (node (node (lf 918820095555379338) (lf 1116985077504344104) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825655833) (lf 88520618360852) (lf 3825655833) (lf 3825655833)) (node (lf 1531274456747122708) (lf 81372048146452) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 115457138711701987074490430)) (node (node (lf 10256777044238889312262) (lf 1117002669690388552) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 17114325175) (lf 630578722809937928) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 130849266090010) (lf 8389369933) (lf 8389369933)) (lf 3473695)) (node (node (lf 8191210140627843072142) (lf 6862945485923151052828) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147973) (lf 1044909888528777224) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 909834881834975282) (lf 62129453998121) (lf 62129453998121)) (lf 3539285))) (node (node (node (lf 2617319431) (lf 819744752580083736) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176731410574) (lf 8855419042361449857082) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858267791) (lf 1062927584633176078) (lf 114912858267791) (lf 114912858267791)) (lf 1007667)) (node (node (lf 783713206245908618) (lf 819750800632234030) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622825) (lf 10804936730) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856315822102) (lf 738672804811276310) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3227907)) (node (node (lf 119307280507029) (lf 1080983768276009050) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548465) (lf 675614712641273864) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 90163309232164) (lf 6376087583) (lf 6376087583)) (lf 3244331)) (node (node (lf 1315079681179164676) (lf 9150422815860589019164) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8560262142083443769480) (lf 76969169600524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 111058862293042) (lf 16040943819) (lf 16040943819)) (lf 3539297))) (node (node (node (lf 79791760533807327459983364) (lf 819744752848519196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879653521) (lf 1044923633363648520) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092016033906830) (lf 6051207677487115059220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13872528070710259417176)) (node (node (lf 114908697043081) (lf 927840490224205876) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124085) (lf 111061479538726) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 1044917583901769750) (lf 5973385241) (lf 5973385241)) (lf 3293453)) (node (node (lf 1286173) (lf 6715398548333900709904) (lf 1286173) (lf 1286173)) (node (lf 13691846853) (lf 7231862342004387381256) (lf 13691846853) (lf 13691846853)) (node (lf 14966972575) (lf 882795695105933348) (lf 14966972575) (lf 14966972575)) (lf 3391803)) (node (node (lf 57727112224777) (lf 6715398556030482104350) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1044912086343630860) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 1062957272387125316) (lf 139104396091597) (lf 139104396091597)) (lf 3482023))) (node (node (node (lf 15944059559941) (lf 927831144039825438) (lf 15944059559941) (lf 15944059559941)) (node (lf 846777897163456660) (lf 88520082243596) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16174948557) (lf 8781388850795878055956) (lf 16174948557) (lf 16174948557)) (lf 69827243499579)) (node (node (lf 10182836931263069331460) (lf 1135007172595253302) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564735) (lf 108862456676422) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 1071939182606008342) (lf 51133398212635) (lf 51133398212635)) (lf 3473689)) (node (node (lf 1302559) (lf 6198817663272125448220) (lf 1302559) (lf 1302559)) (node (lf 126457663258823) (lf 891787497708077064) (lf 126457663258823) (lf 126457663258823)) (node (lf 1810593) (lf 7919255590) (lf 1810593) (lf 1810593)) (lf 3227975)) (node (node (lf 19998916652) (lf 9150422816960100646942) (lf 19998916652) (lf 19998916652)) (node (lf 121509793849485) (lf 8781316789903305113614) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090831) (lf 130850071953518) (lf 132507192090831) (lf 132507192090831)) (lf 3506557)))) (node (node (node (node (lf 872488965) (lf 954852740864573456) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 9371765740242601426990) (lf 4228243495) (lf 4228243495)) (node (lf 61029271330891) (lf 8781388847497343172622) (lf 61029271330891) (lf 61029271330891)) (lf 111225898279994892218925104)) (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 891801246838079508) (lf 8120639541) (lf 8120639541)) (node (lf 14564368533) (lf 891794097999233044) (lf 14564368533) (lf 14564368533)) (lf 140754602934462)) (node (node (lf 118209782161559) (lf 1080976071694614604) (lf 118209782161559) (lf 118209782161559)) (node (lf 9371806279240076607646) (lf 5534689829625983565832) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853197) (lf 107760327360538) (lf 14832853197) (lf 14832853197)) (lf 3227941)) (node (node (lf 270361) (lf 9297933718055750565916) (lf 270361) (lf 270361)) (node (lf 128107668906183) (lf 8707502790911056789516) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608430249) (lf 107760058925106) (lf 128108608430249) (lf 128108608430249)) (lf 3359067))) (node (node (node (lf 4764852231) (lf 927831143637172248) (lf 4764852231) (lf 4764852231)) (node (lf 3288703017) (lf 88520082333708) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 8781532962685419290638) (lf 113813078204559) (lf 113813078204559)) (lf 16980287669)) (node (node (lf 927837191354310794) (lf 927837191689322542) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8254890043) (lf 10805493786) (lf 8254890043) (lf 8254890043)) (node (lf 119311441649815) (lf 738672810448420886) (lf 119311441649815) (lf 119311441649815)) (lf 3318163)) (node (node (lf 6789122479188201341064) (lf 1144050655733727352) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1450145) (lf 7305586267904576503816) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 90168141070372) (lf 8523604047) (lf 8523604047)) (lf 3457325)) (node (node (lf 94569275629730) (lf 8043699236229295472668) (lf 94569275629730) (lf 94569275629730)) (node (lf 181424653697099) (lf 7305649320498383061004) (lf 181424653697099) (lf 181424653697099)) (node (lf 68727060930605) (lf 127551536955442) (lf 68727060930605) (lf 68727060930605)) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 927831143905607708) (lf 110511187435657) (lf 110511187435657)) (node (lf 3691421747) (lf 725157614727577612) (lf 3691421747) (lf 3691421747)) (node (lf 5436465169) (lf 8559964871516177481748) (lf 5436465169) (lf 5436465169)) (lf 13872528070709319761976)) (node (node (lf 7674638256168252833928) (lf 1080962877555081268) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074925) (lf 107762944606258) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 82471559774230) (lf 14564384981) (lf 14564384981)) (lf 3293455)) (node (node (lf 33537051025421) (lf 5829873772398985314328) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 738665113598590984) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 909817292601770020) (lf 761945) (lf 761945)) (lf 3440961)) (node (node (lf 101716168319113) (lf 6862999530218191224862) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710733) (lf 76974001635340) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416012) (lf 1062958371898753094) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3408249))) (node (node (node (lf 42334217805837) (lf 774711505823563816) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258023) (lf 88520215707662) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948497) (lf 882786895388786708) (lf 16174948497) (lf 16174948497)) (lf 14020102025499227553852)) (node (node (lf 117110136348821) (lf 927843788759089210) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341883) (lf 129753177604204) (lf 8523341883) (lf 8523341883)) (node (lf 12765696388745191309338) (lf 1062939679260966938) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3277083)) (node (node (lf 52231030431771) (lf 6715326497336932417564) (lf 52231030431771) (lf 52231030431771)) (node (lf 44535120453701) (lf 1071931485487251464) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445732885817342951584) (lf 107760058925094) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195211)) (node (node (lf 4094009381) (lf 8043699237328807100446) (lf 4094009381) (lf 4094009381)) (node (lf 130306155323533) (lf 7231799294908138962958) (lf 130306155323533) (lf 130306155323533)) (lf 140203907735727) (lf 3408255)))) (node (node (node (node (lf 1409392645) (lf 1134996725959720976) (lf 1409392645) (lf 1409392645)) (node (lf 7449468943) (lf 8855355985369596788782) (lf 7449468943) (lf 7449468943)) (node (lf 61029271330831) (lf 909805195020779534) (lf 61029271330831) (lf 61029271330831)) (lf 132507057856721)) (node (node (lf 43433863553039) (lf 918828892922937388) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 88520752775190) (lf 12416639157) (lf 12416639157)) (node (lf 1745093) (lf 1044916485330108436) (lf 1745093) (lf 1745093)) (lf 1056889)) (node (node (lf 963870386017198226) (lf 981897979403911246) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 466993) (lf 666607514997129224) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 111058593857562) (lf 16980353237) (lf 16980353237)) (lf 3211559)) (node (node (lf 1319065) (lf 7896026204447548293148) (lf 1319065) (lf 1319065)) (node (lf 114912455598217) (lf 7231790286609372577804) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 1062958370958917682) (lf 136904835670185) (lf 136904835670185)) (lf 3318163))) (node (node (node (lf 1122313) (lf 1080953530968047640) (lf 1122313) (lf 1122313)) (node (lf 7583703057) (lf 725160912994074632) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491847) (lf 8781559984283183562766) (lf 131406606491847) (lf 131406606491847)) (lf 16913170612)) (node (node (lf 82209907429036952849072140) (lf 1080959579020197934) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8254873651) (lf 891802896977936420) (lf 8254873651) (lf 8254873651)) (node (lf 122609976533143) (lf 909809593067290646) (lf 122609976533143) (lf 122609976533143)) (lf 3482023)) (node (node (lf 32437673631771) (lf 6862891436130552741904) (lf 32437673631771) (lf 32437673631771)) (node (lf 42336097181701) (lf 675614719083724808) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070935) (lf 1044925280483164196) (lf 14967070935) (lf 14967070935)) (lf 3195187)) (node (node (lf 10846928735012546469894) (lf 8855419025868775440412) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 129207314784459) (lf 76969169698828) (lf 129207314784459) (lf 129207314784459)) (node (lf 1639378441600868396) (lf 130849803452466) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3342701))) (node (node (node (lf 109961364504713) (lf 1134996726765027356) (lf 109961364504713) (lf 109961364504713)) (node (lf 1482805) (lf 88520081489932) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 81371779514388) (lf 7583965257) (lf 7583965257)) (lf 8523849851)) (node (node (lf 1220629) (lf 900819991971561526) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 10805526578) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 882787998524538902) (lf 14564368585) (lf 14564368585)) (lf 3457297)) (node (node (lf 85837127663781805736230924) (lf 6641539518842936737816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762757857351) (lf 891787497707978760) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056849) (lf 1062939680201080868) (lf 1056849) (lf 1056849)) (lf 3547567)) (node (node (lf 828759099802157192) (lf 7600878300367170224158) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 100344827939109294114897932) (lf 891789699952721932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 1044946172144058442) (lf 1957999) (lf 1957999)) (lf 3539321))) (node (node (node (lf 86321394720907) (lf 837761900606865448) (lf 86321394720907) (lf 86321394720907)) (node (lf 12752191671) (lf 78068681285646) (lf 12752191671) (lf 12752191671)) (node (lf 14631485652) (lf 81372048048148) (lf 14631485652) (lf 14631485652)) (lf 16980484317)) (node (node (lf 954862087519248530) (lf 1080966176089964602) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228243487) (lf 5460866824533992112136) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 130849265991706) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 86441664369572614550765582) (lf 7600770212876601507868) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57730333745223) (lf 882780301674709000) (lf 57730333745223) (lf 57730333745223)) (node (lf 15705358498) (lf 111058593857574) (lf 15705358498) (lf 15705358498)) (lf 3391821)) (node (node (lf 7315234829) (lf 8043744273325080887326) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629901) (lf 675618017350172686) (lf 130306960629901) (lf 130306960629901)) (lf 140203773452495) (lf 3539327)))) (node (node (node (node (lf 4630683653) (lf 756694357796782104) (lf 4630683653) (lf 4630683653)) (node (lf 131404458745999) (lf 8043681238323460374586) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300615) (lf 882783596854001678) (lf 114912858300615) (lf 114912858300615)) (lf 9445818464106941382832)) (node (node (lf 96217938927759) (lf 1080958479508570156) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622761) (lf 88520753365014) (lf 12416622761) (lf 12416622761)) (node (lf 14832803989) (lf 82466727739414) (lf 14832803989) (lf 14832803989)) (lf 2105593)) (node (node (lf 84628054252200188107210772) (lf 1080980469741125716) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564857) (lf 8559955857719852957704) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 129750560243738) (lf 16980353181) (lf 16980353181)) (lf 3326247)) (node (node (lf 24741763391493) (lf 7822257242551085383708) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035209) (lf 675616913275142156) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129196200) (lf 1044946171204288562) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 756694358065217564) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686383) (lf 74775448043528) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 1062927585573175310) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528440148023)) (node (node (lf 97316511015053) (lf 819754099167117364) (lf 97316511015053) (lf 97316511015053)) (node (lf 12752224443) (lf 3355754529) (lf 12752224443) (lf 12752224443)) (node (lf 8120901719) (lf 82471559675926) (lf 8120901719) (lf 8120901719)) (lf 3293449)) (node (node (lf 1270046982769180699) (lf 6862900443329807499280) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1459212463588810756) (lf 1044909887320178696) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967038159) (lf 90168141168676) (lf 14967038159) (lf 14967038159)) (lf 3391797)) (node (node (lf 1384489) (lf 6862945487022662680606) (lf 1384489) (lf 1384489)) (node (lf 981897982156300426) (lf 76974001537036) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507057873069) (lf 909834884787814468) (lf 132507057873069) (lf 132507057873069)) (lf 3309935))) (node (node (node (lf 9597722763) (lf 810737553727979550) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 882794047046451212) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448521) (lf 7231862348601457147924) (lf 14027448521) (lf 14027448521)) (lf 8389615675)) (node (node (lf 29138736029701) (lf 963870386754863158) (lf 29138736029701) (lf 29138736029701)) (node (lf 16980091061) (lf 107762945048644) (lf 16980091061) (lf 16980091061)) (node (lf 14564270233) (lf 909809596020375574) (lf 14564270233) (lf 14564270233)) (lf 3277079)) (node (node (lf 990879889489035404) (lf 6715425574329711493144) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118211393167559) (lf 1071931485487153160) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 111055640870950) (lf 1827025) (lf 1827025)) (lf 3293509)) (node (node (lf 1044936280432255112) (lf 7600896314765679738910) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 121509793849541) (lf 1071933685316304908) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438094895) (lf 1071984262582747240) (lf 69826438094895) (lf 69826438094895)) (lf 3391869))) (node (node (node (lf 112710479126669) (lf 954855490918711336) (lf 112710479126669) (lf 112710479126669)) (node (lf 12752183446) (lf 1062938032275816462) (lf 12752183446) (lf 12752183446)) (node (lf 14631485586) (lf 1044916484390141972) (lf 14631485586) (lf 14631485586)) (lf 69827243729007)) (node (node (lf 30238650343447) (lf 918844286085726280) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325087) (lf 7231754255613330292744) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 108856349179930) (lf 6241869853) (lf 6241869853)) (lf 3522845)) (node (node (lf 122608365592719) (lf 8855148809891132719132) (lf 122608365592719) (lf 122608365592719)) (node (lf 57730333745221) (lf 891787501197901832) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857454854342) (lf 130849803452454) (lf 130857454854342) (lf 130857454854342)) (lf 3457359)) (node (node (lf 103915460010125) (lf 9371927861033094037534) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 891790796242763790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8855513644349823500462) (lf 774708755769425936))))) (node (node (node (node (node (lf 1335435) (lf 900809545336029200) (lf 1335435) (lf 1335435)) (node (lf 1062952877965025420) (lf 8855355984270085161004) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 52232104534087) (lf 738668406764765198) (lf 52232104534087) (lf 52232104534087)) (lf 62129856946281)) (node (node (lf 918828891648401546) (lf 1134999476013858856) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639543) (lf 88520618459156) (lf 8120639543) (lf 8120639543)) (node (lf 12544200349672429617172) (lf 7453367392674450538516) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 140203773386943)) (node (node (lf 10256777044239291965446) (lf 1135017068199903304) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819226783) (lf 639585917232857096) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 7919255578) (lf 6241755165) (lf 6241755165)) (lf 3490079)) (node (node (lf 1318945) (lf 8043537106642709839900) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 1071931486293049352) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 1044942872669356082) (lf 66527500509225) (lf 66527500509225)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 837759151089598488) (lf 4764803079) (lf 4764803079)) (node (lf 130854635823246) (lf 9150566947541339553850) (lf 130854635823246) (lf 130854635823246)) (node (lf 131405666967695) (lf 1071934784022134798) (lf 131405666967695) (lf 131405666967695)) (lf 16980582613)) (node (node (lf 927828394321764490) (lf 837765199141748782) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622809) (lf 8657453082) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856248573974) (lf 738672805616582678) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3252619)) (node (node (lf 101715094462601) (lf 1135026963804553306) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548449) (lf 6051207670890045292552) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 882795691481808932) (lf 6376054863) (lf 6376054863)) (lf 3260715)) (node (node (lf 1315079681447600132) (lf 9297996768450533867548) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8560262142083443753096) (lf 1062926485121351692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130857723322570) (lf 1062977062656868402) (lf 130857723322570) (lf 130857723322570)) (lf 3178857))) (node (node (node (lf 79791760605864921497911300) (lf 837759151358033948) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174686377) (lf 1071945231127920648) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 675621310516346900) (lf 1712209) (lf 1712209)) (lf 13872528070710259417144)) (node (node (lf 7674566190327676371080) (lf 954862087988478004) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124077) (lf 129753177489446) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 1062931982679687190) (lf 8120901705) (lf 8120901705)) (lf 3326221)) (node (node (lf 15944730714125) (lf 7896026197850478526480) (lf 15944730714125) (lf 15944730714125)) (node (lf 14228717765) (lf 7305649318299359805448) (lf 14228717765) (lf 14228717765)) (node (lf 17114587295) (lf 8707755005684329529380) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 89464347790445215167578120) (lf 6862972508620426952734) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 51132458688581) (lf 1062926485121548300) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091565) (lf 107760327770180) (lf 139104396091565) (lf 139104396091565)) (lf 3506545))) (node (node (node (lf 24740957921293) (lf 963859941058854942) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 88520082276364) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 738671710668357652) (lf 14027432081) (lf 14027432081)) (lf 8255135803)) (node (node (lf 99516339626131) (lf 1144014371850010678) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228341815) (lf 1044946175029739594) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 1071939182874443798) (lf 67626206978075) (lf 67626206978075)) (lf 3490073)) (node (node (lf 17044242358287) (lf 6346391615862070296604) (lf 17044242358287) (lf 17044242358287)) (node (lf 126458200129735) (lf 909801896485994504) (lf 126458200129735) (lf 126458200129735)) (node (lf 1777873) (lf 8187691046) (lf 1777873) (lf 1777873)) (lf 3293511)) (node (node (lf 19998916654) (lf 9297996769550045495326) (lf 19998916654) (lf 19998916654)) (node (lf 130305886871693) (lf 675618011176157198) (lf 130305886871693) (lf 130305886871693)) (lf 132507192058063) (lf 3539325)))) (node (node (node (node (lf 1409359877) (lf 963859940119330832) (lf 1409359877) (lf 1409359877)) (node (lf 3154436111) (lf 7896044228741662457902) (lf 3154436111) (lf 3154436111)) (node (lf 61028197556239) (lf 738668412133474318) (lf 61028197556239) (lf 61028197556239)) (lf 132507192107241)) (node (node (lf 25839664226311) (lf 819749701120606252) (lf 25839664226311) (lf 25839664226311)) (node (lf 3825541145) (lf 909815645347594260) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 8560199058696801173524) (lf 14832804037) (lf 14832804037)) (lf 1153061708313116862)) (node (node (lf 118209782210711) (lf 1135019267223158860) (lf 118209782210711) (lf 118209782210711)) (node (lf 516145) (lf 666607513386516488) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 1044943972181000218) (lf 16980353243) (lf 16980353243)) (lf 3309861)) (node (node (lf 270353) (lf 8043564128240474112028) (lf 270353) (lf 270353)) (node (lf 119310502125705) (lf 6051198665889813790732) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803273) (lf 107760327360562) (lf 136905372803273) (lf 136905372803273)) (lf 3539291))) (node (node (node (lf 2617434119) (lf 954852741401444376) (lf 2617434119) (lf 2617434119)) (node (lf 3288702993) (lf 10805583994) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491851) (lf 882783600209592334) (lf 131406606491851) (lf 131406606491851)) (lf 16913465556)) (node (node (lf 1187857) (lf 954858789453594670) (lf 1187857) (lf 1187857)) (node (lf 4228341811) (lf 10805526554) (lf 4228341811) (lf 4228341811)) (node (lf 14967038151) (lf 82466727837718) (lf 14967038151) (lf 14967038151)) (lf 3326211)) (node (node (lf 7969822190145161576596) (lf 5829855753602429288464) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9445588753034933305504) (lf 7453160220494521352200) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 882795691481907236) (lf 6375989279) (lf 6375989279)) (lf 3359023)) (node (node (lf 98967322140834) (lf 8855355975473992138780) (lf 98967322140834) (lf 98967322140834)) (node (lf 181425459003467) (lf 8707601870102859120652) (lf 181425459003467) (lf 181425459003467)) (node (lf 62129722466349) (lf 1071986461069115442) (lf 62129722466349) (lf 62129722466349)) (lf 3195245))) (node (node (node (lf 110512261177481) (lf 954852741669879836) (lf 110512261177481) (lf 110512261177481)) (node (lf 3959857203) (lf 725160913262510092) (lf 3959857203) (lf 3959857203)) (node (lf 5436448841) (lf 675621315885056020) (lf 5436448841) (lf 5436448841)) (lf 16712016057)) (node (node (lf 10134659219) (lf 1135006073083625524) (lf 10134659219) (lf 10134659219)) (node (lf 4094074909) (lf 108862456250418) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 7305793441184017317910) (lf 14564384969) (lf 14564384969)) (lf 3375377)) (node (node (lf 51129237069837) (lf 6862891440528599253016) (lf 51129237069837) (lf 51129237069837)) (node (lf 43435608825863) (lf 738665113867026440) (lf 43435608825863) (lf 43435608825863)) (node (lf 761937) (lf 8781695104366632828964) (lf 761937) (lf 761937)) (lf 3473729)) (node (node (lf 128105521160357) (lf 7896017198347805163550) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458639373) (lf 882782500697964556) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994218401956012) (lf 1071965570885075014) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3424633))) (node (node (node (lf 9887652997286160605188) (lf 783718705078321192) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 65424633258007) (lf 78073982828558) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698602709) (lf 1044916484390043668) (lf 14698602709) (lf 14698602709)) (lf 14020102025499227422780)) (node (node (lf 810733705035423890) (lf 954865386523361338) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228309039) (lf 130852689231982) (lf 4228309039) (lf 4228309039)) (node (lf 14832853195) (lf 90167872618522) (lf 14832853195) (lf 14832853195)) (lf 3293467)) (node (node (lf 86440483642843358226989070) (lf 6862900449926877265948) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 48933166964805) (lf 74774709944328) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925351) (lf 108859570569254) (lf 1925351) (lf 1925351)) (lf 3244363)) (node (node (lf 3020201997) (lf 7896134291938117009438) (lf 3020201997) (lf 3020201997)) (node (lf 130306960629957) (lf 7305586271203111387150) (lf 130306960629957) (lf 130306960629957)) (lf 132507191861423) (lf 3441023)))) (node (node (node (node (lf 2483134469) (lf 1144003925214478352) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 7896026217641687826484) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 1044913185855160334) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9445818464107210014928)) (node (node (lf 43433863667727) (lf 927836092177694764) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 882787998994300950) (lf 12416639145) (lf 12416639145)) (node (lf 14295802005) (lf 1071938083362816020) (lf 14295802005) (lf 14295802005)) (lf 1056881)) (node (node (lf 963870386419851410) (lf 1080977171206242382) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1056825) (lf 7231790284410349322248) (lf 1056825) (lf 1056825)) (node (lf 14832803997) (lf 111058862293018) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 1319057) (lf 8043600157037493141532) (lf 1319057) (lf 1319057)) (node (lf 128107668906181) (lf 8707529812508821061644) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621465800) (lf 1071965570347876402) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3342687))) (node (node (node (lf 13745036271623) (lf 1134996726496591896) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879702701) (lf 725162012505718792) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 8781695092272004923406) (lf 122609439662223) (lf 122609439662223)) (lf 8523817079)) (node (node (lf 82209907429036952849072136) (lf 1116988376039227438) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254873627) (lf 909817295487451172) (lf 8254873627) (lf 8254873627)) (node (lf 999917878962077846) (lf 1044917583901671446) (lf 999917878962077846) (lf 999917878962077846)) (lf 3514795)) (node (node (lf 50029859676187) (lf 8043483056850111528976) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734143692805) (lf 74769341038600) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967070927) (lf 1062939679261081636) (lf 14967070927) (lf 14967070927)) (lf 3227955)) (node (node (lf 1324083581899038726) (lf 9150566931048665137180) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 120410282221707) (lf 882782497342275596) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639371844329504812) (lf 130850071887922) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3211631))) (node (node (node (lf 109962438246537) (lf 756694358199435294) (lf 109962438246537) (lf 109962438246537)) (node (lf 33538661834789) (lf 738678858970333196) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436416017) (lf 81372047949844) (lf 5436416017) (lf 5436416017)) (lf 69827377979483)) (node (node (lf 15944596496389) (lf 918834390481076278) (lf 15944596496389) (lf 15944596496389)) (node (lf 8389107741) (lf 17247977522) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 8560181045397803286550) (lf 16711885013) (lf 16711885013)) (lf 3490065)) (node (node (lf 103914386137229) (lf 6862900447727854010392) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468216364308684806) (lf 909801896485896200) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 106390194915959185433296928) (lf 1071946879187402788) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178821)) (node (node (lf 1044936280432255140) (lf 7822239229252087496734) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 114912724082885) (lf 891789700221157388) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 1071967769908330570) (lf 69826572574799) (lf 69826572574799)) (lf 3187075))) (node (node (node (lf 95118293049483) (lf 900812295390167080) (lf 95118293049483) (lf 95118293049483)) (node (lf 104465954168982) (lf 88520215904270) (lf 104465954168982) (lf 104465954168982)) (node (lf 119861130461330) (lf 882786895388885012) (lf 119861130461330) (lf 119861130461330)) (lf 16980484285)) (node (node (lf 954862087519273109) (lf 1116994973108994106) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8523341871) (lf 6051162634893771505672) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 7919157274) (lf 6241869909) (lf 6241869909)) (lf 3440925)) (node (node (lf 105014031999119) (lf 7822131141761518780444) (lf 105014031999119) (lf 105014031999119)) (node (lf 48933166964745) (lf 882780301943144456) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 1071984262045827110) (lf 16040927463) (lf 16040927463)) (lf 3440973)) (node (node (lf 59926403915789) (lf 8855419026968287068190) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 675618017618608142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773255855) (lf 734170311808974864)))) (node (node (node (node (lf 4630814725) (lf 774708756306296856) (lf 4630814725) (lf 4630814725)) (node (lf 104465417232526) (lf 8043699252721969889338) (lf 104465417232526) (lf 104465417232526)) (node (lf 131405666967755) (lf 891790796242960398) (lf 131405666967755) (lf 131405666967755)) (lf 9445818463007429755056)) (node (node (lf 113810124972175) (lf 1116987276527599660) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622745) (lf 82472030126102) (lf 12416622745) (lf 12416622745)) (node (lf 14295802005) (lf 882787994900316182) (lf 14295802005) (lf 14295802005)) (lf 2105585)) (node (node (lf 84628054252200188107210760) (lf 1135023665269669972) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564849) (lf 8781316786604770230280) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 130849803452442) (lf 1826911) (lf 1826911)) (lf 3424553)) (node (node (lf 29139809902597) (lf 7896044218846057807900) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906121) (lf 675616917838544908) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621220008) (lf 1062960569982206002) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473761))) (node (node (node (lf 40133852274697) (lf 774708756574732316) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686313) (lf 88519813251080) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 1071934784559497230) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7986667575)) (node (node (lf 114908697059469) (lf 837768497676632116) (lf 114908697059469) (lf 114908697059469)) (node (lf 12752224443) (lf 10804936742) (lf 12752224443) (lf 12752224443)) (node (lf 5973401625) (lf 882787994900512790) (lf 5973401625) (lf 5973401625)) (lf 3178765)) (node (node (lf 1270064574955225115) (lf 7379409277394614468624) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1459212463857246212) (lf 74774978183176) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587351) (lf 8560172045895129923620) (lf 17114587351) (lf 17114587351)) (lf 3424565)) (node (node (lf 22542605918217) (lf 8043537107742221467678) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576194228362) (lf 882782497342373900) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104127639757) (lf 909834885056249924) (lf 139104127639757) (lf 139104127639757)) (lf 3342703))) (node (node (node (lf 13624254603) (lf 819744752982736926) (lf 13624254603) (lf 13624254603)) (node (lf 12416622757) (lf 1157532865769537548) (lf 12416622757) (lf 12416622757)) (node (lf 16174948559) (lf 7453223277486374420500) (lf 16174948559) (lf 16174948559)) (lf 68727731871803)) (node (node (lf 46732801155093) (lf 981884785264377910) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 909835987185123398) (lf 12684992669) (lf 12684992669)) (node (lf 16711884953) (lf 909809596288811030) (lf 16711884953) (lf 16711884953)) (lf 3326231)) (node (node (lf 990895282853224596) (lf 7896017195049270280216) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 127007486189767) (lf 74774709846024) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826977) (lf 127550328553510) (lf 1826977) (lf 1826977)) (lf 3342661)) (node (node (lf 8560118009301034107016) (lf 7822257243650597011486) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130305886871749) (lf 76974002192396) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648386740367253582) (lf 127551537070184) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3416479))) (node (node (node (lf 112711552868493) (lf 963862690173468712) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515577) (lf 1071945231530573838) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 1062930883168059412) (lf 1744981) (lf 1744981)) (lf 69826975227999)) (node (node (lf 47830836387863) (lf 927851485340483656) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325179) (lf 8559919828922833928200) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 111055640870938) (lf 6241820749) (lf 6241820749)) (lf 3359007)) (node (node (lf 999887088878010510) (lf 9150296715071022415900) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 57729259970569) (lf 8707908112678497615880) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 130850071887910) (lf 1908841) (lf 1908841)) (lf 3391829)) (node (node (lf 130303739076749) (lf 8043618178033072422952) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 909805195020681230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9372026984762365821102) (lf 783715955024183312))))))
set_option maxRecDepth 524288 in
private def p26352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186634f86188c2f1a7c30b44558d2e1152099c195026504be0ca812e8ca71a7432941ad833206b20d5c199035506c60cc81b0830706440c1468f8d321a3a346c6990d191a2e34c868a8d131a6434446798d3619e2775c1971dd51f3e28880e68e3f1f4438f47538632155c3e787529e230c643aa87529e1f15ec21c8368888b017405d8086887f02ec0534227888a157421f422384460c7c113472f8fd61cba76ec0331db93c3600f8efa9c2300b470846a98d52000a785c01f0679397e72f81ba8d9b1e543664f09838606e2783c01f067d3c163dc87649c6b00cc71a8de68f731f243dc4f0389d20ec2780c1bb0d57000c355871a95af00cc56b4eff8cfa1f243dc85e29dfb00c42518efb86b61d8e00187630fb21a8a579c04f014d1ede3ec87b695af38f40dd4ad395a62bcc3118ad695a718843128ad29df319545144ef784ce06ea77ac3710675384e70981e49de700540384ef1812602544e44e1b82ce00a4365c09b0006386c3654eef8316036c14781209ddb090406447bd8bc20eb43b887bc9dd711b412480ca9dd30b8c33c4ee788c614342b6460b8d2e182a0b1c19302c53b9612082069d9713ec349852503120b2c32f813b05d63b2c3384ee38ab215741fe4ead899e14f422e856c8f1f0ccc22783d48e13155c756817489d705c4275878f0e113b860c780690a0e055276fc18b05a6019c0aa4e5b81a2396a0e4c4d3025d030606081c900ad3b7638e81b89d473a8c19e4edb87c23b6602f80849daf1f1c36bc7a30dad3b5611a845901693b4e068800a9da3142475a89bb0ce53b3e1c383449d9311fc3174a2b831a0a44265811d1d7219324ddc7e50df71e8c37d49a98af20e9a4c1ca2b137626a409d898294573b244f4813714553b361a084009be3034c6f84ecb8fce05cc35cc6b90e11394e729860c9d9304e409a89fc9d8f0adc0f24ec58af617e237ac38700a9130e261818b0522036c09086f502a13b0e146818b0996036408e474d8632047c3a686e38fa21b8a760c74d06313a363268e8d06313afe0c6812101723af637187d10da53aee148864902423ae63e986e78f461b9a75bc06100153ad616b81549d67034423c4eb18aae02d435a879e9d5f155c0b98ead8dfe1e6236ac5570dc61f443ce46b58d6a1b523c7c6b90f1d1bfe3f586fe8dd31ba43c04eab8246033c08a41af833206ba076c0ed0c5d3aa62ab864d0d661e72753c39b06893a5674a81a48db31ae436c46f783161bda752c33b1d473a540d146f58dea1f7c37047c38d6a1f0a750c05f00153a7e1ac8e9d867a3a6e3ab87609d3308d422c860c9d2f0b5c284864d0ce61f343eec7df0fb93a56387875d8f2a1d72374c7d10fc1180635c86e88bff18042b785fe9d2715ec1b44e3b808e1c4c35dc7d70d751c7638e8e3b06b13a4625983689d1f1a642a1856c931b14440b042d585aa0b2c163898c85ab262416a89a69d1b1acc3a64e6f9cde05520afc5571cae1fa43cc40e785b6064c073815e9d0b064c2888e849cff0c0473f4e8b8326057a744c30104e53a1e18e82ba9d0b14dc2b64e7388ba14dc7418e730ada0ecc26a834894bf09bc1388bb494bb297452f832e8b1b16342ba461f8d3e187a741c50b0a1a0d223a5c74b06313a0630385e09cff08e410f4e7388ba39cc2b64e7d899e11e273dc4d309b211e23a4c749063139e61948e77863a087a73ac19903a905fe0c8817e9ce70e0c21e4e7184d631ca3e7c6b90f491ace35987ce9cdf155c37a87df0f351e862d285748eff1f7c3bf46b78d6e1e842ab47498e921fa63f587e88e7b1f7c39e4e6d89b6194a375c7c90dd51cfe24f80f08def055412d86f70fa21cfa096c195025939ae2318341074d39a603c800a95132a1c544832e9ccf06640054e65892a11ea393c6ed0f761c9a098c19509ba04c2731c19502611b2636487d90ed939862bd85749cbf026c72ec7170f921b2a342c6910a521a1272dc49908f51d0e3f587428d4f1b2c3538717036d3966348852d0d09395e34886849cab1f7c37a4e5386321f0c3e2874e8b6b1a4c34b85b48ef71fac3bd4e518e421eb63eb87ac9c27384c1d74e4f9c2e1c8a726c26303611c6638c86dd8f761b7271ace3506ad1d9e3ca87669c3b38741d84e4b9c86079a352c6a50005392610781e69c8f1c2c3894e45802a1cae71480031c361baa358c6b10e55390e39486ad80061aae35686aa9c830ec470981e69c1f383c1ab4e3f8d621c7271ec71d06b638ee35887689c731f643644e378966045a71ac7670f2a1c6a3b7c7c90edd38ce00f87258e4a068c353870c8e231ac43884e3187c20d22717c1a71c5b1c2c3904e2b828e00540394e038006380c0d34e29828e0502713c0330371389610881e29c47033c0054e218056085c0dd470b8fae1c2a35fc7d70d7d1ce63dd87389c3f0ebc70ec0030ede386e3e486a49c3302ec02e80a89c2f1c540db4e15803e068a705ce0b0675384e39487718f2a1dc2708c3b106b6383e6fb876c9c1b0ebc19f8e0b8ed61d5e3eb87569c1312541a44e07834a38160018e038e161f5c3504e01803607dc1e68dff828e01ca6fec05d001537ee1e4833e9bf306ec6f581e69bef1f643b14df58f921c926f9c0331bd937c6259847c9bdf08446f48ded837637ae39187158fb21c526f4c21103cd379e01981ba88ab115411985850c15) (q (ReplayFast.packedGroup 6 0x40660cb819500a5405e22f85ef047a187280ac54102fd1b7e083835b0dbe1da2809c53d065d3a8e00f8ea2a02309ac7e5500f80ba02ec2228085201b0b7c7454fa989a2194a2a9c54d0aa2154c32c82ed1f510a0617382810e95054e28487dd1caa19c415b8152a01714fc804c3050d193f0e1ef8fc2a00f0b842e58678a00b133c26e8114a00707d47b98e6f03c540062b885989e5b0c242fc4ee78aee183c2fe4e638a1a144c23d44938ac2056424980f501e20a7c7314ad395a63cb2756cad31dcd3a165698eac9ce72b4c739456d95a63a12197cad30ad90b0e569832e85830b0418d82c2825304a47fa4fff9fda27ea4d3c137134d3a5674a833c9ffb16247c985b69ff710b41e14ff985f21a0a50fc02f1ecd270e29882f90ea525464bc80fd12a127064d689ed026a287a4b3c967138604e44e04ff7812602447a24ff5817601527f9c2b703cd3fc61058f449dbb128c1388edc9fdf06f40db4fed945204d44dc4feb89d20adc7204fe9803e0cea7f3c79d0b6d27a632b89e89fcb08547a24fe3881600b4707ce0f07593f8631b86809ddb3bb43c84fdf8352080a7eec1c1036d3f6e19d87570e413a9600f8ea49c7f38fc3d54fd98b4215d27a2cf4507593f5e3f886089fab059c04d4fd383823dfa7e8c217005606da45ac8bb0bae22d2719ce3303c93f3e3ee87909f9b1a7c76b898c9f971aac0dc47f18f861fc27e4c5a300be0f9c1df4fc78efa1fc27e2c5a10bf13f0e2d183be9f831f9433945f78bee1a3a7dfc29b0ca53ef60ae816105b603ca7ddc50b09e53ee618381829f6f0e0c1a347638ec60d5a7dac36b0b353ece180829904e93ec605680a71f5f08ec0664fad804a00bc5964fab88120eb27d4c66f0fba1d2a7d3c3c9067e0ebc7d2c47f1f47138423d4fa19c8607927cfc14700e63e7636086a49ea707441c88f71035a0d941218f529f37034c6644f9988fe11e276ac0231da93e5e2bb85749f2b11fc23a4f9383d23c627c8c6a90dda04fa7c7c18101593e362bd83649f17008c7b34f899c86078a774c1bd1dd13e1e232861e9f0b0f341e48bbe976f0f341e48bb69f0707440d74f818d6619327bfc02f03713df61b98b3c9e27009478947498e921a0a7bdc37f1da13de614e81dc839f073c7bbc25f035d3dd62338e989ee707d40384f7183a20e442cd4f459e8a1dca7b7c01316813db635887be9ed715e41b24f698026008c3524f678d4a3d543b787d88e731ce43544f6588463d027b1ce05034509f623a84a1068e0dac799427984fa0c7413c4f61803a316a7afc20b03753d7624a834689d714942754f259e4a0cfa3ecc36b0fb13d6e1368b2a9eb31384250847c98db006c6364f5783ea2eaa7aacf2506753d4e22f861a9ea31d9c1ac4f4f8c0e16227a6c39b068d3d2e16287529e931b1c3af4e0b86d20d9c201836b1c160eb27a3c271005e06ea7a2c6b103c53d0e1c383469e830e041b24f3f8af20e141b24e97837e3a5a79ec21503c53cee22d83449e5f15e47974f39880605940564f37841e00ac0dd4f359bda078a799c03306b13cc63be87969e5f0e141b34f2d868e0d1426685130ad93cae71681e29e53048c02c4f27803e00445a94f258eae000a791c2750532044a790c0150d593c7e27083ae9e3b083c0f14f1b8fd61a0a78cc1bd03592cee1bf8b3a9e2f046c00780231e2b041436e86a8804300843564f13801e1aba777c7cd1ddb1f7433743f187e20d22774c25503553b5600786ac9da30f24009833a9d7700c41ac4eb584aa18ca3ecc7d906c93a5e00881a29d13008c3564e6f8d8a1ca2736c20b03c528ae01080b1001a1a9436080708fd71adc3f947df83ea0f342dc47d988060eb23ebc6a31bee0d623e2c02d0f891f460cc85748f930f341d647c588160d6a3ddc6090f631f0c3cb44eb831213aa3d4c18b1cdd1e9e0c58ed08def0b3c37b47a58d263a5a3d1c6951d751e7e14b8e888987140c2614795898a3bba3c7c69514551e2627f878e8eab062c75a464d8d2a1932325c6950c95191e34a86468c8b1a5432241538316054a0a8c18b02a105560c581548d031a4434046838d221a0a324c6950c9119b6349866c8173063c05c40b5831e02d2306c6970c1904860c68120823b063408e411f831a047a337c6930cdd19ce34986728cd71a4c33546718d2619c2304c6970c111cce3aa87328dfb1d5437e47478f461e22383c7a30e0d1abe3a386ae8de31d1c37846df8e8e1b7a363c7470d8d1d063ca87408ddf1e5437746c58f2a1b1235ec7950d791df63e2877c8ef31f143bc47318f8a1cc2396c7c50e591e1e3e887868f031f443c047758fbe1dd23a2c7df0e891e363f5878c8ddb1eec37646db8f761b6a3cec7c90f611b063e486c08f371f643d447998fae1e9a2abc7a50aad1e5e3cf85568f271e742ab47918f36155a3a8c7990aad14ce3cb85328e9f1e4429947418f2614ca18cc75106311a863a7831885271d0414940038d42000a357c6af00051a8e351800282e306240b84173831205ca0b7c18902dd02de0c780b682eb06240ba469d8d3a39b234dc69b1dd13a660cb8eec839306540e4498d831e3b5234fc6971d311a660c9898c819b065c06640c7832e031a065c197019503260cb80c882bb064c0ae415b8326056a0b0c19302c106160c88184830306440c0461d8d3e187230dc69f0c35) (ReplayFast.packedGroup 6 0x64c4d08197129206444f08187064e0cb411a84592192047416782d30292053450c8a051d7e00f47ef89fe823b05a422c82350ea60c640a5814f0dae1b9c4c68167023905a611a816d02d605a418c86d70dce42922a8c79502aa06544b18193032e25240c889e11df242f42a8828f051627fc50c909d215628944c184590a6206544b18193134206444f081870c5618a45118fed0a06131477647959df228ba2a8c155219242f42a8819512c6064c4d08197129206444f08ef9030e0c643a586e70fba42d44ff803d0f2a26dc51150b582aa432485e8551032e252477c909d216a116451250c9832227840c990c785f2430285ec19302aa26840c889e1059e0b5c50c86291fd942d60ca8963032626840c889e1030e0c643a586e70fba26dc5118503098a036c3a98169023927e637386d7099242ea4dbc6271fda14243374551832e2524118823513fe427451241559df2065c0c8818712b626dc09a82c9128605542a8854d098a132426589f313d627e485a90bf21863c441188235137e42f44fb50c383220a2c31589d0a17f06443f38627217d42d60c88193218505560c889b7026a3be40c98155137e42d486050b7851e08c401e831920be1b5c85b50b592b60a3c0cb8191026a250c118803d0592061c2b5832d0d220bb482f8f110632051c3fa86d70172152c22c868313ee175430d4155832226dc09a895b1df242d40aa8291051627e44e8909d13ee43160c88193026a42ac4c181971286116416485690656061c3148653213e27ec2bf8af10cde1f8c3f287c30d6e19fc82941558322064c0aa90c385da430685589828fd70c9c2b286788df715ac19685ed0c3505564db8135216a065c0c889431df2061c0c983270ad615941968155045208d44e489f70c3642f42ea85ef0bda27ac4f8898308ae14b433c8683213e1faa0aac9b7026a06440aa89d112b6065c4a18187216a0b2476086e306321b5c85d86fb1e221e143f390c10c5a27cc2818ee082ab061c4db8135216a0b2476086e312b603640aa81209dc3036c0908ee1090e00dc01d8f54a18326dc16481351df2064484f90bf8cde27ea85ec56b065a164c30f50bb807e115c85cc121216f051c05c50b583221a5c34a89f7213a27e20aac191136e04d4193856502aa1a4c33c89fa82ab26dc0c8813512b6065c4a1803700761abc3af803f13d603641648ef9030e064c78883190f0a1bec77089c102aa27cc19c90b186822b720aac56b0aca140c0aa806308020cc4243505f807a08c44dcd05f024126de2b28327032626dc33c89b89d1b018c05c49b78322064c4bd82eb12b60b2c85889b70522132c7464f818baa1a3a746c6930326065c49b819112f63be42af81870ad60cb41908aed0d1a260c2988e8d0afe187c4da82350c0e1d22746c1930d26065c49b81871f0226d411a8e8c9f0306440c9897b0a6215ac196861b0baa1a0c7c087eea163256c2b4832b2162194a859c62b136542c677c8193032e24dc8578a4b007e00f44d58595130d42be0cb819513de165402950ad80b600f452550ab8abe0c843464ef98abe0c843468ef88f271e4c3c384a4a153065c0c8893d046a278a4d2c1910326279409b89a4934f06440c989a6a14f06440c98195129e04dc4ab50a5931a051c08e50a39e221f5432450a1936e04d44fc509f826a14244fd495b8322064c0ca895b026a254a84ec56b065a164430f4ef98322064c4c18565064e19e484d90991df1426e0c881930cca19647ff50998322064c32b89a7934e279a84bd08900661da41ab509583fa0cba849c5111d154036288900ca12307bc0d1406f8316063c037508f802e007c1ea410f821e15040c0508d87be0f02845ce9320463e32844c0330d5d1b2620782170d91421e1b3845d06d138be71781e4a10b0b8411b8200a1070f0422d83c2a10314341fe45e78bce41fe22f861ca053004c814507d88fe03d283dc5470d1941e61f083bc9353156c2ae836913520d8a83bc489068d41d62d283c2a0e714dc1e050718ad615941fb819703260212837c32b03220c840ca906d84ea04424f7c197032a01524acc191032a256408089eea0d7065c0c8842d014d41a61b58054a0cf2abc3108aac9c8f391c0d15065837e3a92831ca670c4a296a830c19703220292379c15102e21bfc379505f8dc63b0282ec2d70cdd416e35d800295b72b343118adaa0b31d5c385833d01be069274ac0db01b23a5282bc37f06e229024a0c1ff036124c61c883648413250407e8930840b08141928208a0ab016402984cf08d60cba829c23508b2182a75ec2910996047c75e80b6a0a30a44324504f8a7611f2826c3e1068907f626a84cd06cd07ee0fd81fd0585412e030842d077d41262d28433077d411e23580caa08b14dc221503da07a411420784131b2141166d0840b1b2d410e1858547030541062878678a07f19e431a503d984e307c2048c20a07714e4346503989b6135c1a345f7861217da81bc5f90c0608f430f503586ca0da4811c535204540ce1e5833aa06315047dc46f18de21dca817c4690c3940b66c983731b0d11060d682d9035d0ffe22d844087f70ffc2b183faa057150c347502986e60cea2fbc5430bed409e08d8048a04b14dc29e847ca047133c7565021881e0ec2364c3b10d92026a80fc5450a8e180a80ecaa3028e2a1a80dc1471469))) (q (ReplayFast.packedGroup 6 0x19c03486b7140a270422c85c91449052683380b906220c4c169814d059e052416b8a05143228a42e38a2503be065c4a48459032a258c75f84c50996288c31587ea83bf281405c85c11432065c4a4819512c623cc195832d006a00f401f89ff143a06a42c681de939b19cc2298fce92d708d422c8e5292cb064c0cb89371342419c05c822f046a262c2e389b48f63171484c469f88b21ec434f40b38322064c83380b912ca19ac09b90ab1306148c3488197127a13f48538187032a189c31480f713be273426280db051602ca335d06712ca429c05c85a9032e06440c38193032a24d44b790ab0a4a260c348866b0c4e18a407b899d132213dc262828b01be02ce54984e9151e12142d1861f0f0a1dfc52786010f2202cc090466b8322064c4b782f90a4a065c49a90a70ad20cac0ca89a7213213ec33587db0fc61fa43e186830baa194c2bf869f134616442c789dd1309259605c90670b5215a419581970322064c0ca8139027624cc4a690ab1306199429182ed12d62604165866d0fb61f8c3f487c30d061754329857f0d3e25f42c8858f13ba25924b5c191032a064c4a686270c5203dc4bb896b13ef037c54949b58322064c4da813513ed252e0c8819320ce157c190868d130615a4195865312b602e40cb81950c1e16442c7805b13fa25a401e8043129527f60c88193130e04d44df49e98ad20cac3298197129206544b180b90c1e16442c789ff13bb016c01e89699496292433e8a468fd7419c3f58a268fdb419c0c881931ffd1fae0c8819321411f1e2d08f968f7710cc83a47958c762b5a2f4c32d064217a4110477b846a18223a4c23508b21eea37dc5a30c3f017c1f383c08beb064c0cb8edb0ad215ac0ca906b1fea014c0e883a08be307440d64553851e417a05cc0b920cd152e205816d841e3d120b4c40f1fc905560aa865f0cb227f20aac9e913c102e60b6819302aa02e409d8197032204e4499816912fa116411a8697032a253477c81870fd6260427d82cb0cde1f9435b84c5099625dc4bf862b215625ac4c1828b0aa505b60aa81930322157c190852313061a3c05c8155027604e40c881930a46260c29089750bea17c441d857482d3055405c8139027606440c9856b065a186c0b485230a42260c2f5897482d3055405c813b027205b40b4819103261fac4c082cb09f61a4c77c81871dd905b60c881950326253426484cb12e21e544bf4169817206440aa813b0272064c2b5832d0c361fac4c082cb0d2617540cb8933032a253477c81870a96113422b897512e21bec2f78795130625a44bf82ed04520a443a440b982aa3be40cb8191030e064c193856b0aca0cb4853816912de24f43e380b9134a0a440b6854b08b211344f189dd0c361bec2f786790baa260c4e389a705ee08a416b874882db06440b48155214e064c4b780b9134a132c3e384fd030e05b44c185230be71adc3e985518c6e41420b6c55f06421a3c3e38155214e02e44d284cb0322064c0b4896f09fa061c2a886b70fa60a442b5832d02da187c2bf864c82db06440b487ed13ba17543e38155214e02e44d284cb032625bc27e81870aa2155c30086d90ea21dec1488861032e24f42b4856b215205b485d89e713b200d41d2834b0af6106c04a89c70be615d23f6c19102d221843f649e78c021b6485c455182aa06440b488610a4227742a887ed8be217d42ba416d8afe05a40c88155214e02e44d284cb0522064c4b784fd1df21fac4d382d702d91bee2b5832d0bd6186a05cc7c7032205a40aa81930fda02e437d852321811f1e0c881930d22430205cc19102d2064c0aa90a70ad20cac26284c913be2764855898313ce194c3ca90a90322278c3f68197127a0cb4190857f0b2a26f401e80b90dae1f1c30585d50bb208844e349e78322065c49e819312de15ac2b2806300d23b344ed47958ad60cb43ca47ed8322065c49e856b065a116422b89e313b21e562c7861e8df705540c8819302d225bc27e8197127a429c0c3856b065a1adc3c885570fca39543bf86d90c021bec4f1861f213a163c4de89d904620a3c85d46fb82aa06440c9816912de13f40cb893d214e3be411a8191032e24f40c9896f20ba279c313862913be273414582cf21763b820b4c565064e19e40b481970326055409b89350df6268c22c81912156260c3488525214e3be40c389a709f62bb4577860715d61e544d2829109963aa23cac197032624d48578a4b007e00f44cc8595130905a60cb819302aa04dc49a86fb134611640c890ab13061a440b48525214e3be40c383270aca175434187f30cf2269c27d86b7099626943f687dd0fe6061c0c984fb0cde1adc16884c5132218ac4ce46fb8322064c855898302d2065c0aa8137126a14948538ef90ad60cb40ca861b0c3e17542bf86830fde1acc37d89a5213a163c85689848df70a44265864c8aa3157c190868e82d3064c0c890c682ab06440c9815513c205a4512855105f20bd44c186fb142115460c98155134206444f0856b065a05a4512861b0fd63fb416b85090baa06544b18551144e132c1488795032e252477c8187145e260c29886830fe61fd435b8f11089a08a451085ef142128be2b5832d0c36065c4a4819113c2061c37d85eb14222884114852f089a1d4a4dbc5311ff105b6777864c82d306540aa89630aa2289c26582910f2a) (q (ReplayFast.packedGroup 6 0x25bc0cb8935214e02e4855898305f21494059829109961a540c380fb02a61f4c3ea86b71e22114c22c899b134617242e282d482a7132c2a840fb8326065c49a90670116429c06e803f133200f44c282351346164c14540dd8322064c83380b92156260c045896f0a4a065c49a80b3214e0a4426586950b52061c06e80fb1346054c189822f131217242e3899b139a269a0a9c193030e429c0cb8935032225bc29280fb13460be40aa845302a61ec44cd40fb846a11640aa40dd8322064c4b79067017242ac4c182f90116065c49a90a701661a540c384fb09f213dc27284e703f2269c4cd899d15d2268c2e5862d07be396c11a898913222b7454982cd01ba0cfc08e875f01f61aba145c32b065a00d40ee41f9832613ec27c89a70b8a266a0aac1550aae077e36c80b682a7065c0c989350b52061c2a78453133617242e282d5134e3c443f3867081ef06440cb893d030e15fc2c980f6829700fc22b814993ce155a07bc69f13c502ce0a5808b20ce03dc09b81910272279427e80b90b52064c2b5832d215602cc4c189a70a46426416b86730fb61fa40a4830f21521a0c2c885d50c39052607b9067011604e409b819113ca02cc4d382d709fa02e42d486730fc61f0c0a58197127a15a419586530afe16440a4860d13c5052e045906701ee04dc0c8813913ca06544ab8197127a064c4de803d215602cc4c190992032292a0a4c45908ae278c2c789d881ef022c833866b0322064c4d2813b12fd022e83385690656065c0c9808b134224dc07b8231046a261c4da81490fd616443294149811603dc83381931342065c49b8235136a054c18a819112f606544a9832b0642132c0a58149023d052e04580f712ca1fb40c98197126e08bc4c580b920ce268411a89b50b9226b428283130b521b843ee814b0ce105560b3816b0daa047a0a9c193032e24dc1188987032a254c195832d006a00fc4d5859303b9047626582910e9903de0c9808b1342419c0c880f72156198c4c140f78326022c4d09067055606540c9808b12a6047407b87eb05221a544d0819112f60bac0c38ec10d6606540c9808b12a603dc3f584cb0322419c85590510c6e260a07bc1950326022c4a986290c4e264c4d980f713ed052607c80fd04ee265a08ec11d0326022c8338191032e24dc3f681490a0a14044e089b3029605540ef8153016d077e0ca819312a6065c49b803f007600dc4d58f552161054e0a58193011626843f682cb017216a40a986d082ab06440c9808b12f6065c49b832d06420234048898f044a022c0c9819112f6065c49b8093136202444c790672156260c0a5811d134202e42d485d50bde26dc7eb89b482a71f7433641498fda05240a5c55f064206440c990670fda022c4d086590d1a260a0a4c193011626841658693023a06444bd82eb032a254c83380b90b52061c33887e50fce3c44148828b0fd6264c85589830a621adc26290b2823b064c04589a1032225ec175819512a6065c49b885320ce02e42d48187065a15542a7845308b211344e089b5136217242dd85c50fda0b5408e86710fce3c441478291130e1fac2c885e6823b419c2af819103260c8432c89830bd61a3a045d067023a052c04582b10291022e0cb819120ce047409a89430172064c34b8693136a27ec2e285c713da022c0348a2c8297065c0c89067023a04d44a18235136a02e40c9822f12ce16f411489c910d217a42ba41498322419c08e81350592256c0c381930292153426284cb13e61fac85590c313063c4485f8627213505260c89067023a04d44ad819302920a4414587eb13a242ac4c186292136252c86289b48293065c0c89067023a04d44a182c912b602e42d48569030e064c2b586a11e221d2c18c872d0ef21f0c3f38e550dce27e44f58149216e054c0aa8753213e141c0a58503138204844f985c5006a0d044da83a70afe25aa0aad067023a04d40c889bf13d6065c4a182c9017216a42b5832d0a92077c30489b50b2618740fc87ed0ce205542f585ed1de227c20fcc1970322419c08e813512860b244ad80b90b52064c2e385c512ce27b403381f91dbe0f548478e9483bf02340c89067023a04d42af81930ad60c842ea841513e2110c1ae89f50a521a3c4c14153830e0474164874b02923c443f386a10f861ad40cb819120ce04d44a180b90b52157c0c983210b8202d42a4806700d2259c4e085cb0b921fb44da86710ef63e040aa4149832e0644833811d026a250c16480b90b52064c2298459138226d42e285c90fda259c0338152823b419c05c81970322061c0c9856b065a065447989e112c625240a481df06221fac34a84cb2156260c17c811d144a16342bf861d0b42277451085e78bce15d24eec18720ce06444f08197129206544b183110fd61a5426581df0292064c05c90ab13060be408e8a250a6216a422680930b8208bc50285c70fda142435b8fc08b831a843a986b5029e02d22c6c6950b521e943268a290faa171c788822f14090c4683390c903be05240cb8949032a258c0c889e1017216a40c381932156260c3488311144a08d408e8f110a9a13143f38a230ce6189c51443118322064c83390ab13d2260a0efc149032e25240ca89630322278483380b90b52061c0c9831705220a2c3f58a192156260c29886290c561fb45118509098a036c33987a70fca) (ReplayFast.packedGroup 6 0x39442db47e987da1fa256ec1f103c52b661e289fa951f085470d4a5d8c4635ea517c3c9143128b63118d749453188c60c4a278c4631ca512c21503cd288e3118c928dfb1bf43c24a218d563f42212c437084a0cba4f9c9f303e225764ae8720943b33cc3118cf694331d743b887d91fd1285e1be8481067928463108d0693071ab44c14a05805e3c924ffc94b067d25763ab8fe90f5a1c2c4ae49fd93d2254a4e7cd6303e200bc4e749fb80523d524fcc6ed028527de180821e93db412c216830f13d927d61358e2093e707c44b949f180521aba4f6d035078527ae01883790236070c02449e98ac2159c1fb900e93cf070c0db49e581a231ea4f1c0d3194d27860698cbe93bf034c66349dd81a231fa4edc0d3198927660698cc293a3034463e49cf83823d8a4e6c0d31939272e2058e109393181c07d49c38c46350a4e0c0d301a2311a4dfc2b304a526f62058e1a8117022c75c811e936b03440698c4a936703440698c44936300641b88f54935b07d403949ab83ea07924d3cf4900e5093e7018729049e07924d2c0d3173925ee2a28180834b25ec0e087130e1606924d1c1c10a9126860e08e471fb926163d882b3130926761e88ef4933703444cc4933800a24cc1e149999a5e006c63b4997803e3d824c9c01f003a31620d2c01b04b206924c8c259131f07c41598e2e9317004c7aa4989804e3d524c3c3c51ea9261639481e493071ca478e498183e23c724bfc02d0d5925f668682b31b1d25ee1358fd292f302ec0294977805a1aba4bac0bb010506ae0e6825d035525ce15981e492e30ad40f2496b86e22d224b3c62516ed259631186251ab1258e69a81c31a49257e02a805306d606f4752495d8b6e161470a47a58f4a16da4adc95512af188c3128c4292ab30ac3108c2892a702ec7fa81f983f2015a4a6c12d00a524ce002893292973f9c3ad4949856e3e8207dc5e101f63f72499c0bb126614ec053494384760b0a49ac02f126924ce0028932927b07c42db49378416386249ac2111f1124ce05d8e19014e24c618381808fdb16bc2c4412d825a04bc26e80568fd7020c043851b1d151fa61fa832e8fcb14dc7dd47d587923d9a3e9c2d904051f3e26984cf01e201d402a47cd87923d523dcc193032e020a3d8c0310d59179e0c485e68f4f069c2dc87a58f3a1c323d1c7cf01111dee1f680c5818a021a1f2c3db07c91d561c580548e9b0f0c84190128e971d7c19e4749860e180a396ca17139603fc4ae46e78a7605fa36ac6d5139e03f44af46df97d60acc5f346d5820604044aa46b7810a0b7c04346a1832a064c077469f8476032a34dc3090d1d19c621583c321160efa336c2b71bd119ae28585130781192e1b88f328c6f017c20f83db077d18a625584788c3f0e441b343e587ca0cba306c23d043d18263ce875a8be705140f480888bd30f141b58f548bcf1a444e145c18d2e1a7a08ec18d023916fe0c7896a8b7b063c3a44553831e154a2ddc02f2021163601886de8aab15e47a9403b831e00ea2a8c01f20b10a0616282808a9f0b5c3d3454d831a1e8a0a9c23502a5152600b90908117132c04544fb88b21dea273c50920b9127e2d1908c83b7127c1a341d983b60ca40ec4397872e41da272c05f20f1114e2d08ee6882b07d40f14315806606da189c5791ee10c462848754821f0c0c087430f80c241aa17fc57912610bb6185907a85ab0bfc81d42c78a32401a147c51d0d350a2e0cc8e4c83f30a8c09741878826085c56b4155863e0ca4139415388b202d476b877a8297128c1ac4149842e38842f180fb8f721c5a07bc237043d03760ff81ac817308ac30540b386520c94132408b8522192a01bc1910326419c01b90c080770b1c1178f10806f02cc833808b006e04e40c88195032604ec4a682910996065c4998695017216a40c386650a460bb401d898109f60b2c33887e50fce1adc788845308b208bc4b9897d0b92259a01dc03705da022c29186650166419c09c8191032a064c09d894d0522065c4998695017216a42b481870ad600ec27c84f712e625dc2e285cb12fa259c11a82c712d63c442bf85810fea25c434186810682175c31c83a112ea0d744bc403b8172419c0458037027204ec01d82ed0a4619940598191032a064c4a684cb0d2a061c3a887e91fc100ee0c98197032224cc229845912e617144be403781661a540459067017216a40cb8191030e064c85384cb0522037409b84fd127a42ac4c18523006e00fc22b814b01ee1adc189822f0fca19cc4b385c7134d00de04581910326419c06e81372156260c2918197127a13f405990a709961a540c3803708a617ca01bc08b20ce037409b819113b2064c05c88612156260c29184fd0166429c14884cb0d2a16a42b4856b065a276c01b803b066203dc2dd85c5134e1e942bf83a11cc2187207bc191032e24f40c389e3215211640a4403b8322064c83380b90116037409b90ab1306065c49e84fd0166429c14884cb06560c9c19683210076277c1a08add09d2426456c85bf0b96187c4b3806714b900ee06d8121090e1dfc37040378322276c4ec8197127a132c34a85690ad600d401e803b006e26f47aa80f702a60e9c3e683410efe277c06d848681bb419c04590a7032e064c49a80dd007e00ec01b899901f613e427b84e713363d54858899c81f7022c83381910326)))) (q (q (ReplayFast.packedGroup 6 0x7c43d2466983e611c42bd85790cd124f605d8b328cd3188c1e480d1003e2bac4c789f304b23252206c3c903e611c42bd85790cd2358c6af8607127a33cc0688c6b0f661ed43ae840c8cd3188c2388cf7079207cc2bc89f31af111c61e481f3003e07c45178e0b0e1e1ecc23886688f4b1e940d1440d8d8e034c06a801f0b520cc46ae8caf1abe0f2470089f11ef60cec5da8c1116a20dac2064b4f8e3606e256ec21115b92c7e15b8e4895db14fc34747d98ebe1dcc3ec4a1584de28524e7c9cf1b51289e6ae8da5005e2522511c0d118ad27e601481670dbb1b7435449e58052059c4fc86a88cd3069c33485b893a3006435646dd8dba041a4e6c2b5169d1ae635c87f48f430844356871b0e521e824d9c2111b6d1ef610887a183c63e4c0db4555856e391a189c4e9075d0a0e35687291bd107ce0f980d1139a0a0c2bc8c950c462742141c9cd01a603441418c490c4a3142141c9cd01a20c4c14187a1139a03443de89cd0aaa26ca4e0c321065609da4d9c0d10c33289c6354555939a0dec30c4283939a034414183139ca6314a141c9cd01a2034c0f985a9050626cc6258c4d079227044f28d7b062615524f2c013004a3d9a141c9cd01a216a457689e50026288c58f828306260344622cb150c462c82189c009062615d258fcc650aaa2c7a511c9cd03e627440688cee93cb2bb44e680d103e631146478c5f1922288c4f24c9181a200241e48f67004600bc2ba83131625317e62f83c91ece00bc62c4c8f8b523194648855507923e2c58f4c45991e0f247b3802f18dd2bb64e680d103e616a42ea8aed0026311462d8c7d0aaa2c52622caed002617544e680d10b523434141855506f62c4a576c5d5139a03440f985a915da316c4f28c7d0aaa0f247c58b1495db17544e680d10b52343457683c91ece008c0178c450aaa2c4a686c9cd01a207cc677c623192927360f98d0d19de27343d08ef09df3188c67247a180121e82778cd0d1bbb3aa450fc6230c4a3792503c625188127360f98d0d19de00745038ddd139a33fc1e48a1f19e53b7e3128ca29bbb07cc6868cef140e394a677c57b0af236a43118ddc940f343400e80d303e600246778a0713c6330c6648cc5079232bc7b380250aea0c4c5954a0799de00745038edf0c421f546d24eef8c4617963128ce886270bfc2f283129d8310e417f47d987921f6274ac2b519f134366868e619ca63b026bac6251a4534362ea801d01a607cc2d48d750f36343435687291d9a39841088ff3199937be6d686211b5535d606986230c4a33a41bd8d809a4b33fc3118d149a1b034c68680231dcd3436686862116e215546d64d0d9b5615545b74beb8c42368a576c6231a1a188c1bd8d749583008c8134abd8c6a18bc1508fa88ce316943384a079b4636e41e48a0709d21dcc1d747d98fb20cea50acca104d633da334c66913f9281e0698ccb0d5e00bc6b249fd84aa18d23decc810c4a325a0f9c1f30f7926be3108c848f7b034424185e08b6737d47b441f38b6607cc2bd87bc83e716cc0f980090aea16943decea901a600743cd8ef10c4233345768ecc8f3734ec3108d3c8b6707cc31286230b6615ec6f280d31b0233a41bd8d228b67034c3128623003a00242ba85a51ab233a46f28e611b0107ce0f985b30c3303442f0cc850c42320a2d9c1f30b650dee017837a8b670344241c62506fb188c64c437b856609ac6f741f38bc23a546928eef0af600740f983c91b6a358c7cd8ef9005e09c43518f550e2a16147bf41f39dde15ec1e4801d0afe181c3cd836b06fe0dec1be801d03e627346838aed19e507ce06983c901aa16a41988ef103e62cac65782110f7a103c5f580c1081a18644d283fb142a051c11089af0636056a0f9c6210792007406a85a906623be45a88ac1157a07cc0148c110182186420683fb176a051c0fa89af140e0b7c0ad440d81a627f20f9c3c9003a1abc79287730f6a120c1d685b70b6610340f98eec9df300bc13886af0d461ed438a85b71f263dfa778c0d3003a332c7308d649ddf034c1e4801d1ece3b7c773cccb1dc318846664edf805e3b366b386211ac93b066838eb98c423422754cdb50c4236da692c5e1003a278c754857b1a7234945768d3a9d5317844f18e95079200747b3802f1a493a562f08e549cc3084401789350d4607a438a8fef035939566d18c198c423692576c2111e8e00bc35545e1803a2bb463d8cef0af61784575c62301a6347c67b8ca104222a3e017826b1e011786069857b0c4600742f08ce51afa00bc129c26b0d5a094a2f0c2b30792188c00e80d5000a181c575879b03d207d41bf81b1151e32ec5cf8b3304c217843f5840f01762fd2547c0051c8e2eec5af82610fd602ec60c840f151d394e3128e4d8c46348a677cc7b01a618943118ce9003a0f247b386250c4600bc6c04c7b8c4a2e763118dd88bc308446f48f6d0bc11e6e19d87590eb61e6c3ce8ffc95db188c677862315da31ec00e83c9173a188c0178f670af6355c1598e479bd200bc7214a21838200ac51049838056260a717c695023938467218e489af703445864d0d81a6337263dc0d319550a0e0688c4484a71cec394871b056625cc12981e91dd206e201dc2830075319e1078e1a95df004c5774c4598b62f9e3118c66973b188c6954aef86fe008c7aa4aed8c463532575c97315d3) (q (ReplayFast.packedGroup 6 0x65402a81dc92bf25c44af4a3f947e188c5244a47837e38ec0dc4a438c422b9238ecde700661c72355c0330d560c5251bc20f1bda3922505ce431fe518c60cb81910c6127f600e86ae8d3b1a747244079832e064c3dc807901091cfe0c981950e7d27561ef83448d4f1a9c04c49c78812383a4e2c385068d25c6069906e92bf2a543118a9892b309ac1388ad08d3b37ac79b46319416251404989c48beb16843e845cb94e629dc536837b14d5170e0b3819112b227522d9c1970326001404243f9841e26821fbc55f0aca05b6279816c83530094700416986620c9c2b58565064201e41fc816907662b120b4c169064e0cb403c82070b8615942b5833107f207a41e28197032206a400283c3014e138406880d307ee172c5198a6d150229ac2d98ec68b970edc5158a4b147228dc51f82b513c90ede52d8a5314aa0acc4f241a9864e0cb403c85650ad60cc41fc820103320c9c190800b076e2b120b4c079064e0cb410382010b960cac0cb819500aa014c0d481d10d3a18c207bc01d0032293a03cc33103d20c8403c816903fe41c40cc895f0bea03dc769833120e20c8419382bf0bea06642b481970ad60654005805500a6034c0e883a103e629f4563802b12e200743568729138e2a8c7638aca938f271c78e8a80938f3b1c4c18a6c92e30cac0c88327065a0c845348a8915262a0c542820f056e059c4e3495f82d201e44af81e903320fdc4fe89710e52002c06986251526292c76a8a9c92e325cc4b88aae93fb2a9451f8abf15aa00944a4495f82d21c2e06886a184c61a822a5d057148a0dcc57043f78026007451a416982d20f14193832d04060f9c2e48a42834f1384154803682db0c9c1908ac482d315942b5833107520fe403c83f70b92172c2e181ff03d20f14190816912be03dc2a58403034e2ac40b68a70834f07a400f83ad0ed61c2c3ab81a713fa0cfa2a5c5690656114c2fe857b0ca6152c00f8a4703ca0aa401b84e11d923832523c01f0e521c843ae870b067e069c23f8eb48a972ac4538854b1569257e2b2856b06620ea41fc8079032e064405383c50ad6159419883a907f201e40f484031fe241820b4c19703220cb41908221014a07a40b4895f148d05a655c816914e1291e55b8169148e2b2474b8e2d1e392ade53f8a3314e608447958e9692bf07a44af4a4383d22adc4af8a42958b0aec01b495f832e06544af4a4394862adc195832d03aa2b14832836b06fe0dcc573905115bd417e11f81dca0bb40e432950599cf604ba828c5790b3540ee03080aca06b135c23c5027a08227cc33c40eb89b203aa809c1a90c69404618e858f0ca5401e15b82b519d53ffe2668515065d3ff618e831b04c93fe6181811502fd1fc608a8180839303a40e4441b869a106a28bc7f10d05056e28b815a9fdf3f9c7f6cfed00153f7e18182991fbd3fb640f81e110413f9e413800a92870c044a14fe590c2002a7f0c23b043d3a6603d8e989f6b01f47da4fdf821209da574c02b0d59076e1c381da93e7124423d472d805627ca0dbc211036d078e57481e28a2f03bc079851702c11b5636a872c9faf0e4c2cd4d7f8a1614e419740eb81d604ba6b9d095088533d66bf8cf509d235ca7b6c66b1ed93f4e28683b309e532e667a816719713f3e2b084b692f702944bd80a89f8311b430e4fb58a3605827cdc545013e05fa399c7330fe9012600e86bb037e15440244f8b860208f41614f818542194a7b8c49508f13db6266874c9ec7142c2668535065d3d8623083649ea718bc16e82649e033c041a34f4987960eba7a2c59d0b2e091c73a4f09860609d2782d02307ba3a141e14f018692408c23d4ef18a7211f2754c537065d3a4e2b8829d05421672744c8c1118a0d344644e8183ee224a729c5790ae9388615a8b3e93d7003c4f5499d803226723e7c4cd0f9d17060c785c08b7b1a5c2de45bf8d2e16fa560c00f158117d602f85f489270344249454f8d26153a31bc5a50c6d187e2bc861e93db01844f64e1984f2229270bc0bb00ba3c3c21c80a71c3215044984e11808201c24f6c9ed0ae2002a705c42b1d2538067028e9693db01844f64d7b885a0da26bcc26d1e6d345630785969a1b0dc46d54129873e04a21abce811e0a0d5a3d1c0050f4533de0198df70e2a0d5c56e831499df07a44d04caf84e23cda649c47f0c69324623282470c351d2e844874a991f1c6c7e84c659c2e1a8a62fc1c11d4531462b1900e8f471bec1f381ff0f462502625c53f0d112ed6307859a95d713847144add837a3ed2516c29704e9289e02c8055048a075a4fec47f13f9288e3558e2093e71aac79b49f182ce085c4e249db804a3c224ecc0131d1124d60b3814288e31894511440d80560ad470841f383e6007c2068579139e11c449a86211d9a00bc1388dad03823f2a49ac471139e10342bd81f3003e359449a8db4939f034c4c8ceef1dcd24d60f88934881b10340f9801f001215d42d2847101a63aa40f889cf0c42264466549cf83e6103423880090aea07c42d28ea901a6007c6668991926a3b324aec2410fa511c60f9801f01a2394c4c88482881b10340f9847113b233fc00f81f1144d19a65168d5c88e3103406881f3003e188c2388991192511c63118d15081b07cc1e4840d0cd211c42bd8579003e07c44ae8935139d25760f880d31992276c4ae8adc8f4b) (ReplayFast.packedGroup 6 0x33c091811285c714741718e8a8a93116c1c9c3930689127623c87e508f90bf624a803680eb151404f84611f36060c7dc80cf063a0c7c18182fd0196032475581230a9201d43e780f1093a05b22a4c461019603242a484610192033c065812301f20354221843d0b4a157c7118e67064e03c474c81590ada089426881d70afe15947f3878f11ed15962b28fed03c21e3c44f45498246033c2a48159093a03c22b2c8210f1e22da2afc32f078201f4078454b91b2002a2a4c123019e12b4005816d08e715c41c58f610ea900de01b8478884b38f418a43f791fa15d201bc0371e010f9601b8942877300dc56943b7806e3ffa1c8c0371f150cbe01b8f6c865b00dc3a6432b806e35fa193c0371ec50c8601b8f04861f00dc6b942c3806e1fa215fc037084909ee01b83e484ef00dc33841fb806e07ea112c03720a9082601b9022832f00dc7564195806e3a120c9c0371ce5064601b8e8e82db00dc1974169806e0b0a09ec38107ae0d12099c0610f7503de0d681af068a0d1c2e4862b0b3d02c608980ab853204ca03cc3010155019601b80d3070e12cc1b1836700ca0d1c6f88e6308b61224754406586be0d1201bc55f0aca05b4058806500f2257c0cb8193064e0c8476d80f715e22ab45718a6500621a94375863115220afc01b82b715d503de0588a4312be019401884a30fae0dac0b440e188160eb2058c32706422b141fb830f027a0c842af832d0d1a02c42bd842b043e180a058c4e100f218c42af83210d1a0c3c0c981971db625c41958277032a1bd4032895f065a089407080f7041e25644a28a0d076e02c44b4413d864225c41958277032a01e40cb86f512be064c09e8edb061e0ee42d283b504460d24318846f01c2170c07b413d8abe159427940f786420c9c15f895f0656064c196819514b22a2451d901d08e6046c4a740e192e2172c53f40d7881e0eb2032c065032e064c03c8edb07ed019603c89710ad2157c0cb819501c2035c00a800d01ee28d437a84b7002a003451a819500f2065c37a8a8d12be04f403284a3152101964b8832b064209ec0cb8193132a01944a3413d92be065c0c88193032a040c4a880650411035e06b8a61032a01e40cb86f51462003c09e40d780f2035c09e41a78ee23eaa06bca590696257c4b885690abe0cac0c98321032a09ec53284b7094609c44ca80d712c105a67ae807881c3069c070849500f103864af8971065606440c9832102d2296452d827304d625b407089d6834f01e44af81970322064c00a81a70c622a2c2d98a86834f25c44e0416980f204f63188a4e81ef18c403cc13d0a9203dc2bc83f700f20c9c19082bb06ca0ecc01b413d87ee01e42a583e701ee292c2a4830f15b60f141b5839112763d5207bc3f700f2152c1f38549061e2b6c07b8a6314f6006409e816906d627ba0b4c95f15b62b6403c413d92be05a41fb8549061e03dc53d80790a960f9c53181670ad2065c0c8856b032a0e9c52280b1127e24bc0218a49127103de4af816907ee01e42a583e70a920c3c56d83c515de03dc1b589ef146228cc00c813d20360fdc2a4830f01ee0dac4f7893b12be2b6c03c83c515de0fdc2a583e70326065451880191e4a11fc06880f081ef257c1fb854b00f20f9c2a4830f15b60f142f480f71eaa27ec0d345e987ee1524187895f0bd200bc0148a728bd30fdc03c854b07ce2b6c1e28f55003e00643858a5682d3065c0ca81691472015456d83f700f2152c1f38a550032257c2a4830f14da00a42f4416987ee15241878a6d00f2152c1f38a55078a28ac3508a8507ee01e42a583e714aa2b6c0b4828b03de2a82350c54915b6257c03c83c515de2aa42bc83f7061e29b42a583e714aa02c42d18197032a046c3fb85748a970fdc03c8adb02d215ac2b2854a8a930fdc03c8adb02d215ac2b285490a97100402f87b88a9301e456d81690a9206b41fb807907ce152c5308adb037a1a8457145498a962ad44af83f700f20f9c2a481bd15b6298400c83c503de406452080231ed23d543608e108a932b6c530895f00f20f140cb81950a9207bc3878ea513b20dac02a8a408d43257c3508ac313a209c45a7454b87ee01e41f3895f15b605a40cb81950062152c52586af0ed21d7c4c385f120d2257c0188adb00f20f147f4814b1575261e1fb807907ce152c5258adb130e0dcc51f4a4b80f22b6c0b4801f0032004c52b85f11461152e1fb807907ce2b6c0b4854b003e006407b828b14ad152e4af803100f22b6c1e28f5515b6152c2b58569074227ba4c3c95f00622b6c4c380789277292c4af45b384d625b4032893a827b257c01486a90dda04f20d3c02f14e504f60b3813d034e16ca525c023005228ca4f2c4e91c3d267e030904892df0dcc84b473f842a392a350c95f005e00c456145b38052059c7c8447395460adc56543b792e20edc526407987ee11cc03c81970326189476c8a6680f30fdc5668a5b00be01e2239c3f708e60c9c19082bd006e13844af896f159a2b545528019056e279453b830f159e00c4356872b0e522a2c76386a103de2aca239c5b320c603441938321057a00dc239895f0322064c0ca896f15162b545528147056e1cfa4b7c6250c462bc239fc94f12de03fc4cf463181a21cfa2e1c9590b8618c410b8aaa8b87065c0c889590b86059c3188095127529261958197065a))) (q (q (ReplayFast.packedGroup 6 0x9ac6fc830585660ad469142a98ae20bec1b4803b000e066469d8d99072a0c14154860d014e00cc3dd86ab179602ec5b7460d8a7624f21cac0070ae615c41058211015a407c6da43058ae20bec1b48d99007600240f387230e2a379c1338305199605e408b43058012001c23e853b058223c40818fe485f700ec00385350a8214fc056820b05f60c14160893c860b03e413c802f04d6237c42f88e70c1a37e217dc03b0a8212c42b8839506ca05ee3e98cd8807715cc2b8803b02f614d42a0853f1272088c2fc823d13ee087c17d8305127e250c28a8d11096a32824a1cdd3096a33a249fc93d04d6217c31281671a4524f66dc893b8a2a341a49cc17b0a7e00ec2b985710c0624ec6198c29187e0d9425a8211127124ee2b8857302f614fc301803b041e22b42078dcf1b6a0d9425a8939872a09e413588a482f700ec00485730ae20da4619820f02f622b42078dcf1de2180a0bdc03b0ae20da46198d9902f609e466c826b125e14ec42f81671a2124be004847c80770024497820b0446175449d817b127200ec0cc8c29181e2fd4617801f151d24ee11185730ae2128429a85410a7e17e411e821f05f60c1420589cb10ca246c476860d8cca04ec691430598861454601403b807611f20bdc2230ae615c4182854702f6026630685f88077102c10580330a3e138429c853b1c820ec448d87e910ca0bac3b687730d22395c13c8e390e2a1ac43fa88d901320c5401d8f1c9273125444a492f801215cc2b88939041e08444974939801215cc2b888ad08161024497cc3f0c06249629f8ef0923f0e240b6490f8012123423c490780d215c41b384ad057d0c1600485730ae2044c3f481170c060a64182827491fb122c23c48a191ba0d3446a489f80d215c41b38f8d0a7a212e211816c8fd300240898fb3022d1f4e65d8033033232ac00380ad014e082c3dd86ab127a2e7a1cac7d30f9e01a41ca816d112a212c3e780690fa60e540b6889508fe32ec66c819919560dac3f44895801211e429a847a8fd3007c3a5439599760664655836b001215742358463096e11e423f87e9112a2ccc1ca839d19a6317c670489588d6118c3f4847f19760664655836b037e3a8c425c49519a51fa60cc8cab000e07a40f78087173d1f4e3e78cbb033232ac03480070ae21f4c3f2816d08ba3d04235846908c60e2c1c48cd3166633840ec8013037e1fec441887907960f245cf878919de021a3f2c0090ae212bc1b4853708f91f4e65d80690ae200ac0128bf516660afc1c58369095e05b23e7c00909aa39f2355c1bf00221aaa3ddc1ef002e3e223dcc1990b2607623c7c7dd0da11e26107821102a51e060cc8035037e0764438477781c6037c40c475583320a7c7a9474d8012001c47981371fc91c2e2b8846308ca165a37cc19918b231745888c6106fe070c43b46f5910622142c08876847f08fc73a46319ff2060a2e5c8fb0bba229a243c199090d171e0cc85c68b93318c0fa8b8e8b8f401c2b1c1991a7a0acc678451d9376054224dc49b0691145627482b711e5143e00f8dfa89eb1ca4377814080d30024034850f0a2a11ea170c2e10332171c243c2430405106622483ab0831056611b822080d301a4248863480d300247318068811306640f78cf080d3121c27a81590b96158c0038573069202242e882c10a3a2254450883f112218c403487fd0d4216ac44e82490b92186a350c6a11b660adc68146a1856a0acc68e46759b120f2c6cf463182b2147424382c11122001c04485598ab22f341598ba88ab30adc15a8ba48a3b0b042b9815909ea174400384870112156442a890f11f201b428e8675056e18c233ac19906222e8228ec6f50a391566160857302b213d42e88007090e022435088eb0cea19742ac467585821a84243800702b202240fa88eb033219d431846f585662f1a350c5b109ea121c0038159011215cc2e882c10d421bd4423806d0c4a2f1a37ac2b70a391a862ac8bdb00da211a2acc1990ab207bc6aa45118c4a2f6a243c5cb0a22121a33ac1f1056a2eaa318c19903e22eca2e4c89500d20f441e687fd0192267c32e8dbe8ab32f6c15a8bc68a3b06641888cec8a37066468e81f119e113d628785c8890f002423d431183de07c45d3405180a239d2120c06700d222520acc19902b2146428e86750c6105662e580091f4609040ac851b0a1a214a0acc19905b2172c31782a104ca035437a84f50012001c2b98349062205642f4808501e2213c42585a90b9a156424388488483066416c85cb0c5e0a8413280d50dea13d400480070ae605140788241124e247c2868e83121e0c442f480850b5217342ac8907090f13041998789090e1e043bb45598ac61584026858f074d0c462b981990d420812120c1450dea15640cc854f062216a437c82050fa61ad42f4831f048208dc121850d102222cc492898d011a02440c188688deb0b640318199040a080412186750ae617340048e628d43173412182008ce300d408f4631840a17a60038199010a257404445cb8a16172600489f28b8706640f78d410796352a059c199016516ce5ac8b8304da2da22bac235016d15b60688497006d15ae80586028ad314dc4d445658a6e05b20adc005024603bc03b82df02b5157e29b850b09120afc0b681931e7502ae089811709b202aa083c02f04d606ec38c8106819f) (ReplayFast.packedGroup 6 0xe9c1198041808220a20b1c2a7045e069441687f7089a01b441582a5103a0a84411829b104a0bec3278651033215c40cd81630c6a39ac1b28829008221744354163854a0a9c117881d0542208c0d2882d0fee1134036882b0536209417d864f0ca2002431380f302c608ce493875282c701a4020882908c60b4a05acc5903863182036c2a70fee0a9440e82a110460a6c41282fb0c9e01a40048007033209fc1918329063a0f1405a862701e620bc0368233103e021c0cd81630eee2e3a119c009000e066410182e10b5220d415e8fe704960b9c16287530b7e07144b140b58fee08c40c7819904fe0c8c19488370d260b442828233103e080c10085a900c619cc3f187e70d6a3c4405a82ef011a39e44104233878a001c2b9819903d2066c03585b1010e17445d7422f834a0bec327865103320a94150829b054e09fc1918329055208cc439887110f61fec22683d5040221b4166822f09ee21e403584c50c4e221c12085b117722f1c1368bd8898b21c4034800901e621f40b184c501be13fc41e8a510f5113de034857108c605b41d383a506820da443e82090a8214fc262888110ae222427b85e687ab0a94119887b034a1fec22682a905f6193c328800907aa170c43c43d580c60a943fd82a110e20a6c439818d05f6193c3288007033209fc1918329063a0f1404382030482189c170887d057a220c26284ff10ea1a5c11a8852848316a41e285730b9a0f54443423384820aa40d282fb0c9e1944003857303320a8414d827f06460ca418e803d10062004405854f00c6206440480870892080c2d482330c4e20542e683d585a214142348673074e1f8c198877907a908ce400818d0c6a203417084c509fe0af440988050d2e08cc429c2e71e95206600485c388c60e9c1a080368a9f20040cc82010ffa066c4b1824b05762012120c2a9034a002415082a7064e09021cac8df1196092c479424185f6193c32882a505420a6c13f832306520904313839510e621c443e892701be2c521cac1990ea60e54493894311b6037c58e81c116210e563a98069117a20044628819118e11341188b5f1626131413780db023e210c37281630d6a3a32120c069000e15cc0cc8635092a0e542318469077e1734101808702c6170c3a982411032230c5ab8bb716b5090649388d71006239442288e1048203642d5854e8b8715cc2e68871110e21e4441886d107a16ac2e18852924f06644a1826d124e2d324a1c19916820964589475383321d4a154cf5d055120660cc88bd10e216cc13681c116990aa62b88365034a0bec3278199054a0a8414d881910760aa449c88730ff600fc42485b3127e09644938b12927f2d8c1b88b64924f09641368b208553066445e887109fa0aa4424893d124e2d6249ec1c116a60dc45aa4939833213f4154884904b22c7442cc1c1162521265a3896b168920ee17d864f03320a94150829b11aa21dc46084fd107623a412587538ea62d0a41dc3231d0d206600482a1054e0c9a37bc009064d1aae43d8877069a21fa27ec03d0086201a195cb35165e145459241a580120a8415381a5064f126407941a585f6193c3288009000e15c415282a105360a9c191831d10b20d947ae81a510522094411881d0552092c15d8fe6855321ac44d8752834b194432782fb00d200240cc82a505420a6c153827f06460ca418e82a90406080403d8fc900c601fc15e81a50c4e2254279847a834b16a442c8f5d0ae20d9403480090ae618d42e6846d1dd618740b6808d09fa0c9c195853b022a213c301820b0d561bdc4608e8903491bde37b80d911ca206447c46ab8ae20d9442487d3034913f6004847d0a8213f4355883b10a703642a7483b908e214c765883a85530c8c18e82bb0551249e1368b82913740b41bc837f1b0521ae0cc8b431a620de469a485d969a09b45a0475396a207045b446f9833227345a142a98ca2193c17d885900d2066415282a105360c8c74582a91092210c41e8845108e20fc021824b03362d0a154c18d0ca2193c17d8859054a0a8414d82a704fe0aa437c80d901b622f443888c5117e230444688c7045a0b9c264844b0c4e233c34985090ea52166034846b0c1a0e9237ccf5d0df2216443888bf1182010c58782b316292166004886b10ba39e404e811110b2066c43988751136215a42cc88f1122216444dc24b01fa04d464e486b90d6066c4478891112606cc125804316a121ae43681e110e92176437819b11152156135826d189d2136439804311a91bde28480d90dee153c5868c47189a07c40128011134106960cc884d10aa010c5aa8b6516322d1c0d28b7890ab21cc080887e90a3225c1a6889a909f213c46e80fd10cd213e07f810110bd21366678cd706fe2cb240cc24b18911f4e4248851069a2132379c0df01b2213a355c8cb10ba3b2c45f44fd91ca233c41b892710d623e442a84fd05e203f4164813501b21bca17dc64f0ca20a94153805300b211ac17d86ab092a0e82036c0690332018c1008163103e01b440c46ab80d20164029846b0c1b1f940b6439580d205b43f283a085f7194403482a7054a0164029846b05a722540b642cf9ada188c6ad42a985920b4c1678a0282f7091c034819909a60a8c0b6861103ad00ee004902500120bec827857105f60da401d8007015a1fa40bd8007007602b410582a9005e)) (q (ReplayFast.packedGroup 6 0x1afc3ab8073067e051483e489f837e0714637464d8c821932447c09d2061221e26b84d1001211e243ec0d901b6231a435c24703ad21765a28d3f0386349a42ccb1d10b22c4242acaf715fe070457c41a58d0a06945ae4685837e07045c0464d85e61a120afc64d0949023e34885290c82057a01cc0390452023c05b4853899e134468a483b9dea3a6c41d484d87ae05b2425c37110ed20f629b853b015919de33b862e85a315dc168483b86e23aea0a5c031029520e62578837891e05b241ac085201a021a325c3711d3a192a415c45d08d6029a40cc02f0d5d205e21083be8a930d9c1b285490ded16fe2df8358808b416c02248158022291a409c435109520362b8806906ce421c802816c8ce7118433947f78882081a3f3c4a902d91a6616f869880ef00141458263093201dc07a47a9a02a11f23d3c53509e50d5e20983568f0f00740098c448397072c0d647818f02007400c801315e91e063c08b17001a2e523c0c015001e2bf23bcc23704063f2410047538a763ee2395c0330e551cf60308ffa8e6711e4285c369210e14dc28581fd02d90b361b98988845b08b416683188dd319bc37484848897013422547098a6e116c0b644778d1214e429f84768def14f41dc46e186360c9410f45b987a207d42dc46d583e637f2314c48d0c511a7e1e890288ce7028434f464f847239dc0ea464d8f0e1fba2f3c5e70c1f0dc47be45e79676343a2e6c3d103ee1e9a2e1c5fd0a263b122dfc4a11f320cf22d8c4ad071e0d9a2bac6250c46371a2a9ccdd09663722078cfbd01e1153e26980f0889708ec82343d586160f5217dc52905f50616084818485df112c17745439cae1ccc10c452785e214bc0ba42a790aa0a9c623451386121a32282c5cd210a173a27fd0531dae0b9a27ec4991d6513de1238593205d0a36146864c886f10dc1d144c585d605ca21bc4371351127e2e2861a88ab14ec0c1431186222e840fa8cec850b03f4142811e883714bc38443d58a8e06021d3c513064f118c0b642fb8c821a02177c52708350b9e22c857485c30b846a381f517590b860f881ef17a50b5607f811e85a712bc0698df10a76044a168c60f1f89064e7e1849f03262752162c1f50fbe197c0f242bd8812084472042bb8aee2ed2154c57b1d21010627e80410fed0a9e1378e70845f08bc7ad8b32854b22b448b85d912350a6e00480071fdd096e00481110a820452117c22f04e22dba120c0070ae615c4194831d0152029c11085470bf108ce2b886110b3506966bb81c51a5103562b985710c2217f2040c5730ae218442fc406d80d2002415282a70ca20204036881d01aa0904230845d0ff603be01f887681ab0a94153806d103a035404082fb0ca201a414d81a502da111c23080ef08ba132443b41a5903a21cc00485450a7a0444427887f0c822cca077c06d054a1fec1508871054e207404082fb0ae6066413f83230652117c22d8883046a03bc10182010b9a018c3138ebf01be21f2077c87911061fec0038573010e21b42e7806b0b5e2c02036c0d501020bec327865100120a94150829b054e09fc191832901de0694223846108ba117c03684fd04b60c9c119425b89fa1d4c0cc880311aa238411884c90b0a2d240cd8259111e3afc0318200845f09bc1358b5e834b01a4004816d0a8a14f4088822f104a206c4188103034908be034816d0a7a151442781a5045e00f44268803074a10dc065422f833208bc59841a5833206942d9822f964e070459441a58332058c0d28ca5038a32da0d2c1bf034903be0348009033222f441180ef02da151429e81110daa23243208cbb19561e0459940ef88c2117422f84fd118208bc46640d581020bec3278651054a0a8414d82a704fe0c74077825b08c2117422f806d01aa13f446088cd045e22f212dc06900120906812816c81ab0c7413f82a705360a8415286510c9e0bec04080ef0aba118422e845f00da13f406a889f0d1e242449588e7045f16142d940d58c9e0bec18e827f054e0a6c15082a50ca20204077846108ba01b427e875308b60d14117825701aa2424473893d0b6508be0cc8b4d1682212413688d480db020422d8461088e0a9c036882a81ab0c742ae868f0baa02042fb845d08b60d1422f846105f6193c14d827f09fa090411780d5046624e446a42418102117423084c9107508be27e81210dc21b9439e87c304b608bc46a845511c108be27e85b3127a070440388a9147a0bbc2a940ef80d20664439881d10e222240c681910a8617dc347846108ba108c22f845b10de1fec43b8883068a0bbc11484c9007e212434b85b3127e096412b89b881030a9418e80810a3e03bc43d852d0d1a2222077c0810a3e0a8418e80ef118a14b434688d081df0c74153829b054a193c17d808101de1944034851f02da0c8c11782a90a5a0902154c75311b2092c15d88ec8483020414d82a50c9e1944034851f02da0c7415382a105f603bc11782410dee08ca120c68d11cd08be0cc8043007a058c117852d0a420904235884d1212240412582d511d1090640188171022092c16a8804845f23fc235880a834b070c1368d5082c7258c0df81c51abd03be28f882d0a5a1a3441c408185f6193c328800903320a94150829b054e0c8c19481a5045e2094411881d0fee20b4226806d1056058c40f8203040202041f983ed01de) (ReplayFast.packedGroup 6 0x12e0258110947f01fc7ba41718a5e05c251ec297037528ee1f3899e947309ac3964a37841e31924d6c1f503c50f361e68147002a26b251ac43102d928ce1c184a906cd28c60148fd4945700bc0158bf0944740540bf854506d1285e13789f8942b1384099413982720792506c59d1922165a4a7ca0d129e304a506c20f042a35aa4b8c4ef02d91c662a286308a2f148c34144fb8a2e13ea0ddc23903a9041601781050e3206ea21bc3a7068210da2a1c2f70a8510de2ae84368d4f00ac35340458056288a011c02300892056501897086af009440a415f8a52057a144c02d06ad08b6144822c8e57005439542cd80260b322e6c0190b990fe601583f8809300940244a0381f2285216ac4bf05a927ee26d90108d9300ac364496b85f225aa24fc465093d00e622b8038830b0c0c0c2462981a218a217dc2f305f527ce2bd8f6493cf15dc68a47098a6e3f4a2e9c01d142d174621c8f8c8b43143438443a789aa0e9a27bc3f303fe25040d68349068a18b42e985d10b4213da0e5c16903f6072a022c01d023601122a4c5790a91272e00280ad014e279c4e58fae93cf00144158fb08ff700944f34673860e0c0408842478ae201544db89510bde165a021c035007e010c33982470ff507b60f68f1092c7280c5a444f5856613d40f34927924e07bc0f88b8c913315cc2b885fd08da0242446c37306e213fa40fc2b31c95206e446881f01be22620c6c189031a206a451c42712c6228a2a7c4cd0a9d26ee1e890029373015c4ea80c313e50fb61f6808692d714c40ba49518142088a438c1990472075418e82208ff331e443887f8929f084461648cd83322334606492d899e11ac0b64923805609ac51b48cf90be236404b88a4847f06642b881d9047e01b42cb4853841e2c2237ac5830de9121e26784d1033215c40ec823f10a6165c1918486919b0844603442580661092464ce8b01d211ea451c0a708762542432cc17042230da405c623161509160368fa8834b069402b9001000e0294451824510de220c2ed887a848b160c12247f9919231aa048c7f910ca202c04888ac90c321844028091114d228e3fc889b842a22b2342c1990d0909164c48b08834b15c42cd8057033209142c181a51a9d09162b8859b000e029442b87fb10de1bd44a740c782da134c06480c7048a089243fc5711d263d1243ec4cd09a218ca438c199172607bc62d408b84d609b4045486d8a421062421c897113a175c45140ef8de603bc42145c9833202d42e4886c905f0c1c11047498ae615c41ea87490301091e0cc85711cea0764123859690470de443b481d801223f22eec8d9114a17744734801937605b2077c6f310fa208a020c0410ff603bc40e41638332226c0b188768eef122c0b646f38eee1bcc41745ad800e020c446884310e22334467880100ce16b4506485580aa15c48438199132621fc0208854905320a44164685834a1a1469481c31a9d17260cc85c88ec7102c3b149218146088a46ec8dd125a248246ec96b124618ec46e4929860628b22c3c3071371160e2c189290b0a24122c1c5830b0e240a342c19916961a145ae4829833220c441489fb103d224e4288892944f00f475e45c98b9207bc0f88b96941b06645dc8baf037e2c0241fc199048a012c0ea47d3833220fc3e982e08a3b0b5c28e4a0383e22dfa43fc19910fe21b443d89fb10ed16be11e822082a701ac2d78152901f0664151805503b1201e0cc880f0ffa202c40389fb869a0b824f9c5730ae211847f085fc8833106427c8f3093df109c00385730ae202a423685fc8a3b139c284851c937308e411047ff93722fa23fcc7ff10b602543fc47ff812e024c3ff49d7996a102c5f4459180da06642c8886a93ab11b42348056939b32ec1078bf49397119c1a249c1800e029423080ac8c93192447b49bb801239ea4dcc21117e508ee0038221044608ec05349b78332289a4a3c947109e206a4cac9950b3926a642d80ff1041265626a863292d3049426c8968932715c42ce8469200126260cc8989038607146034989833230240df8c16930f26244c38c109313083c10a8d62930f084461340ed83320b6c076826492e3326c1368ca08c7322ec31c88b692db23ec31c88f692d718e431e88e6925b24b432088e28acb15c41b384db0ac925a63aa863292c711b42fc495f833234ec00f80171b1a41345e549598ae225624aec103056623c24acc36709ba15960348571210e15941b4492b883e108411142a5854a22d645a85dd0bb624aa4a8c42702d91d363a68139026a21a2221c0070ae6110c839822690cf1a0c4db852910cd24f649e8848857b1b7c15e489f861602b242ccaff028e2cf205ac859113e02d24a7c091186d251e0b284a1109e040c41249458a1a14d40b6494389b60e8215ecbf117e62fa415e8bee927f336466e840b17e9057e320815f0c991ba628086e8927321745b981c116a524c61b98f32924f2e2c0fa8c0a81d73b1c15b84f480b73a9c7a6839b0be23e0c0e8807f00b60a7c07547a380be06643d1800a9203009c1b984090ec501de03b8e6691ff264c6368d2691cb017405d897a919300cc46448d1841e3c740158e4e81ef07441cd80f691973f446f58f3c919306dc6f58e24830f128c13881868a930e142a448c78cc2178a461c0a7126202a2460c00505f900860088020828b))))) (q (q (q (ReplayFast.packedGroup 6 0x1f944788d8308120d346c588e90bf20e842c7896d007503a607480091cc903a6034800909e614d47b840ab810a0b040cc8ceb0a2a34ca042c1991a7a021400d801f190a15b46c7408580d2002405580850ab613cc23d84cd08f9021605581231b6604e45e680690012001c0d480e9058613cc0b6847b017e1adc04284991d1503a607481a90156048c6d9814502722f340048007033215743f284b102f211f424e8113015a045c29c80a706020a6405d823b03762dc41d182d102c503a60d48255028a363c09c8bcd1ace01a40038ccd0d5e1ab43af8729047e22543f2847f1b36281419e8373078a0dac5b8900f017601540748084847f048c6d98139179a359c034800702da02fc1f688c303d2109c7128db6835302ac6d28255028a363c6848d6700d215c4615820f035233346338167137a366c3f28f67144613cc1d58868835302ac6d28255001206a43f284b11b3611f420584e11c3906a66b3820f0156369412a81231b6605146c78069001215c4279816d08f611f46f8847f0942366c325840b1b5a3a7c212861515b902ae0918db3028a363c09c8bcd1a12359c0038fc90df60f9c20184f1035230ac6338ccd015608dc4b883bb0ef611742308db703d2015c0de88ca846f002473d84ab0c62044a055c139179a048c6d98fc90806359c68481451b1e06a46158c67199a083c37d84f1033234f4034800916e206fc11b816d1cf602aa11bcfc9000e24ac230845f10de0fb422e823e8157002431484ab08f218c405541a99ace066469e80090ae627b415d8a3b1b361f3c73d8db71fea08445b88373037e22a443888768247066469e81451b1e04e45e68d67001207c412a8123190a27f44c181a910ba30ac5b88da5057602ec3e78e7b00a9048e0cc8d3d03e2359c0918da5046e260c61542379ace066469e800905761f3c73d8ff5046d0aee03480070ae6123c1df83c309e209ea091c1991a7a07c46b3800910ba1c4435888191c2a3a5c78e8ccd037a2dc4615812312f109566b38069001215cc0158033005e30ac6cd8ccd0fca37c44f684f2846f06a45b8414580120bf209cc1451b1e04e41a282371ace066469e81a916e23b3c1cd8d9b1b5a00cc70289a2827305146c782371a12359c1e281391b3600cc35286c11bfe15b46424139846e359c0cc8d3d001215cc2a48dad07f2268c615870f0e1a27b436287711bea36940398139075d051611b8d091ace066469e8255078a06a45b88145005600cc6158d9b057600bc66642bb80d215c42d882bf096905160cc8d3d046e00240a24255833234f411b8d091ace00240d48b7105760e7c0a2c6a50006380c360825502890e7e6b381991a7a01a42b98571005600cc0178c2b1b36333482585b11b4a0afc50c82ff0e1e268c6d642bb9ace066469e823703522dc4003857307a20f2c6d98da5077e0aec57489d1185600cc2168d9a857708dc6b381991a7a001c38787290346268c71281bd1b5a36dc15d839f077505166ff814519090cbe23d832f08f908de0cc81ef1a79080e11b82210636080a1c0c0d309660d8c6f883810a7620dc23c46fd80be20d2247c42114690d7610a8211182904f61ae813c885311b405443c181a638da0c9c05f03250eee2d283bf0782107c4b8435d89120e0c1a1413d86ba04f41dd84290df90d761ae856f069212242478a7f070205b4214836894ff15bc1b3465394fe412a058c0b1022d0a8616c865306460a8481f42d98c660b643174a8582da134481a4a83813a3ee24d6c48912e1181e303821113592a0639e8a7f8ade35ea53ec2c70cf20b740d84a7b94f60acc15b8d9a94f733f415a8d1285b30b7433c420785b2081a53bc14701d529ce24a84748b3f118c1d042438486167a1aeca73095e12a4426841d06ba20e41a14a73895e12a442683bb0ade3d0425784a9109a20e41a443bb827a25c41dd4a71871201844b883bd04f60332535c1b7042237ac7f9492d80c2230c496836494cb0c740ea4a63957a14647044a6187e205b2193c4951c120fc41938346949306640ec43f1891e0fc249ac3810686116c7a04321918238241908f5c819b230c0668faf063e3e3a426c3dd10991c9e15b8ff30e4e24d21f1c5a307c60f644a2832c9273363c33e8d8a902f018440b46fd893605b20a8c6fd02a11436825850d0e7912b6256816c90bb1dcc524438d8af2421c1c68366835300440d441c59272217453081c51ad1252e00c83d114c9170e1e8894b067510ae535842b14c63e342ae842b0af616942e14a6394e2298c23d497189e225c2538ca6309e213bc5384a6d87c629b2538c16d095211e2536c3d902d929ae215857b0b4a0d9470584af08de0e9c1dd45c388d2170a4bec97d14d30adc15a8cfa94cf40dc289868d0bfa0c7c7c34923856a248a4fcc27113f1269e00c89a7067529967ed841494c7001413b4a61837e217252dcc1d041e356a52ccb07041e2d4225ac36506d212d41934a4d802229321c6c38d02d9295e1088df31c490e161c285d08a13062c2848eec823f0a4408f466b8cd613540b64a5583e238ca3b1c02d0ec5093613682b30d3906e612681b894a709b415a869c9463085c4fa8e5d146129460c4818b027d293e270872a949b07bc7004a4b8d4a1abc3b78a498ebe3e9a523c54102160602522c4d31289290e2688a4188ce2512047c4bb011d) (q (ReplayFast.packedGroup 6 0xa7407787f91901021604282c1024636ac6d4867d11f50ab62b88597033201540ec86f500822da2104c0070ae60efc40b841f130d03a629a8069000e15cc268816d01d20eec40b898681d301a429a84d102da082c00385730ae20ecc5218465015217f44c3407d828a00ec16080070ae6066403e80e90a6a0ab41df820909a20f8c13d82f0841301f4160814501d2001c01d8573055a0efc10488e90a6a066447b82bb07c6251413d84650e16081447a88910b020b1c69a42bb8ae20ab40a280e9000e00ec2b983bf04120d9429a82c100fa229c255851304f223ec469863b1aca36644af80331c950ab6160807d028a03a4034853508de23bc00480370942229c01d84030e1217dc0ca892b11d623ec474816d066612a42688d5b1b0636343ca88f681d30b0403e88a7028a00ec034800901d20ab429b892b206a05b2156c2c100fa0aec47d814501d21594478803b000e15cc0cc8571077e23b41708463055a0d4c19789430b1e23d42fc85d71b1634e400f8e4a865f06641f083df05e3081444882c71eae34da163c1f103de2f1a156c2e106d6001c01d8573077e0f140a280e90aca01f404282c1033233f46988ff30e521d747f482c71b0638c41ef82ac85c301f416088ed000e00ec2b983bf11e205140748565010a00240cc88e9069a33f46988ff30e521d7423c82c7878a11fc26b8f071b060f5c4b842bb828a03a42b282c100fa23c4453803b0012001c2b981990a7217dc1df88ed08f20e9c26b88e914da09ec1a682ad85c206ee102889081d30b0403e88f1114e051401d8009000e15cc2b888f701d214e42fb869b0bda0efc1b488ed11ea11e41d388e90b2e0d342c08d9281d30b0403e88f1114e051401d808500d200242b8896d1a0e3fcc39187290e2a1d740748537125605b423c89ad0f9e39ec0fe8d8d11d207dc6868d9881d335940cc8d3b11e2001c2b98571077e0da447683c51b320d4c1a683151fba23a47f481bf1b5636345b783411e9901f6074807d028a001c01d8573077e13c40dd407d81d201f4042800908f20ab445d86591172189c07488b100fa021431c82b71a0d0ab60a2803b0a6e0024034847912561dda074c07d028a00ec04280690012128429a846f006e29a407484030e12065412a892b02da39ec25484ab09a229ec13c81f70246405c1b885831212235448284250c7635920fbc5710b2e16742f7887112a20152074c085028a14d4004846f006e29a403e85c70076001c2b98571077e08241b28a7b01d2180c45d88a90cb20dc445c8123058e222c0fb84d114da07c435041f78ae2165c2e28a0c81d315c40a28007007615cc1df820906ca29ec1e285c7010a01a429a800908de00dc534801f094201f4074816d0956134413c81f706e220ec48488d5120a18ec66541f780d2051429a803b0b8e01f4042800908de00dc53480070ae60efc10480e902da13442b883c5003e048c2cb859d0c0a06f40fb83e70f4a1a820fbc57100d2051429a816d09a208240918597001211bc01b84010b8a18ba074c57106ca29ec0038573077e06642b383db07b2119423381a90ab2081435085f906e20dcc0fb889d0ffa088c421808d09fd01f60a285390a2602140a280690a720024074846f006e29a42b882bb000e00ec2b983bf04120d9453d88a906e60bb481d88af056e0ab45fd809108ce031c521807d148a22dc42084c310410aee034846f0e1217dc0ca8255915622bc19988a881d3051429c803b010a0024003857303760efc2fb80e9056e095473d83bb0d11095645880091352044c64e423f800e15cc22e866a837715c40a2800908f2142c53d85c7007606641d983a7103a29b413d81a90d42156410281f710a106a60cc8a6d04f61a842ac82051d010516055803a81d30c2c8218433205502ae00480070ae60cba01dc0850582002401d80ab01d204e424e81450a2a33f20a2c00908f6133403482bf1026312c4c38223117622cc33288a6827301a429b84f281d302ac0348d910fca13cc09c40ab8076100c0348009093a128429e819509e602ac23d84cd02da116c1a280e91aba36140198f0c81d300ec0348009093a065429e84f308f613340b6845b068a117c230847f015612842018085058206ec019835b0ec21d943ab8df50ede3c0c67d83b1075a007c325850f028a0f2c40288f51c923f3201dc085058200242b8803b015611ec0748139037606a447688f309d20eac67e88eb0fca0e9c1b241a9801211f423d84cd00d215c453d81a90fca247c1b241bb810a0b0428a8cf28353002423e847b099a021403481990ae229ec09187e506ca07040b6838b03b2199c4404139858235746c881a91be2330c13c8da304e2234a074c009007611ec23f847d094203a4055801f010a0b0409c81bb0a2a35743258d9c837733cc3258d00827300ec04282c1027206a4310893a8353021415b8cfe828b199c0424139807603a416088ed058223cc004847b08fe11f425080ab003e021400386610cb623ec47c82ed201614fc1db8fe511a6111c178813906de051467f874d1cb60b8c42341458312148420584e309d22a9c757413991d23a7c1ce8033004e2d4201dc08500d213cc01d8bea8247021415b8d00807700ec3108084807700ec6b240e981d2021416080690ae615c45348cfb1b0a356c476851509e614e429a855d0ab6) (ReplayFast.packedGroup 6 0x1c1c05a8e5b025d036616088f300121a0c72b86570c7623e447b862708f502d607c8e790dc20be4160806912d605c40498137100a211c2258eeb107e3ca474540b380ce051404cc0090166042c23e40678582002400385730ae2019c05a80f101e6026430180ef11da3f9445385cb028a23cc67a82c1041e03620a2c0690a7613ca04cc0090ae615c41118673013103be05a80f300ce15cc2b880ef0c0603b2079c0092086044c805811081e302d403380090ae615c40b281130222032c80580eb0c0603a407680ef80760acc15a8d1719f23014108840f115903b601d82b3056a3482075c5730ae2088c3708e79072217e2074c2c111da15cc2b888a70c06172c04b80d9980230d428a8c40816b019c16080690012001c2b98571016602d47f388ed1fca036447984f301961f9429c88f111f603fc25f80e9114e180c04b82bc81d3088c06385d501bf057c46940d9858223b4004800701663f9406c88a7012e138423e80e904f2234c07e80df0a2a2fc2074c8ed114e025c2b9857117ee306c07e821111a615ac62040d989c2002400382c101663f9401d80690332082c37080c711a603f406f874d01b2211c6568cbd17ee3a2c015856d103e007c66a40df902a00ea06cc0b300760b0403481990e9a14544238cb5145632a4745881f0ada007c66840b58166019c05a80c901b2031c00484e108fa11ec266803b00d20acc15a8d17180a33e413588d910be0eac205809311ae29ec40184670c19036606480b300760acc15a8c0519f209ac13c88ce819300ec159803b056a328a05ac0b300ce02d436f80c90196245443480931022036404b88b281b315cc2b8822301b23cb47f040d99cf21b8401d82c1033208f41c8821f072a396c7fe40cb80d21e9a064c6df00ce00ec03480090ae615c423e836909e629ec29c80c904461b8473c85d50bf20e4406589d7081624fc5298cde8197002400389130a96246c41684bf02bd03262b985710c060324209889a81930ad467340b580ce01a405a84f30fca14d453d80b300ce00ec15982b51a2e301467c820f0816024445680c782aa27da05ac0b3106621a407e827911bd02ce00486e70f510246427826b128e2582033c573000e0f0c27083bf058201a40cc857109e2031c0b6884d032e29b413d846508ce0d9402a80c902ba1e04033846f0122166c02080b30de6032c42480b512fa071443a40b58076179c05a898f16f5032e16088e903521be205ac19906e2179c5c2885912c603aa059c199016a2c7458c884b162d024602a81990ae22924327859701aa01b473a831f0166115434780ef01220a945f2406780d205740b6846700aa0664102857106ca119400484790c6220a43e9811300ce01b4313862b0196292473a864f01aa05540488689109e0a945f940cb80aa01a40ae8199040a15c42cd85ad01b21722064c573000e0f0c1df84f1018e01a413d8009093203c2033c199040a119c2b88365100e0154232870b03b2215402086f500ce224c5bc40c78ae6001c1e184f1077e01a400481990ae2159c3e7823702fe031c487854f091a03c407984d102ae3ed41f38055204e21fc0768a6703b2185c73c81a4818f15cc00383c309e208dc0bf87cf0ace0efc00481990ae2122c23c84d10c6618bc05982dd208209947e485c5053a39e406485fd0349021645088d880fb001c16080091fce00ec1608009091611e447784d104f218bc46982e3054e036c423403b80d2002400385730ae200ec0a2807d04160214063898701960efc2fe860308ca14e447e816c819701f40638987010a051401d8009000e1c2447e83ba818f0214034803b018e207424740c7810a00240a2806900fa082c0438479007615cc00383bf0152119c3bb4087800e20f2042c07d0416051401d8009000e15cc0cc85710a6a11bc04283b3010e02b405482ed08ce29043018a450956060418d831d1f6a153c13282ba810f00ec0a28085076601f429a80e908de082c0048573033215c44c385fd0c06119452289450d1a0c6c18e808704ca18bc2a785c5051d021e03e81450012032a042c14500d214d42378009006e01f401d80070ae60efc0ca820902da39ec2548085133e021c0638a49136e0c8c14e80cb81e6424c17840c780d208940b18a58810f00ec042899f028a01a429a800900fa08240b68e7b000e15cc1df819501d211bc2b885970b3a184c063887f090e032c079808702ba0bc2063c2c100760514034853508de002403e820902da12ac13c820b010a267c0bf80070ae60efc2b8819501d2165c2f5830d0c26279c2ce8e7b03a601540b480c7065e3a640ab82db05c2206c10581e1053623bc06f88be865f00242a785e905e303bc170cc6b041e2f82042c03b028a01a429a846f001201f4104816d095609e42548e7b000e15cc1df819501d2082c16085710886312c042812320fe186c2ce82ad013e0c3417081d30cee05a2170c03b028a01f4034853501d2001c2b983bf032a15c4042820b041205b425584a90886048c83f859d001239ec237819910fe0754079832321260aee0778c6b04223202156c007033225ec02a8a648247001c18f824912f5021601d814500d214d4237800900fa082462580070ae60efc0b684a9088612ac13c8e7b032a03a410582c10ae2165c156809f061a021437a8583149223944db80f11f7a))) (q (q (ReplayFast.packedGroup 6 0xec16085730ae217ec1138df104f202cc40a88d3114a037e07781308167019c09c803b05820acc47a88f301d223aa04cc06708be157409c85730ae2410c0bf85fb1be2089a04bc067001215cc2b880990a8a410c7dc817f030a042c40680b3012e089c22f85fa8167026403385451f72059405980eb0806287401d82c1041e00ac45382511cbd026606f80990166019c01d80690ae2088c2fb892b0bde10bc0b684d309ba137c2cb87e9018e205447188dd11c223542c08d1881bf02640598067080600ec03480090ae203ac06f8131056a03bc0158e7b012602ac0b6870908be117420e8345115622a453d897d066a0dc468d8cf70d45037e160886108c2037a075c0b300ce00ec1608c0517f20ad445382111802107c06fc095015502660598067058201a400480070272037c04c8fe511e6229c0c4852505ea03ac5ff8c0502e62fe453784e30dfe08446008093093a03c404b819517fa111c230845f11d21d4440288f506ee0dd427f40eb81be0b0404c806710c21184075409980ce002405980df0132025c22e845b093a12841a2897d026204e408c803b056a171c15780ef180a007c459885b115600ac27c84eb04d63c52077c2b5041e301206fc0b300ce088c06f80f101d604c453d82230baa019c2f785f7027215cc2b8846108ba116c0978809068a242c431891107ee24344be80ef05d6149444685631a2e13ec0f88ff682633a5401d412f878a019c22e834512fa111c53d82230baa17dc1058403007604bc128885f11ce237c71a818905d61494348866509f20dbc78d412f80ce1174111820b0806099c1808e7f1c6a26e4119860e81e310d4211809681df0ad401d40df8582019c00480071fca037c475845b01d7024c04b40df8582019c2fb88fb05f2062411185ef11ea04e447984f908a203ac06f880481d717dc47d82230baa39e4370846108960f9404b88e911a614f404788f081bf0b04370822300ce17bc47a80df027223cc27c85f711f60be429285d500d2002424e847b032a23a42de84fb098e195c47b862711f1037e03485a90b5619e447c40b380ce00ec160806900120acc04c80b30272025c23080df0e9a211c07588610dc22322075c2c100760acc0598067027223cc04c809708c2117c47a845d08b60d1447580df01d21754004874d108e2014034815311220b7c46440e9900a088c4538861129e03bc1e583c909d21e2460d40df80ce0264059809708be00242b9857120863ee40bf81850bf6042c40682268167026401d82b300ce0b0403480091cf602ac0b6870908be1174495841f068a23ac47a88e9114e253c19988ef08de23c425d80df208602cc2ec88fa81bf00ec15982c100ce01a404c80091cf605b422e88e901561c24475841f068a24ac453894f066623bc23788f10976117c47a8461100a107400385711fca218429588cd01be03a42bf859b037a29547e683cf0b8103a6466803b058218ac43284fd117e0dc412c8be281bf23a447a857111ee165c2c088648167026401d82b30582410c0bf818511f603e406f40998126019a04bc0690ae205b421e84d309ba0d9a04ac5370169024e004902480cf00ec04982b3012a024c033803b056a171c6028cf9041e22b43708e79112a126401d819904ca315c12c88c4812b024c04b8a7b012a00ec15982b5180a102c68b40978fca019e049803b0566025c034809509e6024c033803b001215c473d809902da0ad46028d170816103c53d80ed06ca3a441c588991cf204c204bc069012a13cc04b89150126019c01d80090ae606642b8847b08fa39ec0b680b30ac6301467c820f115a088c73c8513010217e44358d1b038221ea059c009000e199432f891b1232402c316854b0496231204bc093056600ea04ac09300ce00ec003857303320efc04a80e9016a0f6c1ec8205112e0acc18840958ae6001c1e18067012a13c405a40958ae6001c1df80930ae215741ed846507b2118c1b28a7b012a088c28985f8812b02540cc8205012615cc2b885fd111603b42098926812b066410280930ae615c410585fd01da104c2ed89271139024e03382c1000e15cc0cc88ed012e0efc1e18093114e02cc07580b507b60f6404a81ba81d7025c074c0070ae6035627883c2816b01a4400409583d215c41b480070ae60efc0cc83db08ce0f642318095100d02ce0038199148a134c1f183db08ce08144028891012b025449340938ae6001c04b83c3077e0b044768067033215c411186e10ef2224404985f90166119452240938012001c16087531fca066429c83091fc239ec402827b14da024c49340b3858223c400480070ae6025c1e187531fca06240cc86e10ef2224411185d5007623ec075869105f2234c08b81030c82193465d8cab0fea07ac13481ec812f0b04476806700d2002400380b31fca02d427980cb12b214e447888fb012e03ac46981170206190449f4097816a01a427985390012001c16080b31fca23b401d85730ae2229c30185cb012e281a05ac009000e0b040598fe511da019c49780b50a7e03a4453809701aa1a22077c35d1869035603484d302da15cc0cc85710bfa05ec06a846508d221d44ea8989068a0d94474893d161103a629f8512816b019c49784d3058223cc4768009000e02cc7f2852f0ae615c447d80e905f2088c73c80eb0baa17e446980d90fe6) (ReplayFast.packedGroup 6 0x63c05a80df0452025c24780d5117d037e02180f081ab13640928754816b066469582111aad025e34a825721450256160804311e201f4469863d00ce179401d408b8582010c47888d30c7a019c01d8009023204542f2407d80ce0b0402188f1008200ec0048007033201f4051809f060609e445388052056042411488fb1fce1a4417b8275145a01b414a887500a623dc4b688bf007a047412b8b4c80fb010c03e80091e4609e203ec0430012010418089c104f2044c04a847c80d7001c05683010475019e07c8043008201a4003857300ce01ac04583bf1186119c0b680b5121e01f2045c043001203e403382c111e201040348007091e39ec7f3810101dd01ae2b9800708620352033c2c1008623c402080690012001c24e847d09e605140438fe50476040c18088d280870b0400480070086229c033853d0a6a15047f2823b063a0c04469806b01f203f44138e5b20b101ae16080670a6a23cc2ad857300d2001c196806b0962326c65e84e9196901ae16080670a7e23ec020808d0012001c2a08fe512d61c1c3f987050efa1c0c35987010eea14f402188a704760c7c2ae88ed00d6175c47a861b0b5218742bf830111a61a4417c81890a6a23cc28f803b04da09a4340865711f2127c475864708920eac27c88f7082e0f4c20d858f06de23a2035c2c10086229c033853d0a8208ec18088d30a7e23ec00480071fca0be429a88f30ab615cc034832d0a3e0104046803b01b233d43f9826b0e0e25aa033c2c10086229c02080690ae21a6c47d806702da01ac476808b08da11ac06188f510e2175c43a859b0d09022e160806b11da010c453869b11f6010404680690012001c46180a7100a05dc2c3810b0b5e089443a8fe711ea00f42eb84ff0afe1a12035c06900ce05b422382c10086229c34d88fb0d2201040468009000e123c0ca846108be116c49084f311d2201447a88eb1fca23cc0c7823509f20be4298808b104e01ac758898d098e1b3c47b86ff00da25ac0b9874d108e130407c81c911dd01ae47585730332018c035850504062242045c18f099200fc2ab86d905cd019e1608043114e00ec0048007033212e426984d1099e3f9c47b88e90522019c46984ab012e254449081f7100a01547f29017007e076407e86f501162ca204bc2c1000e00242698043114e12ac266804100d215cc4618a8308f608ec279831b00fa0efc7da854e80cf0b0402188a70602019a021c0410416010c0878075095609e2033c4d1099a02cc13a404384160104160806900ce209c269804300ea1504523816d0616025a03ac069000e02b44e0853d02d9010e1608067104e234c10580410076001c13581b3008621d408582a3107e0292033c2c111a6082c020803b00d2002408c80670222096c0bb8aed095605b403a809709e609b447980df042237942748d1e81bf08446eb40678582234c01d806704d609bc04cc6251b01025e16088fb04160104034807509e623cc67a85cb0bb223b422f88f480eb001c2b988170842119c05440678076010c3128cbc8087084477c803a80830b040048007012e010403a901501be3f9c7f280eb11a603f40218223114e1ffc10a820f1971010e04b82c1000e002406f8fe7008201d480a8fe501d6234c07e806700d20654474853d0132107c0b684d1025e229c73c8247008608bc594412f8582037c03a806900ce14f404c841f02da133447781950dee001c04b80091fce010480a8fe501d6234c07e88e900762734055826d0e1232c419988ea81d7010413c40df80ea1284020809900ce100c01d800701920acc06f813104d62b5c53d82770446386203ac0670126010404c809700ce00ec1608009000e18c40c68075015611e42708709047e0d140978fe711e23f9447580eb11d212fc295844f02a6327c6588bed152e083c27a824d026d054e04b82c1000e00247f3804100763b7c19a815317de336c2068cb282a70cd4227835106e61a9437581410a0e188c29584bf094a1e4c3c583170c020b5209bc5070f2504be00480970c62010407fc0c901e709e407440df80760acc06f40eb8012001c0758fe681d3213c4a3883080eb002404c806700d215c4705841d061e11e2020c09700ce002407f809900ce01a429e8041083a12b2020c09700ce14f40348075044a065425084030ae203a4230845f0082166c12286f516b22de442985b315ad01d6033853d012e0024079811103060c7c18e831b00d206540cc81d500aa118403a816d04ca21f2079c06700d206542508099012e100c074856708c2117c20e805501e60a5c73a831f145903ce02a82670ae2166c0208fbf0dea2d645bc885315ad03a6033853d00d208dc0b640c7806638f47134099812e0264079855d1f7204dc0338139012e03cc22e846100aa02640cc864f0082054c2ae8fb90076031c074812f094202420a9c2c116c22cdc28a8b56826f39e4004867320d904be0338099044603cc211845d08c2082c09c8097080600ec16080c701d209ac4698ad714f5026604c80f281ff1c6408940f380ce01a40048093093a1f9c21e40f180121272077c27911a503ae47880ff1fc902ce14a86328133019c04b8069001215742b3809901e602cc40984b7093903a602a82c10012001c064832b1fce23a401f8804816702642ae868881330264033845d08b60d1422f84610272)) (q (ReplayFast.packedGroup 6 0xf4020803b00d20024438883f006a044405d80c902c209ac0748845104a238c42f84cd059204d426188da8087019c03d823b063e0c74020808b007a03b404c803b03320acc15a85c70086075c68d81c100e9010e01e85c700ce01ec11d831d000e0104053806b01da026401d8009008621c441f811105fe02ec0648a7b0ab209ac0f78a568087010403480070ae216642cd8887008501ee020808b007a03b40338099007615cc183858702b20604421807505660ad42e380890a3607040df85590b9e346c59f8129058501d644188890bae21ea033c03d0082001c2b9857100ce01d405685fd010e03b404582a480eb100c03d803d008200ec0348009012601f453d80950272127423d84a1099a05b403a8427021e0bb407680970bb209444734097807a026401d825115ad025601e807b008201a424780ab0f9e1c241a2897d012a122c12a4095807a010421980ed00d2123c04c803b0012176404a8479095611dc064827904d6239a04ac04100d2023e245848e80f7019c01e804100d201ec047848f01561f3c3848903121a0d144be833309162472047c03d00f6019c020803b001204e424e847b099a01d4087825111c101f60208069001215cc4f682bf0952127203dc067007a010400385730ae202b42fe8917010e03b404588b480cf00f402080070ae615c4047809701920254056817700ce1a343014067807a02542b8807b000e01040548249015a025c064806900fa023c0b6806700123f0404f859d200a13540598f08813f00244948115025620fa04ac03d012e0324034804100fa023c0b6809f0956025204fc03d012e0324034804100fa023c0b6809f086612ac078409f808200f404b80c900fa023c033807b00d205b44b480690ae205b400481151e1224a41948295132a41fa03dc03d0082025c064806900fa023c03d409780d2010403e808f02da00f400485730ae2027c201809714f627b40fe813908f5027e04c803b04d603e401e8041000e02b43a483d5030203b418185dc812f026401d826b01f201a4020807d011e05b40048007012e128423e8e7b0f9e13cc04f82790a95027e02080f90246019c2b8843320fe09e42ce80e9013e0ab204bc099069600ec13580f900d2010403e808f02da019c01e8009000e15c404b858d037a059405680951cf61f3c37b827900b216744be88d50566179a04cc03d00760acc098409784d6031a04ac06902da00f40048e7b022603fa047c041000e021c04980ac810f010404380090a8211f2033c0410012019c0478541010e11f2047c04100fa01a40048a8480fb001c22f842880cf01040348009000e02b44438075091e1272021c82b02d900f60218041058200242b98571007a0bb40338603086601f4469810f093901f6160803d05da23ec02185710ae6019c3018041086604e44798523114e01a480f89ef02da12e417b85fb0baa00ec03e826d04d206cc72b88750fde1644359864880fb0b0401e82ed11f6010c2b8857300ce180c0208433027223cc29188a7013e201411489ef203e175404680690012150c31d8a8511ed019e01e8009060e01f407c8067030101f6160803d0082028c476809d100a11340468009000e01f47ef8f0912523f9c036887511ee08c4513407d858200f402080a311da027417688fb0086175404680690012001c469807d1186023c0b6900511d212ac478864d1f8e0bba047c2c1007a0bb447d82f30082028c476809d100a11340c7852d008615cc2b885f90d221754046800708d2119447483bf11d6051447984f90832023c26488f10216209a03ec03d0012019e2a0904e807b0b04004803d11f6019c492851280cf0b0401e88fb0012001c7f28043008200ec03488a7015a02944e08433087617ac0c8813920121a3447a84b911e6234c18e831f045614940338a0301fa2574269882680cf0b0446988a705ea010c2ea8041011a00ec0048007033205d438187050dc61cc410c8269036621d441f81d50ce23f9a01ec009000e0b04021804100d219ec033807d11a609e401e80ad138210ec0b6809511e2044c26f896c812b01a40218041087601ee255816c807b002400382c11fca0104046806700fa234c13c80f912d61c0c371870705f21a440c4804303320c043f4821b04ea28b4086832300da0a5443a8fe711ee22fc265811f045a3b0c01e8891108e201403d820080fb002400382c11fca0be4298867b00861754020808d007601a42b9857104de190431d896b11e223dc38384d10fe6228c0b6853501b1019e004800705823f9417c853100861754020808d0076395c3f9870712d603e413c88d304d60262021c04100760b04004804311e2019c03e80950d1223ec04b806b11a6045c32085e4812f0b0404a868911f6010c478809712da19040368f0911a5025e04a868900fa0b0447680410076025c0bb8a1f11f6172c2eb85af11e9025e04a8689058201f4476806719ca060418385ca812b010c004904f0582010c478807d012a234c020809711f61904033803b0012045c2f24097800e151c345830901590256020806b02f209e2045c0070d1e1a6c44f407d858201f44698095011601040348097091e037a04bc043001240d204ac2e505e640ac47d408b858201f447b808b104e010c47888d30c7a0a1c25e8041007601a40048095022e028c04f88a7100a) (ReplayFast.packedGroup 6 0xfe205ac4e11be102ce0698084815b12547a140ab86e2007484b40a989c229ca053c36b078a383a052c1f1049d028e2518f168143034c17e409f8a92014204ec1e91cd9026668180871a09025e7ac83b0801305b41c480088127024c6024095967e189459c4093810a2ea2048c373158101261b98048800f001c36a408f800e39a2045c0071f2d02260038eb6810f001c3e34085800e37f2005c007001502060e086ad1c0e1c6c0dc4055892a3dc47328a630f4d0146028805480fb001c7ec407b9a46189468340758c463ae2036ceff0e2d00260048366809f12cc027406b9a3e188c6824069800e394a033c01d0e95016675580cf060609d412e815b0355015e1b98f0a80ab29cc7048a330b420da2028c4af09521254531893502d9013e069804e801300241b2404f8e6637c2025c2170511010e0038ea0808312547048347078a0dac4e3403f83f2015201ec40b1c8100ee0f780171f41002625482be800f01a401d8041007a0264033820b000e100c0508043019209ac025800909422b5c53d82bf09a609e402a880311aa209401f807a8013010400380690012127404784788097026401d803d0086032413580670082001c0518403041601a41b581951c6a29ec15f84dd01e5010e0338041000e028c201820b013200f4034800900860dac0ca81170226099c26e8e35057e29ea021c04100ce001c0508403010e082c04c803d120e29ec02184a1084a06f40df805700f5010e0208067000e028c3f4400780ce00f42b8804b06ca29ec0038301009e0144021810d145a09d402c806d00f616741bc80808087019c0208043009e05e43f440518082001c021804f02f2099c01e857100960d9453d80670416026438e84a10fd1013e0338007060200f42b8804b06ca29ec043809904e61e7c036829900b2167403d8081037e208a003c099007a15c4025836514f6010c28f806704160104046803b000e15cc02780c904d6236404284a10a7e14d408388e70786237c17586650276131468b870708121fcc28b404f8086010400481790962045a025c043010e026401e80410076001c1b5804b038206fc040807b07360bfc4be8a7b009e099c13580c902f2096c02680a6809f026404380670416379c38d875d1e1611fc44a404b8086019c02080070332012c027879f147a05e4579404f8096019c11c805106d6010c043820b013200f4020808d0076096c064802f04d606d441287130f3201ac13f806d053a238c45e84cb04b201d403d812103a6013c372808110061ad4173858880eb01ac04c803b007a012c033823900a2010c12d80c904d6082c01781b50e361af41b58087008200d400887b9008e02bc120406b810e00f4025806704720144021825b0192026401d826b041600bc0da8713104a0dac0cc8e7503ae00d417f839b0b2a29ec4be88e31dba1c742a884bd0a99014615180508097010c04c803d0082023401d800910f601ac03a85d500fa215c175804b04ce09ac136852701921c1c08b87f30a7e3964444404b800e0104021807d014e02bc035804b06d6156c04380670416026401e8069001215c44398089019212d453d871d06ae128403d804d0225022607c827880fb026401e8041007605e4064827904d621ca03ac04300ce00f4076823b0b5e151c03a406b90f6010c0338099007a0104046803b063e0874180817d061203b4439885700ea09ac13682690a4e40bc381857f0b1e1acc3238884809721e40038573077e21ec021851f00ce00f4020808d00760abc15982b51a2e0eac44080cb028a14e411d88571112175426286b910cd010e0438099007a00ec03480070ae601ac0258081038221ec02182b3056a01f41df887909e6345c1d58880808702640358081010e070402580670082010c10e803d0ae20d9443b8a7b06e20de4355897d011201ea03ec06908c601f2044c9b90771021e2e3803c810300f401d82b3056a346a03dc03d00760acc710404b80d6019c0208043043a086c04c803d007600240cc81d7052e0a8c02587f1022a01ea025c069010205b403380410086086c035819903ae0a8c14b8a490416026401e803b0012133c1dc880f1fea25f4447804b0ab2032400c8a8e8103019c0208043043601ac0cc81d705460a5c52481bd043a082c04c803d0012001c23980c314f6029c02a8033062a1fc41b5871b09423d42035c0670082010c10e806900d605b4346808080d701ac0de80670082010c10e8099007a00ec004857101120d9453d80870b2228b40458085049609ac74480c901aa0452045c03d00ce082c04c857106ca29ec18a871b0ece00cc2b384a1077213341ac897d0956026401e8067041600ec064826b11b60cdc54740878ae615c404340898ae615c42c980878d1a17e2035c0690ae201ac03689930b3a01f63e7816c80d7019c0208043043a086c105803d00d2001c2b981990ae205a4035809d0e9201f40b6861104663f5c231836b12fa1adc2ac850512961a8203ec06700820874004857100fa167426884df04ea1fc203ec0091e124012035c0670082010c10e8069000e029c03e816d04ea01aa03ec46b046501ae0338099007a00ec03584d109be1fa403dc091019101ae2b8807a8087019c0208069000e15c4021823d0b5e20bc18d831d0602029c2368fc102da221c035807b8f9e1672035c0670132)))) (q (q (ReplayFast.packedGroup 6 0x7c02780d303e6277c5108cc50b4601a2027c6211996013c2bc80431b56031c5e5418f8c42363400f86211a0e085c5108e1b0042100c6d582ff16dd050e6b38d8f0056050c66684b301a6010c5e680c7149a36b430f8b708287007c68482171c360084510840316e20bfc6d6412392ca37744ab86250aea007c7268215103e00ac09840ff85661cfa07ac6251bb1035e00580b598f63952058ccdf0c4a330a040c081001e005457d4081962a00345c9406d979e005464440659b1a33ec6c58d5b04e227c202cc0f5051500fe373847c80231e1c5b1800f18ed002e4ad8081007e0044079806d01620194069800b0966007402c85e1003a000462b8a5318a902c616780d3001612cc00e80590c3101b601f806d016201962ba8cfb14b6035c6c780651fd502c6040803f096613f43c3406d810204c40cb406588060aa2008c081007e0044032806d01fe39840008997133100061078001056637e40f382670e520f043778165016a050a036c065096613f447f4011807e034c25980b10102398403680110246007c0098b428023063c1268d4300222dd20c7c01f002609345a641239a5e00445b1406d9e4e063a01fc95b007e048c773405599a6004c599403f80da0204091805503323b3401f81ab1b1e007403b8c84807f0e1c7a18ecf041e125c24483eb007e057c0578a3f06c606b420181bd0d4d06ae3108d0709d2083c393419980aa048c04080ad01fa18845e680191b1d03f66c68019179501560918081075203f45b8800f002632146c780d1092e271402a40fd80da0ea40cc80fd0246020431081a99b1a004c5b74199824602043108b6f001a2f2a0cbcb510026356a091c06d0102048c31281970c4602b46e3801d090601de0688076832f18940408623015a2f7c00c8dc681eb034424c8e5b04c61a6407a412380da02041d486250246065c07ec4f701f9065e0ca80130ae9048e09181958c462e22091c123001a003c2b68b9a8247048c5bb80191609048e006801317a103f604f80fc81e303c45ba8019160503c60068013179d01b6040806d1dde329c00f8011003632fc59581db189101b60408123026a03c40ca8d391a7a34ec207821700da3d1a0cac0f1003e00440ca8d8f015a2dc20cac01101e2065431080ad16dd065600f815281e318943118de501e239820c7cf6f1a4d048e04f8122831b13a4393418381a2002a091c123029b15d40944123824609e42bd8081003e053469e8d3b04e239841608a2302ce0adc4e9414d803e188c0cb41238102048c094801f0f35048e2ba857b0102007c13c8d2d1a560ad41378a231cc20b040b389d282171c6c39487bc81fb382424a812302ba3edc55e84751d060a82040c08112aa02044ab40fb835e417c0d840d79b1602d410b802b20421b243b681650e2a3bdc1e040818102035c09a8df109c200ac357877320423772079c0d309660194058c47d016200da040c081032a3b9a06bc57b0102060c2bd8081026a00ac03e809f009e1ab406b871b1af2334a06bc02b0d5a053438d8d7919c5020609a808101ae00ac0c640d781f2069409a40cf93063e4c0674081826a020406b802b013e03cc6c640d78aea027e2bd809e810304d404080fd066204d4015857b0baa0612040c135005615ec04085f5029a188c4918de2810302044aa810b010204d40c7856f0af237bc3cd8135005607046ee840f042e3f4407d89c913421c6c302818103d21dc406b418f8056013c773818d9bba085c0228db90d5e0632022c2710089042e040879b0af601f404081350216063c6d8410b8af6013c03e8621199a042c6d9418f831e26040568729145e3632040c957026a0664015808112c906660cc8579026d06967778a1f042e2a3a0ccc04f032b065409a41979956248c6ac419594723bba0c8c5610ab612a41c6418f9a762dbc6d881f1037e1c944c0418d881e1dcc3df88c7204106261f48342816315b42af8489070202c20c2c17f029a36320c1c04f1dcd035e06b85ce830336cc3108db082ff36d403e8db081af0f1406b417d945230420bdc6231d9905de1e5831282eb0b5c2844173889221b20b8c0190b85058e24a8a6282c30f5c1a4415f891220e20aec51914f9056e26a843682b314d42b4415787ba126a0aac01312010026254800882a718846c6414d83e6292a0a2c1391a7904ee61d8621187904e63118d58826f18943118dde826b3b34098c6250c463602097cbcd0c422f2a095cb710c422dba094cd8d024b18846c741239e5e3cfc25783ff1c1104863108d66808f070c1bf8f7b008e1fea08fc1b71c7e3d3a08ec9e912a6167c62883a082371ce44df409d8176253418e832312f602743f5411981a63302082c4a304e2046c08240098af212bc00441158d5e1dcc1e58f491f4a3c92089c5531e1d04460a686e8821f005c00d8b92821b083c0158e4b04a21cb2085ccaf1bd62602084c3c5020f3c7c13e41038c463232080cc8b163602b4643405786e6004435787d70ebe12847cc805681ff12cc27e40fd805603ce3518715195d03c62078a3081db102c015820f01da392c09d8e1c81df33f42158d0481db00ac10786ca81d70e3c0cb40e981a6010a06fc9330109011e2c48789008d03664d180171c0903565b6808716d5033e0158a3681970c845394021837e008464740c983e2260a063c01703de) (q (ReplayFast.packedGroup 6 0x29e24a8e09014e0d1a092cec71b49048e7638db6824330e40438c3c822b1a7c30485b8822718943118dd282131eec5e040c389d2030a080c2b7007503fe00f801717a1029635680a480af366c3108d98804f009c02b40fd872e298205ec0bd0fd5035e01880d681f313a418980f3878a03ca07ac9391b1903ce00282b71d8e17cc0a040f1802e006c5cd40ef9c8625ca075c3d10599039e1e88f5481af128c77e8f390db9033605d894c818707bc53b40b184c218d2056c4e91e921bc471440a9892a0424704409f86e216fa044c0d30111020e1f5839280fb0054634407980f2051203dc0151c8a1f5c25080a880f318943cd40758422379a032c3df1c1101567908729082901461f08e08809b0f4410781f51296078c2c288d080870944725400b800a02ec0ff8941088a020c1fa80e6800f00648194001800e034c25980010016010c216865306c6056c23c4043800e034c2598f710086002e0058001000e12cc069804c8017001c2598001085a2a040058652809b37c423c849d1f760d8c0bc82d30782049c026807904e9010e00380d3096637c423c81591f7500de3118bb08053006400a8c768013100406188c2800f00040038579005200240218ccb1aca368c017805108723c3c1c28ec1095e36340d480370faa36c2028c043001236e400380291b46332c6b28db50a9201440d485551a0d01466da82111b720bfc2018feb1a0d010e0048ee1000e00a40a98007001205ec0008043070a3b047878439095e00dc2e8836b024a00bc3108db316e20f244c54043800e00a40a98ddd0002001c004817b0a920494017827104223d1c79a871b03d21dc4021862102f608447a3871b000e00242a4812513b22dc2021c2ff080618841d683c5079611145e64009800e00a4000834b008610e42e88f0f070a3b041b584af0262188c004811319a601545998025006e1f3467140098c46001c01480f50002001c02183851d823c3c25780090c4604c40178439006e15e42ba80510c4a1abc3ec8de280a303c42498786806f114c28982d0805300040c88579085a35ec7b582ff095e29c2003c0511dce0144014842b0af6175401b8ecd005e01946d18d8d000206140bf800701f90196014842b02a600a40288ecd04e200bc01b857b000201f43108dad1b1e36cc03281f314962dc400c8e17179900de0008f0f095e12a42e8843913e60e1c0af816d07e20334002803680a300a42bd807d0262027c13c80011dde0b04215826b0c4618942ba8e61026e37646f1806505660f245c48a1b1c2e0fea022c3c9062500fe00c8114805300fc00080ad00a200a40588f5d06be0d847048a731d0613cc0c7853b07e6272a01fc0431dce37740228043005201d46838d8d1b4636e433685550e52007c00e8771007e320a03ac2111e8e1c5c6fa807502a608447a387171bea1c6c3b881e700f63ae4017866d0d5a0074642407b8002034472d808509c23d242ac407592fa37a201fc00101a2396c042803f09c23d245d5406593b6276438d40459d9a010e7778a1f0c4604c41bd8d74805300a42b7800100c210b439e850d077e13c4461846712e212a42458363071e136c0668fc905b100fe00080d1010a0162014c00100c210b46bd84af125a13bc24883bd0a322af2010cf9d079900064ad80d701e60002005c36309e203aa000ce6101ae00a406980430002002c6b28db901fa00ac1078a0a801718840008029029a048406b800b01a6010c5e68019085636dc01587a0800300a406b84b3058210ac111802106960acc3118131041e1a74507826707820bb45098529094e1d1c3f9800105f500a60108990800300042064021804201ec01080450052035c215800b007e03440328db51aca320c034c01d0f41019601480f900d200740d2806480d331cc4918c98807f008402280d7085600fc6da8d651b720adc723804301f900fe01480d7085600fc356871b00ca18944fa8de480cb03fc6be403f82ce03e413c82c101ae0064032826b007e0acc80a89d280cb010c5dd40459ada36344918dc68043035c215800b0696019402280d103e601a43118cf301de00846294069805201a400e801900ea27743d18b9280eb09bc03a87a30ab21a745c84075849a31c2022c34b01ae10ac03280750202188c679804501dd040600c8043024501d601480d7085601d4034c6ad0e36188c6578d6300d2359a03ac16700ea035c21580650032040402186211799040607c8279058209bc01fc2b3007e274a03ac0d7085603e480a84a100ca09e4021810100e9048e5d18ba512462ea2080c02902ce040400c89d1142e27e43948d630286359a080c2c10ab2297c4e94065929e03e413c8223058201944be82ed202a284c5048641141d0196111862300c9013e5ce8da480430074022400b92b6013c07980210016353400581970043013c01080f3827a0f7c1ee8549031d008600580211b46002c07a4021809e027c09a804f001603cc01040b180a212547b88163095212bc1b0816d03120a82010c0b106620d2c2b68123008a008400d8100832f188c699418f892a3d741c182a082a718843118da482870adc51241238c463682063cd4500322eca034c2b70e7d013e005804f085601a46d18069009e10ac0058c1880d3013c312842b00162e72027cddd12b6048c3cd812301ae050c766818f02a6) (ReplayFast.packedGroup 6 0x256a048c0b30199011601e8035002a007401980cf0d5a042c02280b301a6063c525808718490116019801d00061aec356810b008a16a406e808701aa06f40488cc8808b007401986a90dda1ab408587290d5e1d7c3b980a9008a0dcc7688db301f20262022cb7101aa011459c40a9806600745258b6b198e028c6d8403d807a00d4198801500b2025c00e8033019e1abc35686a9184630ac53a8a790ebe1ca408586ed06e2027c055833b0ba62fec0b980f2807b00d400a801d0066018c02c80cf0d5e1ab4001875f0f561c6c35d803d12820374130825f1ef202a46118047160d02a618f807a807b00cc00186bb0d5a1c6c35787ab0ebe00f41b980471da2369a01ecb6b01ee2da201ac015006a02a405685f103fe363c0e7805919f625f4274803d0166058a056cb6300b200440678c1d016632fc0518d8c8153005427b8083039e382424a8055078a05741a380b101fa18bc1b581cb0b1627ec7f187d10b4e01b45838f13015100d601a80ad1b0e00cc00a8059019e000c60e86bb016632fc4f5809716c502b601a8d8f002a01640088cfb12fa13a401e80978016025a01eca5b007a307204bc0b30239014e20587690ee6025c3e24035802a008627b8e09092a0fc40ae83470c5e18d40b68f80802b00540898056802b02d40038059002a00a40108053004200d41e581531bb9014e01987a1179100860108035002a0164014812f010e0f2c019908913621dcc68081771b5900d600a8189177d0086003801500a600cc0108d890cea05044d88da71b661a840568098804300547c2805300b200a4006803521121dcc1d780330d5a1ca43da82c50041014e0068059005200cc5e38bbf1f0a2f1c5258f5501a60dc40298bc4802b00540ac80071b21056601980071786125467f834702ea369200ac00702b200540cb82fd1c12034c1e28d9b19fa057c4f2419782b2005401986af01531dcc3b480a882b32f0417e8e09092a26945d283c5068e2f340ac836b179607a478c8edc832307347bb4169802a3e7a0abc62517ad02fe5e08d97183e0504044815e811f38c4244815707c2123c27289ad017e1bf202dc05d12e9002e005808480ab016c2f88ea701a6023a010c1f5130600cc8448021000601547d087b50d7e08343ef85b700e63bcc16b82e705721d14368416383a2033402941458ed23cca096c033005e336a095c0331f59049e32e89aa822f00543d840a384e2028a060c267022d022e2d2808a817b0074067407b80ba07ec05e816880db087421d86870bfd00a60148b93003a2efa003c0010c4618945ef80070c4a188c02c81430066120c69183051eba0dac03d40258c46049a003c62300b2001c01280c1025a01b2012c6250c462f7c089810d006618943118c431b8e04ac0bc899f004a377a095c10d006618940218c41011201ac1298ce6800f188c02c8007025601b402c812d803a2e62095c0590183006403640078c4a188c003812b17be003401986a50d82188c02c80c11b8632246de83cd1a150306086895700661a94360862300b205141b58371018204b46ed8c951baa0f3468c412d83a21fdc2f8412b8c4601646e58dc9191a34445ea81f505660f3473781e4800f0034312862302262f7c2ba80430066189431180070be2021c0f480ef1a3d001e844875f1bb2001c6ef40f787923bd2003c371000d020607b81d10be23e0c1cd8f4d040e18ac121405383a217c47c1844100a63b9414f812c804b0f144d8400d825600340128b6300022d940198059010205ec3d08b6c804b0034095862500b2058c5bb8b23160a000400a817b00862e1a006c001001a0164040812b02520094356810b02f6365c6db8c81179212541a3813d02eb0dac0ba400d80020644312802500b205ec0068059092a0d1c1b587a1032d0036007800d1735065e3128c971ba22f74035817f856601ea0bdc17b0b4a032a0bdc49505fa38241a380d308c605fc771817a82ff382424a834708c6021c0bf819582da0e920c8c12b0ae9063e0678c26830b0adc0c241899b1e25f467d818589d21caa0bfc3ef093505ee84083fd1f9e29ca0bcc5a50aee1f420bac2b700f505b62ad84cf09e629ca0b3c21100a9058e312800116f904ae095814302c3000402b41438002044a095c1430255010e01986ad0e36010a095c12b00eb18940ca40438422010c03a4143828604bc312862317bd051601986ad02c61cec0b38d2504d616ec4c2816d137d050e02c878702860b341e580b4828705d41b98033028a004c3eb82cd0ebe100c25083c507a20cf423f8479000a0efc0a1816082eb18941b98033028a004c3eb82cd0ebe100c25083c507a20cf423f8479000a0efc0a185a30b4a37820b6c1e91dd1059e01981450fae1d7c250833d08fe349423c84750566293c4da416387961abc3eb87730ebe12847a4833909c23e520b0c5a30b4a36ba03bc2b70505016603b8058818b017c1ed80c480a706b42208ee500a5004e009896e82bf00cc0178cc082b707740d64159856e13a470940e78032039a0a9c033034e042a023c013008d053638d8f5e828b00648444143804a004c3d0414180321e8209ec10b1a0904de110897a81ff1a4c0ba40c781fe031a098c4151ca216e2065c065092a032c0b0815712e240e416c40a7881600b405341278002374a04fc75f0ed2027a03ec07d1765))) (q (q (ReplayFast.packedGroup 6 0x1ca43b986eb005607c401180351b4a2c7c610403581f203b461540238ee6027c0118029207a3bec250847d09c20ec405a402b93063b1c6154029810e37ba011cd9f00a6309200ac00d000a004c00f805d002a021406980d1000600a405d8023005607a43f5831b064a04da015c033003e021406980d1000600a401186ad1f421ca47128d05056e36da001c01f21121da40014029806600a401a8a3b03e20602014c09516da01dc5b84015802a398402e801f00661abc35686a50ed21dcc38787290dd602140698003005202ec01581e9088a016c3f583c505b60b8c6498f24805701740d181bd0139000e00f8033000606fc02489311f9618fc641402996ce03e45b8400d80260014097800d00661eec06c8211005200ac6d64035812a25245b8402b811636da014c03302022842006c00d01a2007c019812f03de00fc6d289491a4900860a88484801b007c01985e11cc21ab4394812f03de0034092401d94b22dc47f98b38802b01740c14011800e01e2006c1ef079605a2002c129000e001403c80110056083c00a801d1b2200346ca81930211007600a801d0021003600a800700f200442b6800d18f100766cd820f007a0bf200ac011000a0054032820f0056001c03c87bb019601442d282c10ab20b1c10282231401005600880a71ca90046002895a801b006c0644005800e00a4002800d1b1a360c4cd801513c10036069815f01a21254704834706d600340658065011e004c1da82c7021e29cc7d086af0942051453d400d9c121254069815f01a23984010801d001a0042010c34706d60f140af8021006a006c2f0403582be00143578773016a3b9c1898db9002a366a010c00718b634ec6988d3313c6383c25182710146100c38e893716850076730849501a6057c068801d004205ec7a68def0c4203645e6402985fa04a2010cda31b72320c0618bca803b001c62d8d31175634cc0c28d3c802b00cc13887b1029a035a009c0070f3500465e48bc300822f02006c00700f2057c01d87bb056e26ca004c0f100f9001e0008007002a00440064007802a003402b8009002605e46ee800712b600740748ee6803b01640c380bd1905005600380b300b2004c004800d0f46073c0b1812b000e02cc02c80130f4600240e781630f0e1e84009800902f23772006c013000e01442ba80090026001c028802902f2360c6c582111b1a003460e81870826042c65f89e10ece1b341ad809b01ea12840b280c10291003602c8013000e014463b8009039e1e8c0598163197e04145b14009802a0034004801180b2004200ac01500110046241801d00210056009800700a215d2008c10d12ad003600080090026001c02c800d000e02cc009805100b218942418575143e04b40344009801237ba006c0b300460082004c0010012005402c8099025200742f040098026001c0088191002a016401480b3012206f401180090019008e2d2843301bd004602c8013000e008400a802900b200443d08ddc804302cc02f87a30c6e04cc219899f09e213bc4b8848b05b2194407d826100f6230c18f807f02b50056003805100250036009800700a206443d1805918fe320463c802918ee0dc4025811f17c206f404840098012007400980070f461e8400e8daf1b6e365c03583710d5e25247aa87ab0fd900266c78d8b14d633ea003c001000e0054004800d0026168c3e88029004615f42f881e9004200740234029802600cc015815f0112307a011c0210026022c00e8099133e0f147aa8def06e2015a010c0090026016403280291b062efc01987a11b1600cc67d8f210e52004c6c7897d163e1cac50a8c1c80130004003802300420cc402c8c79006600a400480450f423202004c01300420cc4011800d00b231fc5c9803518fa00240268be0806b008c02c800718fe2e4c63e80351901008600680590046001c63b80810041008e0038001004501160458012806b0f4430340238046004c0bc800d0be207a402c8045005200d40238033005602fa023c6a50d5a37d4085812302790116040800c8047004c0068021004600d402c8029019e02fc02c8021005200cc84486ad0ebe042c6d78da9133a2f2201acd831b122efc6c5803302cd008e02c8013001a008401480990013018409984330112267c27884ef001100860c88e09092a0112009c0130042016424140218026005602c8c8300b226ba009c001016a004c08980348027004c0118035002a033c4ab4015803a15d2009c013002a0154010404582ba41743174023802a004c02c800b817601740c880910016074404b8e09092a057405890130fd5004e01a8015008a011c2ba801300ea00741b987630afe0554789875f1da218940908c408027011c2ba8075016601643128623006600741b987d70942004c202840700ba0b3403383c5078e11fc2408475106a02bc0118a9f15361e4a023c1cf09ee382424a808301fa0f140ae8347016218bc1b581cb0b1627ec7f187d10b4e01b44ab4045806600d400a804500c602cc054801d008e033c40540a992ce003c31280cf1861018e01980a900ea011e00e80630c463c4c00186a30c4a1d7c3d586bb0e2a011c6ef40a992ce003c01980030d7618946e089eb19a90116704849507e20fac0ca8346807b04640c68cfc806b015c00a8035007a011402c81cf03a2024400e8099819e) (ReplayFast.packedGroup 5 0x1ad44bb82cd016d004600c802f005607d41e880eb00460cfc4ff875b0ebe1b043ce8f7300e616e411a845909ce25dc00887e2804700d401580eb07a207d4017801908fe007401184e1094200ec4a589a7067605c411587590eb637dc360879d06b20d547b985b9005a113405b878f09cd00ee07583d103ea00641b7836d06e200ec3da87cb0b7216dc2da8501007a1b0c36286db0dda1ca420a89ab04560ac415586e90cde051c0b487db0fc21f7409f8a51005a00c437f86b30dc625ac01f8643051a38bc072403f85020a14072403d9c560444039403b83ea1b1c3588f731c5601cc20a8229029e12144bb81df0f0900ae01a8013001600aa01ac019001604d40038033000a03bc0fa81ef1aa500be00c82b7005e07d41e889ab0e461ca43908e390d8a1d743d6806f00e201cc715899d0d3e0cec19f85b50b6e115c281836f046a12143c287830efe1b643e1879105ce182c208816b005a085404d402f801618940c040118d6a02da005c01100160582008c1430017003c09a8005001604d40048623010e18946ef8dc70066007c008400b943e04d400380790016007c02140118d5e0042015ca5d1ac100a63128dc48023004404f40278022024a012c0110109008e0088478803b004423d401b803226ea00ac10d0009004609a800501a2000400a80110205005609a8007002203445f38135139e09ac00a801b003a26fc39a87370e2a37d4713819d12e5007613581a1033e25cc6f58f7e8037273c135802f130a046c0cd85ba802b11c4008c135139e09ac017800f0036096408d8e60801f004409a400b8aea002609a80050c4a0284004856d18ea002c5b0800f000235c465e8031092a0d1c1b586af0ed2052c6c0400b801215b463a8cbd000235c40188495068e359c1b58cf9001605fc5de40138c460012004c0010012366c01280098012013c009856d1c120f1400a801b06fa321200ac033092a1a8c3578df70ee6041a004c49500a2032c004876904fa0ed47044013800e34f40038138801300cc003856d00121aba005c347073238241e282fd01a623042b68e31064e19a4009800b0ee60eb41d780e1080613840be84750a8210fa009c0010025002e1b58001197a31d401886af1fc6006c0be800b1a59004e3118d6e800707c40778002801b1894002c0010007015c00a800500260034011801f00661ab4013871b0e520344001801d005607a40f880c512b6083c7248fdd0051009e0028013001a0054011801f00661ab484480270e52027c00e802b03d207c4062895b1c9200a63508fc90df600a4822402b9306256a011ce61002a00340028013003e00cc35690890d4a)) (q (ReplayFast.packedGroup 4 0x8c00d89a700e60db41b886c50e521ecc20a89ab0b7216dc16585010456007430587c10fba1974337401d8e5207d471281348037008c23f83d1002200640c585030036045409885b90f5e1ecc3da879d0f6e1b143ae86b11ee6267419d89ab04520dbc1b682c905d2008407180db022e17344bf86ad211202dc1a783510d9e1b4c36b86b50dfe1cbc3a186b30e3e05bc10c81c7003a138401585df0d22198c18c8797057219fc1288645052500ae34b85d90e821e5a00dc50303ea0f4400c802b0a3a139c24087e3059a1ad400d833b02e2039c3ad802d0d820b9c7b9401b89ce1f8c3e186b50fb61e3437f83d1059a07d400c836d06e203fc017801b1ee61b0436286bf0d4a1ca43d9876b005a00c41a78351135616dc3e482e9017213b40b785d90e9d00be0fa802f0e521c844bf87ad05ce16da017c1f5082a08a401c80b70d5a3cf43d990530b6d00ae0fa83d1003200bc7b9802b0b6e1ed43588126805f1b14394812680570b5c349850303160f4400c823508b200ac34f833b06de19744d587230e5237d435887b70042045c352897f069e0d4405b888d0d9e1ad432d86550dfe1e5c2f18533042605ba010c503004100ae3ad8df5024d008e0fa83d100320cfc4ff875b0ebe1b046fa879d1ee601cc4d585b9046a116432e84e70fc6) (ReplayFast.packedGroup 3 0x26a000c007800d03e2002400080131306007c6e340018002256a001c001001604ec0048135001e002c0028015003e00a2000c135004a0004002801702ae002400b8011003604d40038025011a0004019800d018e000c01340178032002400b4019802204d400280010032044a00bc011003604d40008017000a189400e8dba803704d40028625026a00140038025006e002409a80050022001c00d80191385006e09a800700023522008c011026a0014012800b0a2100460048135001600040068dc51b9a004400d401d8066029200dc00b1a3900661e8801903ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26352 : (runProg 6 (evenMask 217) (s26352,get4 s26352 0) p26352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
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
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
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
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 60] [63] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h57 h66 h67 h77 h83 h85 h89 h105 h114 h122 h123 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s26352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1142 u85 85),Z5420,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1976,(R Z7078 u77 77),Z1976,Z1976⟩,Z2838⟩,⟨⟨Z293,Z4294,Z293,Z293⟩,⟨(R u32 Z1414 32),(R Z6166 u125 125),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2151,(R Z7244 u89 89),Z2151,Z2151⟩,Z3234⟩,⟨⟨Z522,Z4570,Z522,Z522⟩,⟨(R u96 Z1603 96),Z6726,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R (R Z7438 u77 77) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3462⟩,⟨⟨(R Z773 u77 77),Z5071,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1845,Z6870,Z1845,Z1845⟩,⟨Z2645,(R (R (R Z7632 u83 83) u123 123) u125 125),Z2645,Z2645⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4066,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1196 u83 83) u85 85),Z5727,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2007,(R Z7120 u89 89),Z2007,Z2007⟩,(R u57 (R u49 Z2904 49) 57)⟩,⟨⟨Z336,Z4362,Z336,Z336⟩,⟨(R u96 Z1452 96),(R Z6294 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,(R (R Z7305 u77 77) u123 123),Z2189,Z2189⟩,Z3317⟩,⟨⟨Z591,Z4682,Z591,Z591⟩,⟨(R u96 Z1646 96),(R Z6762 u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),(R (R Z7485 u77 77) u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3517⟩,⟨⟨Z900,Z5143,Z900,Z900⟩,⟨Z1865,(R Z6932 u77 77),Z1865,Z1865⟩,⟨(R u113 Z2708 113),(R Z7708 u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3762⟩⟩,⟨⟨⟨Z160,Z4134,Z160,Z160⟩,⟨(R u96 Z1241 96),Z5994,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2027,(R Z7169 u125 125),Z2027,Z2027⟩,Z3018⟩,⟨⟨Z385,Z4430,Z385,Z385⟩,⟨(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),(R (R Z6407 u83 83) u89 89),(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2253 48),(R Z7344 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3375⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4778,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1749,(R Z6793 u83 83),Z1749,Z1749⟩,⟨(R u112 Z2434 112),Z7526,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3583⟩,⟨⟨Z993,Z5211,Z993,Z993⟩,⟨(R Z1922 u97 97),(R Z6983 u89 89),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2769,(R Z7758 u125 125),Z2769,Z2769⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4210,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u122 Z1351 122),Z6066,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2065 112),Z7209,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z3117 57)⟩,⟨⟨Z477,Z4498,Z477,Z477⟩,⟨(R u96 Z1560 96),Z6578,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,(R Z7386 u123 123),Z2295,Z2295⟩,Z3433⟩,⟨⟨(R Z721 u77 77),Z4996,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1799,(R (R Z6817 u83 83) u125 125),Z1799,Z1799⟩,⟨(R u112 Z2477 112),(R (R Z7583 u83 83) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3642⟩,⟨⟨(R u21 Z1044 21),Z5263,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1957,(R Z7042 u89 89),Z1957,Z1957⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7845 u125 125),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1146 u85 85),Z5521,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1989,Z7089,Z1989,Z1989⟩,Z2864⟩,⟨⟨(R Z298 u66 66),Z4310,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1424 32),(R Z6184 u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2164 105),(R Z7255 u123 123),(R u105 Z2164 105),(R u105 Z2164 105)⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z544,Z4586,Z544,Z544⟩,⟨(R u96 Z1607 96),Z6742,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7443 u77 77) u89 89) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3467⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5091,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1850,(R (R Z6883 u123 123) u125 125),Z1850,Z1850⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7692 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4082,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1209 32),Z5745,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,(R (R Z7126 u89 89) u123 123),Z2014,Z2014⟩,(R u122 Z2985 122)⟩,⟨⟨(R Z349 u67 67),Z4382,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1466,(R Z6326 u77 77),Z1466,Z1466⟩,⟨(R u105 Z2217 105),Z7312,(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3323⟩,⟨⟨Z600,Z4710,Z600,Z600⟩,⟨(R u96 Z1652 96),(R Z6766 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),(R Z7497 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3524⟩,⟨⟨Z920,Z5147,Z920,Z920⟩,⟨Z1871,(R (R Z6945 u77 77) u125 125),Z1871,Z1871⟩,⟨Z2734,(R Z7719 u89 89),Z2734,Z2734⟩,Z3794⟩⟩,⟨⟨⟨Z165,Z4150,Z165,Z165⟩,⟨(R u96 Z1247 96),(R Z6022 u123 123),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),(R Z7177 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3075 u58 58)⟩,⟨⟨Z403,Z4446,Z403,Z403⟩,⟨(R u32 Z1522 32),(R Z6434 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),(R Z7349 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3384⟩,⟨⟨Z677,Z4854,Z677,Z677⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6800,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2456 48),(R Z7538 u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3614⟩,⟨⟨Z1027,Z5230,Z1027,Z1027⟩,⟨Z1930,(R Z6988 u89 89),Z1930,Z1930⟩,⟨Z2776,(R Z7774 u123 123),Z2776,Z2776⟩,Z3854⟩⟩,⟨⟨⟨Z262,Z4234,Z262,Z262⟩,⟨Z1362,Z6102,Z1362,Z1362⟩,⟨(R u112 Z2073 112),(R Z7214 u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3158⟩,⟨⟨Z498,Z4514,Z498,Z498⟩,⟨(R u32 Z1574 32),(R Z6626 u125 125),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,(R (R Z7397 u123 123) u125 125),Z2315,Z2315⟩,Z3439⟩,⟨⟨Z737,Z5059,Z737,Z737⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6833 u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2483 112),(R Z7591 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3651⟩,⟨⟨Z1095,Z5267,Z1095,Z1095⟩,⟨Z1962,(R Z7055 u83 83),Z1962,Z1962⟩,Z2820,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1161 21),Z5537,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1994,(R (R Z7096 u83 83) u89 89),Z1994,Z1994⟩,Z2872⟩,⟨⟨Z308,Z4326,Z308,Z308⟩,⟨(R u32 Z1432 32),(R Z6226 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z7268,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z559 u67 67),Z4618,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1632 32),Z6750,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2378 112),(R (R Z7459 u77 77) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3496⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5116,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1854,(R Z6904 u83 83),Z1854,Z1854⟩,⟨Z2672,(R Z7697 u89 89),Z2672,Z2672⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4098,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1218 32),Z5954,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,(R Z7136 u125 125),Z2018,Z2018⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩,⟨⟨Z354,Z4398,Z354,Z354⟩,⟨(R u21 Z1480 21),(R Z6350 u83 83),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u105 Z2228 105),(R Z7322 u83 83),(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3328⟩,⟨⟨Z616,Z4745,Z616,Z616⟩,⟨Z1712,Z6773,Z1712,Z1712⟩,⟨(R u48 Z2411 48),(R Z7513 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3540⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5167,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6957 u123 123),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2754,(R (R Z7725 u89 89) u123 123),Z2754,Z2754⟩,Z3813⟩⟩,⟨⟨⟨Z187,Z4166,Z187,Z187⟩,⟨(R u57 Z1267 57),Z6035,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u48 Z2044 48),(R Z7187 u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u122 Z3094 122)⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4466,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨(R u32 Z1532 32),(R (R Z6526 u89 89) u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z7354,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3393⟩,⟨⟨Z694,Z4915,Z694,Z694⟩,⟨Z1774,(R (R Z6807 u83 83) u89 89),Z1774,Z1774⟩,⟨(R u48 Z2466 48),(R Z7555 u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3618⟩,⟨⟨Z1031,Z5242,Z1031,Z1031⟩,⟨Z1943,(R Z7000 u125 125),Z1943,Z1943⟩,⟨(R Z2785 u114 114),(R Z7793 u125 125),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3861⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4262,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1380,Z6114,Z1380,Z1380⟩,⟨(R u105 Z2113 105),(R Z7222 u83 83),(R u105 Z2113 105),(R u105 Z2113 105)⟩,Z3182⟩,⟨⟨(R Z507 u66 66),Z4530,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1578 32),(R (R Z6710 u123 123) u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u105 Z2332 105),(R (R Z7410 u77 77) u125 125),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3449⟩,⟨⟨Z747,Z5063,Z747,Z747⟩,⟨Z1821,(R (R Z6838 u89 89) u125 125),Z1821,Z1821⟩,⟨(R u113 Z2514 113),(R (R Z7604 u83 83) u125 125),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3668⟩,⟨⟨(R u21 Z1102 21),Z5287,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1968,Z7060,Z1968,Z1968⟩,Z2827,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4050,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1173,Z5603,Z1173,Z1173⟩,⟨Z2001,(R (R Z7105 u83 83) u123 123),Z2001,Z2001⟩,Z2888⟩,⟨⟨(R Z323 u5 5),Z4342,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1445 96),(R Z6286 u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 (R u105 Z2172 105) 122),(R (R Z7292 u123 123) u125 125),(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z565,Z4642,Z565,Z565⟩,⟨(R u32 Z1642 32),Z6755,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),(R (R Z7477 u77 77) u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5138,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,(R Z6915 u123 123),Z1859,Z1859⟩,⟨(R Z2676 u114 114),(R (R Z7703 u89 89) u123 123),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3758⟩⟩,⟨⟨⟨Z148,Z4118,Z148,Z148⟩,⟨(R u96 Z1232 96),(R Z5970 u77 77),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2022,(R Z7162 u125 125),Z2022,Z2022⟩,Z3005⟩,⟨⟨Z379,Z4414,Z379,Z379⟩,⟨Z1489,Z6386,Z1489,Z1489⟩,⟨Z2242,(R Z7328 u83 83),Z2242,Z2242⟩,Z3339⟩,⟨⟨Z628,Z4768,Z628,Z628⟩,⟨(R Z1734 u33 33),(R (R Z6782 u77 77) u89 89),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2430 112),(R Z7518 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3559⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5185,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1911,(R Z6966 u83 83),Z1911,Z1911⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z7732 u89 89) u123 123) u125 125),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4194,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1315,(R Z6050 u83 83),Z1315,Z1315⟩,⟨(R u48 Z2050 48),(R Z7202 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3109⟩,⟨⟨Z471,Z4482,Z471,Z471⟩,⟨(R u96 Z1556 96),Z6538,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),(R Z7368 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3399⟩,⟨⟨Z715,Z4929,Z715,Z715⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6812 u83 83),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z7566 u123 123) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3633⟩,⟨⟨(R Z1038 u83 83),Z5258,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1953,(R Z7029 u123 123),Z1953,Z1953⟩,⟨Z2796,(R (R Z7817 u123 123) u125 125),Z2796,Z2796⟩,Z3868⟩⟩,⟨⟨⟨Z283,Z4278,Z283,Z283⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R Z6127 u89 89),(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R Z7239 u89 89),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,(R Z3208 u125 125)⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨(R u32 Z1582 32),(R Z6718 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z7422 u77 77) u83 83) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3455⟩,⟨⟨Z768,Z5067,Z768,Z768⟩,⟨Z1828,Z6850,Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R (R Z7621 u83 83) u123 123),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩,⟨⟨Z1121,Z5304,Z1121,Z1121⟩,⟨Z1972,(R (R Z7069 u77 77) u83 83),Z1972,Z1972⟩,Z2834,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4002,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1143 u85 85),Z5432,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1977,(R (R Z7080 u77 77) u123 123),Z1977,Z1977⟩,Z2839⟩,⟨⟨(R Z294 u66 66),Z4298,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1418 32),Z6170,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2154,(R (R Z7246 u89 89) u123 123),Z2154,Z2154⟩,Z3235⟩,⟨⟨Z531,Z4574,Z531,Z531⟩,⟨(R u96 Z1604 96),(R Z6729 u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),(R (R Z7439 u77 77) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3463⟩,⟨⟨(R Z774 u77 77),Z5072,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1846,(R Z6872 u123 123),Z1846,Z1846⟩,⟨Z2646,(R Z7688 u89 89),Z2646,Z2646⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4070,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1197 u83 83) u85 85),Z5733,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2009,(R Z7122 u89 89),Z2009,Z2009⟩,(R u57 (R u49 Z2908 49) 57)⟩,⟨⟨Z346,Z4366,Z346,Z346⟩,⟨(R u96 Z1456 96),(R (R Z6298 u77 77) u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2209,(R (R Z7306 u77 77) u125 125),Z2209,Z2209⟩,Z3319⟩,⟨⟨Z593,Z4690,Z593,Z593⟩,⟨(R u96 Z1648 96),(R Z6763 u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7488 u77 77) u123 123) u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3519⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5144,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1866,(R (R Z6933 u77 77) u83 83),Z1866,Z1866⟩,⟨(R u113 Z2713 113),(R (R Z7710 u89 89) u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩⟩,⟨⟨⟨Z161,Z4138,Z161,Z161⟩,⟨(R u96 Z1242 96),Z5998,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2028,(R (R Z7172 u123 123) u125 125),Z2028,Z2028⟩,(R Z3024 u51 51)⟩,⟨⟨Z386,Z4434,Z386,Z386⟩,⟨(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),(R Z6414 u83 83),(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2254 48),(R Z7345 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3376⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4779,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6795 u89 89),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2435 112),(R Z7529 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3589⟩,⟨⟨Z999,Z5217,Z999,Z999⟩,⟨(R Z1923 u97 97),(R Z6984 u89 89),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2770,(R Z7761 u123 123),Z2770,Z2770⟩,Z3829⟩⟩,⟨⟨⟨Z247,Z4218,Z247,Z247⟩,⟨(R u122 Z1353 122),Z6078,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2067 112),Z7210,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z3118 57)⟩,⟨⟨Z478,Z4502,Z478,Z478⟩,⟨(R u96 Z1561 96),(R Z6594 u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2303,(R Z7390 u123 123),Z2303,Z2303⟩,Z3434⟩,⟨⟨Z723,Z5007,Z723,Z723⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6829 u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2478 112),(R (R Z7584 u83 83) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3644⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5264,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1958,Z7044,Z1958,Z1958⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7848 u123 123) u125 125),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4018,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1148,Z5524,Z1148,Z1148⟩,⟨Z1990,Z7090,Z1990,Z1990⟩,Z2865⟩,⟨⟨(R Z299 u66 66),Z4314,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1425 32),(R Z6190 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 (R u105 Z2165 105) 122),Z7257,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z545,Z4602,Z545,Z545⟩,⟨(R u96 Z1608 96),(R Z6746 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),(R (R Z7451 u77 77) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5097,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1851,Z6887,Z1851,Z1851⟩,⟨Z2662,(R Z7693 u89 89),Z2662,Z2662⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4086,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1210 32),Z5746,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2015,(R (R Z7127 u89 89) u125 125),Z2015,Z2015⟩,(R u122 Z2988 122)⟩,⟨⟨(R Z351 u67 67),Z4386,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u21 Z1474 21),(R Z6334 u77 77),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u105 Z2219 105),(R Z7318 u123 123),(R u105 Z2219 105),(R u105 Z2219 105)⟩,Z3325⟩,⟨⟨Z601,Z4718,Z601,Z601⟩,⟨(R u96 Z1653 96),(R Z6768 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),(R (R Z7499 u83 83) u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3525⟩,⟨⟨(R Z931 u114 114),Z5152,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1873,(R Z6948 u89 89),Z1873,Z1873⟩,⟨Z2748,(R (R Z7721 u89 89) u123 123),Z2748,Z2748⟩,Z3800⟩⟩,⟨⟨⟨Z184,Z4154,Z184,Z184⟩,⟨Z1255,(R Z6026 u125 125),Z1255,Z1255⟩,⟨(R u48 Z2035 48),Z7180,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3077⟩,⟨⟨Z404,Z4450,Z404,Z404⟩,⟨(R u32 Z1523 32),(R (R Z6446 u83 83) u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),(R (R Z7351 u89 89) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3385⟩,⟨⟨Z678,Z4863,Z678,Z678⟩,⟨Z1765,Z6802,Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z7541,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3615⟩,⟨⟨Z1028,Z5235,Z1028,Z1028⟩,⟨Z1931,(R (R Z6990 u89 89) u123 123),Z1931,Z1931⟩,⟨Z2780,(R Z7789 u123 123),Z2780,Z2780⟩,Z3857⟩⟩,⟨⟨⟨Z263,Z4246,Z263,Z263⟩,⟨Z1374,Z6106,Z1374,Z1374⟩,⟨(R u112 Z2074 112),(R (R Z7216 u83 83) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3179 u58 58)⟩,⟨⟨Z501,Z4518,Z501,Z501⟩,⟨(R u32 Z1575 32),(R Z6670 u125 125),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2318 u41 41),(R (R Z7400 u77 77) u89 89),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3445⟩,⟨⟨Z739,Z5060,Z739,Z739⟩,⟨Z1818,(R Z6834 u89 89),Z1818,Z1818⟩,⟨(R u112 Z2485 112),(R Z7593 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3661⟩,⟨⟨(R u21 Z1096 21),Z5272,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1963,(R Z7057 u89 89),Z1963,Z1963⟩,Z2821,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1163 21),Z5541,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1996,(R Z7097 u83 83),Z1996,Z1996⟩,Z2873⟩,⟨⟨Z309,Z4330,Z309,Z309⟩,⟨Z1437,(R Z6230 u125 125),Z1437,Z1437⟩,⟨(R u105 Z2169 105),(R Z7270 u123 123),(R u105 Z2169 105),(R u105 Z2169 105)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z560 u67 67),Z4626,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1633 32),(R Z6751 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),(R (R Z7460 u77 77) u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3498⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5122,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1856,(R Z6906 u89 89),Z1856,Z1856⟩,⟨Z2673,(R Z7699 u89 89),Z2673,Z2673⟩,Z3755⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1219 32),Z5958,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2019,(R Z7143 u123 123),Z2019,Z2019⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,⟨⟨Z366,Z4402,Z366,Z366⟩,⟨(R u21 Z1483 21),(R Z6358 u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u105 Z2230 105),(R Z7323 u83 83),(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3333⟩,⟨⟨Z617,Z4751,Z617,Z617⟩,⟨Z1723,(R Z6777 u123 123),Z1723,Z1723⟩,⟨Z2427,(R Z7514 u89 89),Z2427,Z2427⟩,Z3543⟩,⟨⟨Z941,Z5173,Z941,Z941⟩,⟨Z1899,(R Z6958 u125 125),Z1899,Z1899⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7726 u89 89) u125 125),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4170,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6038,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2045 48),(R (R Z7191 u77 77) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3103 u123 123)⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4470,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1533 32),(R (R Z6528 u89 89) u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R Z7360 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3394⟩,⟨⟨Z695,Z4916,Z695,Z695⟩,⟨Z1783,(R Z6808 u83 83),Z1783,Z1783⟩,⟨(R u48 Z2467 48),(R Z7559 u123 123),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3619⟩,⟨⟨Z1035,Z5247,Z1035,Z1035⟩,⟨Z1945,Z7004,Z1945,Z1945⟩,⟨(R Z2786 u114 114),(R (R Z7796 u123 123) u125 125),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3863⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4266,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6118 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u105 Z2122 105),(R (R Z7225 u83 83) u123 123),(R u105 Z2122 105),(R u105 Z2122 105)⟩,(R Z3184 u58 58)⟩,⟨⟨(R Z509 u66 66),Z4534,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1579 32),(R (R Z6712 u123 123) u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2345 u77 77) u125 125),(R (R (R Z7412 u77 77) u83 83) u89 89),(R (R Z2345 u77 77) u125 125),(R (R Z2345 u77 77) u125 125)⟩,Z3451⟩,⟨⟨Z748,Z5064,Z748,Z748⟩,⟨Z1822,Z6842,Z1822,Z1822⟩,⟨(R u113 Z2517 113),(R Z7608 u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3670⟩,⟨⟨(R u21 Z1104 21),Z5293,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1969,Z7064,Z1969,Z1969⟩,Z2828,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,Z5654,Z1184,Z1184⟩,⟨Z2002,(R (R Z7106 u83 83) u125 125),Z2002,Z2002⟩,Z2890⟩,⟨⟨(R Z326 u5 5),Z4346,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1446 96),(R Z6289 u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u122 Z2179 122),(R (R Z7294 u77 77) u83 83),(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z567,Z4646,Z567,Z567⟩,⟨(R u96 Z1643 96),Z6756,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),(R (R Z7478 u77 77) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3505⟩,⟨⟨Z894,Z5139,Z894,Z894⟩,⟨Z1860,(R Z6916 u125 125),Z1860,Z1860⟩,⟨(R Z2677 u114 114),(R (R Z7704 u89 89) u125 125),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3759⟩⟩,⟨⟨⟨Z152,Z4122,Z152,Z152⟩,⟨(R u96 Z1235 96),(R Z5978 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2023,(R Z7165 u123 123),Z2023,Z2023⟩,Z3006⟩,⟨⟨Z380,Z4418,Z380,Z380⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6394 u123 123),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z7330 u83 83) u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3351⟩,⟨⟨Z634,Z4772,Z634,Z634⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6784 u77 77),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z7520 u89 89) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3560⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5186,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1918 u97 97),(R (R Z6969 u83 83) u123 123),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2763,(R Z7740 u125 125),Z2763,Z2763⟩,Z3823⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4198,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1333 u58 58),(R Z6058 u89 89),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2058 112),(R Z7204 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 Z3111 57)⟩,⟨⟨Z472,Z4486,Z472,Z472⟩,⟨(R u96 Z1557 96),(R Z6562 u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2285 112),(R Z7369 u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3417⟩,⟨⟨(R Z718 u77 77),Z4932,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6813 u83 83),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R (R Z7578 u83 83) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3635⟩,⟨⟨(R Z1039 u83 83),Z5259,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1954,(R Z7030 u125 125),Z1954,Z1954⟩,⟨Z2797,(R Z7835 u123 123),Z2797,Z2797⟩,Z3873⟩⟩,⟨⟨⟨Z287,Z4282,Z287,Z287⟩,⟨(R (R Z1411 u83 83) u123 123),Z6146,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R Z7240 u89 89),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,Z3211⟩,⟨⟨Z517,Z4550,Z517,Z517⟩,⟨(R u96 Z1600 96),(R Z6720 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),(R (R Z7434 u77 77) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3456⟩,⟨⟨Z769,Z5068,Z769,Z769⟩,⟨Z1830,Z6851,Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R (R Z7625 u83 83) u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩,⟨⟨Z1133,Z5305,Z1133,Z1133⟩,⟨Z1973,(R (R Z7071 u77 77) u89 89),Z1973,Z1973⟩,Z2835,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u85 85),Z5459,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1978,(R (R Z7081 u77 77) u125 125),Z1978,Z1978⟩,Z2840⟩,⟨⟨(R Z295 u66 66),Z4302,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1419 32),(R Z6174 u77 77),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2159 u41 41) u58 58),(R (R Z7247 u89 89) u125 125),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,Z3236⟩,⟨⟨(R Z536 u9 9),Z4578,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1605 96),(R Z6730 u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),(R (R Z7440 u77 77) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3464⟩,⟨⟨Z775,Z5077,Z775,Z775⟩,⟨Z1847,(R Z6873 u125 125),Z1847,Z1847⟩,⟨Z2647,(R Z7689 u89 89),Z2647,Z2647⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4074,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1198 u85 85),Z5743,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2010,(R Z7123 u89 89),Z2010,Z2010⟩,(R u57 (R u49 Z2911 49) 57)⟩,⟨⟨(R Z347 u67 67),Z4374,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1457 96),(R (R Z6306 u77 77) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2212 u41 41),(R Z7307 u83 83),(R Z2212 u41 41),(R Z2212 u41 41)⟩,Z3321⟩,⟨⟨Z595,Z4694,Z595,Z595⟩,⟨(R u96 Z1649 96),(R Z6764 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),(R (R Z7490 u83 83) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3521⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5145,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1869,(R (R Z6935 u77 77) u89 89),Z1869,Z1869⟩,⟨(R u113 Z2719 113),(R (R Z7711 u89 89) u125 125),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3764⟩⟩,⟨⟨⟨Z163,Z4142,Z163,Z163⟩,⟨(R u96 Z1244 96),Z6006,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2029,Z7174,Z2029,Z2029⟩,(R Z3073 u58 58)⟩,⟨⟨Z392,Z4438,Z392,Z392⟩,⟨(R u32 Z1520 32),(R Z6418 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),(R Z7347 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3378⟩,⟨⟨Z671,Z4814,Z671,Z671⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6796,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2436 112),(R Z7530 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3591⟩,⟨⟨Z1005,Z5223,Z1005,Z1005⟩,⟨Z1924,(R Z6986 u89 89),Z1924,Z1924⟩,⟨Z2774,(R Z7762 u125 125),Z2774,Z2774⟩,Z3830⟩⟩,⟨⟨⟨Z258,Z4222,Z258,Z258⟩,⟨(R Z1354 u89 89),(R Z6094 u123 123),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2070 112),Z7211,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3121⟩,⟨⟨(R Z480 u9 9),Z4506,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1572,(R Z6598 u125 125),Z1572,Z1572⟩,⟨Z2304,(R Z7393 u123 123),Z2304,Z2304⟩,Z3436⟩,⟨⟨Z724,Z5057,Z724,Z724⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6830 u89 89),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2480 112),(R (R (R Z7586 u83 83) u89 89) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3645⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5265,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1959,Z7049,Z1959,Z1959⟩,⟨Z2816,(R (R Z7851 u123 123) u125 125),Z2816,Z2816⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4022,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1159 21),Z5531,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1991,Z7091,Z1991,Z1991⟩,Z2866⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨(R u32 Z1426 32),Z6198,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2166 105),(R Z7263 u123 123),(R u105 Z2166 105),(R u105 Z2166 105)⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z548,Z4606,Z548,Z548⟩,⟨Z1624,Z6748,Z1624,Z1624⟩,⟨(R u112 Z2376 112),(R (R Z7452 u77 77) u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3491⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5100,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1852,Z6896,Z1852,Z1852⟩,⟨Z2664,(R (R Z7695 u89 89) u123 123),Z2664,Z2664⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4090,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1212 32),Z5879,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2016,Z7133,Z2016,Z2016⟩,(R u122 Z2991 122)⟩,⟨⟨(R Z352 u67 67),Z4390,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u21 Z1475 21),(R (R Z6342 u77 77) u123 123),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2224,(R Z7319 u125 125),Z2224,Z2224⟩,Z3326⟩,⟨⟨Z612,Z4726,Z612,Z612⟩,⟨(R u96 Z1655 96),Z6770,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),(R (R Z7500 u83 83) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3531⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5160,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6950,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2749,(R (R Z7722 u89 89) u125 125),Z2749,Z2749⟩,Z3810⟩⟩,⟨⟨⟨Z185,Z4158,Z185,Z185⟩,⟨(R u57 Z1258 57),Z6030,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u48 Z2039 48),Z7182,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3078 u58 58)⟩,⟨⟨Z405,Z4454,Z405,Z405⟩,⟨(R u32 Z1530 32),(R Z6494 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R (R Z7352 u89 89) u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3388⟩,⟨⟨Z679,Z4904,Z679,Z679⟩,⟨Z1770,(R Z6804 u123 123),Z1770,Z1770⟩,⟨(R u48 Z2461 48),(R Z7544 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3616⟩,⟨⟨Z1029,Z5236,Z1029,Z1029⟩,⟨Z1934,(R (R Z6991 u89 89) u125 125),Z1934,Z1934⟩,⟨(R Z2781 u114 114),(R Z7790 u125 125),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3859⟩⟩,⟨⟨⟨Z267,Z4254,Z267,Z267⟩,⟨Z1375,(R Z6110 u77 77),Z1375,Z1375⟩,⟨(R u112 Z2076 112),(R Z7217 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3180 u58 58)⟩,⟨⟨Z504,Z4522,Z504,Z504⟩,⟨(R u32 Z1576 32),(R Z6686 u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2320 u41 41),(R Z7406 u77 77),(R Z2320 u41 41),(R Z2320 u41 41)⟩,Z3446⟩,⟨⟨Z740,Z5061,Z740,Z740⟩,⟨Z1819,(R Z6835 u89 89),Z1819,Z1819⟩,⟨(R u112 Z2487 112),(R (R Z7595 u83 83) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3663⟩,⟨⟨(R u21 Z1100 21),Z5280,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1966,Z7058,Z1966,Z1966⟩,Z2822,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4042,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1164 21),Z5555,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1997,(R Z7099 u83 83),Z1997,Z1997⟩,Z2878⟩,⟨⟨Z310,Z4334,Z310,Z310⟩,⟨(R u96 Z1440 96),(R Z6250 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 (R u105 Z2170 105) 122),(R Z7281 u123 123),(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z562 u67 67),Z4630,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1636 32),(R Z6753 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),(R (R Z7466 u77 77) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3500⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5132,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1857,Z6907,Z1857,Z1857⟩,⟨Z2674,(R Z7700 u89 89),Z2674,Z2674⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,⟨(R u32 Z1221 32),Z5962,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2020,Z7148,Z2020,Z2020⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,⟨⟨Z377,Z4406,Z377,Z377⟩,⟨(R u21 Z1484 21),Z6366,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2233,(R Z7324 u83 83),Z2233,Z2233⟩,Z3335⟩,⟨⟨Z621,Z4757,Z621,Z621⟩,⟨Z1725,(R Z6778 u125 125),Z1725,Z1725⟩,⟨(R u112 Z2428 112),(R Z7516 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3555⟩,⟨⟨(R Z957 u17 17),Z5183,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1905,(R (R Z6960 u83 83) u89 89),Z1905,Z1905⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7728 u89 89) u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4182,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1307,(R Z6042 u77 77),Z1307,Z1307⟩,⟨(R u48 Z2047 48),(R (R Z7200 u77 77) u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u57 Z3106 57)⟩,⟨⟨Z459,Z4474,Z459,Z459⟩,⟨(R u32 Z1534 32),(R (R Z6530 u89 89) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R Z7361 u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3395⟩,⟨⟨Z697,Z4924,Z697,Z697⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6809 u83 83),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2468 48),(R Z7560 u125 125),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3620⟩,⟨⟨(R Z1036 u83 83),Z5250,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1950,(R Z7007 u123 123),Z1950,Z1950⟩,⟨Z2787,(R Z7806 u123 123),Z2787,Z2787⟩,Z3864⟩⟩,⟨⟨⟨Z275,Z4270,Z275,Z275⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z6125 u89 89),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z7226 u83 83) u125 125),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,(R u122 Z3201 122)⟩,⟨⟨(R Z510 u66 66),Z4538,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1580 32),Z6714,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,(R (R Z7419 u77 77) u83 83),Z2348,Z2348⟩,Z3452⟩,⟨⟨Z749,Z5065,Z749,Z749⟩,⟨Z1826,(R Z6846 u123 123),Z1826,Z1826⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R Z7610 u83 83) u123 123),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩,Z3672⟩,⟨⟨(R u21 Z1105 21),Z5298,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1970,(R Z7066 u123 123),Z1970,Z1970⟩,Z2830,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4058,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1194,Z5712,Z1194,Z1194⟩,⟨Z2004,(R Z7118 u89 89),Z2004,Z2004⟩,Z2891⟩,⟨⟨Z334,Z4354,Z334,Z334⟩,⟨(R u96 Z1450 96),(R Z6290 u125 125),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2181 122),(R (R Z7296 u77 77) u89 89),(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z588,Z4658,Z588,Z588⟩,⟨(R u96 Z1644 96),Z6758,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),(R (R Z7482 u77 77) u125 125),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3506⟩,⟨⟨Z895,Z5141,Z895,Z895⟩,⟨Z1863,(R Z6921 u89 89),Z1863,Z1863⟩,⟨(R Z2678 u114 114),(R Z7706 u89 89),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3760⟩⟩,⟨⟨⟨Z158,Z4126,Z158,Z158⟩,⟨(R u96 Z1236 96),(R Z5979 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,(R Z7166 u125 125),Z2025,Z2025⟩,Z3009⟩,⟨⟨Z382,Z4422,Z382,Z382⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R Z6405 u83 83) u89 89),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2248 48),(R (R Z7331 u83 83) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3357⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4773,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6787 u77 77),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R (R Z7521 u89 89) u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3564⟩,⟨⟨Z989,Z5197,Z989,Z989⟩,⟨(R Z1919 u97 97),(R (R Z6970 u83 83) u125 125),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2764,(R Z7746 u123 123),Z2764,Z2764⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4202,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,Z6062,Z1347,Z1347⟩,⟨(R u112 Z2061 112),Z7205,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z3112 57)⟩,⟨⟨Z473,Z4490,Z473,Z473⟩,⟨(R u96 Z1558 96),(R Z6566 u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2286 112),(R Z7375 u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3427⟩,⟨⟨(R Z719 u77 77),Z4979,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1796,(R Z6814 u83 83),Z1796,Z1796⟩,⟨(R u112 Z2474 112),(R (R Z7580 u83 83) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3639⟩,⟨⟨(R Z1040 u83 83),Z5260,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1955,(R Z7033 u125 125),Z1955,Z1955⟩,⟨Z2807,(R Z7838 u123 123),Z2807,Z2807⟩,Z3874⟩⟩,⟨⟨⟨Z288,Z4286,Z288,Z288⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z6150,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z7242 u89 89),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,Z3222⟩,⟨⟨Z518,Z4554,Z518,Z518⟩,⟨(R u96 Z1601 96),Z6721,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),(R (R Z7435 u77 77) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3458⟩,⟨⟨Z770,Z5069,Z770,Z770⟩,⟨Z1832,(R Z6855 u125 125),Z1832,Z1832⟩,⟨(R (R Z2626 u83 83) u123 123),(R (R Z7628 u83 83) u123 123),(R (R Z2626 u83 83) u123 123),(R (R Z2626 u83 83) u123 123)⟩,Z3684⟩,⟨⟨Z1138,Z5306,Z1138,Z1138⟩,⟨Z1974,(R Z7073 u77 77),Z1974,Z1974⟩,Z2836,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4010,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u85 85),Z5477,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1988,(R Z7082 u83 83),Z1988,Z1988⟩,Z2841⟩,⟨⟨(R Z296 u66 66),Z4306,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1420 32),(R Z6182 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u58 58),Z7249,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3257⟩,⟨⟨(R Z538 u9 9),Z4582,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1606 96),(R Z6737 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7442 u77 77) u89 89) u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3465⟩,⟨⟨Z777,Z5083,Z777,Z777⟩,⟨Z1848,(R Z6880 u125 125),Z1848,Z1848⟩,⟨Z2648,(R Z7691 u89 89),Z2648,Z2648⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4078,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1200 u83 83) u85 85),Z5744,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2013,(R Z7124 u89 89),Z2013,Z2013⟩,(R u122 Z2984 122)⟩,⟨⟨(R Z348 u67 67),Z4378,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1458 96),(R (R Z6307 u77 77) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2215 u41 41),(R Z7309 u89 89),(R Z2215 u41 41),(R Z2215 u41 41)⟩,Z3322⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u96 Z1650 96),Z6765,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),(R Z7491 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3522⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5146,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1870,(R Z6941 u77 77),Z1870,Z1870⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z7718 u89 89),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,Z3793⟩⟩,⟨⟨⟨Z164,Z4146,Z164,Z164⟩,⟨(R u96 Z1245 96),Z6014,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,(R Z7175 u83 83),Z2030,Z2030⟩,(R Z3074 u58 58)⟩,⟨⟨Z401,Z4442,Z401,Z401⟩,⟨(R u32 Z1521 32),(R Z6430 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),(R Z7348 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3380⟩,⟨⟨Z676,Z4843,Z676,Z676⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6797,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2437 112),Z7534,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3613⟩,⟨⟨Z1012,Z5224,Z1012,Z1012⟩,⟨Z1929,(R Z6987 u89 89),Z1929,Z1929⟩,⟨Z2775,(R (R Z7768 u123 123) u125 125),Z2775,Z2775⟩,Z3831⟩⟩,⟨⟨⟨Z261,Z4230,Z261,Z261⟩,⟨Z1360,(R Z6098 u125 125),Z1360,Z1360⟩,⟨(R u112 Z2071 112),(R Z7213 u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 Z3124 57)⟩,⟨⟨Z491,Z4510,Z491,Z491⟩,⟨(R u32 Z1573 32),Z6606,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,(R Z7394 u125 125),Z2305,Z2305⟩,Z3437⟩,⟨⟨Z735,Z5058,Z735,Z735⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6831 u89 89),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2481 112),(R (R (R Z7587 u83 83) u89 89) u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3649⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5266,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1960,(R Z7053 u77 77),Z1960,Z1960⟩,Z2819,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4026,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1160 21),Z5536,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1993,(R Z7093 u123 123),Z1993,Z1993⟩,Z2867⟩,⟨⟨Z306,Z4322,Z306,Z306⟩,⟨(R u32 Z1430 32),Z6202,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2167 105),Z7266,(R u105 Z2167 105),(R u105 Z2167 105)⟩,(R Z3261 u125 125)⟩,⟨⟨Z557,Z4614,Z557,Z557⟩,⟨(R u32 Z1629 32),(R Z6749 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),(R Z7455 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3495⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5110,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1853,Z6903,Z1853,Z1853⟩,⟨Z2671,(R (R Z7696 u89 89) u125 125),Z2671,Z2671⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4094,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1215 32),(R Z5951 u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2017,(R Z7135 u123 123),Z2017,Z2017⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩,⟨⟨Z353,Z4394,Z353,Z353⟩,⟨(R u21 Z1477 21),(R (R Z6346 u77 77) u125 125),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u105 Z2226 105),(R (R Z7321 u83 83) u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3327⟩,⟨⟨Z614,Z4734,Z614,Z614⟩,⟨(R u96 Z1658 96),Z6771,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),(R Z7512 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3536⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5161,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6954,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2750,(R Z7723 u89 89),Z2750,Z2750⟩,Z3811⟩⟩,⟨⟨⟨Z186,Z4162,Z186,Z186⟩,⟨(R u57 Z1261 57),Z6034,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u48 Z2041 48),(R Z7186 u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u122 Z3093 122)⟩,⟨⟨(R u65 Z434 65),Z4462,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1531 32),(R Z6498 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z7353,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3392⟩,⟨⟨Z680,Z4910,Z680,Z680⟩,⟨Z1772,(R Z6805 u125 125),Z1772,Z1772⟩,⟨(R u48 Z2462 48),Z7553,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3617⟩,⟨⟨Z1030,Z5241,Z1030,Z1030⟩,⟨Z1942,(R Z6999 u123 123),Z1942,Z1942⟩,⟨(R Z2783 u114 114),(R Z7792 u123 123),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3860⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4258,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1376,(R Z6111 u77 77),Z1376,Z1376⟩,⟨(R u105 Z2110 105),(R Z7221 u83 83),(R u105 Z2110 105),(R u105 Z2110 105)⟩,(R Z3181 u58 58)⟩,⟨⟨(R Z506 u66 66),Z4526,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1577 32),(R Z6698 u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u105 Z2326 105),(R (R Z7409 u77 77) u123 123),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3447⟩,⟨⟨Z745,Z5062,Z745,Z745⟩,⟨Z1820,(R (R Z6837 u89 89) u123 123),Z1820,Z1820⟩,⟨(R u113 Z2511 113),(R (R Z7603 u83 83) u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3665⟩,⟨⟨(R u21 Z1101 21),Z5286,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1967,Z7059,Z1967,Z1967⟩,Z2823,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4046,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,Z5592,Z1167,Z1167⟩,⟨Z1999,(R Z7101 u83 83),Z1999,Z1999⟩,Z2887⟩,⟨⟨Z320,Z4338,Z320,Z320⟩,⟨(R u96 Z1444 96),Z6255,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2171 105),(R Z7289 u125 125),(R u105 Z2171 105),(R u105 Z2171 105)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z564 u67 67),Z4634,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1638 32),Z6754,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2387 112),(R (R Z7467 u77 77) u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3501⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5133,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1858,Z6912,Z1858,Z1858⟩,⟨(R Z2675 u114 114),(R Z7701 u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3757⟩⟩,⟨⟨⟨Z146,Z4114,Z146,Z146⟩,⟨(R u96 Z1229 96),Z5966,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z7159,Z2021,Z2021⟩,(R u57 Z3000 57)⟩,⟨⟨Z378,Z4410,Z378,Z378⟩,⟨(R u21 Z1486 21),Z6370,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2240 u123 123),(R Z7326 u83 83),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3337⟩,⟨⟨Z622,Z4763,Z622,Z622⟩,⟨Z1727,(R (R Z6780 u77 77) u83 83),Z1727,Z1727⟩,⟨(R u112 Z2429 112),(R Z7517 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3557⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5184,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1906,(R Z6961 u83 83),Z1906,Z1906⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7729 u89 89) u125 125),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4190,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1312,Z6046,Z1312,Z1312⟩,⟨(R u48 Z2048 48),(R (R Z7201 u77 77) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3108⟩,⟨⟨Z470,Z4478,Z470,Z470⟩,⟨(R u32 Z1535 32),(R (R Z6532 u89 89) u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z7364,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3397⟩,⟨⟨Z714,Z4926,Z714,Z714⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6810 u83 83),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R Z7562 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3632⟩,⟨⟨(R Z1037 u83 83),Z5251,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1951,(R Z7008 u125 125),Z1951,Z1951⟩,⟨Z2795,(R Z7813 u123 123),Z2795,Z2795⟩,Z3866⟩⟩,⟨⟨⟨Z281,Z4274,Z281,Z281⟩,⟨(R (R Z1409 u89 89) u123 123),(R Z6126 u89 89),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u105 (R Z2131 u97 97) 105),(R Z7238 u89 89),(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,(R u122 Z3202 122)⟩,⟨⟨(R Z511 u66 66),Z4542,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1581 32),Z6717,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7421 u77 77) u83 83) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3454⟩,⟨⟨Z767,Z5066,Z767,Z767⟩,⟨Z1827,(R Z6847 u125 125),Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R Z7619 u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3674⟩,⟨⟨Z1114,Z5303,Z1114,Z1114⟩,⟨Z1971,(R Z7067 u125 125),Z1971,Z1971⟩,Z2833,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4062,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5720,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2006,(R Z7119 u89 89),Z2006,Z2006⟩,Z2892⟩,⟨⟨Z335,Z4358,Z335,Z335⟩,⟨(R u96 Z1451 96),(R Z6291 u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 Z2182 122),(R Z7297 u77 77),(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z590,Z4666,Z590,Z590⟩,⟨(R u96 Z1645 96),Z6760,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2401,(R (R Z7484 u77 77) u123 123),Z2401,Z2401⟩,Z3510⟩,⟨⟨Z897,Z5142,Z897,Z897⟩,⟨Z1864,(R Z6930 u123 123),Z1864,Z1864⟩,⟨(R Z2680 u114 114),(R Z7707 u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3761⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,⟨(R u96 Z1238 96),(R Z5986 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2026,(R Z7168 u123 123),Z2026,Z2026⟩,(R u57 Z3015 57)⟩,⟨⟨Z383,Z4426,Z383,Z383⟩,⟨(R (R (R Z1516 u77 77) u85 85) u125 125),(R (R Z6406 u83 83) u89 89),(R (R (R Z1516 u77 77) u85 85) u125 125),(R (R (R Z1516 u77 77) u85 85) u125 125)⟩,⟨(R u48 Z2249 48),(R Z7343 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3372⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4774,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6792 u77 77) u125 125),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z7525,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3566⟩,⟨⟨Z992,Z5203,Z992,Z992⟩,⟨(R Z1920 u97 97),(R Z6982 u89 89),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2768,(R Z7747 u125 125),Z2768,Z2768⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4206,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u122 Z1348 122),Z6064,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2064 112),Z7207,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3115⟩,⟨⟨Z475,Z4494,Z475,Z475⟩,⟨(R u96 Z1559 96),Z6570,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2287 112),(R Z7376 u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3430⟩,⟨⟨(R Z720 u77 77),Z4985,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1797,(R (R Z6816 u83 83) u123 123),Z1797,Z1797⟩,⟨(R u112 Z2476 112),(R (R Z7582 u83 83) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3641⟩,⟨⟨Z1041,Z5261,Z1041,Z1041⟩,⟨Z1956,(R (R Z7036 u123 123) u125 125),Z1956,Z1956⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7842 u123 123) u125 125),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3875⟩⟩,⟨⟨⟨Z289,Z4290,Z289,Z289⟩,⟨Z1413,Z6154,Z1413,Z1413⟩,⟨Z2136,(R Z7243 u89 89),Z2136,Z2136⟩,Z3228⟩,⟨⟨Z519,Z4558,Z519,Z519⟩,⟨(R u96 Z1602 96),Z6725,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),(R (R Z7436 u77 77) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3460⟩,⟨⟨(R Z772 u77 77),Z5070,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1834,Z6869,Z1834,Z1834⟩,⟨Z2628,(R (R Z7629 u83 83) u125 125),Z2628,Z2628⟩,Z3708⟩,⟨⟨Z1140,Z5368,Z1140,Z1140⟩,⟨Z1975,(R Z7074 u77 77),Z1975,Z1975⟩,Z2837,Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26352 ok26352)
