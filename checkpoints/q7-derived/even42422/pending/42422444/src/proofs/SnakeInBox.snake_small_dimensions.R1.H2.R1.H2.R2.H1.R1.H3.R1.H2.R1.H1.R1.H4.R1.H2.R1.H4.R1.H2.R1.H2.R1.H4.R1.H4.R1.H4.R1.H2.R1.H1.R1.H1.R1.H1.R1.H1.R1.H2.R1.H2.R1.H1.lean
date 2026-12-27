import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s33308 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3539273) (lf 945853783786012692) (lf 286731)) (node (lf 99517145063557) (lf 6420151563962208682000) (lf 9224317900536851087428) (lf 99517145063557)) (node (lf 1646665) (lf 7600869300864496861228) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 134151224066122) (lf 8255266891) (lf 8255266891))) (node (node (lf 42334217805837) (lf 3309943) (lf 1125982378402594838) (lf 42334217805837)) (node (lf 3288719401) (lf 6420178589958019465240) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 9372026963314640552008) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 137448081276936) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6493974569610265067656) (lf 1134990677302861848) (lf 137449960325156) (lf 6493974569610265067656)) (node (lf 101717107957911) (lf 6862963500321660567580) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384919) (lf 141296773791758) (lf 14564384919) (lf 14564384919)) (node (lf 1153061709118423230) (lf 76972793872396) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 32437673615371) (lf 900818886352863267) (lf 13154189380) (lf 32437673615371)) (node (lf 4228341791) (lf 7896017198347805163550) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 7919116314) (lf 16980353237) (lf 16980353237)) (node (lf 3244315) (lf 9002893891570336563214) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 137447141359636) (lf 9597689991)) (node (lf 57727112241161) (lf 6346391609265000529936) (lf 137447141605450) (lf 57727112241161)) (node (lf 50033081294923) (lf 9298140892434703007788) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057627309) (lf 1157559260491448428) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552966797) (lf 3416479) (lf 606234) (lf 112711552966797)) (node (lf 16174686377) (lf 7379481339386699038744) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 9372081016405773746266) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 78074720927756) (lf 2056315) (lf 2056315))) (node (node (lf 1243039680132481045) (lf 963856087936163868) (lf 1125990074983989284) (lf 1243039680132481045)) (node (lf 12416639157) (lf 6863008536317934354460) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 1157562552718147598) (lf 8120901657) (lf 8120901657)) (node (lf 3252619) (lf 945833992576466958) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 1144014369366499382) (lf 134154512400466) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 9297996769550045495326) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 107762944606246) (lf 14967070935) (lf 14967070935)) (node (lf 3195173) (lf 78073245319182) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 82470351618070) (lf 92918464454791)) (node (lf 59926403915789) (lf 7527055287578597376016) (lf 129750291824748) (lf 59926403915789)) (node (lf 59928551661581) (lf 9372080992216517935150) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503521126143666798638) (lf 9126969352) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9961593105864873598986) (lf 774698305241579536) (lf 1098986069003108378) (lf 9961593105864873598986)) (node (lf 33538661834789) (lf 9371783742546483036184) (lf 33538661834789) (lf 33538661834789)) (node (lf 46734814781461) (lf 9127075848) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 1098955282677137420) (lf 2072701) (lf 2072701))) (node (node (lf 118209782161559) (lf 1116979577059827742) (lf 16778215462) (lf 118209782161559)) (node (lf 138001394393267) (lf 7896161312436369653788) (lf 138001394393267) (lf 138001394393267)) (node (lf 52232909905947) (lf 17247879188) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 6567779558648170446862) (lf 3293449) (lf 3293449))) (node (node (lf 52231030431767) (lf 1117004865827602467) (lf 16778215542) (lf 52231030431767)) (node (lf 1515697) (lf 9371927861033094037534) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 606241) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359023) (lf 6979534868) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7379454317793767399556) (lf 3244399) (lf 129752439291926) (lf 7379454317793767399556)) (node (lf 8707709976289488437388) (lf 9298122862643030704144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 9372026953419035902006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528305913909) (lf 9127116808) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600842271574514024582) (lf 810731500307120152) (lf 882795691481808932) (lf 7600842271574514024582)) (node (lf 9002857885867424759972) (lf 7379409283991684235292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 9395511308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104127525053) (lf 76970780311564) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 84628054252200188107210772) (lf 810742495423397932) (lf 7382827046) (lf 84628054252200188107210772)) (node (lf 4094009373) (lf 6641602572536254922782) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1318938) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 115458251046926) (lf 3277077) (lf 3277077))) (node (node (lf 270365) (lf 1117010363385823267) (lf 945853785665323058) (lf 270365)) (node (lf 112713432342661) (lf 7822320299542938452008) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 16375513121) (lf 876611) (lf 876611)) (node (lf 3350935) (lf 6979633172) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 107757106135060) (lf 1138821)) (node (lf 94569275629700) (lf 7895891089861657165840) (lf 1126007667170328644) (lf 94569275629700)) (node (lf 12101532535098593321028) (lf 8855247897879028072492) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 68726792478765) (lf 141304022384714) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887797121271134789642) (lf 3449251) (lf 11006148634) (lf 9887797121271134789642)) (node (lf 7583703085) (lf 7600770210677578252312) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 9372062994310682837068) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 945830694042025992) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7674638256168252833928) (lf 711654505380560924) (lf 7748515306650433257508) (lf 7674638256168252833928)) (node (lf 855785096552530070) (lf 8043555121041219354652) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14967038103) (lf 88520215805966) (lf 14967038103) (lf 14967038103)) (node (lf 1056893) (lf 945832894541742092) (lf 1056893) (lf 1056893))) (node (node (lf 10404224882845128286218) (lf 1116991671687872547) (lf 13154304068) (lf 10404224882845128286218)) (node (lf 4228243487) (lf 7600878300367170224158) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 90170758316068) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 78072305500174) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171591) (lf 3359063) (lf 137447141605396) (lf 1171591)) (node (lf 89464347826477860678582280) (lf 7526983229984559317008) (lf 1126029657402867786) (lf 89464347826477860678582280)) (node (lf 58829979639883) (lf 7600878309163263246382) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957301805228) (lf 137449758998638) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 7527046286980976582794) (lf 3539325) (lf 901146) (lf 7527046286980976582794)) (node (lf 1378133375302656034) (lf 7379508360984463310872) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1522266157846519874) (lf 9372081032898448162936) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827243499579) (lf 639588119879991308) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47830836387863) (lf 1144000075715338268) (lf 1062939679395774500) (lf 47830836387863)) (node (lf 12416622761) (lf 7379535384781250838556) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 1318932) (lf 14564384921) (lf 14564384921)) (node (lf 3318163) (lf 1098956382188765198) (lf 3318163) (lf 3318163))) (node (node (lf 120958896832669) (lf 1116994970222878778) (lf 901224) (lf 120958896832669)) (node (lf 466993) (lf 8043681222930297585694) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 17247830054) (lf 14967038159) (lf 14967038159)) (node (lf 3326245) (lf 10066509844) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92919001325701) (lf 3228003) (lf 90170020102166) (lf 92919001325701)) (node (lf 97318390243469) (lf 7379508356586416799760) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 9371864822732938641460) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991999184976) (lf 74774709698568) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 96217938927759) (lf 954842291477438480) (lf 6979928090) (lf 96217938927759)) (node (lf 64325255864357) (lf 9371864807339775852568) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045589) (lf 88519813693448) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658419804) (lf 9002686724887965515788) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6715326495144419672198) (lf 1144001175226966046) (lf 107757106135078) (lf 6715326495144419672198)) (node (lf 1126004373065261234) (lf 9150566931048665137180) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626072694811) (lf 141297310711830) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293453) (lf 9002749776382260445198) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614550798350) (lf 981897974504865859) (lf 8707746006181656166450) (lf 86441664369572614550798350)) (node (lf 2105521) (lf 6641602578033813061672) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 14093533217) (lf 2105567) (lf 2105567)) (node (lf 3195187) (lf 7919058964) (lf 3195187) (lf 3195187)))) (node (node (node (lf 5033271307) (lf 3441009) (lf 137449020801046) (lf 5033271307)) (node (lf 34637770711055) (lf 6346382606463792283672) (lf 34637770711055) (lf 34637770711055)) (node (lf 61029271330831) (lf 9371864826031473524794) (lf 61029271330831) (lf 61029271330831)) (node (lf 1675407238955171892) (lf 945830694041731080) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 44531361898509) (lf 900803493190197272) (lf 1098968476816818212) (lf 44531361898509)) (node (lf 1098981675520925860) (lf 7895918118056491204636) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 882794047046451212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445872513899808129212) (lf 115458116829196) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119307280507017) (lf 963864884029186092) (lf 137447141654566) (lf 119307280507017)) (node (lf 12685107373) (lf 9371720695450234617886) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 107762944606234) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 134149948997646) (lf 3211543) (lf 3211543))) (node (node (lf 1319069) (lf 1117012562409111587) (lf 1062947375977168946) (lf 1319069)) (node (lf 954875284611965060) (lf 7896161319033439420456) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66528037642281) (lf 1319030) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 137447141064724) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1098986069003108372) (lf 1204363)) (node (lf 1324083581899038754) (lf 6420169578360718196752) (lf 115456103563338) (lf 1324083581899038754)) (node (lf 14027399365) (lf 9371765739143089799212) (lf 14027399365) (lf 14027399365)) (node (lf 62129722466349) (lf 141301337997394) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479093899) (lf 3187075) (lf 97859890626586) (lf 112710479093899)) (node (lf 11879702701) (lf 9297870665461944008728) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9372081009808703979598) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445950943320) (lf 1098953083654324232) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 115460667523219) (lf 783712101566103580) (lf 882795694837497892) (lf 115460667523219)) (node (lf 3825655833) (lf 7527055294175667142684) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 17248141326) (lf 5973401673) (lf 5973401673)) (node (lf 2105597) (lf 76973733642252) (lf 2105597) (lf 2105597))) (node (node (lf 1286173) (lf 954863182198259747) (lf 15838576714) (lf 1286173)) (node (lf 12819325103) (lf 9371765731446508404766) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 17248321572) (lf 8523604059) (lf 8523604059)) (node (lf 3522845) (lf 1125977980356083726) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 137447141654548) (lf 40133852274697)) (node (lf 828759099802157192) (lf 6346436645261274316816) (lf 1126034055449444426) (lf 828759099802157192)) (node (lf 99740291233316286277107722) (lf 9371783754641110941742) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856929839) (lf 630578719588712456) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 17043571204107) (lf 3473791) (lf 882803388063301658) (lf 17043571204107)) (node (lf 102816485367955) (lf 7600878297068635340824) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410953375891) (lf 1157502079175065608) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204713140443) (lf 675616911396077580) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1252047977422454807) (lf 837756396606275614) (lf 13153894438) (lf 1252047977422454807)) (node (lf 16711622825) (lf 8855274910680699322396) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 4966326292) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 675618016410648590) (lf 3449251) (lf 3449251))) (node (node (lf 17044242358287) (lf 954873077803057219) (lf 15838593132) (lf 17044242358287)) (node (lf 1564857) (lf 8043708244528061857822) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 17247944742) (lf 14966972575) (lf 14966972575)) (node (lf 3260711) (lf 82471291109396) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 82468338450454) (lf 110511187435657)) (node (lf 130304812884133) (lf 7822320286348798918672) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 7896107283534492270646) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057660081) (lf 74771756957704) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113810124955787) (lf 1134986279256612880) (lf 7919452186) (lf 113810124955787)) (node (lf 93091568025198314593337380) (lf 9371909843336049639448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400518164) (lf 639588115115261964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792886373586534460) (lf 76970780213260) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7896026205551489900678) (lf 918826688061136936) (lf 115454224449574) (lf 7896026205551489900678)) (node (lf 1548349) (lf 9372062967922403770396) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 17248206870) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408145) (lf 801718802353274894) (lf 3408145) (lf 3408145))) (node (node (lf 122608365592719) (lf 1144027563506122819) (lf 97863514800178) (lf 122608365592719)) (node (lf 614467) (lf 7600842277067709333544) (lf 614467) (lf 614467)) (node (lf 2105565) (lf 1319016) (lf 2105565) (lf 2105565)) (node (lf 3391797) (lf 882795691481792532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597722763) (lf 3178869) (lf 882787995303313430) (lf 9597722763)) (node (lf 104465417232526) (lf 7379400274593406222360) (lf 104465417232526) (lf 104465417232526)) (node (lf 122059751022734) (lf 9150566947541339553850) (lf 122059751022734) (lf 122059751022734)) (node (lf 139104664330421) (lf 97865662087176) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072140) (lf 963853888912646168) (lf 107763145932836) (lf 82209907429036952849072140)) (node (lf 34638307680295) (lf 9297870667660967264284) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426915254295) (lf 945844441829752844) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827243728991) (lf 137448349712396) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 7969822190145161576584) (lf 819750794189783086) (lf 11946229810) (lf 7969822190145161576584)) (node (lf 12685058205) (lf 7600842271570151194654) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 17247584282) (lf 8389369933) (lf 8389369933)) (node (lf 3326231) (lf 801718803963985934) (lf 3326231) (lf 3326231))) (node (node (lf 319523) (lf 1144046255204073507) (lf 107759119450180) (lf 319523)) (node (lf 14430101705) (lf 9372080988917983051816) (lf 14430101705) (lf 14430101705)) (node (lf 1621361844068098088) (lf 97867340365874) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3178821) (lf 14093533204) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 13221568645) (lf 3195219) (lf 129749620441108) (lf 13221568645)) (node (lf 26940786663461) (lf 7822122127965194256400) (lf 129749620686922) (lf 26940786663461)) (node (lf 14564270217) (lf 7896161321232462676012) (lf 14564270217) (lf 14564270217)) (node (lf 13429734148749316948012) (lf 141303619682408) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 112710479126669) (lf 3309947) (lf 7382286362) (lf 112710479126669)) (node (lf 11879686313) (lf 7895963151853741735960) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 9372081013107238862932) (lf 14027399313) (lf 14027399313)) (node (lf 140754200461528) (lf 74774173515784) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 46732801187861) (lf 918820090991370268) (lf 1062939679261278244) (lf 46732801187861)) (node (lf 8120639541) (lf 9371729701549977747484) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 88520216395790) (lf 8120901717) (lf 8120901717)) (node (lf 3187075) (lf 9529622542) (lf 3187075) (lf 3187075))) (node (node (lf 33537051025421) (lf 1080963973643788342) (lf 16778215498) (lf 33537051025421)) (node (lf 12819292319) (lf 7822257243650597011486) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 311329) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 9002956941965119864846) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1188989885655154697) (lf 3408225) (lf 10066542614) (lf 1188989885655154697)) (node (lf 101166882300040) (lf 6641602564839673528336) (lf 129749754937448) (lf 101166882300040)) (node (lf 42336231399437) (lf 9150512897748741242926) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 639585918843469832) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43433863667727) (lf 684626312694005776) (lf 97863917256730) (lf 43433863667727)) (node (lf 102266796662930) (lf 9297978751853001097240) (lf 102266796662930) (lf 102266796662930)) (node (lf 119860996235410) (lf 141296371138568) (lf 119860996235410) (lf 119860996235410)) (node (lf 139654890217658) (lf 76970780164108) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 100615582834835) (lf 954849988058832926) (lf 15838576678) (lf 100615582834835)) (node (lf 67623924949019) (lf 8043699236229295472668) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398278171) (lf 10805379092) (lf 51133398278171) (lf 51133398278171)) (node (lf 3383707) (lf 1098956382188814350) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915343) (lf 1117002666804314179) (lf 966766) (lf 52228882915343)) (node (lf 1548473) (lf 9371909846634584522782) (lf 1548473) (lf 1548473)) (node (lf 1056863) (lf 13153894433) (lf 1056863) (lf 1056863)) (node (lf 3457321) (lf 97859890528276) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7379382255801213173892) (lf 3178861) (lf 107762206408726) (lf 7379382255801213173892)) (node (lf 1062952877965025444) (lf 9298059812248247402512) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 990906280989720716) (lf 9371900852629469298742) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1153054011597390000) (lf 90169080578056) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7600770206283894702214) (lf 756688302966595608) (lf 137447141654554) (lf 7600770206283894702214)) (node (lf 134702322573477) (lf 6420178592157042720796) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206611) (lf 88520081489932) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067180253) (lf 7231862344203410636812) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31337759301653) (lf 1116985074618007587) (lf 134148203823142) (lf 31337759301653)) (node (lf 8389107771) (lf 7895963155152276619294) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967399051474) (lf 141297311350806) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3522833) (lf 1098956382188912654) (lf 3522833) (lf 3522833))) (node (node (lf 999903581619609742) (lf 1117009263874179139) (lf 97864454324274) (lf 999903581619609742)) (node (lf 1459208065542299714) (lf 9371765736944066543656) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1777825) (lf 17248911468) (lf 1777825) (lf 1777825)) (node (lf 3359035) (lf 1125990074983677972) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42332338626571) (lf 3342709) (lf 1062931982679883798) (lf 42332338626571)) (node (lf 104465417232526) (lf 9150287705672744402968) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965263) (lf 9372062984415078187066) (lf 7583965263) (lf 7583965263)) (node (lf 138554908508340) (lf 9127657480) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 114908697059469) (lf 1080947480969109528) (lf 129753378816036) (lf 114908697059469)) (node (lf 65425170161703) (lf 7895963154052764991516) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 88520082178060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138711704186097745982) (lf 882782497745174540) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50029859676187) (lf 1080959575597277230) (lf 11946344498) (lf 50029859676187)) (node (lf 16980091037) (lf 9371729702649489375262) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 17247830042) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 9002812826777043746830) (lf 3490073) (lf 3490073))) (node (node (lf 1315075283132653602) (lf 1144050653250650179) (lf 107760058974276) (lf 1315075283132653602)) (node (lf 1646727) (lf 6715425585324827770924) (lf 1646727) (lf 1646727)) (node (lf 8255283307) (lf 1157559257807093828) (lf 8255283307) (lf 8255283307)) (node (lf 3293509) (lf 16375513108) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548875) (lf 3195211) (lf 97863514603540) (lf 548875)) (node (lf 99517413499013) (lf 7379382255796850196496) (lf 107759522349124) (lf 99517413499013)) (node (lf 57729796874309) (lf 7822230229749414133804) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 7919452193) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997286160605194) (lf 3342711) (lf 945838392099880982) (lf 9887652997286160605194)) (node (lf 3288719377) (lf 6641539518842936737816) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 9372081006510169096264) (lf 7583965257) (lf 7583965257)) (node (lf 69826975031351) (lf 801715505429102600) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674566190327676371080) (lf 1134990677303123992) (lf 801730898591891492) (lf 7674566190327676371080)) (node (lf 105015642841239) (lf 7527046286976412385308) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967038163) (lf 725162012908371982) (lf 14967038163) (lf 14967038163)) (node (lf 140754602934462) (lf 76973196525580) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 50029859659787) (lf 963869282075574307) (lf 129755526299716) (lf 50029859659787)) (node (lf 8523341883) (lf 8043591150937750011934) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 8658010138) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 882783600209592334) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 1062964968028782612) (lf 10134560903)) (node (lf 57727112224777) (lf 6420178585559972954128) (lf 129749754937418) (lf 57727112224777)) (node (lf 58829979623499) (lf 9372026947921477763116) (lf 58829979623499) (lf 58829979623499)) (node (lf 139104127393965) (lf 141303082827884) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 14093533210) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 7600842268271616311320) (lf 16174686353) (lf 16174686353)) (node (lf 12470404365078758056002) (lf 9298276037806919712880) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 69827377979483) (lf 6567680478356856487948) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1243039680132513813) (lf 1080949679992627228) (lf 9002956954059747770404) (lf 1243039680132513813)) (node (lf 12416639145) (lf 7896026204447548293148) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 10804838420) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 78072305057806) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736230924) (lf 954865381221621818) (lf 14093828178) (lf 85837127663781805736230924)) (node (lf 516145) (lf 9371783745845017919518) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 10805133350) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 1125977980356378638) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110510650499207) (lf 3539297) (lf 82470754271254) (lf 110510650499207)) (node (lf 59927477723149) (lf 7600842263873569800208) (lf 1126029657402884204) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 7896026217641687826484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538449985582) (lf 882780298318872584) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 96216999387275) (lf 810727102260609040) (lf 107760058925082) (lf 96216999387275)) (node (lf 29140480991253) (lf 7896107267041817853976) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 10805641224) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732084845) (lf 82472767504396) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100615985488019) (lf 1116979577060089886) (lf 97861501337638) (lf 100615985488019)) (node (lf 138001528610995) (lf 9298122869240100470812) (lf 138001528610995) (lf 138001528610995)) (node (lf 52232909840411) (lf 141303619682324) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7231862345302922264590) (lf 3326217) (lf 3326217))) (node (node (lf 86440483642843358226989070) (lf 1117004865827602499) (lf 882803388466102322) (lf 86440483642843358226989070)) (node (lf 1515681) (lf 9372026940224896368670) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 1318986) (lf 1827037) (lf 1827037)) (node (lf 3408175) (lf 129749620047892) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1138699) (lf 3285391) (lf 10067230742) (lf 1138699)) (node (lf 1433647) (lf 9372026932528314974224) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9372062982216054931510) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 801715503818391560) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 819738698689306648) (lf 90164919844900) (lf 1187857)) (node (lf 1098981675520925874) (lf 7526983236581629083676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 990910679573217476) (lf 10805673996) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445872513900345131228) (lf 97865930522636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84628054252200188107210760) (lf 819749694678155308) (lf 137447141605414) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 6862963501421172195358) (lf 8389107757) (lf 8389107757)) (node (lf 6241869909) (lf 1056794) (lf 6241869909) (lf 6241869909)) (node (lf 3293461) (lf 9530310670) (lf 3293461) (lf 3293461))) (node (node (lf 270361) (lf 1117010363385823299) (lf 9002956961756329164850) (lf 270361)) (node (lf 117111478853765) (lf 9371846801737359360040) (lf 117111478853765) (lf 117111478853765)) (node (lf 876579) (lf 16375881844) (lf 876579) (lf 876579)) (node (lf 3375425) (lf 7382286356) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 945863679390810132) (lf 1204357)) (node (lf 98967322140804) (lf 8043465042451602014224) (lf 9224471022924181962820) (lf 98967322140804)) (node (lf 12101460473106039078920) (lf 9150395803058917769260) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 59930564993069) (lf 141301337882706) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 95117487743115) (lf 3473785) (lf 801730896981164058) (lf 95117487743115)) (node (lf 3288670225) (lf 7822131139562495524888) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 9372081008709192351820) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 74773770616840) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 711654507528044572) (lf 882795693897973796) (lf 12013723795)) (node (lf 101167352135830) (lf 9297933718055750565916) (lf 101167352135830) (lf 101167352135830)) (node (lf 999917878962176150) (lf 141296773939214) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1056889) (lf 8707809035685718540300) (lf 1056889) (lf 1056889))) (node (node (lf 10404368998033204142090) (lf 1116991671687995444) (lf 137452107808836) (lf 10404368998033204142090)) (node (lf 8523341871) (lf 8855256897381701435422) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 11006148641) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 78072708153358) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1237127) (lf 3424599) (lf 129749754937364) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 7822131135164449013776) (lf 134148204118090) (lf 89464347826477860678565896)) (node (lf 58829979607051) (lf 7896026214343152943150) (lf 58829979607051) (lf 58829979607051)) (node (lf 138554371571884) (lf 141304022384750) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 16375513114) (lf 7527046286980775231620)) (node (lf 1378133375436873762) (lf 7822230218754297856024) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 120410953392339) (lf 88520082333708) (lf 120410953392339) (lf 120410953392339)) (node (lf 13946306041455445884986) (lf 639588120282644492) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 47832447000599) (lf 783713201077731358) (lf 90167873224740) (lf 47832447000599)) (node (lf 12416622745) (lf 7527109337371195686940) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 2105364) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 78073244581902) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853224588) (lf 1135009369000796218) (lf 16375513192) (lf 990895282853224588)) (node (lf 1056817) (lf 7600977379558972555294) (lf 1056817) (lf 1056817)) (node (lf 17114587351) (lf 141303082745894) (lf 17114587351) (lf 17114587351)) (node (lf 3162407) (lf 882787994900283412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110511187370117) (lf 3260771) (lf 738672807227195414) (lf 110511187370117)) (node (lf 130304007577765) (lf 9371765723749927010320) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 9372026952319524274228) (lf 130306155323589) (lf 130306155323589)) (node (lf 111225898279995991998988336) (lf 82472499068936) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 113810124972175) (lf 1080943082922598416) (lf 129749620441114) (lf 113810124972175)) (node (lf 33538661720085) (lf 7896161310237346398232) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 141296371826696) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658419772) (lf 76968364294156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7895918115861830975622) (lf 774711499381112872) (lf 945863679390810150) (lf 7895918115861830975622)) (node (lf 137451705696443) (lf 9298140883638609985564) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072629275) (lf 738678859641421846) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326221) (lf 738668412133474318) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614550765582) (lf 1080977167783411779) (lf 882803390882021426) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 8855211866882985787432) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 14094180434) (lf 1826977) (lf 1826977)) (node (lf 3277107) (lf 137447140966420) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1812062219) (lf 3457393) (lf 801723202010497046) (lf 1812062219)) (node (lf 61027123585063) (lf 6641530511643681980440) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920488879407095882) (lf 9371873833230728282170) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 139104933028053) (lf 74774172975112) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854089) (lf 918817891968114712) (lf 90167872634916) (lf 26939175854089)) (node (lf 1499191) (lf 8043492070646436053020) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 882782501436162060) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445872510601273245884) (lf 9396092940) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 828750302635278472) (lf 1080958476085649452) (lf 107764085456946) (lf 828750302635278472)) (node (lf 12685107357) (lf 6715398556030482104350) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 107760797122586) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 9530425358) (lf 3227927) (lf 3227927))) (node (node (lf 1319065) (lf 1144034160575987747) (lf 97864454619186) (lf 1319065)) (node (lf 112163609419908) (lf 9298122875837170237480) (lf 112163609419908) (lf 112163609419908)) (node (lf 62129453998121) (lf 2105462) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506497) (lf 11945787412) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 80273610948740) (lf 3490125) (lf 107760058925076) (lf 80273610948740)) (node (lf 1324087979945549858) (lf 6862891436130552741904) (lf 1098993765584617546) (lf 1324087979945549858)) (node (lf 14564270277) (lf 8043618180232095678508) (lf 14564270277) (lf 14564270277)) (node (lf 68726792233005) (lf 1157562557281550418) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835723) (lf 3219847) (lf 4966367258) (lf 112711552835723)) (node (lf 11879702697) (lf 9371657641756916432920) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 9298122900026426048596) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950812216) (lf 74774710140936) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004497941) (lf 819740897712562204) (lf 9224254832549881741348) (lf 29139004497941)) (node (lf 8120639543) (lf 7600842270470639566876) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 801729253887852558) (lf 8120901719) (lf 8120901719)) (node (lf 2105593) (lf 1062926485256241164) (lf 2105593) (lf 2105593))) (node (node (lf 15944730714125) (lf 954863182198366262) (lf 901194) (lf 15944730714125)) (node (lf 12819325087) (lf 7379535385880762466334) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 882795697723179044) (lf 6376087583) (lf 6376087583)) (node (lf 3359007) (lf 945833994053369870) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3539291) (lf 134148338384916) (lf 40134926016521)) (node (lf 101166882300068) (lf 6420223621556246741008) (lf 137447141720138) (lf 101166882300068)) (node (lf 99740291233317385788735498) (lf 7600959373956556062766) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574799) (lf 7748263089678137262088) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 25840603766799) (lf 3506559) (lf 97861501337626) (lf 25840603766799)) (node (lf 102266796671155) (lf 7896026202248525037592) (lf 102266796671155) (lf 102266796671155)) (node (lf 119861130461395) (lf 1157503178686709768) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067032763) (lf 76967558938636) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1252047979033067543) (lf 900806791725080606) (lf 606246) (lf 1252047979033067543)) (node (lf 16711622809) (lf 9150422815860589019164) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 10805133332) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 675618016813301774) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870935) (lf 963880277192015939) (lf 134156257230956) (lf 34636696870935)) (node (lf 1564849) (lf 8043735266125826129950) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 11945787425) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 1125982378402168852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261177481) (lf 3211625) (lf 82470351716374) (lf 110512261177481)) (node (lf 130303739076749) (lf 7896107262643771342864) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 9371846809433940754486) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663525072) (lf 74773770223624) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 113811198697611) (lf 702645107102547992) (lf 137447141359642) (lf 113811198697611)) (node (lf 93091568025198314593222676) (lf 9372026936926361485336) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 639588121557712908) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067245805) (lf 1098955282677186572) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7896026205551422750854) (lf 927833887450095656) (lf 6979928102) (lf 7896026205551422750854)) (node (lf 4094124085) (lf 9372080982320913285148) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 882794047717539862) (lf 138003676356819) (lf 138003676356819)) (node (lf 3440913) (lf 882783596853903374) (lf 3440913) (lf 3440913))) (node (node (lf 855771900802154638) (lf 963886874261880867) (lf 1062947375842672690) (lf 855771900802154638)) (node (lf 680003) (lf 8855220874082240544808) (lf 680003) (lf 680003)) (node (lf 1810593) (lf 2105448) (lf 1810593) (lf 1810593)) (node (lf 3424565) (lf 90164919828500) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9530605707) (lf 3195253) (lf 882787997316579350) (lf 9530605707)) (node (lf 12752126127) (lf 7526974227183351070744) (lf 12752126127) (lf 12752126127)) (node (lf 1712209) (lf 9298140900131284402234) (lf 1712209) (lf 1712209)) (node (lf 138555110105300) (lf 107761266884616) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 82209907429036952849072136) (lf 963853888912908312) (lf 11006459940) (lf 82209907429036952849072136)) (node (lf 30239992635415) (lf 9371657643955939688476) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 1157540562351046668) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243663455) (lf 801717704452358156) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 972878685320454280) (lf 927837185984978990) (lf 129754318340146) (lf 972878685320454280)) (node (lf 16980091061) (lf 7895990176750040891422) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 115459526115354) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 7748434229762512535566) (lf 3408153) (lf 3408153))) (node (node (lf 417827) (lf 1144046255204073539) (lf 1062957271447322692) (lf 417827)) (node (lf 1695945) (lf 6641611587432091074604) (lf 1695945) (lf 1695945)) (node (lf 1621357445551554600) (lf 141299190513714) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3195205) (lf 851988) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 11074117765) (lf 3227987) (lf 7382581268) (lf 11074117765)) (node (lf 31338833174565) (lf 8043483056850111528976) (lf 7382827082) (lf 31338833174565)) (node (lf 114912455598217) (lf 9150539918246993887276) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788191944845393964) (lf 10805493864) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 112711552868493) (lf 3342715) (lf 7919157274) (lf 112711552868493)) (node (lf 11879686289) (lf 6641602569237720039448) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 9372026971011221946454) (lf 16174948497) (lf 16174948497)) (node (lf 140754200461496) (lf 1098953083654569992) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1243022086335823893) (lf 927827290380328988) (lf 90167336058916) (lf 1243022086335823893)) (node (lf 3825541145) (lf 6862999529118679597084) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 141296774529038) (lf 5973385241) (lf 5973385241)) (node (lf 3195139) (lf 801718802353127438) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069837) (lf 1116992771199516707) (lf 14093713490) (lf 51129237069837)) (node (lf 17114325175) (lf 8043618172535514284062) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 1318950) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 78072708399118) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188989886728896521) (lf 3440993) (lf 801723200399687702) (lf 1188989886728896521)) (node (lf 828759099802157192) (lf 7600833256674315042832) (lf 7919747176) (lf 828759099802157192)) (node (lf 59928551710733) (lf 7896161322331974303790) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438324271) (lf 74768535683080) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961593097067841052682) (lf 702640711203520528) (lf 97864454127642) (lf 9961593097067841052682)) (node (lf 1482805) (lf 9371765728147973521432) (lf 1482805) (lf 1482805)) (node (lf 119861130453138) (lf 725162012505718792) (lf 119861130453138) (lf 119861130453138)) (node (lf 1144052860663316666) (lf 945832893064839180) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 118207768879251) (lf 963857187447791646) (lf 901158) (lf 118207768879251)) (node (lf 11585104751533025091634) (lf 9371864809538799108124) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 51133398212635) (lf 17247830036) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 78073244631054) (lf 3178761) (lf 3178761))) (node (node (lf 52231030431771) (lf 1135017065582231619) (lf 16778215534) (lf 52231030431771)) (node (lf 1548465) (lf 8855419026968287068190) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 13154656324) (lf 761945) (lf 761945)) (node (lf 3522857) (lf 107756703137812) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7379454313395251101828) (lf 3244397) (lf 10066935830) (lf 7379454313395251101828)) (node (lf 1062946280693858444) (lf 7600977371862391160848) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062963875027648652) (lf 8855401025763917086774) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007157) (lf 7231862342004387381256) (lf 2007157) (lf 2007157))) (node (node (lf 7600842263877932630150) (lf 756688304778575896) (lf 1126034055449444378) (lf 7600842263877932630150)) (node (lf 134702591025317) (lf 6641539521041959993372) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 738678858970333196) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067180221) (lf 738667309669056524) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 48929945346069) (lf 1116985074618228776) (lf 7919452198) (lf 48929945346069)) (node (lf 4094074925) (lf 8043537107742221467678) (lf 4094074925) (lf 4094074925)) (node (lf 137453853442267) (lf 90170758299674) (lf 137453853442267) (lf 137453853442267)) (node (lf 3178773) (lf 97866064740366) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843072142) (lf 1144030862041055299) (lf 1125997771565383730) (lf 8191210140627843072142)) (node (lf 1459212463588810818) (lf 7379535391378320605224) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2105553) (lf 901153) (lf 2105553) (lf 2105553)) (node (lf 3391803) (lf 311316) (lf 3391803) (lf 3391803)))) (node (node (node (lf 24740957921293) (lf 3211639) (lf 82470754664470) (lf 24740957921293)) (node (lf 12752117902) (lf 9371648634557661675544) (lf 12752117902) (lf 12752117902)) (node (lf 5436465169) (lf 9372080998813587701818) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982617780) (lf 9127706632) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 97316511015049) (lf 1080947480969371672) (lf 11006754852) (lf 97316511015049)) (node (lf 65424633159703) (lf 8043537106642709839900) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856315822102) (lf 141296640311308) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 115457138711701987074490430) (lf 7748515293456293724172) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 32437539397643) (lf 1116988373153112110) (lf 137450899849266) (lf 32437539397643)) (node (lf 1564735) (lf 6715425577628246376478) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 141303082745882) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 882783597256802318) (lf 3522841) (lf 3522841))) (node (node (lf 1315079681179164706) (lf 5756068777307456864272) (lf 1126007667170033732) (lf 1315079681179164706)) (node (lf 1761487) (lf 6862999537914772619308) (lf 1761487) (lf 1761487)) (node (lf 7315742795) (lf 141300398473284) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 966676) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 141841429446666) (lf 3244363) (lf 97863917256724) (lf 141841429446666)) (node (lf 810742502202318980) (lf 7600743184681767469072) (lf 1126007667170279492) (lf 810742502202318980)) (node (lf 57730333745221) (lf 7896017206044386557996) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722712141) (lf 10805493834) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9887797112474236461066) (lf 3408249) (lf 82471291830294) (lf 9887797112474236461066)) (node (lf 7583703087) (lf 6862900447727854010392) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 9371927886321861476428) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 882780298721918984) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7674638256168252850316) (lf 1143997876691820568) (lf 801730901007810596) (lf 7674638256168252850316)) (node (lf 855785096552530070) (lf 7822194192156302082076) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122609976631447) (lf 88520215707662) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105473) (lf 1098955282677579788) (lf 2105473) (lf 2105473))) (node (node (lf 50031738740763) (lf 981883680853491747) (lf 13154238532) (lf 50031738740763)) (node (lf 4228309039) (lf 6863008537417445982238) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 17247944730) (lf 16980353229) (lf 16980353229)) (node (lf 3293467) (lf 9224254820455253835790) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122439) (lf 3424597) (lf 1098993765584617492) (lf 1122439)) (node (lf 57727649128457) (lf 6862900443329807499280) (lf 1099008059235991626) (lf 57727649128457)) (node (lf 50032947060747) (lf 9298276000423524368428) (lf 50032947060747) (lf 50032947060747)) (node (lf 138554573168844) (lf 1126029660020228204) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 7526974222789667537028) (lf 3473789) (lf 851994) (lf 7526974222789667537028)) (node (lf 1466419) (lf 7895990173451506008088) (lf 1466419) (lf 1466419)) (node (lf 1522263958689046594) (lf 9372063014101892137072) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69827377979451) (lf 639588117866725388) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1237015) (lf 1116978477548199964) (lf 945846089620799524) (lf 1237015)) (node (lf 12416639129) (lf 8043600157037493141532) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 17247289364) (lf 14564384969) (lf 14564384969)) (node (lf 3285391) (lf 1062927584632930318) (lf 3285391) (lf 3285391))) (node (node (lf 103364831715468) (lf 1080966172667043898) (lf 137453047332946) (lf 103364831715468)) (node (lf 499769) (lf 7600959365160463040542) (lf 499769) (lf 499769)) (node (lf 17114587355) (lf 6979633185) (lf 17114587355) (lf 17114587355)) (node (lf 3260709) (lf 82465117093908) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110512261111943) (lf 3162467) (lf 1098960780235325462) (lf 110512261111943)) (node (lf 11068532865974057410572) (lf 8043564121643404345360) (lf 137447141720174) (lf 11068532865974057410572)) (node (lf 100344237589254090412032012) (lf 9371765743541136310324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974385) (lf 74771756908552) (lf 1974385) (lf 1974385))) (node (node (lf 113809185431691) (lf 900799095143686160) (lf 1126007667169984538) (lf 113809185431691)) (node (lf 64324987412517) (lf 9298059816646293913624) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 882794046778015752) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329366109) (lf 675616914885754892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118208171532435) (lf 1134993975838007326) (lf 945853783786012710) (lf 118208171532435)) (node (lf 104466222637234) (lf 9371909845535072895004) (lf 104466222637234) (lf 104466222637234)) (node (lf 67626072694859) (lf 10805493780) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178765) (lf 738668409180684302) (lf 3178765) (lf 3178765))) (node (node (lf 86441664234464075638292494) (lf 954876376337989699) (lf 7748515314347014651954) (lf 86441664234464075638292494)) (node (lf 2105529) (lf 9372062969021915398174) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 1056842) (lf 1827033) (lf 1827033)) (node (lf 3457327) (lf 7382188052) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006739467) (lf 3309935) (lf 134150485868566) (lf 1006739467)) (node (lf 26941189316623) (lf 9372080975723843518480) (lf 26941189316623) (lf 26941189316623)) (node (lf 61029271330891) (lf 9372080996614564446262) (lf 61029271330891) (lf 61029271330891)) (node (lf 1675407239156768852) (lf 882780298319020040) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 9346855575561) (lf 819738699561877528) (lf 945846087204519972) (lf 9346855575561)) (node (lf 1098979476296319140) (lf 7600770212876601507868) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098999269854716114) (lf 17248124940) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445872513900345131196) (lf 107761535320076) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107194376) (lf 918828887084392492) (lf 129749754937382) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 7600833264370896437278) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 2105370) (lf 6241869901) (lf 6241869901)) (node (lf 3326229) (lf 129751902421006) (lf 3326229) (lf 3326229))) (node (node (lf 270353) (lf 1135024762163740739) (lf 9224317890641246437426) (lf 270353)) (node (lf 117111747289221) (lf 8855355982071061905448) (lf 117111747289221) (lf 117111747289221)) (node (lf 194620672196642) (lf 17248977012) (lf 194620672196642) (lf 194620672196642)) (node (lf 3408193) (lf 134148203528212) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 107759119400980) (lf 1138823)) (node (lf 98967590576260) (lf 5829873768000938803216) (lf 115455700910154) (lf 98967590576260)) (node (lf 12101532535098593320968) (lf 9297969755648862617644) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68727060930637) (lf 1098993766457311314) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787531) (lf 3506553) (lf 90166933094426) (lf 112709673787531)) (node (lf 7583703081) (lf 8043492068447412797464) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 9371927887421373104206) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 1062924286098489352) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161207443) (lf 756690503801831452) (lf 882795694300626980) (lf 14161207443)) (node (lf 104465954168982) (lf 9371720694350722990108) (lf 104465954168982) (lf 104465954168982)) (node (lf 1777753) (lf 9529729038) (lf 1777753) (lf 1777753)) (node (lf 1056881) (lf 9002956940865608237068) (lf 1056881) (lf 1056881))) (node (node (lf 10404369013426366930954) (lf 1144013269854871604) (lf 14093533258) (lf 10404369013426366930954)) (node (lf 8523341855) (lf 9150404802561591132190) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 11007172644) (lf 6376087639) (lf 6376087639)) (node (lf 3473693) (lf 1098956382189207566) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3359067) (lf 129750291808276) (lf 1122313)) (node (lf 97318121808009) (lf 8043492064049366286352) (lf 7919747146) (lf 97318121808009)) (node (lf 99739700883462732043010058) (lf 9371765740242601426990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1135039063399170220) (lf 141304022384758) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7527046286980976582788) (lf 3383707) (lf 966682) (lf 7527046286980976582788)) (node (lf 102816619602099) (lf 7896017195049270280216) (lf 102816619602099) (lf 102816619602099)) (node (lf 118211795902611) (lf 1319041) (lf 118211795902611) (lf 118211795902611)) (node (lf 13946297033705294348346) (lf 9002650696090946486284) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 47832447049751) (lf 819741997224189982) (lf 1125990074984284196) (lf 47832447049751)) (node (lf 16711622837) (lf 7822257242551085383708) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 107762944606228) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 675618011176157198) (lf 3350935) (lf 3350935))) (node (node (lf 990895282853224588) (lf 918844280247222339) (lf 966760) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 8043699237328807100446) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 10805428262) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 82468338319380) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261111941) (lf 3309923) (lf 738672810179985430) (lf 110512261111941)) (node (lf 130304007577741) (lf 8043618164838932889616) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 9372080995515052818484) (lf 114912724033677) (lf 114912724033677)) (node (lf 111225898279995991730552880) (lf 675614715862499336) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113811198713999) (lf 1116971880478433296) (lf 7382581274) (lf 113811198713999)) (node (lf 64325524299813) (lf 8855401009271242670104) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762089264516544363790356) (lf 1157554855733985288) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792889672658288700) (lf 9395453964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7896026205551489900690) (lf 783718698635870248) (lf 107759119400998) (lf 7896026205551489900690)) (node (lf 137451571470514) (lf 9371927859933582409756) (lf 137451571470514) (lf 137451571470514)) (node (lf 104576584825608357357961242) (lf 10066599958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 9224110705267177717774) (lf 3211535) (lf 3211535))) (node (node (lf 105014031999119) (lf 1117005965339246659) (lf 9002893911361545863218) (lf 105014031999119)) (node (lf 9445588753034933305504) (lf 6715398561528040243240) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 14093918290) (lf 1810649) (lf 1810649)) (node (lf 3309875) (lf 90162503909396) (lf 3309875) (lf 3309875)))) (node (node (node (lf 5033287691) (lf 3482023) (lf 801723204023762966) (lf 5033287691)) (node (lf 61026049777679) (lf 6715317487938654404632) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448463) (lf 8043735281518988918842) (lf 14027448463) (lf 14027448463)) (node (lf 139104933028021) (lf 1098953083654029320) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44531361882121) (lf 927825091357073432) (lf 1125990074983694372) (lf 44531361882121)) (node (lf 31339772698647) (lf 8855148809891132719132) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1157532865769537548) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 9396142092) (lf 2089087) (lf 2089087))) (node (node (lf 972865490711134344) (lf 1116987273641484332) (lf 11945984050) (lf 972865490711134344)) (node (lf 16980091067) (lf 6862972508620426952734) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 4966326298) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 137448483930126) (lf 3277079) (lf 3277079))) (node (node (lf 1319057) (lf 1117024657037197379) (lf 1125997771565678642) (lf 1319057)) (node (lf 116561655931012) (lf 9298239969427482083368) (lf 116561655931012) (lf 116561655931012)) (node (lf 66527500509225) (lf 16778535034) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522881) (lf 13153894420) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 9463472261) (lf 3457359) (lf 115454224449556) (lf 9463472261)) (node (lf 1324087980348203042) (lf 7379400270195359711248) (lf 115456640434250) (lf 1324087980348203042)) (node (lf 13490495625) (lf 9371783753541599313964) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314408012) (lf 141303082745960) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 112709673787525) (lf 3244411) (lf 6979633178) (lf 112709673787525)) (node (lf 11879702673) (lf 6420223625954293252120) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 9371909876321398472788) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445145505848) (lf 1125974681821200392) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190542357) (lf 900805692213190684) (lf 945846087204814884) (lf 46731190542357)) (node (lf 3825639465) (lf 7895990175650529263644) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 88520216346638) (lf 5973401625) (lf 5973401625)) (node (lf 2105585) (lf 76973733691404) (lf 2105585) (lf 2105585))) (node (node (lf 33537051025429) (lf 963870381587324982) (lf 16375513162) (lf 33537051025429)) (node (lf 17114325179) (lf 7527109338470707314718) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 90170758856740) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 8707809036785230168078) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 137447141720084) (lf 40134926082057)) (node (lf 96768365985928) (lf 8043537100045640073232) (lf 115456640614482) (lf 96768365985928)) (node (lf 1679437) (lf 8043708253324154880046) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 630578721601978376) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43432789811215) (lf 3539327) (lf 945853783786012698) (lf 43432789811215)) (node (lf 100067639189650) (lf 8855256894083166552088) (lf 100067639189650) (lf 100067639189650)) (node (lf 981902380739747986) (lf 88519813005320) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204578660539) (lf 9395404812) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1252047979033116695) (lf 918821190502998046) (lf 14093533222) (lf 1252047979033116695)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 115454224113684) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 9002686725987477143566) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915351) (lf 1080973869248479299) (lf 15838658668) (lf 52228882915351)) (node (lf 1564833) (lf 9371900839435329765406) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 11946696754) (lf 778333) (lf 778333)) (node (lf 3326247) (lf 2550349844) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261243017) (lf 3309929) (lf 1098960780235423766) (lf 110512261243017)) (node (lf 130304812884109) (lf 8043681215233716191248) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 9371864823832450269238) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753663525040) (lf 1098953083653931016) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 113811198828687) (lf 702645109250031640) (lf 115455700910106) (lf 113811198828687)) (node (lf 101716973740197) (lf 9372080980121890029592) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 141296639574028) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067245789) (lf 1125976880844062732) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1253401) (lf 1080956277062172707) (lf 129749620441126) (lf 1253401)) (node (lf 4094124077) (lf 6715371534432717832222) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967399051474) (lf 88520752971798) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3457297) (lf 78070291939342) (lf 3457297) (lf 3457297))) (node (node (lf 999887088878010510) (lf 1080980466318344259) (lf 97863917453362) (lf 999887088878010510)) (node (lf 1613893) (lf 7379508369780556333096) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 15838576673) (lf 1777873) (lf 1777873)) (node (lf 3359031) (lf 945846087204503572) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155085) (lf 3277173) (lf 945838390623420438) (lf 1155085)) (node (lf 11812593806) (lf 7895909108658213191704) (lf 11812593806) (lf 11812593806)) (node (lf 5436465229) (lf 9371927876426256826426) (lf 5436465229) (lf 5436465229)) (node (lf 138555110105268) (lf 9127411720) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 82209907429036952849055752) (lf 981868287690563608) (lf 115459727441956) (lf 82209907429036952849055752)) (node (lf 65424633258023) (lf 6862945485923151052828) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907479) (lf 141296640262156) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827243663423) (lf 7748434228663000907788) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 17044376608779) (lf 954858784151855150) (lf 11946278962) (lf 17044376608779)) (node (lf 12684992669) (lf 8043564129339985739806) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 141301337702426) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 801718805977251854) (lf 3424537) (lf 3424537))) (node (node (lf 1351717) (lf 1135043453861691427) (lf 107759522103364) (lf 1351717)) (node (lf 13893181575) (lf 7527055302971760164908) (lf 13893181575) (lf 13893181575)) (node (lf 1621361843598065704) (lf 107762944655428) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3227973) (lf 15838576660) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 13221601413) (lf 3277139) (lf 134148203823124) (lf 13221601413)) (node (lf 22542605918217) (lf 9371648630159615164432) (lf 134148204068938) (lf 22542605918217)) (node (lf 119310502109321) (lf 9298113870836938735660) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091597) (lf 137449758998632) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95118293049477) (lf 3375485) (lf 11945787418) (lf 95118293049477)) (node (lf 16174686381) (lf 7822194189957278826520) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 9372081014206750490710) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153058410180837560) (lf 74774710386696) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1243039678521868309) (lf 954848888547205148) (lf 1098968476817113124) (lf 1243039678521868309)) (node (lf 8120639529) (lf 8043591149838238384156) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 1098966829294845966) (lf 8120901705) (lf 8120901705)) (node (lf 3219847) (lf 882783596853755918) (lf 3219847) (lf 3219847))) (node (node (lf 85835946946058649289785356) (lf 1116992771199623222) (lf 129756465823826) (lf 85835946946058649289785356)) (node (lf 12819226783) (lf 8855274911780210950174) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 1056806) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 78073245270030) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188989886728962057) (lf 3473761) (lf 82468338352150) (lf 1188989886728962057)) (node (lf 1417261) (lf 9371720687753653223440) (lf 137447141654632) (lf 1417261)) (node (lf 59928820162629) (lf 9371927869829187059758) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438094895) (lf 738665108095533064) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593105863934074890) (lf 711647910458277904) (lf 107759119400986) (lf 9961593105863934074890)) (node (lf 31339638579237) (lf 7379535382582227583000) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 88519813054472) (lf 1744981) (lf 1744981)) (node (lf 138555311210682) (lf 76972793430028) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 100615985504407) (lf 981871586225709086) (lf 16375513126) (lf 100615985504407)) (node (lf 94905178124558541550665754) (lf 8043708243428550230044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978075) (lf 141303082745876) (lf 67626206978075) (lf 67626206978075)) (node (lf 3211529) (lf 738668406764765198) (lf 3211529) (lf 3211529))) (node (node (lf 34636696838159) (lf 1144024264971190339) (lf 16375529588) (lf 34636696838159)) (node (lf 1548449) (lf 9150566932148176764958) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 13154394180) (lf 761937) (lf 761937)) (node (lf 3391789) (lf 4966268948) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7379454317793297612932) (lf 3309933) (lf 115458787917846) (lf 7379454317793297612932)) (node (lf 1062952877965025420) (lf 9371864802941729341456) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062970472298815628) (lf 9150548930943806783542) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 68727597867093) (lf 738665110645800968) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842271574581174410) (lf 774702703288090648) (lf 137447141720090) (lf 7600842271574581174410)) (node (lf 134702859460773) (lf 6715326497336932417564) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 1157515273583230988) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664527069) (lf 8707601870102859120652) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31337759285257) (lf 1134999473396146216) (lf 137447141359654) (lf 31337759285257)) (node (lf 4094074909) (lf 9371702681051725103134) (lf 4094074909) (lf 4094074909)) (node (lf 137453719216338) (lf 17247289370) (lf 137453719216338) (lf 137453719216338)) (node (lf 3195157) (lf 107761669537806) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 981902372551442499) (lf 945853785262669874) (lf 1318945)) (node (lf 1459212463857246274) (lf 8043618178033072422952) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1712289) (lf 1319022) (lf 1712289) (lf 1712289)) (node (lf 3440955) (lf 107756703236116) (lf 3440955) (lf 3440955)))) (node (node (node (lf 42333143965709) (lf 3252619) (lf 1098960780235718678) (lf 42333143965709)) (node (lf 1450033) (lf 6198817661073102192664) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 9371864833728054919240) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511255) (lf 134149546344456) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697059465) (lf 1116976278524944408) (lf 134151425392676) (lf 114908697059465)) (node (lf 93694038668630720082395158) (lf 9371702679952213475356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384979) (lf 1157559254048997388) (lf 14564384979) (lf 14564384979)) (node (lf 140754603163870) (lf 8707745985290935238668) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 50029725442059) (lf 1135002771931029550) (lf 13153943620) (lf 50029725442059)) (node (lf 4228341815) (lf 6862999530218191224862) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 10805428250) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 882783599270068238) (lf 3162395) (lf 3162395))) (node (node (lf 1315079681447600162) (lf 5829855753602429288464) (lf 8707809066472044118084) (lf 1315079681447600162)) (node (lf 1761415) (lf 7379508371979579588652) (lf 1761415) (lf 1761415)) (node (lf 8255299691) (lf 115459526115402) (lf 8255299691) (lf 8255299691)) (node (lf 3424585) (lf 16778215444) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1106053) (lf 3260747) (lf 1125997771565187092) (lf 1106053)) (node (lf 98967590600869) (lf 7822104113566684741648) (lf 107760059269188) (lf 98967590600869)) (node (lf 57729259970569) (lf 8043591158634331406380) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 8658010186) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9887797121270329483274) (lf 3424633) (lf 1125982378402889750) (lf 9887797121270329483274)) (node (lf 3288702993) (lf 7379409281792660979736) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 9372026965513663807564) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 882780300735184904) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7674638256168252850312) (lf 1143997876692082712) (lf 801730901544681508) (lf 7674638256168252850312)) (node (lf 104465954169010) (lf 7895981168451274506268) (lf 104465954169010) (lf 104465954169010)) (node (lf 14430134423) (lf 738678859104550926) (lf 14430134423) (lf 14430134423)) (node (lf 1056895) (lf 76973733396492) (lf 1056895) (lf 1056895))) (node (node (lf 50031738707979) (lf 1080962874132160564) (lf 134153572876356) (lf 50031738707979)) (node (lf 4228309023) (lf 7379517371482252951582) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 141304022384666) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 945833992576909326) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3539285) (lf 7382827028) (lf 10134610055)) (node (lf 57728185999369) (lf 7379409277394614468624) (lf 129750291808330) (lf 57728185999369)) (node (lf 58829040082955) (lf 9372080991117006307372) (lf 58829040082955) (lf 58829040082955)) (node (lf 138554573168812) (lf 10805493870) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 15838576666) (lf 7527046280383705464964)) (node (lf 1378131176279400482) (lf 6715425574329711493144) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1522266157712302146) (lf 9372081028500401651824) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 68727731871803) (lf 7748272099076415275020) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 30238650343447) (lf 1116978477548462108) (lf 9224317882944665042980) (lf 30238650343447)) (node (lf 16711622839) (lf 9371765730346996776988) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 270356) (lf 16711885015) (lf 16711885015)) (node (lf 3293443) (lf 78072707710990) (lf 3293443) (lf 3293443))) (node (node (lf 120957017759884) (lf 1116994970222805027) (lf 15838576744) (lf 120957017759884)) (node (lf 499761) (lf 7896107270340352737310) (lf 499761) (lf 499761)) (node (lf 14967070879) (lf 8657895462) (lf 14967070879) (lf 14967070879)) (node (lf 3309861) (lf 82465922400276) (lf 3309861) (lf 3309861)))) (node (node (node (lf 84122371432581) (lf 3195235) (lf 82471291142166) (lf 84122371432581)) (node (lf 90673421238059478307602444) (lf 8855220860888101011472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 8043618184630142189620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946281) (lf 74773770174472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96216999387271) (lf 927820693310562320) (lf 115454224449562) (lf 96216999387271)) (node (lf 64324987412501) (lf 9371846792941266337816) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995510293) (lf 1157540562082611208) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 675616916899020812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118209782210711) (lf 1144001175226703902) (lf 97863917256742) (lf 118209782210711)) (node (lf 1126004373065261234) (lf 8855419025868775440412) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 50033349713947) (lf 17247944724) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 8707601871202370748430) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550798358) (lf 963883575726948419) (lf 882803390479368242) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 9372080983420424912926) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 2105418) (lf 1827025) (lf 1827025)) (node (lf 3162419) (lf 134148203429908) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1812045835) (lf 3408241) (lf 10067296278) (lf 1812045835)) (node (lf 61026184060967) (lf 5829873772398985314328) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556239) (lf 8043699252721969889338) (lf 61028197556239) (lf 61028197556239)) (node (lf 1675405039931916340) (lf 74771757056008) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 26939175854093) (lf 900803493189935128) (lf 90167335764004) (lf 26939175854093)) (node (lf 1098981675319574692) (lf 7822131141761518780444) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098997070630109380) (lf 1157522970164740108) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445872513900345000124) (lf 9395847180) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101715094462601) (lf 954857684640227372) (lf 134148204118054) (lf 101715094462601)) (node (lf 12685107381) (lf 8043555122140730982430) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 97867339808794) (lf 8389369947) (lf 8389369947)) (node (lf 3162391) (lf 9530359822) (lf 3162391) (lf 3162391))) (node (node (lf 1319071) (lf 1144031961552699459) (lf 97863917699122) (lf 1319071)) (node (lf 116561924391109) (lf 9371864816135868874792) (lf 116561924391109) (lf 116561924391109)) (node (lf 66528037642313) (lf 966689) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440961) (lf 7919157268) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1062957271447273492) (lf 1204359)) (node (lf 30239724216359) (lf 6198808649475800924176) (lf 1062964968028782666) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 9371756731943835041836) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727060930605) (lf 1157559258746617938) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049483) (lf 3539321) (lf 311322) (lf 95118293049483)) (node (lf 7583703057) (lf 8855148807692109463576) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 9372026966613175435342) (lf 14027448465) (lf 14027448465)) (node (lf 66528306077753) (lf 74774173270024) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 774704902311346204) (lf 9002893903664964468772) (lf 14161436819)) (node (lf 104465887019158) (lf 6862972507520915324956) (lf 104465887019158) (lf 104465887019158)) (node (lf 5973401685) (lf 10805690382) (lf 5973401685) (lf 5973401685)) (node (lf 2105599) (lf 945832895481266188) (lf 2105599) (lf 2105599))) (node (node (lf 10404369013426501148682) (lf 900819985864613942) (lf 852042) (lf 10404369013426501148682)) (node (lf 12819325111) (lf 9297978755151535980574) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 11006910500) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 78073245024270) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 7919747092) (lf 22541666230281)) (node (lf 101716168319113) (lf 9371657637358869921808) (lf 134148338384970) (lf 101716168319113)) (node (lf 99740291179273090748661770) (lf 8043618181331607306286) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 76974940848136) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1171471) (lf 3408255) (lf 16778215450) (lf 1171471)) (node (lf 100617462112403) (lf 7379517368183718068248) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410819158163) (lf 141303082745889) (lf 120410819158163) (lf 120410819158163)) (node (lf 13946306040904549089338) (lf 639588120819515404) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1252030385236410391) (lf 819741998096760862) (lf 11945787430) (lf 1252030385236410391)) (node (lf 12416524441) (lf 8043618171436002656284) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 141300398063636) (lf 14564368537) (lf 14564368537)) (node (lf 3416479) (lf 675618014397382670) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 954873077803057187) (lf 16778215528) (lf 1302559)) (node (lf 1564861) (lf 9371864810638310735902) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 17247879206) (lf 17114587343) (lf 17114587343)) (node (lf 3227943) (lf 82470754238484) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001391241) (lf 3342691) (lf 10066640918) (lf 92919001391241)) (node (lf 103915460010125) (lf 7600959357463881646096) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 8043618185729653817398) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279994892218925104) (lf 9127018504) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 96217938911371) (lf 1116971880478695440) (lf 134148203823130) (lf 96217938911371)) (node (lf 64324987297813) (lf 9298122867041077215256) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 1157559253780561928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672121417788) (lf 882782497342177292) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7896026202252887867526) (lf 900812289283219496) (lf 107759522054182) (lf 7896026202252887867526)) (node (lf 137451705688242) (lf 9372026939125384740892) (lf 137451705688242) (lf 137451705688242)) (node (lf 104576584825608357357895706) (lf 10805755926) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 9529769998) (lf 3244303) (lf 3244303))) (node (node (lf 122606218043535) (lf 1135020364117164099) (lf 945853783786209330) (lf 122606218043535)) (node (lf 565315) (lf 7379481348182792060968) (lf 565315) (lf 565315)) (node (lf 1810641) (lf 852001) (lf 1810641) (lf 1810641)) (node (lf 3326259) (lf 11006148628) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033385995) (lf 3506545) (lf 801723204426416150) (lf 5033385995)) (node (lf 11142328850567662002190) (lf 6862891440528599253016) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14966972559) (lf 8855419042361449857082) (lf 14966972559) (lf 14966972559)) (node (lf 136905641074869) (lf 1125974681820905480) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907356971112272592904) (lf 954846689523949592) (lf 97867541135396) (lf 82209907356971112272592904)) (node (lf 65424767508519) (lf 9150296715071022415900) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254355) (lf 88520081883148) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827243729007) (lf 9396207628) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 972878685320454294) (lf 810743594935025710) (lf 115460666966066) (lf 972878685320454294)) (node (lf 12685058221) (lf 7379481342685233922078) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 8657649690) (lf 6241820701) (lf 6241820701)) (node (lf 3293463) (lf 7231925395697705566222) (lf 3293463) (lf 3293463))) (node (node (lf 303139) (lf 1135039055815114819) (lf 945863679390859332) (lf 303139)) (node (lf 116561924366468) (lf 9372026945722454507560) (lf 116561924366468) (lf 116561924366468)) (node (lf 1621361844068098120) (lf 17249026170) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3547567) (lf 606228) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 11074084997) (lf 3162451) (lf 6979928084) (lf 11074084997)) (node (lf 1384489) (lf 7600761199080276983824) (lf 1126015363751493706) (lf 1384489)) (node (lf 14027399305) (lf 9371864818334892130348) (lf 14027399305) (lf 14027399305)) (node (lf 13429788193594314407980) (lf 10805428328) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95118293082253) (lf 3277179) (lf 129749620146202) (lf 95118293082253)) (node (lf 16174686383) (lf 6715371531134182948888) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 9372026969911710318676) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955257345633878072) (lf 945830695518486536) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46732801155093) (lf 900805692213452828) (lf 90166933405732) (lf 46732801155093)) (node (lf 3825639449) (lf 8043564128240474112028) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 141296774479886) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 675618010907705358) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069845) (lf 981884780365135907) (lf 966730) (lf 51129237069845)) (node (lf 12819292335) (lf 7600896314765679738910) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 141298250874916) (lf 8523604055) (lf 8523604055)) (node (lf 3440927) (lf 945833994456023054) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188972293469110281) (lf 3375457) (lf 82465922433046) (lf 1188972293469110281)) (node (lf 101166412497032) (lf 6420241635954756255760) (lf 115456640663634) (lf 101166412497032)) (node (lf 59928551710789) (lf 8855364992568851546158) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856700463) (lf 9002641686692668473352) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863553039) (lf 684626310546522128) (lf 97863514603546) (lf 43433863553039)) (node (lf 102266662445202) (lf 9150404799263056248856) (lf 102266662445202) (lf 102266662445202)) (node (lf 117661972979858) (lf 74775447896072) (lf 117661972979858) (lf 117661972979858)) (node (lf 139654890217690) (lf 882782497342128140) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 87421443301523) (lf 927828389891956766) (lf 852006) (lf 87421443301523)) (node (lf 34638576115739) (lf 9371783744745506291740) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 141301337702420) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 9529671694) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870927) (lf 1117002666804314147) (lf 16375513198) (lf 34636696870927)) (node (lf 2105535) (lf 8855401012569777553438) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 17248436274) (lf 778329) (lf 778329)) (node (lf 3424553) (lf 213012) (lf 3424553) (lf 3424553)))) (node (node (node (lf 6198790635083801870468) (lf 3342697) (lf 97866601611286) (lf 6198790635083801870468)) (node (lf 846773498580074636) (lf 9150485859658302554128) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1062970472298815684) (lf 9371873831031705026614) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140753663295664) (lf 738665108229881864) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 6420178585566483398790) (lf 711652308504789016) (lf 7919747098) (lf 6420178585566483398790)) (node (lf 103915996995749) (lf 6346391615862070296604) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510330785989) (lf 1157507577001721868) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067245757) (lf 90169349013516) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13745439023113) (lf 1080956277062393896) (lf 7382581286) (lf 13745439023113)) (node (lf 4094124061) (lf 7379454321087469649950) (lf 4094124061) (lf 4094124061)) (node (lf 122060556427474) (lf 88520753217558) (lf 122060556427474) (lf 122060556427474)) (node (lf 3490065) (lf 1062927584633077774) (lf 3490065) (lf 3490065))) (node (node (lf 999903581619609750) (lf 1117009263874179107) (lf 1098976173398507570) (lf 999903581619609750)) (node (lf 46734412161093) (lf 7896026211044618059816) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105561) (lf 15839010924) (lf 2105561) (lf 2105561)) (node (lf 3522871) (lf 1098968476816801812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 15944059559947) (lf 3309941) (lf 82470352011286) (lf 15944059559947)) (node (lf 104465417232526) (lf 8043483061248158040088) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465225) (lf 9372026955618059157562) (lf 5436465225) (lf 5436465225)) (node (lf 136355885252788) (lf 115457848393736) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 79724190736521) (lf 981868287690825752) (lf 11006705700) (lf 79724190736521)) (node (lf 65424633258007) (lf 7379454319987958022172) (lf 65424633258007) (lf 65424633258007)) (node (lf 12617996333166656897046) (lf 1157554856002420748) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 115457138711704186634616894) (lf 801717706868277260) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437673631771) (lf 963865983540813870) (lf 134152364916786) (lf 32437673631771)) (node (lf 16980091053) (lf 8855220868584682405918) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 10805379098) (lf 14832853205) (lf 14832853205)) (node (lf 3473689) (lf 801718806379905038) (lf 3473689) (lf 3473689))) (node (node (lf 29140078370853) (lf 1135043453861691459) (lf 1098986069003157572) (lf 29140078370853)) (node (lf 1761481) (lf 7600842279266732589100) (lf 1761481) (lf 1761481)) (node (lf 7449976939) (lf 141300398358596) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 901140) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 13221798021) (lf 3293523) (lf 7919452180) (lf 13221798021)) (node (lf 57727112241189) (lf 6198817656675055681552) (lf 7919697994) (lf 57727112241189)) (node (lf 972891882211803272) (lf 9298122878036193493036) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139104396091565) (lf 141303082762348) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835717) (lf 3391869) (lf 13153894426) (lf 112711552835717)) (node (lf 11879653521) (lf 7895981166252251250712) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 9372026973210245202010) (lf 1728595) (lf 1728595)) (node (lf 140754200232120) (lf 639588114242846732) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10182981059645553180693) (lf 963856087935901724) (lf 90167872929828) (lf 10182981059645553180693)) (node (lf 8120639513) (lf 9371756723147742019612) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 1157559254183215118) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 78070291791886) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280084) (lf 1135007169977540662) (lf 14093762642) (lf 85837127663781805736280084)) (node (lf 17114325167) (lf 9150422816960100646942) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 2105382) (lf 8523603999) (lf 8523603999)) (node (lf 3178789) (lf 1098956382189502478) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152083657228297) (lf 3490145) (lf 945838390623027222) (lf 9740205152083657228297)) (node (lf 33538124849165) (lf 7379481334988652527632) (lf 134148338385000) (lf 33538124849165)) (node (lf 59929625468997) (lf 9372026949020989390894) (lf 59929625468997) (lf 59929625468997)) (node (lf 13503584177088541573198) (lf 74769340989448) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 9961593105864873607183) (lf 756683906732064784) (lf 107759522054170) (lf 9961593105864873607183)) (node (lf 31339638579221) (lf 8043618169236979400728) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 738678858701897736) (lf 64327135158341) (lf 64327135158341)) (node (lf 139654822838458) (lf 76973196083212) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 118208171548823) (lf 1080950779504255006) (lf 966694) (lf 118208171548823)) (node (lf 11585104751533025091610) (lf 9371873816738053865500) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909905995) (lf 10805428244) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260681) (lf 90169483231246) (lf 3260681) (lf 3260681))) (node (node (lf 52228882882575) (lf 981896874993221699) (lf 137455329034356) (lf 52228882882575)) (node (lf 2105533) (lf 9298140884738121613342) (lf 2105533) (lf 2105533)) (node (lf 1056861) (lf 17248583748) (lf 1056861) (lf 1056861)) (node (lf 3506477) (lf 115454224056340) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7379454317793767399558) (lf 3211631) (lf 10067181590) (lf 7379454317793767399558)) (node (lf 1062952877763625100) (lf 8043708236831480463376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 9371909859828724056118) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727597867061) (lf 7748371176069194350600) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7600842271574581174406) (lf 783709902542848024) (lf 11006165028) (lf 7600842271574581174406)) (node (lf 846777897163571364) (lf 6862900449926877265948) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134705007206597) (lf 141296639721484) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664527037) (lf 9395552268) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84628054144109948558278664) (lf 1144006672785104936) (lf 115456103563302) (lf 84628054144109948558278664)) (node (lf 8389107765) (lf 6420241643651337650206) (lf 8389107765) (lf 8389107765)) (node (lf 137453853434066) (lf 270362) (lf 137453853434066) (lf 137453853434066)) (node (lf 3227925) (lf 9530064910) (lf 3227925) (lf 3227925))) (node (node (lf 270367) (lf 1080981565829988419) (lf 8707809056576439468082) (lf 270367)) (node (lf 117111747322053) (lf 9371783751342576058408) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445732885817342951584) (lf 2105454) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522875) (lf 4966367252) (lf 3522875) (lf 3522875)))) (node (node (node (lf 42334217707533) (lf 3277175) (lf 82471291535382) (lf 42334217707533)) (node (lf 3288719405) (lf 6346391613663047041048) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 9298122893429356281928) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511223) (lf 9127772168) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114908697043081) (lf 1116976278525206552) (lf 11006820388) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 6641602571436743295004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 88520215658510) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754603163838) (lf 945832893065281548) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 50031738724379) (lf 1144009971319988270) (lf 115461874925636) (lf 50031738724379)) (node (lf 4228341807) (lf 7822230222052832739358) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 17247879194) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 882783599672721422) (lf 3195163) (lf 3195163))) (node (node (lf 99517413531813) (lf 6198790635077291409424) (lf 945863681806843972) (lf 99517413531813)) (node (lf 117661570236550) (lf 7527082324569524437036) (lf 117661570236550) (lf 117661570236550)) (node (lf 7449960523) (lf 17247830090) (lf 7449960523) (lf 7449960523)) (node (lf 3457353) (lf 97861501337620) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p33308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d567078e14a6a70c7418f8bd900aa2aea9a8c28d051e2f640298a4aa69f175c1e583c502e54d36707870f0e2a31843888c6507be4d2e62a860d1c294d2624380f4a68f0a3c243864ea68b0d7c368534386ca15d434b86d1110a4d06450889e9c1f383c6e9533da666292c017933b82e62aea999c5db07960f2404d8108a5b71e9c3fcc8350ff1383e387871318c61c5463087110bd22f6499d8e0f0e1e1c4c631871118ca1c5463085e917b20f1431392db26663112707ce0f0e1e1c54630871318c6179c62985e917b2043c15a87150e220f241e286270c4a07fc11d8045009a004c04992de9c1f1c3c38a8c610e26318c2f38c530e224cf431386251c1e0f7c995c7110e1e3194389932b18c5383e387871518c21c4c63185e917b20f141df8e0f267f07fc174477b8e6e1dea707c70f0e26318c3888c65188a197c70785d70ba213846fc8c590982350a99ec70f0e2a31843898c630bd22f64388933b8c4e4ce6389871107920f1433a81ff04654cde1ef8672a66b07fc16f4d479a8e1a3469d53338cbe3792998c5e71ba54cbe0bf86a71b0d4cb62f287f111222112995cc590cba3792994c7150e22189a993c5d707960f140b7802302e54c962e883cb077e06b2991c3bf076e1c841a449eb8bfe0f4437789eb0bc94c861e8806d085d4c7e38a87110c494c762548723800a20744318722a637176c2eb801d002a107a38bc005007a1cec38b531980764c5e3d5873b91221cea98ac3c9076e009c13853138e1e16bc2ef531187260762585d31106b20d54585531196020d8c59a530f875a1a5497487e6a61b34940d1530b876e17240ec52c98b824b244558836a61307a40d452ff83d215f497f530783d20dac1c783cca60b12dc2ab5303816e02d454053018522097297fc5a30bbd4bf629584e499db168c97b8ba48cb31c5424b865899d333a467683cca5f70f7c2bf8458a5f31c5432c52f78aee15e41f752f5951202cc5514c338fca0eb25d2c48b0826177a5b7cba5016e02d45b74ba5974a02cc61952e3a5c60eb2979c1ff04754bc61fa8012a5df0bcc7f352ed8a263492975c73710854ba639888869a4b17043c488a110710676692819ca5cf22843de52e583d2161c05081aa907f228441148138e6a20fc2e047bf8ae2184c12384490f7e210440952e38fc622ae45688aa8eff1dfc3b4c8930ed14b8645087d099bb14c434f478190fa1e0266dc29906de07fc66e8cdb07994b7e14c836f03fe095a96ec1eb25a6175c1e647d383460b4c3c588890fa54b6e0ff836f05c105ae0f5816a83a7079c0e952d98a56124496bc3df083d34963c783ad0e6a1faa691cd231a4a0f326cfc5850dd5366e6cd8d9f07994aa69548768a5ab17ec7fa4d2b9a5234ac1e652d383d605c2968c1e70726074a3d6d2a90f594b3e953881a913320d444c52cda49e200a3d7c7af259721f43a747d9915a1f6237dc7070b361bea964c7070df54b1e4508788a58b1c3432692c3875a21ac43687e8a5831c243868616a57f228443352bd90fa2252414c8ad105121664488858a5774a341084847908e179295cc7b10edb218c3b652b78bb6174401180130032005423052b587920efc00f801d04c14ace3cf87aaa50b01c494247b58e2a1c44219842d0bf610d43128dd88e5b1cb43da474d91261d32958c5070056054a957c01907d54ab63918004a557006400952a991262062953c87d10091c86388870f0e421ada952c06725470f74950c7f10e324a7e38b8004a53b1fc444887c6a4fb07c493e47a98e5a1ea2390c5d10b921c842ab44a787a6129a94dd26d102d499e002926703f94a660338193031a048c3be875b91221d6a94bc0670326063210ac1f104294a561e9865f0cba0aa494584a6903f20d440f5291a5221792949c5e5094e4a46425928f90c62072946c5e50f5a224c423528b903e20d43e6421584da0852390c7110e1e1c8435c5289843e084a943c1f105ea36fe2f28dbf05554a1600e8012a507064c0915281a49e1f2238ec2a70f921c743d68212a4ff136c339527d85ea0aaa93dc84b0bc949be3e3879f91221e7a92ec2c505511d164488744a4b70f442fd9272a4970b1c2f282a91b7f212c688c8630f951c7e43e871e97a7010c08347218e42377a5e5c07101b51c861df83b7068a14dc38a87111796189439085ff1b8d1c8621a853717a61c84424925d1b8d2f4e4028d651b8e0f4403784309797043c0f8924b1796496c4248721100a35946e38dd907a22f4c0378431086636fc21d8467003e339493b8d10a4b7496c1e88dc6a4b7492c92d524d8e261c4416c867497db49bc2194bcba49a2f2a5e9c3d517a52f9641a880897a7492c6b28dc71bb236fc03783d1086e49ca5e5c3c5079208cc1df8259076e09cc38a87110bb617446ec8d911ba6191c5f68bcb17a6184c120826d17ca3394688845724f3007493bc07124eb00a400952738862201439092718e3e0012937d257100949b644887f0a4d70f442f25269842a496692c87ac8e53179442687278e521c9c00252678f3e224438b526580de090421d926383260222930c0710042004a92fc071002549761e8925b83e2179292cc71d0e371c6c00252578e42495642485e4a4a7141c25d525190fa2122927c8930f5949366e9821f1b21492e2fb8dd8a49307c410a524783e60a9a251c3d30945) (ReplayFast.packedGroup 6 0x297498f8711191617441e583bf182e183c67b807b1039314e2ed83cb0792014c084481d835a2cea3e5c3bf263e0f243878715190e1c446458e150c1e097460b42a78f96207415386810949311642285e49823144c34b4bd997ce17a46e948678e221c54433862c978b1c4c3878c890e22322c1e283bf0cb6197c1748c48976b1e24450877290d71ccc4354b7982e62b225b4c3c5077e28be32d82e890d31a843878711191617442e483bf076e0d2c2ad8c690d4e3212433c3c9077e095a188c3c9077e09620e0c191047a183c03d80ad19ed031e09280a1024e219c18887150e261c4438787050ba20f2c1df80c70cb607045e38bc3178a179c9a1869715e6221c0d6873110d2193c144828f16d2025c5174b5d8d2e103c44587ff90da1ffa58fc7130e2219d2063c1250142049c433812b018e070438a87130e221c3c5e38bc3178a2ed42f3865d1c31070609281c09497045c08a8b1e90cf1c5438785c907960edc241848508ee2f0c5318c8f0196076a063c5d70ba213ac27287150e1e176c2e483cb07920edc43380c703b62ee45e184ad05120a341478b6916ba28bc0838105011600540208012818f175c2e884eb09ca1c5438785db07960f240e08bb9178612b4142828f16f228bc06380c300264a1400c810890cf0f540e087150e261c3c3828bc3178a179c207864f0ffb1ff44448868838317241e583b703ad028638a87130e221c3c38285d70ba231946308c6318ae314c241851d0bce316471180a118220a24307864f10d21cc43fe88670382103a433c86700ea1c3c6f28abb18ae314c2ed83cb079200b401881091495219e387871518c2315c62984830e26318c2f3871118ca0284608860f0e0a0a2432788670e5e1ef47118e0f1c42197c6228363078a0efc1238b2783ea0ba2050c70f0e2a31843898c6318ae314c2f38e0f0e223194050934a83830f5427540a18e1e1c4c6318de515760c7c0f18c5718a6147438a8c6109064ad45ec80a101362c9c525828f26921d4c3aa87310e661dd43f4883d0382058a5ecd2b50e1e1c4c631871118ca315432f8c451bca2aec18f871518c2315c62985e70a3a120c70785db0ba20f241df846104c20f540fa81ff081e2f64400828d04561eee39b87ba98ab1c3c3898c631bca2aec18f8e230e2a318462b8c530bce14742418e0f0e22319438285db0ba2388434b860d1116315439987ff256a103c99583d508c14ad63878de51576315c629802d00624ccc5254de59c4637949a88e2318b2315c707870f0e26318c3888c650bae17441e483c5077e197c62284eb05c64ad495b83eb012609729a8c70f0e2a31843898c6318ae314c2f38e0f0e223194608860f1c294cf60ff8258a65701d4387871518c21c4c6318c5718a6179c28e84830e0a0c7c34b88870e624cac0f18753164e025c525828f01e94cae03a870f0e2a31843898c6318ae314c2f3851d0e223194382934326561834525809b18a94ade2eb83cb078a05bc993810b0025388e387871518c21c446328e0f0e26318c62b8c530bce38543068c550c1e304432d851d0bae0f2c1e283bf1c4601d404d80a10126292c593932b0cea0c7418f8bd9157607fc0b9816f05be042c95b4e238e1e1c54630871318c6315c62985e70e2231947078e150c1e30441e483bf04b93166387871318c61c446328c590cba4d346f24c579c1e1c3c38a8c610e2231947118c550c1a315c016871318c60f241e28e150bd208e45ec4e2398ae00b42ed85d725ae1c3c38a8c611c462f6462b802d0e2231942eb83cb078a4d44307933d18214d46388870f18ca1c4c6318c590cba383c710934d8e261c44339533b87be13aa995c7110e1e31941b285750e2a3184243828f03ca1c4c631870507961a5c44288870e5e1cc43c487531076068407885c1037202bc9858b909c47315c0168ccd87920f1411c4c579c1e1c3c3898c630e2a31843888c650bb6175c1e483c5267617a45ec8c57199a107c11d860f0c1a304462a81ff07be311433d865f199d315e387871518c21c4c631933b0bd22f64707871118ca1c149a8935300aa014c55d8a4b03c61484243932b18aa15c4306934d00ea03d43a887530eaa1d5c39787310e661cd44068775107a21bc22381630b82192c2328c5707e2317c27a8e22a69b1c3c38a8c610e2231943068e0f19ee01f49ab532b8e1e1c54630871318c64cec2f48bd900a6292c02a8abb26a64d4470785db0ba24d3423083df26aa4cac608807b26af4c94593532b8e1e1c54630871318c617a45ec8e0f0e220f241df8261265607fc33d53558e221c3c632871318c6316432e8e0f0e2a31841e483bf19ee33f4307867b182207fc130534d8e1e1c5463084870e26318c29081e30e22319403a80f50ea21d4c3aa872f0e621ccc3de87750fd220f40b181c1164e0284608860f06c609120e0c1250e221c3c63287050b920f2c1db857506ca17041d681c103ae2e4299dce0f0e1e1c54630871118ca176c2e893550c1a315499d9357269a115a99dc70f0e26318c2eb83cb078a0c7c9a9933aa6af1c3c3898c6318b21c44632865d26ae19cc66753578e1e1c4c6318c590a321c44632865d0e0a1a5c44587330f72221c39887530e2a31849aa860d18aa183c6088e0f07920efc9a8934904c207d470c822b0cf607fc5ec534980ea026c52581e52691)) (q (ReplayFast.packedGroup 6 0x58c3f3877591121dd2256c5c907960edc08581d685fb1f9c1d642af999e055c6a14145879601c4985404180821c543878713194a3214157889d0026042c17e8bc3028605140508c9b0d0236146d88df30e424c8c716833918ed0bf6388870f0e2a329c1df82af190a010444e80130ba20f2c0d48b4f06ca0bf456984ad0cb6042c0928713194a0c7c29081e30e0a0f241e283b7190e1cbc3b987e5110a058c34b802d04720c1c5f780a1044a315a643c7110e1e1c5465383bf055e3214020889d002617441e581a9169e0d942ba82fd15a612b432d810d03c601d438285c90f12227c0d086cd02f21a84525c559193d227638a87110e1e0f2c1e483b700e22274138930b187e2f0c0598a63011a022c3ebc1bd0c5a18446ec44ad8e221c3c38a8ca70e2632942eb85d107960f141df810b021a0b8c27281a91896325c525865f1a850abe64280410e1e1c5417e8ad30b920f2c1e283bf076e35443eb889d0026321c64484ad055e0b8a256c7150e261c4438785d70b920f141db924d060a19cc050812b193612b42854c898e2a1c4c388870f189619d4388870f0e2a329c3898ca50cbe17441e583bf191d321e387871505fa2b4c6a887d7113a010464280130e22329c3898ca50ba20f2c1df8c871896197c6448c8f9a86044c0d48b4e99130bf46a8870f0e2a2b4c3eb889d008232140098b1f190f1c5438785c907960f141df83b705be0abe15780a103ae049c5e14c8585fa0f241e2801b002a08c498d87bc913b1c443878715194e17442e483bf076e01c468587210696156c6908c770d4e327a3ebcd510e1e1c542e483cb076e02bc0ed8bc303623592021c10f05c501063eb80290e1e1c4c38a8ca50bb60f2c1e48107008601045648dd28faf0094666870f0e2a298c007800d000e0bf456981e300ea2fbc017828b004a1ef43eb87310ea603d423d92f1191d1f5e017870f0e261c54652831f0a42078c3ba8163024a003c00680070e2a1c3c2e483cb076e4bc40148c8f1966076c05a8bc28e73078c0b280f505ff1dd4444875285fb4c9c63e82fd024a1c5438789f10e22329c3898ca50e0a04dc629813b0272042c0868bc3169e326c05085130d020c4c1c38d851c2237cc0bc8177252a31dc3499323111e0bfc39b87d685fb321463e812500ea1c5438785d10b920f2c1e483c5077e0edc009807118a64c2c5a78bc3190e0bf405081411936166439c8179193e156c3c9c7211b351ce6388870f0e2a329c1b2857503c21c141df83b703421e1c3c787390e6a1e4c45381c70d9a0e04350834b18ed0bf6388870f0e2a329c1b2857503c21c142e885c9070e0bf40d087870f1e1ce439a8793114e071c36685930d421f562ad8c9e85fb0e1c38787130e2a32941898711194e0d942ba87050ba217241df83b702f205dc64f8c770ab60d143508721054a1b3417e889d115a1f52643c70f0e2a0f2c9858bc30e22329c3898ca50bae17442e483c5077e196c32e865f192e312c27282e30a0e054c25d82ad0ab631dc39081771ab932162eb83cb078a00540b94c7d87960f142eb816e98d307840bc85931a4a0682631c5db0ba21162630c8410ef13166142864e94bb17ac52e4c57870e0eb262ac36503452cee32f934495931c543878ac90bce2cea564c7150e1e2b246404c4987920f1497942478bd2091a60bcbd9106d2f9e2e08be38eea222441d47338e661d525ecc8ad0f252f160b28bb5034521ee3e4871d912621ea365c1f10e39184638a87110e1e1b2c3088ca6967717b45f74ac98bd22f8a52ec033199521a6388870f0e2632a438a8ca70bb6175c20f8c830bce1f4e0188cca8c23184461346cb8e2a1c3c36547bd8e2a1c4c3878ca515a62fbc64085ed006a332a365c60d0c26308a188c3dd25b607ea144c7370eb1091e0178cca838306c468b41bd837a070498f8310838306f498f870f0e2632243888c8b0e2a321c1e483c5182e183c70a85e70bd231f45f3823b005a014c0268a5d03822cec99287150e1e321c52e8487263e1c446458c170c1e32bc1b18289037a1c1403a8bc501ea1d44434872f113e1b2a0dec7130e1e322438a8c8717b21f2c03a81f50e1e1c4c644871119161c546438705037a31f424185e7048e305c0ff8c490cbe2c7c70c42478512183c1b182470c9e4afc3de41bd8f9601d40fa870f0e22322c38a8c870fa600b40298a5d03ca0a3c24380f50ea21cbc3de81bd189207fc60b860f06c6091a0dec70f0fa60154564805314ba1c4c64487111916197c0de47d38f96006c387871319121c4464585d107960efc3e9865f189207fc0d48b78975f009c0834b798bb60f2c1e480ad015601c408347d38f96006c03a81f50e261c3c64487111916176c2eb83cb07920f145d78a5d020e01c46298b3b015615d41b281ff18920c643e9811316f11f4e0f087d298a70f2c2e883bf03512ebe3e5801b0ba20f2c1df80e3175e07fc0d480ac975f1c3c2eb83cb078a31245bc81bd8e1e17441e583bf037a044c0d48b3a85a70c2405041bd8e261c3c644852106321c44645835f0e2a321c243828f03ca1f2c03a81f50e0a17241e583b705a61f4439787510ee61f940788161075a02bc09281bd03b62eba3e5d31f07920efc12e87ca903b0b4c9708772808b0f241e2804504711f2e387871319121c5464387cb0bce31f42f48be718a6) (ReplayFast.packedGroup 6 0x1c5465383650aea1c4c6528705078a0efc025872f113e0284075860316761b445178c4a81d7010467280eb0e1e1c5402083bf079202841308c2304823642075c70f0e2a0284025872f113e1c4465383650aea1c4c652870516761b445b48c4a81431c4438a80a101d618920e2c10f002503ae38a870f0e22329c3898ca506ca012c397889f0aea1c1405086030da2197464b865b01d6175c2e8933a814303ac050801700961cbc41187110e1e1c54653857500821c4c65285db0ba20f241df81c508c20f541ef8c970cba1464268811515a6015412e8208838b06f402083c9077e070c09d8cf68387010438a870f07920efc04082828277097430840eb8142005c025872f113e208c388870f0e2a329c1b2857500821c4c65287050bb61744640851d01d6325c32e86d10c060fb423081bd07ae18446fc84d10cf607fc0e140eb83ea012c397889f0fa21c443878715194e0d942ba8713194a1c1407581c30276312c32f83190d9a0714168428384ba308a0e2c2a50d421c3c38a83bf076e0d2463b83391ac9070e02087150e1e1c4c6528ac919ea064c6bc413b8142005c025872f113e1c443878715194e0d942ba80410e0a176c2e881ff0276196c92686cd0da2180c30887cb08c2136c35087110e1e1c5465385d10b920efc1db834718ee1a9c525413b8bae174427583eb0e221c5402085db0ba2189c22e40eb87920f141df83b71a550286025872f0e221c3c38a8ca70e2632940e1865b0cbe312c075813b00821c3c38a85db07920f2c0848a630e22329c2ba81e100961cbc3c481c30cb61c4c652865f189603ac62a807d0f96028464b85d725ad03ae38a870f0142325c2ed83c9079601040848a63101a1c4465385750bae17441e280eb02e613ac56983d507be06f403e8481038a11220e1c7150e1e012c39780a1192e176c1e483cb00820424531889f0f121c4465383650aea1c142eb83c50da2180c0e1817315a6044c62580eb083e0f7c0de807d038b184465881ff005e2fba075c70f0e2a0f2c1e285d702e62b4c0898c4b0bb60f24020810914c632043de80eb03fe01ec61141c38e1e1c542ed83c9079601040848a630e22329c2ba81e10ba2315403e87cb08c20f7c09dcc810e1e1c542ed83c9079601040848a630bae0f140b98cb900622b4a050c70f0e2a176c1e483cb00820424531889f10461e243888ca706ca15d40f08713194a1c142e8865d0a321b4430180a118aa134403e83d508c21f2a050c7150e1e175c1e583c5022a0282075c70f0e2a176c1e483cb0082042453185d7078a32c401880a182e62b4a025c7110e1e1c54653836503c201043898ca50bb6175c1e583c90ee603ac625804b15a6148418f816302c200b408a8109192e298c017803117de320405081f503fe308c03d841f050e0f541ef81bd09021efa050c3c9078a08ea025c5d707960f140b7888500821c3c3898715194a1c142ed83cb0792070c64d85130096298c0848c8f009e2fbc18e8cf51a761a540c981c480971c3c3898715194a070c64d80eb18960a0c025831d07462fba025c70f0e2a03ac62581c319361f940f087110e1e1c5465383650e0a22143898ca50a260a0c1d688390bae0f2c1e283bf02e60e8c050801700960ba432d869681434c9c1e583c50bae05cc071870f0e261c5465285130e0a0efc02d80a100264adc09d82e30cb61a4a050c70f0e261c5465285130e22329c2ba81e100821c140508bc30b32170424087cb082a318a050c7150e1e17241e5813d01420df41c28c77187e033c98843a387960f142eb8173005a1c3c3898715194a144c41c87510e22329c2ba81e10e0a015464084850b8203cc2cc80af26162f0a0e1c70f0e2a1f943888ca706ca07843898ca50e0a04fc0a08bc301420c4c1c383ad0e1e1c540758c4b0f2a07840208713194a176c2eb83cb07920f140b9828314c6041464780af1a7633d40c981c28507010438a870f05160a1c5f792df184503ae3f287950ee61c443878715194e0d940f080410e26329438285db07960f2418c8c8515a60a0c2db85130a3a326c6408c7d027e05045e180a1070e0eb40e580af020a298c07587150e1e175c1e283a30516039c5f781cb00aa2f0c09f92d281d71c3c38a8713194a0a0c28e8c810a26326c2db8773190a2b4c18c87e50f2a1c44653836503c201043828cd7027e05045e180a1070e0eb40e5828b01d62fbc02a8cb085071c3c38a8713194a1dcc6428ad306321c44653865f110a1d440f087050bae0f2c1e28697190e04640b98c97005a32246478a63195e0a0c07a4caf80821c543878481090a1f2c64083df18c50a0e01687150e1e0f241db828b05062fbc61f80551902121407780af04e1323e0278051159132261e583c50e1e1c543898ca50ee6321456985d7190e05bc18c8711194e197c38288850d261f943ca836503c201042ed83c90326071464d813f02822f0c050838703860eb405780e71911071641c87950e221c3c38a8ca70aea07840208713194a1c142ed83cb07921a04050813d178616642e081c5015e03a4644c10514c504ee38787130e2a04ec6524c878e1e1c4c38a8ca50e22329c32f82bb163e350a09dc13b0272326c34080a08097012c0248ac8990b0c640f085210226058262bcd471a851ee643687b8978b078c5e2489d8e261c4493f47e7875a))) (q (q (ReplayFast.packedGroup 6 0x35e42a38ca089eb2274387871105a631345a981e10cb61c4c65480410e0a0f2c2eb85d10b920f1420a817315aa012c18f8521003a12b46458b7908fe15cc6248bf10bd2382c34b8887111220ec2e08d790a82155c65044ad8e261c4499b43198906179c28e8b5c85a71c4c38882bb0ce90abe9988c82854f34ec6fb84c11c15070e52e8c82837b141c0a5413b8e2a1c4409d81bc8357006420a83ea81a7229c067c8410f1d031e20a805c80970efc1db804b0696010439080c70e2a1c4431380ce818f1c846d480410e421c4c06385d1077e0f2c0d5870f07920f141db933919be348c0c98318819f36bc6d486471b55031e06387211ab9031e1db83bf0696012a061c0c3169a2cdc0c28af281870a9c5d1817918e9028667a8d79032634ea025c5d1077e0f2c0d580c30e261c442ed85c90792031c05082af0ab2034c06786750ce612bc00980170406070c084804a855f1c4438786b88143031c388870f0d720efc1e4924d04ae17442e485590142070e2ed85d12652227423040cf877e0f2412b80410e221c3c63d8c150c1e4ca46ec40c78ba20efc1e581ab01861c3c2eb85c9076e1c94067924d1aca031c63a8b3702f202845d181d7095a4d34076801307ca138a063c3bf249a17441e581ab01861c3c2ed80c7169a0a9c05084ad00264d341f28458818f1c44387817f018e2d4a067c70f01a631d42e883bf079606ac06785d70b920f141db81c31b0e35c42a28d7501da05bc0eb8d4915822e8c09382d283871c3c63a85c907960edc0bc8ba303ae03b40e18e130a8e38220e1c54919e6064c69b40ed821a494a069cd651bde0ce46db40cf8e221c3c5a98b4d166e031e3538dee8187196c38785d107960f241df83b7035601cc061825d04ae49341a287190e4a034c07680c7019e070c5a68b3715e606146b241c3877e0f241db8257249a0d1438c87250e1e184463a8ba309ea05e444e8d7903860aba076c3bf076e0d142e883cb0356010438780ed0e5e31ac31b8cfb0d2635fa397c5d1077e0f2c0d583b7068a03b438780411aca05fc646863719f61a4e0c98d4081db1c3c020871116a62cfc5a68b370c6e03b2069c3bf076e0d1438c8725015e1c4438780d101a6031c3498b5315e62d3459b86a7030a361a392c7110e1e1aea38cc7110e1e17442e486b90ab51a4e1df83b7068a180c30881e10e221c3c3828c7b18ea2e8c2ba83650da2164c1c4817911520724316c7370f39184638782a71ac913d63878c75174605e46b88d750a8a361a061c0730ba20efc1e581ab0e1e176c994845d037a012c30884f5018a030c58c80410e1e387c31b8b3e80971c5438881bd0c5a184402544f59af633dc0c98d3c868f4b0c327431996a217a457e42d1882a016a157c0410e261c3c63c85e917bd0a9e0bf81771781070e2ed85d108b2070c0ff8b1e83870f241df886704c1031e38780c7163103b63538e2a818f1c443878c41187a4cbc618404b8e1e0f241df8cf704ba012c50e80811479012e03e807f1619010638a870f0ba20f2c1df8041009606b45a7404b80821c3c38a85db07960f241e283bf076e012c09280c702124b745318ad301da06f403e8cb102ae335209dc62d0c2233da076c70f0e261c5465283c9076e0efc1e2804b024a031c96e8ad30bb60f2c020810914c61c4465380ed0276197432f8c9718964bec64087bd006232c403d933f184504ee076870f0e2a0f241db83bf078a012c09280c725ba0abc56940ed8bb601042e8845908ba180c38787130e2a32941e483b7077e0f140258125018e4b74569831f0a420f2c0848a630e22329c1b2857503c21c142eb85c90cb62274368889f0e5e20e444286930a16326c27984f519e6331c07685c0818f012c092870f0e2a01043898ca50bb617441e283b7005a0c6464b834715a6148409d87cb25f611746408603061a031a09dc1e10e221c3c38a8ca70aea0d940168319192e0b4409d81a100820f241df80811846097438a8711086a189209dc70f0e2a00b418c8c97068e2b4c3888ca70aea0d941688713194a148418f85b70226312c02580410e0a176c2eb85d10b920f141df878f0e6a229c153865b09d60b8c09d87cb07be11746408603018e1b3c15686a118ee1a9c3ea413b808210d409d8719263e070a38cc435263e33da09dc3bf00820f24301813a854f1e3c39a88a70f121cbc442870f0e2a00b418c8c97068e2b4c3888ca70aea0d941688713194a148418f85b70226312c02089f313e21c142ed85d107920f141df83b70d2e1a4c36686d10c0617e42f2845d108a212c0de87190e4a18443f8826103fe2fbc2f683db0e6233f4674924d09b6339c1538cf28e6301042e885db0c0611740e181bc8b6f07842db42d18096049438a870f0bae17241e583c5076e075c5e1817905a2327a18cc04b024a1c443878715194e0d942ba8713194a1c142eb85d10b920f2c1e283b70cba14643e881d7178605e464f855b0aae1a8424f86cd11461cc441284cf022a0c623e8c70f0e261c546528711194e012c09283650aea175c1e583c506321efe28c81e1063e04542dbc165176a067a1d1c0190693009400943478096049463e42d185a20c660b78ad285a31c3c38a83b70b92012c09283cb03ae2f0c2eb812919360a0e255850a81d712ac27140a1877e0f2412b87150e221f5a025c7110e1e) (ReplayFast.packedGroup 6 0x1c7e5208a5b017228a238cc1f125751c163828a2d01722912382c0b5016e2dd2349c3f307d519365b78a4e80c306c406080050e3e1d3a02fc061000e017a308c1e1022a0c6c0b245db86ea06b22ebc70d051a17ac32744f585360412256c5a50e05112618182b9072605221e5c49b0546041a18cc4910af2177a157c70d0c990a9e0f5813f03b5091e24c8104847719c42c086e6835b07a40d6422b821e12ea100c3650d9d05060a08325009507fe2e185c708b9072e29285a90916177a0e1c3d708fa11220dfc02701ad06a60ef8475017205c62e08c17039504ee0f0835702fe067a07dc51502520582050c1e500fa15cc0d1408d8b822f8c0b0404b8a5205ba022c02101f608b402d4043808a1c44387808d009601c46298b53008649d2046c08d002a006c05040458ba2176c04684590275010e04680450e221c3c2eb85d1078a0efc2758c990086046408a8c4d15aa4adc17140438e221c3c02285d7011a17442758c990e2632a41e283bf1a8634bc33084bf189a010c69b413b8e221c3c1e483bf19164c7c12e8c27027602049928b52811b0abc0258029082a1c4438783c9078a023411c8bf0811b023400f804b008a1c443878713195201041e585db0ba20f241e283bf042e082c104934f15aa091c532810901364a141f7804325f90236388870f0e2632a402083c9078a08ec5f885e90119028602287110e1e0f2c2eb85d1078a0efc1748173037e13ac6268ad50142350a025c04b0e221c3c3898ca900820f241e2808d0bd208cc5f840a1822e3262046c0451c32365c388870f078a0efc100404d863a08aa025c171008a1c443878713195201041e585db0bae17441e483c5077e012c5328107020a005c0268c830bce38640d483ed07d61394046809b0026010c106404d808a1c4438787131952010420a805303522fc42f48e1880970114388870f0e2632a402083cb0bae17441df81c3002e012c0d68b53009a105427581a9193238646a18cfd023217a403d8c4d17e207fc613404d8e221c3c1df85d10796070c00b804b035a2d4c02087131952320c2f380a0809700b40208487051e0794388870f0e2632a403a80f50eb21d543f7886d108620043bb804b1906179c28e840c809700b40b880450e221c3c3898ca900821c141e585d70ba217241db841509d6326428c8c570352347c70c8df90bd2131c5f885c100aa2b54025831f009a058a0d4c7110e1e1c4c654804518ae06a46fb868d1bf5070e0e1801b054e0114388870f0e26315c65442a78e221c3c03a84ad19060f2c1e285d702e62b5407180450e2632a402085d118a62d4c08a8c9909d60c6415344ad8e1e1c441e583c50bae05cc56a80450e2632a40208031095a333c0d48cb883871c3c38883cb078a175c0b98ad503ea011402085d1077e06b427a8b53022a044c64c8c4d09d6184403d807d184e322c0ff83df03862fc2308c3d50e221c3c3898ca900820f141db8cb1095a00bc6418bf107be336c09d44f599aa32e40728d00895b1484243828f03ca179c01880f5081e0fd63ac87ef10010c6602287110e1e0f141df8b53022a044c64c8c4d07be0ba40ff80ac85a704542b78bc4840334ec17482cf189906a602287110e1e175c2e883d5099606a20dfc0450e221c3c3898ca90bae17441e283bf05d213ac6268661193105c60128170835313ac64c417180821c443878713195206a464185e70796176c2eb83c9078a041c532802b02e21f4c56a41a987ea1c3c38881bf14ca32440d48201262a1c443878c91188202dc68d42018e221c3c64881a9037e29941e585c9076e076c5e380b51a3507064208756837f0f2c2ed83c917a506a6388870f00820f241db863704f231020a2c28f090e03c2026c1db037e2f1a025c70f0e222b541e585d70ba20efc0d48b53022a3264271810d0a0e004c0a2814a808b0f2c2e883bf03521c443878713195201041e585db0792012c9938ad5040207040268c830212011453282a7848e2fc2100c02500950136387871100964c9c56a8007001a0f2c2ed83c9009a070464184ad0052041c05241c18e1e1c449938ad5009a0f543898ca9063e196c02087050796176c1e485e7063234ec018815714ca2ebc6ac404d8e221c3c1e585db079221a45328029020d012e387871105a631343898ca900820f2c2ed85d707920f1427a804d02e6107c56a8c8310d2179c5328d3b054e332c0258107006a055c0388bf11ab208ec08682010025013627a870f0e220b4c6268b5303c21c4c65480410bae17441e283b7005a184418f85210382179c2f48c8317e20134029804b14ca01d414784870e7203d408a8755193221b4271877702c604943498013028a2f1c093830d18c91a4e1e283bf0022043c99a80a283831c44387871319521844290831f005a13d45a981e10cb61c141e585c9076e34ec1538697022a223464c88410ef2058c092804b002a070400984af03ae35e46508179178d0706388870f028a01c45e381c11af1184601684f50e221c3c5a981e10cb61c4c65480410e0a0f2c2eb83c515aa05bc157805100aa012c5328bf100ea0a3c24385e9063a03d415387570a0e210464e888d18210abe38787110e2632a41578040854f1c4438785d70ba2138c1538c9889eb1c3c388889d09ea320c02087110e1e1c4c65485e71c1617442e48dff0aae)) (q (ReplayFast.packedGroup 6 0x42c15b4c779ab2355c1e64c75a68230ca5b4c43716d131ae25e8537097131a617a821298cb0bec1094c638b620762517c23d145d31661dd83c105c5315e14c825c85570bdc1554c5583ae0382629c4bf0cd1313617a924697c7007c5f182a107d6312e24992f8989310d40d54c4185ae227a61fc52f02dd30f614e92f898630aec1054c27847a28bc1094c238eae1ec2564c4f31591308697186f8982f101c4254c15a54e10c2608c32904712fc627683fe97df0b6415a4be3803e1964150829d04112f7e16d820a89eb125427a4bd38036497a5e3c10f057102b694e82a8815302b400480a8978712e425b84fd16a12ed635e86b9073612b25d7c6bf0d6e0db43754b7986e61baa5bbc10f056d0c3e1ec92db03f10c2e18783b106152da62188537097212f41ee4b5d8442084a5a9c4db07dd2c6658c84b896a315442a985de969f1af43758b4d875e1c0a59fc2fb0f692cee42c8c44966f136c58fc4b71633002c1f74b0da5420f6201cc73d00711c8621792a70e412bf696784a695e71bb43444ad58c8e17ca444c54711112b4e25e84a695930bec09a474b8e961fea560c019082a0fb2532c31f0fa5298e37686ba94bb08740fc4a5b80320fb2527c48907d5292e17d924890b71e6c1d642f990b62202177c2f905de1f4a40ac8150fd528f621a8a3c948f149c34e4a45858a491a520c8670df11c561b98714947b12f41f74a2f842e0822514c68d0ccd287642d85e493e3055c4f5c1330eda4ab2456c72711431f34923489f86820ada44ec2c7248d22662c483790359225e22983ee810f03940434895897e130c7e84893a21e13047eb4891886e13041ee488988664b3c4224887903e1e9a43fc3770dd521f6161887c90a31304428487da48e49bc0fe4875906e186a438c8470e3a1a1a436c36904b921a625f84a483530e240d44867902622ca431c01f07dd21861e9800490bf10dc1ee485b903e1292429c01f04192146252929b07b9213e20a802500b1213621d842e909710dc1ec484982160ae2422c5470951210e325884190d61faa41ec1e1261906760f0819c907707cc925472f8c7a1cba41ac56918d10b4e28d82d28f7f15bc3df4831a6064bd2308c51b0c2111260858448818f006406342d180320b4207dc1e301f5070e2b581c284031c2410047ef8e1a31621eec3cf07b91a5e38586968d2b1c2c34a46918e161a420d0c1e10341067e0f0819e834707840d146f78e0e1bda37cc7070df103be0f280ee87b70f3c1ed43d9879e0f620fcc1ef03f107ee0f781fa81eb079407a40f183ca03c2324c70d0c91193e386864e82cb078c0b2415f83c6057a0b0c1e302c1058e0f181628d9b1c2436646d18e121b42364c7090d911b3e38486ce885f0f44217443187a210c2216c3d1085910ce1e884328c971c3432547df8fde1f7a3c8c7ef0f211f8642088308f3721043cd40058fc200123e7c7e10f9d1dc63f087708ecb1f843b2474b8fc21d2a3a1c7e10e851e1641a87848edf20d43b74763906a1d8a3a4c8350e911d0641a8740902b21b440a481190da20423e2c86d0f8920ae444882a904b2224412482f914220ba406c8a110191f6e45087da905b22b4416483990c621d23c1c8630f051d864318760906f21f442d474790fa1d1a411c89310a51cf6449873c901322444384805912221422f2c84d0bc9170642185c08fd720f42e047e990761702395c8390b811c4641b85c0875b1fac1d6470f8fd20eb2002c72b000912961e984a489530f4c25441c783be071a0e4c1df039103ce0f280f28bb707cc92e42a983e60aa2109c1f1042508460f882108baf120c2eb42a78b5a0a9a04ec09d0bb512b638784ac84771c4411d47138e26337227ac1ed09e9091e0f68246809707ac02547f1803e0fb23f6c3692601011600b8044828b07940a2413b8ad204ea3f2c70d268d1f8e24892fa8e2b1c446cf410983da0422081c1ed020504060f68100820f07b4083410583da04120d3c1e9034d06960f481a483b7079c0ed41d783ce075a32bc7150cad195638a86548ca71c54329417383d605ca0b6c1eb02d905be0f5816e8dd71c4437547038e1e1c0a34fc7130d3d1a76389869c8d371c4c34d46998e261a620eac1e703a907660f381d88e031c3c38046ff8e1e1bfa37ec70f0df91ba638886e88dcf1c4437346e58e221b92371c7110dc50f2e0f683ca828307ac0a047d786ea4b923dbc8890f6d1f5636086bc8fa70eb42e092eb0fd91f463f183ac8f970eb43f787ec8f83087c39b47bd80e203dc05347b583e24a223cec6010bf2464213dc5e524a2218213ac275076609ea3c9c06f0f1f10dc92d47358bfa1cd23c4c8ad0f811de6357889910110efe2fe86ef077d018603580608eb31a34343475790c621fa0fec1ef03f91d564318896855707cc155431183de0c421e4c87d10c10f1692787f2877f1abc92b8894876f07cc6df404180820f241e283bf076e1e4a3a7d29109511cde94682128e6b1bbc32145d19126217a2e4c84f0bc9010e01092aa808317442e483c9077e0edc1a5855b008237bc6ef82731bd61bbc02140418ba217242ad8def1b8e35941e8854b00de377c02087b5100a21f44248ddf1b8e1c3c4f58dea8e6300741f540438e1e010c61e86a718611cbe3198a47016a2dda392cc130d4a3082020c63d0c6e0102390c84924d5) (q (ReplayFast.packedGroup 6 0x280c0f48a1507860ef41e383b50296294c0948d4b1976354c96e822318ed05d62cf838d039102c669492db1b76338c00d8d8d19c6005466181eb03ce2bdc54381e914e24b6c6718b5702ea02c455e8aa907b61fcc39e803d044635da554c00703da00240f381eb15ee2a1c0f48a7125b6338c5ab81750162341406c801b00160f0c1de83b5097a15bc08c84c1155235cc16f84b9055a2abc1c38ac703420d9456286b306952b1e0f581e7150e0ed43c38bd90392167c56386b51c452af60f581e7150e07a45388ce30036002c1e183bd157a0e041ab8bd5097a15bc08c84c103422aa46b9878705be12dc5ec87d9054a0ae40e4833d0b3e1a846c88ac697ab0f6c3fd876502420aec16182b71acd2d5e00d801516ae07ac0f48a7111d237e45ea81191ae92f560f588e91bf24a7c39d879f17aa2f8465f8d89044236525f0cdf9253e1e7c0f681e9161a07f421a823d01512f5601e81fb197d2d5e0f588e91bf233146c9929f0e7600f410e8da095ef338c00a801b25b6002c00381e703d62d5c6628157005e354c0a58cc502ae354c2ec83c303d2174c1e3823115ee045428384e317c12d5e003800b19c6006c00a8b57005e330a5abcb57078607a41e392dd17a92f6e0938d4e96af0f0c0f483c7197e00bc5ab8bd584622bda5abccbf02ae352c01783c3078e044c5ab823117a92d5e0f581e702920f0c1de83c705be0ab41188bdb16ae05dc6ad52df86fe0eb296ec11502263562075c5d90ba603aa96dc01d19c549ae247926aa5a3132c94ac4070d1a0f6c94a85f481bf006c129820c81bb037400680de9b4715242544d558afa06b212fcda305f6355212dc25b0776097a95fc32104154aee1478487055d0bfe18f852102c60bfc07952b786460a4c11c52b58046054a959c10f256a0ae4968839303b2141495952b5821e0e6470581d92567169c25d52ab8a92129a128c5c30b9e11c2127c25104960d32124c249049e0d3294ec39b253716ac38152958ff22152948c5270d314a263b287fa9c230e842d981d892ab15ec37448cb919638444aa52758dd219e2939c1f303e244ba935c295019a041292fc4bf1be549762d286b50e01496e298852d0fe1387e1cf8e1ea4af16841a785250a461fc270ac5a11c29494e2f1854715fa33ea928cca50d9926062a284a6922b26044738113122949363b28122a497083419482089abb129c6ae8a28845f005c117820aa21f101c1ec4fd7892e195a7e8c3731bbd38b62bf834e9c5708241b7820a88bf1224238445b88be173c22d4e238b5e1c02710c7430ff5387e2d787029c33055c01e40558a66015270ac5250631384e23384329c2300bc47c436b86d64c22707c3231c11382e1cc81470b5a076a704c29906d20d326ffc54b0d5d37ee2538765104137e61e381f1076a0f0c1de8d9a9be737cc1ee4df7886a0f726f9d29b094d37be00f83730c3a08ec1f74deb891a0a5c32b4de58b8e173c5e385569bbf18ac31384930cad376624b86529ba716b40ea4dc78726169c0eb4dbf8c02152c2194db787a22fb26d8c2d9056532460f882f3192136be03880f7002a1ef40528dab86ea4c226d4c5270d3d0a0e29182829b3f0cc434e4245a5ce09126cbc13d02dd36462d5839b0e01361e1bb86230dd1361629a833302e535fe1518108999708842fa8ccb042535ee29a816e82a314d434e414d829a003c0a84d7988aa1cc25e1c5790afe12e2020c04117852d460208b508633010418c41cb8082072a676c04119d92e9602092fe8bbf010498343cd80822e921a7c0410bbd0d3602083cc85cf0d341d7834e85cb0b9c1dc82e49aeb4a841ed4d179a2e2efa59ac179166935c603287269acb19a42538d5d903e21da6acc3db25b607ea517c5f3145e18626abc3cf0e51354622e801d08ad34de69b83dc9a93211c4118ad49a7b2ba40938a7494db2b740948a6c98cf01bc69e4b6796722eb40bb8c6696c72b5c5b3817f16c5351e07b80589a8706846a0c1450e661e3269ec4f3111134ee0ac87d29a6f07bc996488b90d6222a39bc1f10e6d34be11082109a57007c1044d2587a24a4a690c2f3248d347e346864713d9346e1e785c89a2f31cc0bb8b4a996301ac6584d0ba61202a23dec0150f790fd61fa840c9a031e7c0fd4cfd8a8e129a67dc06f086533de97487e884f709ec39a4cf588020f6a679d27b19d334449234c9992b23262673c5eb03f133960d7826301c1337e323821719011dfe0d8806b031e1dfc09a4cdd83e24a3410a474f89e61d3a5d1c6a3174521c617b887099b7071c31685c085a300941684cd7843e084266ac2cf03f5327e64f82a8999f087c0fc92b3042133361088ccb8e5a215a663c3d124e532e617582bb056930c610b8c30996707bc6534cb183620302657c7550d5d32a61368210994f4cb41ed4ca5a6821caa650c1f30bc92e2e21a84bd10c52ad655a81291715021e03280868c5f18bc2f24c9fa516129a64ec7a11937493c1094c99908e325e41185f49923496410946f590d622c2347c28f090e0d942ba81e1114e21bc36786d10c96193c34786f50759323e193869e991b07943f587e90e661dd407983a902c9322e2e685c50a5e14a49824c898aee156a643c01f07d5015602a832f02e5321626e8413190700741f64b3b8c8e2cec30c4c818d1a17c263ec0e101b231ee14a810898f3) (ReplayFast.packedGroup 6 0x2d1a5c2c61d0d45210624388410fc92d6e240807d0e5620342234b4783ce07a45a3817717752d2e2e583b50e01297e6b08a5f18e12c9e6b081e703d2345a590d28104252c76941875b253d29960bb8b1c94bf079c0f49260927b35840f381e9189e2e140bc8b20911f2024334484384c60372413c1ed03ce2ec452f80b318691ee61e383b504e11d4e147848710851c962908a648d9b1bbc344423b821e2ddc11d84b88d8b0c7c290930e8d1f1a3c35386a517811a3e5d18b9a8ce300a406b404d9ac2172c1da870303d20134347818503ce05fc92b8aed0e4a1afc338468f83da079c2ee83c70d8a28943a985dd078e4be40268a6f25c62ccc29081dd03ce07a43628adf0ad21b345a480c30b22204c437817d03da28944988df9173a1c9c347862f25751a3e0f381ed0d8a28940268a6f03d22b7c9718b330a421b342b481dd1692030c2c88b9d10261c941de85d3111e079c0f480c3150a1aec34786471c511ede3bd828925cd1b360f386c50bba0f1c38686cc8ea7121c366d2f917391b161de85d31692223c0f4804d02f2495c5988b490e4a1aec338ce251c52191c70e460f911a1a5a026c04d0bba0f1c96d81eb009a2afc9718c710a420c7c30781e9165e07b452681e7173607741de83c7051e121c33881bb06ba0d840ca8199188e304c39c802f267a2f72338c1eb157e07b452681e7173606dc0d98389070e0bfc6178c4f0cdb00b401792b717b906ee0dd8487051e1f4c1d68197033607046308145036205820ddc28f037606e40da83ad0382318496e460f809a17741e3870d25b505ee63081c10a3e4baa026c1e7151a1b140bb804d0a42183a026c1e70d8a05dc0f68a2d151a0f0c1de817b16b600bc145831b24ae2eec24392e3177a17a4336873901ea044c3a98b8325d21edc34b804d0cb62c9a336c31b051600bc0f381e9077a0f1c03a807b03262d8c0b282610eee07d43dc804c82f7079c3628177151a05ec18f860fa5c62ef20bdc1e703d205ec1c182fd9692030a0bdc6c502ee07b40f38a2d0bba0f1c0bd828f184105ee362817725ca079c1ab87250bb207743e588a916962e0c0bd8bbd1b3e196c3368cf70d9a2efa0bdc6c502ee079c5a58b83151a07b451681dd25ca0d5c17e8775075a070497592571776033c3e58827115224f40bd8df9077a174c30786eb0cb619c45d9856f25e12d2e0ee86c502ee4b941ab82fd0eea2a340898b4b02c94bc608a80a1161a1342307c6c506ae05dc39281e703d20ef41e38cf7177e0804366865f0c1e2e0c99e8b62a5d700c424292e782ca064c07a52e583ce1c3492b8bba9697079c36281770bba0f1c5a5870d18434be45dd4b4b8d8a079c0bb8a8d03da28b40188ba9005a044c1ab85d903ba07a42ee83ad019e02845b38b4b25ae2eca5a5c5dd0ba615bc0d1807508b91b163628b498b960ed438146c583d21b145a585d3077a223e35f86e88d8b079c0f48aeb07022a341ac92e316920c7c29087d50e1207a40f68a1b03ce2bac39285cb03ba17741e383b51c4a1c04061859f0d8a4be45a3828f0c8e3082362c1e703d22bac2cf870903da286c0ee9257168e0a3c24387cb0fa6223c3628696a5c717641e1869ea5c31af438047258b960ed435087010e492cd60f681e7144a0a3c5ce4b3383ce07a45cf817916652a160f381e9166929be0f381e903d629bc0bc8a84a5bb05140c98160a4c32d240bb8bbc99ef05dc2ba8bbe951b079c0f481eb151a05dc53b4ba18e160c7c2908cf70d291c962e983bd0d421ba40f681e703d217740618ba10d4629349308287051e1c9461e8c6ea4c307a459785d3077a1a843748c730aea0d940f38b9b0b3e0e3438385dd078e4a4c93092dba5f231ba930c1dd03d62afc0f68a4d0bb20f0c24387d30a424982949c1eb157e17641e1831f24c31a7c63852578bba0f1c97c4e238e661c3a5d0c1e703d21aa43528d168d47079c0f486a3166b2cd45d04dbf86420c323bcc5ff00de0ce42a58dbf0dde1de244ac57d2611224e44a88928e471c8c2534e0f83c207940ef8a0d00a22b826f7c781031536861958d958a5e05ca6c9c1470b5a075a6c4c5110b2a1702337c32d0cde1a726bbc29b021135d603580049ae7137426f834e9ad307c4002488980de22225f6c5ff00da2fb2304c6090cd1359e0b685290a5e12ca6a9c6d30d79352e00c83e89a6f0a9c294813f076205ba682c57908b9331641187a0997f123432b4cbd84a6037c22a86291bde18aa65dc17f05512fb61e8846717d9327e2d9870098ef15e43f8849124ad225e00e889698bf17142e3841f07fd316e1c7820d1c1e082a5f0c41307d92f5626983ec977313042534bb78bee31125abc7610f492bde00a926095a30f3c69b4acd87a64a4a563c00b01492b1619a8c9e957b09040fc4aa98786079c1da81eb00560c1c0a44a7185b2082a52cc5f71675295e0f381eb18b62edc0938acc94ab079c0f58c5f1772049c5684a53876a0f1c13941bd83ce07ac08681bc94a3370c0378d609493338c0348dc2942b11546dd4a0385b219e2075c19f038e2f643c340b18bb207b40f381e90ba607ac003800b25b6338c00d8015016228545018a271a5204540898a51149213ac33786710cb6295c52c831f0a420d942ba8a5301d629540bc81a11ad232f46ad878b25ba4ba4111869694a707b40f38a2703d6))))) (q (q (q (ReplayFast.packedGroup 6 0x9c2061c31f0d2901366b081e903ce0bf40ca8d6101e2030c0bf81e703d607a40c28a67063e14840f68a0d0e16013430181dd0d5216441c1817b15e2159c1ac86cf114e22a440987cb0902121c1438ae315da18845b1417b81860e0c07885910d5206546b0817f03ce07ac0f4818514ce0c7c0f68a0d0e16013430181dd02f61594571861d0c462bb45b1828f06aa0d1c3e585e7116a2b8437c86f70c6619f457283f115d105ee0268d6101e2030c0bf8185032e0e0c2c886a9032a079c0f581e914ce14840c3870b03ba05ec570871111561be437b867d15d2079c0f4890b1bf20fc457286390e51065e0f481ed03ce2834240848715c61874576417b81860e0c07885910d521bb40ca8d6102fe079c0f581e9030a299c18f852103da283438585d90b960f0c0ee83bd076a00c424287110b8222ac3bd86f702c619fc33e812515ba2ba428583090d7e08ea061c1950e1603c46b0804d0c0607b40f381dd03d229bc290831f02f6196c6a9819702f215a45128b4b018616440dc8031090a0d740e08813074e0a1c45386d116c6187c54241b981e2079c0f48d61009a05ec6a9819702f22d2c061859103da28942b4819514de1484385860303ba2e4c0dc8b5b08420fcc5cb41b981e235840cb817903ce07a4026817b1aa62d2c061859102fa15a432d819514de0c7c290870b0c0617741e381b90cae07060f381ed144a07745ce8b35090e09120dcc1e7172a2e4c49881ed144a14846fc85d90bba00b40178727161a06e420f888507be20fc5cc811509a106e642a831f0a421c2c6fc81dd0d2e17cc3178752832f07a40f68a131ac203c45378197005e0bfc57a419783ce07a46b0804d02f6354c5a580c301e22b7c2c981ed1426196c0ca8a6f063e1484385860303ba06e40e08b31032e0e9c1438b010c42187c5958bbb1509065e0f481dd14de07b450981e715be164c0e08b31071a0e242408197170a2caa0e0c28f090e0e220dccd61009a05ec6a980f10a7a37b20bdc1e901e235840bd817914de06e42b28563165a0e940268d6101e206e40bd817903d215945958563165a07b45098bc11662065430181c1015e02cc3dc8b0e874b07a41d28b2a838307b40f48a13090e0a3c2ec85d301e6070443787e50bce13ac1ef8b28874b07b40f48a130bb21774016803125ae2ca20dcc1ed03d203c46b0817b02f2284c5e08b31090e0a3c2c9819514de0c7c290870b03ba0e942e08af505120bfc0dc80f2874b00bc14583898372170414480f2832f07b40f48a130c0607742de84811656188430e8b0b150a1f2c45486ce82f717741e3819701e2079c0f48adf0ad207b451281951ac229bc18f870b009a180c0ee8b4901860e240bd8481090e11ec5ca8b9d172e188430e8deb16c62a145b683610d9e0e2c63a417b9ac203c40f381e901860e242c88adf0ad2065453785210e16013430181dd077a174c40988a7040205ec5424389877a174c35086e70d450d760188485048b1edc2e041978cae2cd20cac0f11ac206540bc81e702fe4b8c5cf419581e2358497181e703d22ccc0c28aee81e317641e180f10d3e297a078c0f1032e07a41ae83a903ce2bac0f58a7707860ed42908195048a058a0cac0f1032e2e8c59381e903da286c1438b09009a3584597828f168e188459c8571074e180c3b99341032a1b3a0dcc1b103722f9c0b1435d83d207b450d828b06b90e1e01682388377148418f87e6832f07a407881e715d607b450d81bb03d607a40788a7703da286c0cb802f06bb2bec17fc02d07860f1c11c4197874a07a40f680f11436065c0f38aeb03d629dc1e183b505fe09160928127061a2c920ddc0b314a62c5a0cac6a10b960ed40f381e91ac22c9c0788195165d065e0f480f1165e07b450d8d61078e121c23d8b47197e2cf20cac6a50e02030a078cd61032a05dc0cb81bb01e2079c1bf8a5316e906ee0f681e71ac206540bb8a2d009a07a43868709168e2efc30e861f175a02a403e8caa832f07b40f38d61032a05dc516804d0b9607a41da8287051e2d8c5a3861f25c207b40f38d61032a05dc516828f168e01340f4828716c6187c59386bb0d1e37b2078cd61032a2a3439c8d61032a2a345de80f082f71afc37340f183da079c6b0819502ee28b41ab8a8d0bb207740f485dd0e1e30cc1d6886b18c205ec5d4824501e206ec3e98573032e15bc5b3816506ba2eca0ddcd61032a05dc0f38ba9009a180c2ee83c70376192c32b8b468377079c6b0819502ee11a41f98bb081e307740ca8357186609143e588a90e1e1ccc0f681e71ac205dc516804d0c06172c0f483b5037603c42da807b00fa2d8c5b38623164e1b3c35087010d1d09160f681e71ac206540bb8a2d06ae013430181e90902121c5b38b470c422d8c03d824483771c3c3e98733033603c20cac1eb157e4b8c52f85210e164a4c0ca81ed149a079c5cd8d6103ba2f04637828f090e06ec0db81b307120e1c17f8c2f0cda24f25e0c5dd078e195a5dec31f07491ce629083a5a5c6297a1aec02d25ad06566b0804d074a0e9c1b0819906ba06541b28c13188e31cc30f8c6f177a07b4526848703d62afc2ec87390a361484636866f14bd2ef66098c4703da29340f58abf07860f1c016802f25e62f725ddc6d1090232921a3c28f090e0d1a5d1c1e903da286c5978d61009a0a1c1478b090c3e) (ReplayFast.packedGroup 6 0x49a61799268a5271f1c4048a28a513151c03785fb086e2bd26d3c4c1071221843fd4ca783de087c6d3474b994e043c3a5524da0d6043c83a40ad858e132c03785fb086e02b442f8af50ff605fc9265281a336043482f526fa26a04348275261a0c604348cf525da0b604348c64837879e11041208836a4af0f3c0f892a297670f3c5d948ad85e622b286ac26d0181432e84191a0a16b101c35d40ad89960b1c056885ea1070b1c368506d859e132c594c4391651365e6cb90caa07f17fc2e44fbf82ae048238bc1ef079e101c0ab82230e2d3e66037916c9e53101c70c4e298bfe46da712c06f232938766c991909bdb01bc8c84c538bf6314a6f5c34f16a213642594b0f880e2c3a6d3d25919513696237846d069d33a60f78ce8880b101426283da9b2f01bc8534af595ea0f726c9c5ff236136262a38cfb259e2ee26c3c1ef1aad35fe2ff85e484f717f413d4d7b80ce3a92667c263199d35b61208067011135662fb90a8811311040c9808907b935263d982129a8f0f3c9514b9397263f6a3c9c5470f2534963c1818e85f313cc17c4d218a9e20bc6b68d6f0e550be617c87589a2f17dc7fb4cf78d1a13cc3674cf389e61b1240ac2f3042919ee25e83cf176e2164402879f0c8e19bc2f881fb07ae1a2c15d867b0c2911ae40a846a99d30f3c5c0467b8d8219ea673c183095133367ff810f2029284e0378a129957130c2534ca7a0da04348ee4c9fa0d604348e74c9d821e466a64cc39303ad305660a810d021e40ea639d0c7021e42ca638cfa9021a3fc2637d065021a4682636c70d0e1617c2630c4290951314e2fb9192989f07cc2608ca6988f43540869040988707840f1811a986b4674086906098673efc0868fa48f7712fc67e42299b4a08a46d387bb0b812ca659492828e931d243d34c2f897e132c7f8474ba3ba042c84140898e960222610d16f0216417260ad03f021642d2609c5b103ad2f9e033909e97bb2d6c10f87ab0f3e2e125dfc441048202225dec10b20b12c7603381ef059e2c725ddd09d021640e25d9c44125492ec60338004975b1d6c3e34359853e0d625d4d26f05512e8e16282c31ff12e860338726973f44e41208ede89d313a49408b5a81771d3405d4b9d8f9a0aa25cdcc9d17092e6611c8204972f191c1108ccd0be52e562fb872897274a345ad4b85858607ea5c1cc9d03f52e06035872896fb1a2c2fa47d58faa19a25bdc17f02452dd610f81fa96b7087c5ad4b6d8bee46a25b3c21718d12d8e2a485f915992d6e179821296970aec0fd4b49a2e617dc8ba4607897e0b143034b17843e3352187c05900ae100410b830e906f179492a8c450ff220dc3cf8b1707b118263048618968f13041618310965f0b3c2618b2e967b2d5c0904b35858e0482599c7cf11352cc641084a690e318844384887910e3352597c12116ae3352596c7a919a92cae294816c846f03dc007800b046d1c8e2a3806f0e4508de11b835d86ba016a594d28907b91e8e3d18cd4964f17dc8ce4b25a62e00da58dc223007b055c20383891c4200f258bcce70c312c3e1118e18961b042c7d44b0b82fa048a584c4bf09823fe2580d2a107112bee1ce81d695eb30543fa44a38a8e20fc41084a295e3148c27140a38146029c2c3930895df168c6444aed80de3cda575c21f1ec52ba62fd932c95c30a7415180a695bf0cb434e4add880e088c6ac47a38e821e9a305cf5f0bf63d92304c8370f45181e30586070c112afe037862090f721ec3ac4aad8bf622d2532caad14ca2b6c0bf8b8294cb06145324aad9636311c0bc8b7c954f1acc1b686e6951b3d7c2ff8f66950b170c2e284ea94df173c2ea84ea94bf310c5bd8129154d294e2d381d4945b28b45c0812715592936192816e945b04b40958a82944b12dc51284ba852b0a540834a258aee13aa3d2cce90f4909562bd86e2849b0954126834c943b205c50dc79f24da20240fd83db0bda199a509c547086124f625292a9026522461e785fb265a2242498c3cf03de22d60378728914f043c15a44258bca17243fc8d2507ba109443048718f4e07ea42bc21d0425210610f8752907f01bc00247e785d608ea3a9c2fb0426308c3ac47258ea61c947cc4753897e1d4a3f2c2c518991d0e3a188568f6f043478b44e9858a3482273c4e90b9a139a309c5fb086e2b42304c3dd0ff61fdc3d488390c1207f2305c1ef079e49ec2e48ad110721ea4334861303f9109e21184270e45181e305860703fa314c41c87a48ee715143008acc8ea7132c790473990424aaa392c4bf09823ca2387c95b19311bb60f187248da307cc67946cf83e621c2362c3d314391aee1e78b0c8d4b1c3442041bb83c606ea351c1e30d891a3e0f9931c8cdf17dc6a4466d83c62e8231cc4771b1118be0f98d748c4307bc3934311879e0c422dec323257d08de00a8d46818714840614235846e0f0411a4571864a365a141c5a10505031e01280c6840315d410045678732364a2b1c52d0cdd06f601581bc8abf0e8464f455d8a62367a0a8c33302a114f624d8d7e88d3043c25b43a9866635ea1d3c39524b90e962c28d86813b160c04e4389880e0f6a1aec32f02dd0d662478104868f0d9c17442ff89b60bf625b824580160fb211dc10b056907062af85c30ab906e62618acc832f15ec3734195854232fa0bdc01b04a60822078c293072e)) (q (ReplayFast.packedGroup 6 0x35626c1d19705ea463c39687cf16ba313444e8e750576465411786d30cf219d46c0c52d0d3d33de05685ff116a44ec26085ff2372364c85485471772205c410926d0f9e0f7462684390576037c77648b58bfe3fda367c3cf001622d47d986cf098207cc679913e8d9f3f9c7f084f305ee07cc1e78cf319ee1b4436784bd05761a2c33b8fe48e9f151c3a74d2189e612941798d209a4b055c0994c4fa51649f245ac8b5098207cc05683cf001e17942e48c4f0d8a2b343fc87cf08021444276853707ba0ffc23e8d25214219ec2a49191232e44cc1639199250e35668ca83351aa534962318565086a16340058d890a8a10e46928d59189a0aec163820b032a429c06f86251daa1b4c7694d5989f620a46c18d810e21349684b8ecb04a605ec0ca8628916b07cc1e78fef116a3eda673c55700992e4e8a085fd22752df61e790ca96f72eb49234b63a31a2cf630091a4961b46642fe919295fb2bf430085ff24852bf691485fd24452ab62a38afd142529062ff85fd21a5214615d8b7d0ced1e9641484fa8c2b12fc56646138ff20e22304c6090c0217f483d4609a10217fc84343c98c1207e20c1cb3d03f502b6056810f0f4a0f24309916c815b1e941e48183015a07bc1e78c530bca2f94428810b0c2a184c8c69197098233ca30ad05b0c2a4172428c1ef079e314c2f28be522da18548b747a58f4a043424f80ad03060f3c42885f724c244ec5ee91a890a30b0c0f785c90da21ea45c28851043e0bcc9404851a09e0bdc89f47a583060f2405682c303de314c33dc2a5022204941e785c90da21f3c154867b167649ba33dc3cf0b921d942608b7b15990f261e4810f213a060c05683cf079204340f7867b1ab2172233dd03905861f3c92382f3211d18fe3d28b848793428c056818303de2244850418383060f240878fea87930f247f84613815a07bc1e78aac87930f247db4607961a3faa0c1c0ad079e060c0f78d1717263fca0c1c18318e110fe6738ac8887b01ac0d8903d2559060e0c183c9815a07bc3c98fee830702b43038fb51f8e3f147e085f70306184c7de418383de087c33d415b80d606c469292ac815b0f24056818309824a240ad85f7087a44cc0f88cf3232d10f6056818309820f24944863f188d056e056818309820f2431f913b03e22d8c6d191b909e60bec42884a5087a10fc40c87690e3a2b24099868903be06cc0da815b0e0e29026d1d1750216418a0c1c3c9015a3fdc7ed8da3079e17dc0f8927b251e1db47fd84f3159212a40c18b949b472c3431f8fea8f8b13cc5648a4b05f6368c34481b3036206d410986f9050222c43e2826e8c7f0f2405683cf03e618fc70184c11122381c2fb85c9159a44cc943818710c1381e0568e0303e622448c94e03815a3fdc2fb83c9079e07cc92a92a70c2a3fba690c8191042493c3e782131862313231fc2a503e60f24056849f079e18fc2608891022204948dc85f7189e31143628acd0a2249b42c6853909f60f74415843d1c0e380c3f4463f83e640bc05685f707920f3c92a92a70c2a407a1e4cfb7015a42341e4863f1a4207c48474d218bee13044488cf31c4118fe31f81f1213518fe44890d0879342342fb80ad1f6e130400783cf03e6313c4489255188a1b1456684010a220f2493684ed0b1a0f741ff843d087e118c86890c90c8e18fc3778d20a11b42340f8913aa11b02b47db88912199411e21a8850a07b1db409a4fe3a4f61d5c3664fb980da3d3a710d0b3021640f2623d05b021645b25b6c4011c3128be20382210712388470c4615886e284a056c0ad233602b45b6810f24e602b400583cf0c2a211c84a8c47216e3ee48464615821e49cc08680ad00160f3c30a85c9107e49cc8e89077145e454a7dcd24f208d18560879273015a0f3c2e4883f222d02b630a80ad1a2d185605686151fe13ece0f98a2fa51a411a30ac0ad254a043c939810d001e002c1e785c90e5a4aac21b861518663ee48238fb48c2b49cc0378721198e118c29b854b1f6649cc6228859100a3f8c3238a2f0c2a100436083ff0a061af495fc6b71fd30e543814fe3a4e617243968faf1fc6411c8024fb3a4e6172439690071fd2411c7d952aba4e617243968fad1ffe411c7ef52a5815a3f3a59dc2f5234502b659d80ad2145422e0368f60a08f0bcc3688c31042540de33c867318df0cb46d44b8183e22e0259dc0ad167631bc639c1f1226931be8c68bb780de355a59dc5fb231902b6056810f24e642a462983cf0b9220fc8c946198bf64662056c3cf021e49cc2fb85c90e5a2edc42c8647001602b459d92d7182a31cc85d9091086e0bec30c4b3ba4e6440c41f908a815b043c939810d25b602b495f8c6f16760bd481b4c6fa08e0bcc84d40ad879e043c93985f7176e21649368647021a4aac59d905b24de10dc42f80ad05ea185425e8c6f0da21b049524b3b879e17dc2e487cf0e5a2edc42c88050c8e002c17b889d0da20aec106820b047a085c59d8617042617c421b86c125424562955c3cf021e49cc95552dba1120f3c08792730bee172441f90f2a5af0f3c2fb810f24e63e6439452cf8672440295fc3cf021e49cc2fb85c90f9e2edc42c88050c8e002c44e86d105760834105823d042e2cec30b85f1086e1b043458675219d4aae2e4883f232d4a9615d8678a5431a2c33a4c278d82280a30ccc270c31) (ReplayFast.packedGroup 6 0x177e2c184e4840b042c181830103c207740ef8205069a31042ef8a79027a013c57392dd09cd29e60f181e103be299c0a3855f14ea29ec33e869b14f1177e2ef82b6a55737841758db32556349a102c29b053e0812955c1e303c222741638dd58f9a1d8c08f4375811237241758d271f6a1d9c3ad8fc1097a13045608db8828312f43f88d8a81130bac0a08db325e24aac0448d4d1a4e0b0c6c580170416366410b8fb50eda1ec41094089a55605046d98d270586362c00b810d0046004c03192f1058e3784117820d0416078c0f081e503be357c0448375141a013c533437586ea023c0d24089847a04340ee8399028e093c12484b724ba375467084bd011236e2955c2eb02824aac6d952f1828236cc17582bb2557349c0f181e116f6046a3bec769025d0dc61b881ac8283349c3be82bb18861d7c3c0810f03c607840ef8d5f25ea062c29b822b25b6159c0a08a6706e24aaa3bec10f03c2077c5bb83351abe4bd40c4877d0eb64bcc1b5857d25e14bd6033806b19c22bdc68652f39a4e043c97a856725e54bd6693810f03c607840ef8a6702824bce25b84bd1f8135560d68d5525e3160c96d44d989b212e2975c68d080e332a973c3d30e4d37ee2618dfb25054b963698d530d7216942bb85569e532d7411093171e514b4611092d094bf229c5bb820b041a0c041818e08945b28b452f52e38aee16941a74cbb9976129a970d2e10a8e15248fd52e1a402152c8f749478b06069a496c92d128219fc4a352dd803e082a96dc10f097136fe2bc855a90070b641034735978e36fc5bb45d19006174439a52d78216075a95fc39905711f6e3ed833a9827035c60980daa557160c98452a98b62032c0ea52a5801e001c16c928d856a4a2e62d82b6a513003c25b800724514a062988698a4df19e43398531065a1a7a934c02b0a0205cc0a452618c5218941bb85810dcd497626d84b6a4b315dc29185a1069d48a691483eca4a701a421c8430a4870c841938674a4530fbc70a84b8a3db168c1a74e2d87da0fac2918e2c95d32ba442550d9a30a09b4898440383e2019420150cb84da45d20d4c59d0351369e0f88da6a07f0f4481f4d7f87a235fa41fc3d1107d1a960f286a49b2f37b46cb4c7798ee218a430c1f110c1364e2fd8d9296d301b4576484f8032213a02dc01501ee008402d46cb8bf62da2347c2c31fe507ce10686cb041106061e790cb00de1a3c86583cf03e6060441f903f2371432e1e791330302465a859c3690689426e36986b6a12f07cc934509596ba0f141c4468f8d1e44fa43ec6d30ce5061e179887c830313cc0f9843f0d1e1f341558181030e1da440c84a883032b240c0868e915b07cc456508d898212fc80e50878b421562817c6d30c553f9e85b810b20811f763ba87dc9fc70ecc1a24425879e10927e3c7d9067d3f060f081e302393ed60ef81e3025d3b567d185ff1f212ec61e78bb08cf7127c33d4cfb8da61892679c4f30ea510fe21f8726948344842fe911a916b290430090d88f7b17fc30091ec8e9f10d431547238a8e33ea33dc67b015a3b543a787230f7a07c489947bd815a1c8c26087bd2266465c27982fb19e6129440c924f0e3a22d23dec0ad23261c8e26083cf0a8e2ee440b926d07ba10d421c872303e207bc9299139226e437c89d8edf08ce0e2473082530f7a3d3a3a7c3cf1fee3f6c7fd81f11fde17fc3a74ed59f6e42a484790ad098207c467985ff21413b4e0348ecc9d970a7c0834e078b561bf249ec4c102ae24f2701d2a9094919ee33d8e030216416a701c67b032245b26efc6d31b47354c35c8ddf076612b233dc191079e19ec085860717422eec2a38bb9103e179461ac1f1209d2e862ff906296fb0b6406f4b338bfe45d2357c60120d119ee33d8191098249cc1e78723177519ee0c88606857f2ccc3574191854a360c5d082bf0322468c17a867b21ea0b0c92387c70f3e2e1410f919a8cf72e840c890a3015a30d415f867b0f82497233dd19b23460bd40f983cf16fa19ec94385c905760ce439691a516ba1b4c73b86791b0319d41178d809a434a4c44e4ba1832244d2406c3cf17410afe40682be90fb037c0bd86cb8576085c36547c18bfe467a15fcc7103231f0469082bf0982003c00580111b460b0c70182f5189a21f43e687c7047a1d8c3fc879f024604841ee83db170a06440408155086a100410b821d043e02ac02e8e349c07380c10f91ac9c0707cc1e78b47170a1e9c3cf881f188a2ee421191969b47422426081f321f6368c87947c19a421f0470148b59c0e292a21fc4f3087d1f067fd87c1116a3fba710c323060d0e861d087028f830bd40f983cf0f823fca21fc76f103e10fa703c63b0d11380e15f8fce9b47151c2ff8acc9b130a7c119468f89e60bdc0f992ad0d1e1db46888135030a0aaa6c1c125022135662fe8fe29a430afc7ed908f21be0b0c0f99133227617fc33d480d824a203267bc6d3257e354a406c2a502211dee36986788d9f06c41368b6a888f0bd410a4403a4b2085215fc00b057e100c89991971a4210162608fee88070afc36785ff2276002c8dc8d2109823fda15fc6cf19ee44cc0568fef0982463c8509197232237046e28b0d1b0620843fd8bb907120f6c1ee84050a6e14e42a084030e561704406877b088e064c6ac87cd0ec64a0c08e82bf02c5356617a927d113a))) (q (q (ReplayFast.packedGroup 6 0xf0489b8bdf0d8e19d4401822f1fb6006c25e825d1cc2187c0ab803d0cb223f20d2c1f1226e07bc86f927318e6043c113837b097a069489e82d9105e136c26a8b77114e005c8988c8f1cc219d41c487f5257a03b4360833503e2178c29b86b30d5a45020d2c37b097a06940f8913703de437c63992731bf2196c27082bb05ae158c6cd8fdb227e1a34514887310ee208c3b181210ebe44c400f84d7116e26dc2fa85ef07be085c4e08209049e21fc89c860d13e922de0aa81f103de437c20084491cc200c401a88cd053e25623afc4e1057607c493981ef21be3f6c1bd84bd226e089c89f8a2910ee1d8c09081550ff2069416b8d9b07b60e242008e61002e008c116805c89c3196c1bd822703e244dc0f790df24e631cc08784e1227e28ac898868d0ebe08ac45b8577002e13ac730852b080e26da45bc22724e631cc0f881ef21be37e452f475f8a0e31ca1bdc22724e631cc2838468844f06940f881ef21be49cc639810f116e229c15d82d905ae366c53b875f03e244f47ed9131099644dc113840107b61fdc41c8a29227d089e61a81f1226e07bc86f82271cc2005c1bd475f83e249cc0f790df18e6229c7ed82d705762f1c61a810f0002178c465822b096e14dc25e84d311a610446438449086a39848998fbf08624a9c3af48d39bf22d441a548cb83e207bc86f801f24e63f6c16c913d18e6043c6fc92290ac6234c1ef88cb03563982465c1f1119644da469c1f1226e07bc86f84491cc2232e0ab88fd0d1a44fa45bc1a506191b1e16c86768cb317a447c44e183e207bc86f81a518e649cc6fc890516ed112600f837b845a138402f422782ae101c473422588722bd20d2d27318e6043c0d28225060629da112cc7324e6043c0d28947079629dc0b985072569069693981a5186a00ac22441a5875e07c40f790df24e631cc08786591fb608941138e6115ee005c76f88d314f206941bd4659a4e631cc1e583af03e2043c7ed8225044e398457b8edf034a29e448443cb821e0e4c95f437b83e244dc0f790df24e631cc0878df9024e04a4489891f012e36a489f913d0d1a2492113c1f11e9e07bc86f82251cc2005c9398c73021e37e484792b303620dec04b822686f706c40f881ef21be31cc93988a705b2089e89e81f1226e49cc639810f227e28ac4a04225876607c489b81ef21be00b40ab823911b20f2c45b803311ce08947a780e51dbe05ec89c86591196191c89d422591b20f2c45b803311ce07c489b8225044e0ecc1d7837b1b3207bc86f8d9d18e649cc05788d300ea006c0bd8a7122721b9432c913d1202232c3638e230289234e1d78c7324e607c476f8a791aaa234a53cc1f10326423a1e5c1f1226e00b41d981ef21be49cc639810f079600a45e981090a7a29e21e5c3cb020e29e647c84990bd6239a53bc94702dd241600f92dd1c120832471c8e311fa19fc4824a6b82ae3f6a372c6e50dd615442c092da94571a7c6d4852d096d2506346894094171b944aa84d90dd112b638184ad0b5608aa503c32b114d251e294852f096d24b6093892c905f49cc6fc928c8efb0a7c08446f58afa07641d793088733148c2c0834e83ab0e640a781d4883b0dcc37343f5a5ae075c0ec8027029d0dd60118148855f160c6d542058a3a00cc2f683f501e5051e210856502871cac417854e827318cc15786f50df1047e15b830481231624375408f8a8e062a045c77d0eb902260448dc906ea3534011808b097a047c047813d1a4e13046dc801907da0fbc2008e0f0b0e004c04881a6811f02246e483751a9a022c25e811f03c607840ee8d27098236e400c83ed07de107409c8399028e023c53a84a114ee169c18c408f8b0e069c04c808e8273078c0f081e503be299c4fe858701321f5c0298371041229fc53e8a8303ee362a08fc1e303c207940ef800b0cf6050c09c8db914ce27f41f785870132069a045c3751a9a078c0f081df0116047c0a181391516251c533411f811633840448dc9040a0dd46a6802307a607840f2811f1b1607bc6938fc10ebe1d843ad8747102e129c0098063010a49ec211c4231b81177e6b88d48823f081408f81e303c2077417580971b66177c15d92471baa349a2efc205011633841ba8d4d004607840f2820d047a004c0318d271f82020c3a3875e812f0b64945408b86ea35340458db31b32042c10280230112372469381f107a63f043b0801300c64ab2047c1e303ca077c4fe8af71abe07646e085a70a8e282a045c20506ea353401181e103ca077c1758d99012e04e409e8d270bbe362c00981f30116023c50640979b320a9410283751a9a008c0f181e103be0bac5038d270bbe362c0f980970116299c0a18012940f078c0f281df13fa015c1cc8e208bbf0b0c5bd8fc0840b006400a8d271b7233847e087610fee0f7421c8dc0823f02246e48de1040a005c6938d8b09860b3c08f8de6840b37840448dc9040a130c69344e185360822102cde11bce138410282bb1a4e047e0f181e1023e1d8c43b8a291b9d13861ba8d4d011207840f281df09c204f40b48a0d0bbe28aa270c3751a9a008c04481e303c2079402c89fb140e14ac2c1884f09c108161ba8d4d2556379c0118089040a362c53c8de11b92078c0f08d27059e2cbc5558a6b042e160c97e805c94f337841ba8d4d011207840ef813d02d2349c1678adb16fe) (ReplayFast.packedGroup 6 0x2a8c5b88bdb1851027e1e183bd078e0ed441340938b960f0c0f681e703d20ef42ee83c7076a07ac12c8257012602c404f801d1af2029400680710f720dec11883f707e6052c32b87031a1e377441385d907861a7c12f841f186e2f4461c85e91991097e1e183b5061a07b40f384670e5e381412f8c2c904f09b46cd441f83da07ac5518a43005e2f421bdc4151af102c60f681e900222b1a04fcdbb01260f1c1de8257078607b40f481eb016202940068071013e015e1198056813f17642ee841f0f72172c2ee84711a1e0dec04f470583da079c382882681630f1c1de8257002a36ec03a85d90bba107c1bd80b08603172c2e9855b060124561e983d11bf9024e04983bd078e096450a825692270d1467345df879e132c43940018002177a484c0011ae1240600092e68f1f00043c748fd80022ba2212c001084923e60008bb091eb00046ac443f800210fa406c001101923c60008d5691cf000468d477380021dca471c001176d236600090b48f2700043c948d3800240fa30ac0010c2910f6000843c919b00045ca48cb80022eca45bc0011afd20de0008836912300046ba48758002499a439c0012545211e0008b0089470004251483f800220fa417c001112106e600081b8884f0004213472980021ca2401c00117d91d7e0008acc8e4f00046db466f800219ba362c0010d8909ee000827a8e430004663471b800229621dfc001077d1c4e00087208d7700044f546a7800227c234dc0010e35199e000929e8c9b000493845ef80024ab22e4c0010b911796000927a8bc700046224583800249522aec0010bc9139e0008846800b0004002406180020182188c2bb0621056e000815a86f7330c2038dd0813f07b40f3809e864f000435d430f8d3e19ca180c04d077a0ed41a541f180021c9a0f7c3cf07860ef41e383b51b3636d44568d4e834b00046a3409f96de027c51f80b9144d027e0f681e70c99024e6e185d30bba0f5422c8093013e115c129843503da079c1e383b504e619c41e183c71b1a069411885cb0bba11c41e383b504e60f0c1de8ddd1986366c687846704da08745e841a5847a00940f681eb061d00f61a2804c800307c40f79273007a069486f800105d60dec16a832306020c9c96e8c35227e20bc89884f3127a39821bdc1f103de437c1bd822709ce12f40f881ef21be0dec00f913f000200f49398df90bc6157416c809714e219d4106810b0d8208f414c8c350fea13cc64384a5086a188c40d8875227115760f8913f227a157434691368abb139c0f881ef21be0dec00f913f007a127c939855d190e17bc2bf89e109ca13cc2ea85c50a5e30d4085802b0296004c1ff80d108e115760f8913d09ce12f40f790df06f6007c89f800105d6069401e849f24e614ac97e841502e64bdc2c18581226e23f44f4892513ea044c4c48a29055a21cc4d3871d0d4e1a14531914089cf0dec0f8913f03de437c0d2803d24e644dc11386c7227a130c3af437b807a07c4898867b034a130400081ef21be49cc6fc913706f60b6415b8c5b002e398420384e7191e1c4c29689ae89cf07c40f790df24e60b640008df9007a44c433d82b718b6006c0d2849f0cea1b1c2c0836d09c606b4297852b12290dee0f89137227e1a6c401400186f607c40f790df034a00f49398001097a13042619131227a007c3f882d914e2083420a833104770a6411c400186f607c40f790df007a49cc0008db1047644c433d82b880030dec0f881ef21be00f4939800105b20ad4005867b14e244c4090c331044d0006000837b0d16069401e849f24e607c411d913109ce19ec4c889d3056a0aec33388770ec604840aa812b116e30d211dc1f103de437c01e849f24b608ec3f884e1190d08ee92d855d15be4b72000c37b0d1600f427684a51036205c3c088090cce0dec0f881ef21be00f424f92731bf20ad411d800b0cf630d41d49131211e4b741068331053238243fa83430bde1fc48a084df0a92421c000466783e207bc86f927305760b64333913c86f707c40f790df007a49cc1bd91310cf62fbc0f8837b119644fa417c03d03e244c433d81ef21be005c41788cb900644da417c1f103de437c93982d9105d200e0d2803d03e244c4260849f227a139c3afc68d13ad0dee0f881ef21be0694939875f05aa08bc730837b02ae200c61a437b83e244fc93981ef21be1d7c16a92dd065e44dc1bd83b12536238a401c23b24e50dee01e927306f6200a45bc02b029d200e0f881ef21be069493989e1130623c43468117022644f44e9891f1b62137c1b547f5882a08e22f7c1f103de437c01e849f0fe217bc643475f83e244fc0d2803d24e644dc3af913d09861a344eb87f5057628a443b8763103e0484252815509da0dee2798c3500560dea3fac99b03e207bc86f92731bf208ec1598905186a30fc1c98395125a23f23afc1f103de437c00f92731bf20b646d88a710cea08344828299068608e41d281aa8cb30cbc025461f8a5e05b2000c1a50002265c47a8985024e044c0c545ef8a4613862bf84e486f7042c0a74227a4b61a7a0d2c1f11fb500f69398c7303e207bc86f81a505aa229c2de81a518e649cc0f881ef21be0b544538327064a44fc89b803d227a1a3447e8301186a005c5358e60807b07c40f790df24e6069416a8c73114e0c8c96e9131060230d419283270772)) (q (ReplayFast.packedGroup 6 0x15c184871f0bb207b40f3869f036a09cc14180d70cee35840ee8375013e1ee4367403d81260ef41da803d0366015c0da828307ee0fb20dac3c7078607ac0d981ed109e08e40da4093836607a400f83c303d607b442783c70472024c10441e98b96015c2ec81e90a1607ac0d981ed109e0f0c1e38231036b0f0c1da8057061a172c1e3870304e62f04143830106f60c3c31a81b4860317641e1869f076a172c381871f060229546158c5d17ae18d42f48e16860317641e1869f076a172c38181e706022dac5c88b8d0c6a19f471343018bb20f0c34f871f03d604a421f8827152e17a470d42878e3e079c0f58301156a295a0dac71f03ce07ac14381b4861f1c7c1878dac86f71c7c0f381eb14aa04b40958a92813f33e46be809f1a310c3e17d8e2686031c7c0f381eb14ae04b40958a8e850f1c7c0f381eb06f507a60f48057077a0ed41a5873483d306cc02b83c3077a0ed40f492db09b60ba418688a684bf314c70e41e98bb20f0c0d9869f00ae0ef41da8735061a1acc453927f05d100360068058813f0f1c1da82730e3e07b40f381e90362027c5118ad900f62d7a121c00b130507761e183bd078e0ed46cd41b394a236ec0ee81b3086a1c8a0eec30103ba12f46f185dd0ba606cc22b85d907861b4c18741dd9b7629441e781b3086a21ca0dacb73024e2a920d9cdbb1ac22614180809304be40bc049871f079e019c333874511f2202c0f381dd03d207ac6568dc31a52375c21c8193119617ec5818ae3010a29cc26284c7085e0a1c12181b5036611ec69d425f81262614033825f0872378c391c5df1a51097e2ec85d309d6019c0f681e91a66380412f819309961c8c50c498583da07a44c28ce2927b13cc05b4915836237bc326485b879e24945dc425d88c60972426c7a90b911c8e03f8b048e3f015c6a7443f956e04a462e437580ae34246818d151a2634742748d06840f0f4403481f083df01a42fd884c837f0f4c21f41bd886a321a0aed3190425052610e81fa81d7001c1f6408188ce17fc39140579b86015c0f381ef03d600340a584ed00c606f46b080811b95015e0f381ef14a2015c04981eb037a00ac0098915029613b40a481ed03d203ac00e80a91a5236ec6e58435098221ca0a4c1ed03d233bc6fe801d015237d48238d3281d7336467880818a8e02da02bc1ed03ce0f1c1da8081037e020407581eb004e081c1e181ed078e002402b40eb83ce07ac0f78081004e052417580751492081c1e183bd078e0ed46e18d9b198636341e8821d127902066878081040e024c38f8125078607b40f381dd03d20ef41e383b503d609c41188cad1b36330c6c6821d01ca28d450789ff143e28cc518856906c205e42c9827f04d203ac0e3815d10b502060408207078607b41e381eb0046006402b40819a1e0f1c1da82710ba6177403a84590126172c2388080840f024c0f7871f009a079c0f5820706ea005c55482ad0419081e04983c3078e26bc11c8206935f0ef438f804d076a0d140f783c303ce07ac15692690299269e5e78a3300622a520dfc273037d1c7e0de871e925b07c43d9471f83d6079c496810b0e3e13b4015814a933724043d9409f813e377238fcdcb14a214dc05bc3d3133502060f681e703d2020438f80b717ea01ec58840b7816602dc5d5492d925a36d24cdc9250951265e57f8a69022e2c124c8d2970f0219324c4c2c3250524b60de892c914307c44504985812602a231fc2c30c7d260e1f284b892b302f43d7821092830874438493d99361a6a496cdcb125a19ec0078011054a0f0c0f681e7077a0f1c1da81eb060e053449e8d451a5a348c42782f5196a0fec69f80d91a7208e413c8cff044209b45e6493d87a613b4007800b0022172c1e181ed03ce174c1e381eb127a213c1fb83fb07da036411c84bd094a20843e7894105520cd4673494185760b0c1058d5b0c5e341a49ec67b1b7524b61528aa8924b0014410491f8872177a12fce011a66177c6fa408183da079c12f891f124a020451080b9146d24960f681e703d2284405c8a0c923f079c0f4807f016a01f456b425f923e01f412f491f83da07a451d8081142d244e4898c5102522e1a489c12b024e2e9a12ec25d0865209e55b8ab30cfa2aea3dcc2f305f637c2397c68d19951c163ac86718eae179220fc035006628021bdc12b025a2a0212fc1e703d22c4c0598ae484bb4a9c32641ef821a097a049c0931bb902c629b872681270dec04985cb077a174c1da8912812702c41e383b504e607b40f380930ce2343a049c1bd076a172c381837b01620f1c1398093078607b40f383bd0ba607ac004800d00c6343c03880dd04ba0d141f9804d00b2156c11c86b90416188c15d83eb03de36ea1bdc7b901620dec20f80110e0a07b40f383c7076a09cc06e80710e5e0f0c1fd8735061a08ac25b8335114e14dc25e82bb1a52358494c8ce28f7302c41bd841f00221c140f681e7078e0ed413980dd0e5e118c6e18de91a9e372c6b085ff18cd1cbe0f381eb07f6052a382c0b11a1d107e058837b078e0ed413981ed03ce035c687437b8052343a058c5dd078e0dec32b80b086f7172c2ee80af08e20f1c1da8273037a0dec3828dc31b96151c6b0437b8b96174c2ab425f8b960ef42e983b50216244a058c3b50b961c0c04f85dd015e11c41e382730786079c0f5830d04be) (q (ReplayFast.packedGroup 6 0x2fec0bb870b03c20d4460185190e561704963862d033e03c4535416b86ee0db41b98bfb07020de457f81770e1607841a883bb075a301430e816b0f0e4b1c4558bd9105a072405780b51472041c01686fb180614643df872b153611dc0288bfc8df70ddc1b6837317f60e041bc8aff02ee10bc1cc8c070b56303c2a7c6a90df2119c2a7461d86e60ddc1d68c0506f22bfc2b786fb0a46300a0b5c37306ee0eb4602836d17f60e041bc8aff02ee1c2c0f083b906a2067c30e8c0314d6146402580f1024a05ac5318a388c3b0dcc1bb83ad180a0db45fd838106f22bfc0bb870b07720d442c0842f0a460e6460385ab181e18742908a9b009604942828a7e8c3b0ddc1b6837317f61aa41c0837915fe05dc0f0835107761e6c4e086f917fe18cc27dcc090c3a4be21d6c37706da0dcc5fd838106f22bfc0bb870b03c20ee41dd8513115e2f6427d871108f211d41d6431d863a2ffa27dc3bb07720dcc1bb837915fe0db45fd8177070222bc3cb882b0a260ebc2b785691806301c37d85c50a5e2a6c09484fb0cfa29f66078a798d621c0237dc37706e60de457f8569180e158437d830e915f144c38581e10392071c05780b5024a04a451c8a9b020e013c016805117922ff42f68477081a1ffc3f5856f187e300a3cdc1e1115e22cc963879b102606840e4847b00ea02bc53c46fb86ee0db41b98bfb07020de457f81770b4216946028c0f0cfa29f437d88b30f36071c092812d02522fe45268a9a94fb0ddc1b983bb0c66195c60444f9861e162c0928a7d16c205dc1c081c70f2e1e6c41588b315063004540849f0a0a043460284bb0a2613e421f867d181d2a0e2c585af0b4616a46078c07180a1aa433e86f695030c3c2c581c70f3622cc53f8569180e10bc21f8c05181e19f437d863325f2302253fc1c70f2a4b1c5ec870b03c206842718a7f0e2214742908bfd15360f7c0b98bff00a201f451c4a7f88ee11d45fe83df17fd29f60e785a70b6616b43e98c07181e3014354867d21b929ce335869c949f04941bb836d06e62fec1c081c70f2a4b1c5ec847306f22bfc0f083510ae6068403e8a39093612646048bfd0e1a1c4428e851f1816054654d866b02a11f4e0bb817f16c2301c34ac5a703b105ae1a88795258e068403a862d17b20ddc1b98119097a29ac1dc83bb02d605cc0288bfd0a2e1a542e0870d1812126c53985850c3a293c230469586ee0dcc1dd847d09060eb65ff8c09063b1874625416b8baa14d429985290212302c5fe8c05009e1c2c5e48639063a30043e8926b05022fca078cbfb070205dc0ef83b906a20eec0e381c9024a02bc0b7816b0752012c2ea850d0a66302c6028bfd0e1604b45fc80f11472013c0828bc900ea0c742f681a10f16033c3c892e9075a18e434a8281180219f45f98e1f181d03c638580af17f60e040bb81df06a202cc2428bf30e564b1c0d080e70fa60c740788bc894f711f439592c7034201d403e8a79820a28e2539ca6b02322ffc3ca8bd9258e068403a810900a2352c5fe847d07ae145c6b5871094d729ac54d8115180529ae08c8113153929a61838c790619298e0ef847b016a05c62ce817094bf142462f4a5b826e30fa52cc57f09220c3a52bc57f07be1244187850315e107b624a81ec94ab1a0c37b4a5194a2295454c812d152d2956093812917ad29465ac8a7d02562d524f5c1e30a42204a482c48712090c5e18b89ea949f12f42008a5a949304a40b14a438a06043407685a7029528ee86b904305f6426251bc5b108bd28d62a287208a17136c2854a33995e1792518c2f725dd289e8b0822321cd288e7318e6d058a395a510d07d20960b148354a1f843e38fa50bc2f305ea3ec250ac45507dd28461e8872883ab07540ec48939126442489184cb1fa928368b5918b0672427a4ffcc2f22fe130c7f649f59612461a4f8d01d0586475a4f5c11702c9275e4eb908893d3472421c91d293c33b6421b8eda93af3b3412090a6806700cc07a480f904a203a4e9c625053a095a4e0c58f08ea051a4dbd1910872460a4d7c2a30cad26164c280cb019a2d7a4c2cb6501922fda4c1c28525bd241614780f2904f168c62f434d8b4615dc269830f069a293a3dcc011096d1e760c989148367052c0a9852f0365022e7df815701151d262d385ad045504d61799249257204d22e8c5fd19b910ce2fe84670ba210ca2c4c58906f24c22391c4b715de12ea38fc4db0ba51b3e2a287268c331e7430c8afc8ba7174c25b45dd8022003c06d409784424a5201ec03d012d176601e92a48ba700f491445cb807a38b21ccc03d0731142e01e9288887f00f4971442f807a49621e6c03d12090f1e01e8dea878700f46d2424d807a09321dec03d1ae5092601e8248849f00f412743b5807a38521bdc03d18ed0dd601e8e08808300f4020434f807a2d4218cc03d0631072e01e81ca869b00f46764345807a4c4a192c03d07990c3e01e834e860300f41a6428780da001212ecac919ca292a118caf30d7d07b604d8d7683d7092c150820883d30f3c1ee926d0bc5079e2ff81dd8a8e1c820dac14b03670c940b940d7872e037204fc03d021a006420a850707fe1a4c1f680ed1786122426991ec810f1d24043409383e21f34155405787a20972026cd3d164500f61de8093076a0d1402683c7036600f400e801f04ae0f0c16f80070012) (ReplayFast.packedGroup 6 0x6843cb8075015e0412074c22903c203ea067c37306ee0db45fd837915fe08a403b8bfd03c20ee41a88485019e03a454d851f01e62d8407dc5a70b6616c42d68c07181e300460286a90e0e0e0c31c87df067d03ce2e2858b0b860e0407980b518020d142d48c0f180a1c1c0948cda81e707243cc8bd90e661c441d580f281d30de41bb837315fe0db45fd807717fa0ee406784850b1607841dd80fb16c203c4074815081f717142c585a70b6616b42b88c07181e30145fc86a90e0e0e0c288886714a903a624285c50b16170c0f080b501e230045ec83450b52303c60287070a221c42067c5c5015700b40188173153501de1bc837706e62bfc1b68bfb07720d4424080ab1472033c187822901f6067c0d0807500fa2ffc03b802d02e629ac1ef8a850dbe118203bc35106e60ddc1b68bfb06f22bfc0f08481015628e4067830f045203ec0d0807700fa2ffc074858b0776041c60785b316c20e040e4815182c21e62083c35106e60ddc1b68bfb06f22bfc0f08481015628e4067830f045203ec0d0807700fa2ffc074858b0e0e041c2d385a3076a2d846008c0502ea05ac23d8bd918161c44287851502a2300a083c35106e60ddc1b68bfb06f22bfc0f08481015628e4067830f045203ec0cf81a100ee01f45ff80e900ea162c60386a9020e15340ff87e30dbe1b6c60184c321b5041e1bb8373077620cc144810681d301d4187858b12c203a40dd8b610b4e16cc2d68c07181e30141c186a9034620cc3f087df11660cf452a88a083770c3c2c58381016a30040e583450b4630146078c070e0e1aa40d18833105a1f8431687111166071c27886f68347153425087e3180503ee5fd8aff061e08a42c5878711562f6441680fb03462d841c080b5038e30040e583450b4630146078c070d521bdc279854c8347162c2d385b30b62301c6078c010706153a07dc787105a2f64455879117f62bfc114858b03c21e6c602879716c2169c2d985b1180e303c600870707061aa437b847b0a9a13bc2e040cf86e60ddc0558a3906f22bfc1b68bfb06a20eec1d785c50a1a14c429285330b76302c6028a9b063e03ec05780cf178a059403e877717fe05863998107920a13ea07dc7d3033e1e2c3ba816101f604940ed8b60819f0dcc1bb83b9077614cc54d802f070e2f22055c37906ee0dcc57f81e106da2fec1a883bb075e184454d80ab0b8a143429885250b76302c602870b063e06ec0168109020e01d40d1878b019e1e443ba80fb16c203240658bf31802260c2ca8c090b8211d418e41bb863e1c2c2db8bc502ee01d43e98b61021203240eb805317e604945e4837f050206ea055c37306ee184454d848106f22bfc1b6835107760c3c0558247021202bc016805317920c6c16981d314d50b4e5fd8aff045216dc0cf85150f0e30145ec879a845305dc0bf8b610b4e301a0e9c37706e60eec055810900a62f2401684810c222a6c0e98229082a13aa114c37306da2ddc240830f06f20ddc57f81e117f60ee41a883bb075e1b5c36f866b09b6302c23084f917fe1484385831b0b164be4604847f051a17a418282290cda0bbc5fc41d386361204187858b06ee0dcc1dd84e325fa0f7c32d86df0cd62ffc97c8c0b18121c2c2f4852108fe27ac30740ab89020c3c1b983770c222a6c03a80ab005a014c07b8bc906360ddc1b9835106f22bfc1698c0306da2fec1d787d303421e1c3c588ab17b220b43ba869716c216b40e98c05024a14540b146978b160ddc1b6837317f60e040e381c9025230142d486fb180102ae240837306ee18441bc836d07720d441dd8107015600a403880af061e2bfc0099285012a18745ff85ad0b42140c3cd8a6509c61e549638696815712041878071015e01d42c5837306ee2a6c1bc8aff06da2fec1a8800b001e02ac3708c0314d6146c0d187870f162f64412879b180a18741ea845509a2133432d84a10dc6301c35885a7181e2d841c1817703911e6e2c58bfb0b5a16845b08a650f2f0e040e446e194ae0f7c30ec46f18bd18461dc85330c3912061bc837706e62bfc1b68bfb07720d441dd85cd0b0a1604370857b17fe301c0bf86970f161e343ba873309021e5c30e8bfb15fe301c0bf8c0317fe2a6c3088109020e01c4055801d1f763f0c21b8fbc8c2300b4029861117911e5e57f8bff09022fec603817f015228e403e8eb2890329ac0b98055005a01445e48a3900fa120414580f48d2f06840cf807d14d628e430ec05102e516ee295853314d505661bb837301ce05ac600836d17f60e041bc8aff02ee1c2c0f08351077615842dd856f0ad2300c60385a3085e0c3c602852f0a562a6c5fe8129063e071c3cb8bd90eea1f44524802d006200d451c8bc9020e03345f98285032a3022073c37706da0dcc5fd838106f22bfc0bb83af0b8e175407385730ad22ffc6038319092a124c2448bfd1472302460085e7016a07243cc886b257618cc53e40e788e60ddc1b6837317f60de457f81770e1607841dc86c1075a039c5ec87110a3a144c2908bfd180a2a6c248804b149e2ffa073c4730b9e2fec1c081770e1607840e480e7258e1cac28e851317fa30140e58499180202d451c40e797f60e040bb81c9038e11cc1d684bd0e1625841a881a1033e019407881f1153621dc376852102b227ac073888d1472126c24c8c0917fa179c3348696875b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3004061c59b0b1e030c60740cd891212345ff8c0900fa350405040ab95fe039c601856f0baa03340b98a9b01561c3465b8c090062125c5fe40ab8baa11cc0f0883d0b8201f43c88bff033e12443e98bfd015e02ac64640cd95fe300c2b7847303c200b40748c090e1a1fac2e087330f222414066819e81d3038c6018aff092e124c5fe8d4b17fe02a41eb807d1d6d033e07183af06a20ee45fd8aff01ce300c2b785d508e60784535816f02e600b40748c09092e12342498bfd1a9630045ff80a907ae03bc03e8ceb019e1702074ca6b077217540b9802d02de04941a88bfb01ce300c2b7847303c21c34074807d17fe12442448bfd180203bc38887eb17b220a43ff80f116c204fc602840b098213da077c5950b3a301409f8b6081d30a3c601856f0b8e11cc2e780f50ea24b1c0d0817702fe2d84603813f026e4c12073cc030baa146434f8c0a819301dc2ea837706e60ee40648c09092e2ff4073837906ee0dcc57f8077019230242498bff0ae6126c51c807d092e2ff42ea847306da2fec1dc8351075e02ac06780e910020f5420540e9875e0d441b9837706da2fec1bc8aff00ee11cc0648c09093628e42498bff00fa15cc1dc85d5092e2ff405580cf091a30042e781e114de138c3358c0b0e16170431c858f180a12ac60340cf8f220a240d080ef019b02bc3e940c986ee0dcc0668c0700ee033c2448c010b1e12445fe849514720db45fd837915fe05fc2b4870d0baa171c23985cf03c20ebc0648c0b0a3a179c409871110de20b495d8633181e1c0435086d701d1039e28e80fa819f0ddc1b6837317f60de457f80cd180e05fc2b4807708e60d441d78bff019e16342c78593180a30045b0848f091628e45fe807d051e06846a1878d015e1ccc15380f500622a6a067c37706e62ffc1b68bfb06f22bfc0668c0702fe15a4386807708e607841a880c91816039c5b080cf147201f407981a125da3012067c3af06e60ddc1b68bfb06f22bfc03b85c70e1a033460380cf181e05fc0f08499091e2ff4600851d13821a8438040f38e1a078403e81a11a864b1c057872b1a6e148454d40cf86ee0dcc0668c0700ee17541dc80cf01f503a62a6849f09c9033e2c8837706da0dcc5fd86a907060de457f85690e1a01dc23981e10772039c5b080cf1166204c4f585131536041c60240cf8dee1be433e867f0c6618d46028bf918022fcc06a8e0a819b01dc2ea85cf06f20ddc1b98aff06da2fec0648c0b019a1a8436d86d70d62303c1c180e917fe15cc0678c0509561392074c473092a12442448a3917fa300414785e70b3604e2066c37706e603246058077019a12445fe85e7092a28e414784891802171c239837915fe07841b68bfb07720d441d78701181e0e0c2cd863301ce4b145b08313063e2fe454d813d14b6047a066c37706e6032403b85c70b9e0de457f8bff0ae6033407484ab0ab103a636f837706e6302c03b85c7075e30140678701181d033e289870d00ee11cc2e7837906ee0dcc57f81e106da2fec1c1867d0b2e054496485e70c662ff42458c00819b0ddc32280770b9e18a437140c980ee17541dc8a7280ef0dcc1bb837915fe0ee403b856f18060324605852d14e503261bb836d06e60334607837915fe01dc2b48c070ade300c217857317fe16fc2da856106a20eec1d7815916c2169c187852b0a5e2a6c27d8bfd180a19f45fd83830bce1a8c147828514722fcc0648276819b01dc1d7837706e60de457f8569180e169453c40c38e021ac4603407786ee0dcc03b8c0f019e2d3203bc37706e603a460480cf00ee2ff4082830f018614b460585e7028d030e0678105061e14341bb837300ee2ff40748c09090603cc1bc8aff06da2fec1a883bb075e057c60585e7019a180c36d81610b2e30142948a9b14d640a437886f30186222c32441618c0607841dd83af10260eb4352886f147219243f7863317e6261413b415f8a1a07842938535180a2a6c53585970fd2170441e87750f2201d40cf817716c2075c092815f005a00c40848a38820b03cc1bb837300ee2ff41bc8aff06da2fec1a883bb0b0a16042bd8bff1806301c28b8104819b0ddc1b9807717fa147406780f306f22bfc1b68bfb06a20eec066830f0b0a15ec5ff8105180d03361bb8373028e0db45fd838300ee2ff428e80e91812120c079837915fe07841a883bb075e17340a88c050a522a6c53581610b36167c6008b610ace2fe433f86a301860a3c142888514722fcc96380cd0fa6067a0b0c31f03c21fa4376883d0eea0a3c03a8165147200b408441518b2e19f440988b3111a1bdc34886a10cb61b8a0a3c37706e601dc5fe80e91812120c067858107320c3c602852f0b2e19f43368a9a820f04fc025410588fa07840bf86a91382164453d8c010b8202bc3c8862d0f2e06845b0807d019628e2079c37306ee1c3460480e98776195a067c37706e601dc5fe837915fe0db45fd83510776170c2e28229019e2ffc08280e90e0e303c1a285a51802301c2108d6e81d311f4114858b03c229ec2e080af0c5a1e5c5b085a70b6616c46038c0f18021aa40a340cf86e60ddc1b68bfb06f22bfc114858b00ee2ff40f083510776033c51c80e916c203cc08281070b82120c27d410786e60ddc1dd870d09f504162e2837706e60ee428b851d180603ee5398c0a81e70d441dd87910c5a) (ReplayFast.packedGroup 6 0x15dc18740bb811602240418dc9007e043401280371b724ad41e781e503be118c009806301a202ea01fcd4d1b3237046f382fb1bb600dc6dc83cf03c6077c2ff812f0eda179201bc08b0106372401b8025082a027c1ff8d4d1b32118c5608de71bb6135c26982fb078602fc68640379b3200fc6a68cc1023a00dc175833e823b020c6e4810d011612da01bc03f1a9a022c0418dc9021a00ac0a78cc11b9e088492e8de103c6079425e8da11a4e229c6d98037023a2cd201fccc103c6077c01f8767025e366417d8de6807f349c04580831b921cec3ad803f1f82050425e84691b65022e6af8351062636e41ba8cc103c6357c0418dc90a0e353427681df02621d9c39d803f0ed21f243b5878103c2062c0c48537066a090c6f0837d06fe36cc96d8b77097a0aec0458d2686ff2274693437d810637242838d4d1bce0bac17b8bc71b65090e26d83e704860fb21bac0831b92141c6a68d5f062636e46f384ed03c607840ef808906ea373c098876b0ed21dbc3c087c91102062419a8bc71b660bdc92386870eb20aec3458de109b619da189c3cf06260dd66af835180de3702189c0831b92141c6a684ed06250cf608684ff02d2053a189c1e303be0c4a05dc0bb1a19023e0f081df011d0c7630086ce860b085c96e42ef804e4a1208ec73d0eb9020e1828db903c6077c0418d4d023a1054660803f0e7e1db409884f31bcd047608e8cc1010635341828db903be36646f384f315920bec177876d0fe21ec442b8d8a85df12f40f181df05dd047608e8d2685df380c098411d860a36e40418d4d03c607840ef8d99158212f408e875d0ed22b246f34083860a36e4041810b1a4e36cc17784151bce05043b187cd063a362c1618c4d1b310c761828db90106349c0858db305de10540a0875b102e357c3f884bd094e151c6e0414198863f04161814085df020c0858db31a4e0c146dc81e303c20794660831d0e7e1d846218fc105760b0c25e8d8b25ba1fc4431885300aa1f5c177431d83c6079419e403f83c60794200831d007d0cfe6e781e303ca36641108b2516b904f624a81aa8107349c6af83051b7204f400f801d1b1633840338082827b04f46af433d806e0c7618e8dce827b00ac009806303c2077c19e8ce11b82151c0c5878302790cf603181e103be01c46868dc10a8e062c3c18807050a376a18ec2211b31020e1828db907a6078c0f081e50d361934333873d0e8e1d6c0418c431f8207dc25e80371582330201cc0390fe50c1669384c1060a1d843fb83dd060a1d6c40b87650982239c21184a686271a6c3b48130860b13047e042f98e761d9a177c1ed13f502fe0f281df04da08543d780be85a71dc444142a78b42156a147c4950c510a26087803c80cb01943ce428580da17fc70940bb81761a6a140c5fd0ab909de16191e309824732138c5330a5e17542e683ed08b1091e180824f1fa20832114c711105213da0ffc5a309120c3a0e9c3d30d3506ee1c7820d04160c8c1ba41a3a272469c0d191b303a646740dd84bd236a0bec17c41d3834646cc0dd84bd021e45cc7fa82c722720bcc44e87c71012469c51491b4834706ec0d1919d021e136c8b98ff5230644e41e7800b234e2f7487c8e1d1f65068e85384bd034507262a384a700de0f4c49241c787be36ba0ddc4bd20c204348ce90a7034746442a384a7104237b4430913883430b1c9498c4c833f0bdc0059247033e1f2425e873d16da0fb20cfd247175a3efa0ceca770a5e2934503417f852605d613883b1047105ae3468c9709cd05961568bb482c318042a5872082030a7c080415f85ea2d720acc407028d054666285f4828f0bd4397413b86ae04ea0a2c8090bc504fe283907e827b0f4c03385ee827705dc0cf408d83c615bc08a808c82730d0c35f839b057104de2ba83650341047e03881d8820f09b4377897113420e7c37f41058b4611c207dca1714623e9a079c4d7163103c603780ef80ce3b9a074c06f00ce3ae2073c21d019f0bd45cd40cd80de0f446b4403d807a2fba064c06910e502ae1988300814307842ba8ca5040101de1508fd6809f0ddc1b9837907722bfc0f0807708e617540648c030ade039c0508a3909361264247849518122ff46008bff0e1a0f5c0558a6b02de05cc077802d009e1fac5e487ff0bd6103a055c37706e601dc0508a3909322ff40648c03092a2ffc1eb849b18121c341dc836d17f60de457f80e70ade171c23985cf03c202ac2e087e90f22209409d84cd180e030e24f855681570ddc1b98077014228e42478c010b8e030a050c0c900ee0dcc1bb837915fe0db45fd83b906a20ebc06780ab0b7203345fe84910916125c5ff8c01181201f4050859b0b2a163c147878d181e301460387330d6236a40a28d91181602bc5fc83130fa60df40ce40cd875e0d441dc837906e60ddc1b68bfb00ee032406780ab15fe039c601856f08e603a43e9819f0f161e34412881101e230240798c01091203345ff807d07ae070c26684450c0a14fc036872681e701dc2e3837306ee030e1d780c281e30d441bc837706e62bfc0648c030ade0db403b80cf075e2fec07487d3033e1e34408878b104a0ee405580e7091a124c6008bff0b36163c03e83d7181e301c0e184d10d62180c32d825481d30ebc1a883b906f20dcc1bb836d17f601dc06480cf0156171c57f80af019a)) (q (ReplayFast.packedGroup 6 0x2892322c21f05f62e0a31cc6011dcd18b608786e506e6227a310c26d102a1ebc658461d83be07840c546118e121c2c33245c18c0217fc91e456f803a11341f44175805200940ba413b8ade078428b81190b821e4409d44f5813613d22cac32b02e508a62ca85110451183e1918329114d181625e8df68baf1a3433886848b7f0ae435e82b706e60c8418044a387a6128a2ddc5bb0b7e306c3318c248b7f198432f8c1c8b773034605865d180516e65288a2d0446087c51145b78c021ca22dac06f07a223322ccc59923ca152c8e745998a8e15248ed4287850e234a222c2230889114e22983e88a7f019c29f437987a22afa048c3790121165e1e987288ae3087c2b8459185862ea45c245718ae22e122c5c547037116064268b848aef221c65545738bf610ec0ee45718c421e9a157c2af014915b60378a108ad30f440f888b68ac745f42acc5471955155e5de916a82fb0b3c66a87a70ec6207c2618cab024605f4480455585ea087c5908a448a9f0f442fd85c88a9b32ec091453f848221d229ac5ef0ec23efa299c435155914c603681f0883f0884654402f934e107c51f802f1541147686c8f5c8a3312f401983808a2b0b1427b45138cea19e42968c8e8a1b00ac934815289ff14ac21f44fb81a2318a213c42707be00a430e44f980d210e446c44f7844607ea046c51b011913c6035891483cf01bc0f344efa5ca00ca267c3d111f907de28d81f6870707d41c1416180de0582250ca6b132d122e26181a0886701b421944818c0228d2102c485040911ee1e78846811f01bc047433d8056290a011c02306790dd62cf837486fb136c58c409f804a027a0f5c01f03d50db61b6837c884f14ac52c44098af62a9a1d0c5b307410eb60418dc8806f00dc6a643ab87a2109a1b5cd7908aa094c0bd80770c51014e24c80531d9500e6007800b0022038406c803906d631ea01cc00f002200e463e43a98cf644c21d3c24114b90e7624185eb0bae1ff42044277859e09da1ccc8990c550a3e24d828e87274b0c325438d873a09ca1c5c3bb04e50dbe149827286d712541f543639f8e1f421adc06d22d90b7e1e98901194109f61a784ba829b1e943884033806605343bd86d30ce60cb413e41d98b4e0e4c0ec42b18b563fa2146c28d0c9d07fe24481ff068a426a126c165176a0e3c183414d8da649bc3bd867318de0cb434f8625049a053423482b0829b1dec019836f0da619cc196814d057e094c16f424d849a1b4c339877b065a1a7c2e28fe8849b1b4c35c909b0ce61dec196869f0b8a17349378c6f0c4a00cc12683b3216611a42ab424d8da61ae43bd803306de19cc19683010686053412682bf8b9a175422c42b18d7a1ae42d285570b9a1a7a156c29d0cad09361b78253049a0d0c16f427d853a195c2ea869e818715e42d0830e80671dec3698673065a00cc34f40a1906228144fe80b9140101360268a6d025a04ac53340338b8a40bc050909b0af2030c01941e3871a0eb47e7414d8fe20b7a050c6d30ce60e9c81786d30c4e124c67b85c506b500ce3698da30ef61b4c3398627006613b48178493065a180c350848b0af21ad41b581e308d20ab4158834304fa0afc0a6831b20ba1a7c286853101410c6e2bc85a30aad09f66c2853507524ad42d3830e81430284096812b15122a1c533827d15210286536831b0b3204a41d58aaf15622ae4383847701410c6e5c48b87171e09f62ca84770e1202820f1d02f0ef60d9c3698627092611ea019c6d30ce61dec196869f0ef61b4c339848b0da619cc29385310a6a143481785790c4e124c301865b0d420e9c35c836b0cae09f4150829705460e64240803318fe307c5678beb14c22d0c18d803500f60d8408a8bc480671c2436488a3114a22a44128733099e00cc53a8b0715f22c540f1836306361f2c1c58b44806704545618a9f14122a6403d848500650e666498399192a30645f48c3b15962d04384836306360e2c63a820089170cb434f85c519ed12062b7856d168511ee7f18656874f0e9c6ef4461862e3a1c10f8e6487eb151c40142bf8b4e0fd2155c2bf0555113e1e8843b0e35111632384011bb2255c337442f886a077603781dc884732e40fd41ed83da1df424c83ea8843007c7d941bd880206f2207c0d915f6036a205c01100121c7a1d6c21d04463f821d5cabb025a2a4a006c00900190e660f281e114310d6e34f83c10cad0c5e72d910b044243820fbc31506b607dc18b438d9c8e287c71e4317822e207418b43338a6a0ccc34f41c38ad6145c3f5881103850e1e10e821f1cf10e0e1c18a271cd50e0e10e821f1d310e064ff89f523410dfe7ea9025058a40021bec6b312a90dd61c686f686a315e42aa887d1a090cfe034872086270b3c514821f165a21e20c4d2830cd21d9443c414580d228420a0c46d005210441ff4131a5022f5434c412f8a5a158c64782b4823b0f4c2f140bf89b612e205dc4bb0972022e281808989ae0c3a024c1451451011e129844f205d00fe248845c8073122c24c80d8806f020c6e4810d006e36e401f8cc10116078c0f284b71b9e12f42038039071100fe04580831b9207840f28089004a373c01f810d256a0cf40a78d99017e0ffc2d880bb01da12dc00b8049008e15dc6c583c3043e1bd450740bf8112022c0418dc9007e0434012833d256a105c07684b70b4e) (ReplayFast.packedGroup 6 0x4a442b78309068e00bc1b4813b232900be27e850709da027401f84ab06f64a44281830f082215bc1848ac125a60d1c6e383350a6e0f440d68091000e00a41f482350cfe0cac24a802e812312ac01f850709fa140c187837b09da027494884110ade0c241a38ac125a606b46e383350a6e0f441fd81f707ce08d40048495081e19fc195802f827602441cc802f0fda0a2c059432ba19e41f49178f8d0cf24562017c1ad07a204ec04883990fda098414c868d016600bc8688193203d0c261e883c107721954130830902760cac1908329018e126c83b921f024e454c17d896289370f4418f8473223e438c825861b1cb911ce2398241244e4554420907888e73b1478388411dc10c7e4b5896d0bd2252a184c3b90782098432a83d1244a4874915911d1e0a191c120896a82770f442dd8091024e1a34913911f04823c1a093d219222e0904780409193b2262c33189f6811b26744cf865d1325012e04e803f0a06110c27e830f0a0e2de443f86eb0c5a0ebc1dd83b903ae0c2401f84fd0d3a02741b68091095611cc28383d10caa1144208837b0ade012c24d870b093a02342f389d513e624fc4d289870276248a046c70b137a23a44d88933122e263c2cf831f024e023224ed219222e3c0480b82410941126e4f68943135227e44ec898b124e26e4386813b8b3e04ea228c3d1079e47c48fa91f723f2347c8f94443975e0ac45a7439d81ca233a1ccc8c90cc219744618b7911a10e3635b82b10d7907de1f783b507d9013e02786ea822b268c4d5865d135100fe1e883cf22fa00fc0bc84db003a225c5a983ed089a1494281830e807f05e406184db206e136c04e83d10daa226401f84b106f6174c00c825b03ee0e344b38399022a046446e896109fa16521ccc3d11fdd0e364eb8ee703263fba0fbc65b07a22474487850707ee2cac11a891711aa243401a81f71cf239747498e4d0c8a399a01fc37d007e090a084c40f021231ec1d98c5486e3087c06743518dde241a099c6ef1341027604e80c387a20f3c8be409d86a20f441e984ed013a114422a844b061e16b437285030a1241d4061921307ee0f4c1e88133004a00a40818f8706e222f40d890c682670f4c1e8915105f6483434688410ea604cc88a82170442055400f805d1d11030e1e883d306a202742258451061e140c28490750dca16ac06184ed2136485c1fb915105f6484490686ef137a26843448c8f0bda27e204ec3510c0606ac1fd809d07ce10440bc85070a060c3c0a886dd206d05462b08b2b07ce0f441e783d3250201fc80e901f202e1a344e689c313b223fc23a851b0886203c266407f87ce4a0459583ef003a100443183d100fe05441c683d10446487483b82cf02ae23bc47f88e10cba149c481415187a239747498e911d160b3c34689d911fe262c08a82e5124e15f496d407f87a201fc72e8e931d220544745407f87a201fc1c6d11d222e412c88f83778d1a055c47f407f87a20ddc03f907d20ee05460a88cd480ff0f440ab8e1911d6236c39e877d0f4222e40fc8cd500fe3c121bbc3d1027e48bc3d18e18813b0d4404e83eb08220a6e045817987a20f4c8c6409d897a0fec0d583510c060f440048007001600741f1801f046a157c283850309ae12ac26d8d67061e1a6404e8179040a0e34145829b117e23142f688ce85370a3c24d829b0c4a0ddc12b438d879e22ec48688d5122e126c28f839d12450a2e80b81932191081675c8edb1e023b8478383131e0905e61a886990a060c3c2838d67046a038c24e8651071a374c13a807d81c60f44059802f00fa26fc4d6893511d605e40188e50805f38c47818ea51dc209b4017409d813a0e62059c90d122e249c4858911051602cc102438d81b60e3406c455f846a0f441e98eff222a40549069151242a087c0678951129e473c097895b0bce255c29e88bf06e201fc66780da80f7157c03d807d12c9157e48c807f121d0dc61e883d31dfe3a240728f86822f276c08b8115131a0dc449441518d1a0542294c44b08364aba169c87b113904ce09982d30d0d149e1b983ef10c6002c17282e925b60c8420482b886a31bb4291852507ce0fb400c8d790a52149c2e285d50b9a0f441e984fd0a024054744921520ea055c47f855f0de60d4437892128de70f441e988f7218e069c0bc88d48abf149c29483d30dda149429183ed07a213f480a850120ea0064744815711fe485446b86f3242600cc90b855f120e1bd637792108de70f441e986f18d1a4832376c3cf07a613f48bf46e58a064852370c411082600ac18783c30a12073c01c814a8a0b136c0194461861e0d3c28284ba862f17ec508420188c20c5c100822322991b6e10b8c648daf13047e546cf8afe138a364c2e905690d9e15c836705691afe1e2910e8d6b0bec794468985f6319461186888d533f747d58e43201a404c808861b84421d4a2bacc4b187a0eec0514201843a0c5a09bc4370c35034e10080d3026d07860f0857524a11a9638687090e16328a351c3ed09c20faa055c2990155082600b82088d2f17dc2fd8f028d230f4c1e891ee8d171d2464c467f9dc23b447628ea51e0e19e617d877e8ce3087c336c3cf0bc617243cf872d03f6084c15d82eb114d19ae30085c88ccb0e3c18683b90695193e15b82b90e6a0c841d782e88c9701bc3008d868a630f442984649928e))) (q (q (ReplayFast.packedGroup 6 0x2641da80e304c604f408a808d01f6333209ec13d0d3e0ee41969274827b19dc20d8672822b0f4490e8e91244a45645cb922a811b0f4432d928104aa023408a90d121a60df486640fb87a23f7c80b8e4501f6057208ac1df0d4a04f40bb82e7022904f648d8921123a248c494850f099204f208bc1030186043404f848725b212da081c507040200bc04e80c307a2045c09f908120f2140c12d907709261bf4081907a840300bc04e80c300b60f448e991db0a06476412d91d10926475437e8102822f0244017809d01860f44014850309fa096c2e7844d0922124c24a82d10dfa05b408b84db0d321b8c09ac04b0561045e01784ed07a20fb400480d901b606bc131813522b645747ef811722ad03fe0ab88da812b124412d405b821e016c23484870fc62bdc213405b87a20f3c04a91f90052043c5e184ed013a00bc048850708ae116c8fd90710922016c5e9820101fd025622c83e508b202542e381410052141c2074459812a043c5e183d10012102c22c85d5089612442498141005e024428386990dc60b441f6804b0c3e0ac617082b088b301c40878bc308b902560878bc3092a025422c807108bb117404e846907be121a22cc495021e2f0c04a83e587ca00a40e24095892a116404a927687cb043c5e18d5107ca027423443cb832623520ebc0db01ba009c1e581d6890f00a41ff44798c7a18dc4f9446b91ae02d44764295892a0a52229c02507fd0aae37782aa88a3107c110931882eb0a4c0ba413d88f204f2075c0eb07fd106e1b986e8827b166c319813c87d3136c25943b598960a8c2ba439d91f6241c31a88de82bb08840ae439993be04a449f41178dde045a1bec6ef06f6279c34089a0822f045c48340e581ca08744ac437b93f2278c341899c86cb27e44bd863513d90d460d88944853708848a8425b87ee091612285230535091612287f1012202746418d0509720f441e99115241e48348a88eff043e090412d894a86130f44890904b1cba44747e9815712061b0c88c42998a460222059c633016507de255800903ed040614c886c816718dc4bf4091818602cc27e80b30122135c1fb8100811b023449c423387a20d42080c24517860f9a048c09101660404281830f08220c22080c233012204040598217005e02741e884ed09b61b8c0458411046a367c6438be3092a0ac417082d3063e0d4617c83d1245e00bc9188e0706a248aa18fc31f0d8648cc3a9915c863f489c3a9915485a70b4c83e42338a0e02ca048c0910032149429183ec8123024408080210166022c56040218032008420d80fd00b1040605985070cb1024604883cf07a202cc8fc850720e2085c080413d87a211aa080c3d1079e00bc8fd84ed01ff0f441e7914923ea1bbc3444091816613f428380910116196407f813d109d03fe05984fd0122022c20885070cb2027401784db09ae1b8c07f83d1020204ec119831f04c20d94169815725220b8447f868d24661b0c9134365920600c44dd4347800e0faa130c3d1005e3a5404e8e8d0d863a4c94882611d150c7e1e888d111720b4c0ab8e950d863a32169d0790d86420209dc3d11f1a3a4478282f901ca22e2048c0b30a06141c27e80ff042e00bc04e83d109da2b04080831f08021044187832b25020d1c1da858525b619640488e911e0a407417c836511710246048823307a204ec1698e8a82770f441b28ec51e0e04ec77942d39d26393474182f705a50d961e880e51f1e3cbc7b8813b85ee04ea048c091119108ce1e8901920423ae47228f1f0d8608ca1a3c31f0166140c27e8411061e0cac94080ff15820404283832b07a201fc80b901f1d72391478f901d0d1a0e72195d0370b0a15ec1be431f95820c263f8823485f341f4748815720390b8691092190d864872158c3d1120627dc46889bb13de00c42f38e8a8467039446840ff81660be411980c309fa141c281841505620c3c07f8659109d08ce05983d1079e3a1427e850304660b8217cc0b3005a13f428183f701860b86158830f089a321c11a42b1803a135c229428b87760a6468542338a0613f42088233061d098634689f68467135c44b413b9a4a0be470c410991021dbc69240b387ee0f441e9920d042e02cc1e983d1242a48341e78691013a483c0179217046a48447038be3020502ce1e7869107a60f4490a809d241e00bc90b84ed003206ac8a880b30a12172c24992111c0e040e32386ef13e502ce1e983d1242a41d437a8688805f0f4c1e8802f2319012e02589ed137217ac4ad404b8096253c2f38956809717b42f489b4807f06c4497402f87a20f3c8be802f0aa2173c281850709fa00fc350809d07a2135c05d80110016003c12283ef112e2b04948865307e216142c381091656040c6e9804b232a3d7c05988c9016a24e2059c08d016a0246467865d11a102364a1865d1289012e3528937139227344e2891b139623b44e788c70b26148432e8365090e0782017c4fd0a060c3c283803f013a0f441e78443095600bc94e82b10e061ac46f283af0762291c02582e106f647dc8fc907123860bdc046404b805e140c381803f0762291c1d983af013a110c35884ab09fa0c3c28383d10caa1144208837b158215bc11992d3035a098409d849d244a44747828241063d00be04e803f0a06110c25584fd061e141c1e884ed00961ae4061841106f6) (ReplayFast.packedGroup 6 0x1c60188071014f0abc05340a1880205e400383d1053e26bc029877d005201c41e181c501b208e41d8827301c225e44b983a1016502562f489f880fb39a474b821f1cbd01ee1c8838b0695013e26d8b3703960f9a026c3390551001e0bc804f009a00c431280c3000e10440188099009e027403e83ef09ae0c3c131809507a2028403d827d0022003c349816f0062030c027809d0356013404c8007082201f41f784d7061e038c13180eb04560c2c0b68b37012a0f441ce8133020e05da03dc0310186013c04e81ab0132001c208807d07de135c18780e300f603ac050822b061605b459b86e7075e38ac37f813301fd028601880c3009e02740d58099009a001c208807d07de135c18780e302da03ac59b8263012a0f441a7834d087e169c0cb8409083a11e41b2839d075e0ee453489c7040200d203ec3e3163d001e01880c3009e027404c809507a20fac1f3800709ae0ffc1e1807c809f030c026807b00620f4408980990356028464383eb07ce007426b84db0d32012c8a99219243a405c7459117024e0874167804f12ae2544306895c81430f448c780310186044c13184010356104405080eb166e026404a83d1163e0f8c26b830f01c605b40ab84bb04560044007830b026616bc0b7c5b301c201f2099c04d012a098c1e8839d06ca05dc09982f882af00c406181130132013404a834d087e11e44e88635139503fe1e89153202e445c7459077043a03fa089c0c3006206ac026807b012a0f441e98113241a3a2414d895682270f441e9920d0c8e483a03dc07b012a00a41e8807c81b7399c828915322aa3f7c56a87431c3101f67af826d226501ee0bc807b0022030c0188091035608d464384130822218c026809504c60f4426b8055061e038c03e8e671fbe41440ab839d09fe02ea03ec09504da0f447af8e751fde416c03881572142069c1e58ee680f7030c0188091035608d4643840100f6085c1e8801302f22cdc0e2810d00fa465c73a918f232a051c8b6407d87a2399c8ad915922863f7c82882c7033d01ee00f8234809b030c018804d00ee321c0d58234809b030c03d804d07c600c46ec809d163e05e2026c0c300f6006400e853d003e002c003800904c600c41e8811301b60ffc276809d005e0f9c2af865509b6135c29185030a0e12ac1d983bb07820a7494886eb035a05cc0ed813b00fa0c2402684731181044e03d800b07a20f4c2468113020a11c40b785a9097645420b7c09507a209b47af4113818600c40bc83e70132135c1e1407b818600c41f580c300620f4424b83ef097a14ac20a8dd91fae0ab404e83bb07820a8c0f5817909b6135c1748d9502de2b840d6820500f622fc45d88b91186044c0f1416f802209f4373862a82bb043495841318a56149423441178b86171427240eb966e4a02071c10d005606cc2d380ec81b3057491640a1806202641e885e10122140c2838299061e218c195807f2522405c80f901d03c61a34387409989a6104c1f3409587a2464a02dc1b502a501367c49077020e0282018c03102f100fe8ed86c323a500c60618031012a016c06181170062374c2818091005e02741e882450b9e124c2ad824325221b8c0258f89219241dc17083508063030c01f848908c6016c08b83d100620ccc23881050b8a16bc11583e9149a05b40b78177082a0f041978cbf00963e2486491d1243618848a94031818600fc02d811707a200c4797845f07a2016c7c78f89018617142d885a307d21a647c6868d01c500c6061803f0912016c08b80310032105442780c7032a0bfc1f692a909ea0d641a68471026201d404c822b0b5e03ac1858177122603641cc8201009a147c385848313ba24ec4b48361106905de1e8907f006a0dea018c03f07e600c20bac3d1020e0364099c68d02ed036606c89e2820f3a2c0ab901681d70f4447f88d7006a06c486890c90d1a433a01ad07f20ee1a3483e4031807e122402d80c3022e0f4417f8471020a28dc2e285af04561a641858031120e239446b88f30d0604b483f403181860bfc1e882f9006a016c1e8907f20ee414472682210d1a26e44ad80311d96233a01fc05b0186045c1e8803f07fe0bfc0758453000e003c2698131097605b4529810702660be401a907f20ee4144726907b04421a34136897b02ea256a01ac3d1006a05de7498157203d00d601a893b1286080433e830b12920e6c256403587a206c40948e51212643244d980350ea504ce02d88ed11ae11ac05c88b9052a237a083c05b07a23c7c71c8f891f1e3cbc1bb8f8c807f030c02d811707a2100424883df08261054234808d02da12cc1858a53063216940bb803f1eaa3e447c58f2f05f604ca01fc30b020e00fc17d892f132a04a4472403f87a2450c84982f7007d041e18583d120d6420483d905105ea041a100c12b025224ba0bbc05b07a23e3c90f907f1d2648b48ad901f08a2055c235415da4363a3c8ea922b028e455a08bc507021a00ac08b83ff07be12da08bc48902070414076405b879e0f4402d917c81f7043401381b280b7016c0bc80fb0afe134c1e140fb80b605e4244825b05fa11bc20983190965038e4f188ff01b304a44a1405b80b605e2046c34f0965016e08b81030186016c1e883d3028200a4243840108260f7c1f0841506161ee425b84b30af20c641a785a70b4a00e406c80e108aa)) (q (ReplayFast.packedGroup 6 0xe7e66a87a911a50e76136809087370bac09943998f3e08ca1cbd2a705210e460da8b9c87170b0c089437da4da09821bdc67121490dde0da87b286df17fc8544003800619aa024c00300910db6001857086cf000c43843658006175a1b0c0030b010d76001853e86b3000c29a428780060a1a1a8c0030e090d1e00184208503000c14040938006024a0b5c00302d5032600180c8868b000c519433380061742032c00300c90cbe00188a0865b000c4c8432b800613c2000c00300010c96001890882b7000c0ad431f8006425a18cc00311590c2e00184028613000c47a42fd80063eca17cc003194d0ba6001843c85cf000c5c042e580062332170c00321050b4e001889085a3000c43a42b180062c72157c0030c5d0a9e0018c9084f7000c13d42a380061c6a14ec003077d0a6e00186ba8533000c6b4429780061a9a14ac0030d350a4e00186668523000c326428b800617ba13cc0030b9109d600185e484c3000c2f1425b8006160a12cc0030ab9095600184e6800b000c002406180060182128c0031075091600183b68487000c94342358872495a119ce531caa2c5c71d4211a082411458b8fa4840b043c05f420189b6090c17f83e70b4236fa0fdc221026502fe26d925d017e0cac15341e3832e078a0e8c00309ce493c0e841f1800625020f1c12b1c9d076e5a588a683ab13040cf4151843e05420e8c21d18d242720e5c003043e17243d481bd970a3f220ddcc15019e30ca0dac00303e106b61b3834b07620ba20d3c439067e31ac568419f884a0eac0d2842b1be5065e2fd90a682ff05fc855419585f604ca0c1c21f026505fe84e8555214905e621c81a482ef0874099417589860b1c690416f897a00ca084c1090d9901fe00185c90bc601fc3d48805097a21440fd416d856e0ad428983350d821aaa0a8c00302a1055e27982fb1a4a4ae463241518266172417587a916960ad209dc00305ea22840f882bb0f662d9c10541358c6217ca099c0030e6d04ae001821d09ce178c927879f042632e40a4412985b22fbc5bb8513071e0db435981278dbe0d2a08ac003043a1602089c0030da10416285840b038903fe2258c8681e7000c496821481d70e241e28d2e81cb2a1464440db914e06ec5bb40d9869e02ea06ac0030b6d030e2a884d88167000c630855c814f0b0c0c140a18a5e14ac02c409d8a0e043425a409986ba016204ac2f505e641fa048c0030e31022627e83c280ff000c659404f83aa052a025c4bd039100fe33d80ad0322477a01ac0030e5100c6001871b037a19ba017d0f501da4122001c3d1079e000c8be40079df24a0c8044003806205e401f81ab01320f44001804f000e0274281802f01160c3c43183e70656054403f901b1c8a3f4c2229016805f10440188c870b9e001c017809d09da05e404c803f0356000c0b683d107ce136c11986e30d3203fc1308309014e088c18f895c800f013c018800708220d1c1ff4007806205e401f81ab000602640b68b370d32013c044800704ea121c58f84d707c60c3c01a804b073e0e5c04881768097001c0bc827307760f0418682e9114e012a048c179075e0ec40e8839705d2229c0484055852209cc1d78258806b34ac96e8e2b052209cc1d8839707222f1c1714007800e0f444a6897b12f2237c01a85e9020d012e07f804b08020f4418580d900aa02441d0809513be23ec0958998812b025431989cd0bd2254a04ac09512bd02260188179166e001c329865707660eec1e0829703d60c34174897711be25c4453812b00a9013e0bc8031009e135c58f804f006205e426b83f107cd013e0188179013200fc0d5800302da0f440278089013a00bc28183f10dc60c3c247848d0d3204d2044c03102f2013c04c83c300061a64044830f068a04142d8822b006205e404c8699007e06ac001816d000e0c2c0bb8091003e4b747158c5905c60ec413c897711be04a4495409194a20f4417280ff03c616e4516911d058e440a044c03102f2026401f81ab02da10442468c87009603fa001c03102f200fc0d58099000e0f44001850700e22cdc34c807708c616c4044830f07860c942468c8700961cc47458f8922a63c040729116811305e40188099007e06ac03880770a0e2cdc00385cf09ae0944079886308d203545d282e5129a25d44b789110232078a03bc02b021a141c1ff80ed0822169c04484b680e3141c086802b00b500fe01881ab007e08d202ac3d1144200d44c5403f806202440bc8099166e367c0d58217003e321c43184010822015426b830f01c6028403880b3078601dc061803901ba09f425d92b700f6498421f8bc7007e05da061c5a703a212ec1b785dc816705e4018809901222cdc6cf8c8710c6104426b80710356007c050830f01c6015400383d1027605fc4bb897b11be00d409580b3061625c201fc6e3007d02ce0188c87082205e404c886309ae0c3c02a8091166e367c0d580070c1e1d243fa81750526237a01fc007022a0f4418580d901b600fc4f289030256267a01fc00704221ec468887ab100a0f44170803f15aa0bcc44e9018814f0f4401a82d313ed01c60188091035605e459b80991b3e321c200801f10c6104426b80a100e2029c145836b002209f43718c11000e05fc08a897b12de197c4be40a7806202440d5801f10c605e404c8b37190e104426b80a1014d) (q (ReplayFast.packedGroup 6 0x8fe1bb815e841f00cc27784bd066a151c253881b103e1e0494b88b71e4d07960748f5f0a8e078401a85ff1f363e7c10f85771e4d07860428435151a07720cdc033010a058e25e8532829b019407483250f661f340a6819b02c607840e484bd158207943f282c506ce07c410f8e9c83cb079410f836d18d240ca0f2d23f07a63a6a0f0c28b251e001440580810f06023c19288550f66180c8bb85590392400c10f8cd706ce09a413282c9059a19842fa85f109061c341c9419b81d20014405814d01020c943d981c9097a2b041c18199842632e41b3418589de0cd40c291d524fa48b20c2c2f923a2111c90f414da32602d617c918e80cb03a403280b5029a3bec8f791fd05261d14932900a829b03a40a68ef91dfa17ec2cb414da2fa15cc8c140b580ca45fc032814d1ef6151c7be821f016a3e042bb8f1c816b00cc25e80b51efd053603280e9000a202c8be81378102461208dc5ff0739000665c8000816b17fc3af40b3859e37ea042c11b09dd019607480b300ca021475d8ef506da3c22042c0e9000a202c1498745036a2174350918d087206941938517010a180c2fd81ef24ca09045df835d08624b0423b858f1a6a04dc0cd81990cb64942042d18d08720c9c0d284bd000a202c145878305261d140da87a7029a187421684771fe2064c83684c7010a062c2ce80b5030a00cc7ca414da31a10e40d284bd064e0a4c3a281b50f4e150c29d814d032641b404281e5090a06140dbc0332339061628b8e0d04ee1fac3ff81b6829b0a543a681b50f9a3c848119001006640941bf85db148a0d9c01a8185041e10a4060406581663ba4059806501d200144058439034a078492985fb029907860748439034a0c9c28b800510160a4c3a281b510ba1a842a1814d0bf607bc1208137177e4b0423b82d106be198c0f0414d8a324672032c2a501d20a4c93687451dfe40540c9837b24262efc90780650066181419640b381d20a2c947814d047e0ac405983950bfe361a1cacbb91d7d02ce002880b05164a3c0da9253087217fc193842d01660754200846309da0ffc0158faf03024012158c0e905164a3c158828b251e0a4c3ad874508060e541f282410882498c7f74403a11a129a1f2d0190806474a1cacad3006508fe0a680e9000a202c204823f072a0f949298ea887cb17fc0ea8f26872b001440580810812216c81342b197723ae211fc0e9029a0a2c9478405094d0536074828b251e0a4c3ad81b50f9a151c1f2814d1d723bcc26082c30a99053629c85410a8e14dc145928f052649b43ad81b510ee1f3411f83dd07b6232c21a847d081a05341ca8444829b0ac443486111a623ffc28881810fca0532222d01d13e24a0a206d019131227a21cad09b1aa61b4c8178625072a1c0c2e382ac87cb151c773854701d20a4c936823f07ba232c2a3853707ca46541588fee87cb10d44db832d9aa6046e369811b205d08fe25e84c1097e4074019901905ca406a0dbc1f116ea10320b1c04b0065046e1a089d281d301bc0358d7a80cb03a40328ea105261d6c29b832d066a0adc15d82d125060904260872509de3e52032c5370d42216c774828b0f060a4c3ad853700ca064c196818b066a06dc15b82bb03e20b441b39283023608fc10d84c502c61f7419d40e99fe203a475a800510160a2c94781b50a6e3fbc21c8327085a100423180b307ca13b410f821d08a6391a1d3c26d063d021e1208087074d10fe22390ac887b12f4019889281ef03dc050443387c6418a215c2f5065d109e28c8ff4884b087c55e435d9d760dfc1ae9022884345bc8d187e5234110761d591a885d301ac174441b866a0812204c21f07cb19ec1f24403898226221f8c5f7106d0f9648083670f660aec10982eb05690f267538f950482191c2fb83c887c701ac17c43ab80d603ca1ccc37704250dee26582b086ab0874174c3771951084617d82e8840b087c1cd82b883a309b421941cb866a0a720dec67b213d05fe84781bb02fe42e40dd90a52112087c86b80cf1f8906ee8479089214205fc85288d30e5a087c84e8c69215905fe84790a106de05fc0859089214a087c12a924f037640e20bfd0a106de05fa0ddcc65215905fe84481512149031e84781e3018e422485290a102fe22d410f826104aa1e7c92781bb037a42ea0ddc8b518ca07447278233013e08420bfc1e3214a422406390a1116a072c0dd817e8397072c85d41bba14a42240f190a1116a095492780c7043e127c6328355037608121aac8b5216228341214205a14a42240f190a1116a0954927821f18ca031c03f8401040a40ec0678fa4840b00ac283872307fd076e1d58cd4818f043c84481e3214222d40ed82050132098409583988133043c012809f1582105400c84d3033a0264063860f1b11076e0f190a1116a4294844821f06aa431400187a903b604ca1aac1e3214a422410f90a1116a19b20aac35506c5029e0aa80a683c742240f1837a87c30434230437ba14a42b484e908f043e033c7db41db85d6076a0f1d08f2142078c844423389b62b020f1c36f021e0dec84f812b04c209543cf924f215a043c0f18233013e2b040ce82110db6031a0f1c10f0a0a136c56081e286f70dbc1bd43d3843a31a21e8c0691d9d0f3e17b8244879706d43e643c580da00d21dfc5ff11e10ede0318034876b14541d5c7a904f1) (ReplayFast.packedGroup 6 0x7848c280f500d215a20f0c08501ea078410f8439168e079c7fb41ef9be605bc0f741e7843e021421c8b47093e17fc1f8842715a1078603e918081eb463c10f8075010a0a9424f86a122fa464c1f8919101ea3fbc28c8b8516ae0782059ceeb15ee39e2042c085016600040f3917122da087c0928029250a0a3477141fd83ba28f40e441e7810a02cc0fe8219000200a49428eeb03ce05fa0f8c1f11cf1079e034854703cd07f6042800102c607f40bf42ef843e0494146c06904ef06d43d9827684330194037817e83cf24f48d6419b8ff60e22059c0b3010a00048b6905705de3b8c0348b3310c209e2059c08504320a340008029250a05fc03780b300ca3baa059c00102fe01bc1888029250a02cc032849f235646a42ff819b234e10ec0f3428d800200a49428eb506aa3fca10cc085000208640bf806702c50216042916b093e00048be91810622087c14691830a320cbc3af428d8bf6153c09587a91ce62af4146408586920214260819f22d90c462a3817e810b130424f819f010904be5ba905e810b00048cb918f0626087c8ca80851dce2bdc73a8add19724252042c07502fe35b48c880330da602140978675086a0c421a4c3491fd90d56034806486933fbc7f58ff302fe01bc204433b850a39c20aad17700660552132c2651c8103de07b8236865f17fc8c2432d821a415a195c54700de1c9a193c4f3108a222440c84630ed2493c12e42ed80de2eea174cc9f02164932167c67b22f9086e034821a855301a411a428d95ee3b92142caf71dc503d61d6917d22da46346e280f51fdd09a657b8ee884cb2bdc75a421b800a202c21c925318d6069210cd05b05de3b9a0fec06724f23b9a0f7d1b715ee497c21c8eec833310143af415b9c962bdc76141558f1e45ca0a1d18f1fde2f7482d40f58586130407a87a70f9a2e140fe821b0432050a07ac7f9103e0f741ed84a501ea129a0a1d24705520bc40aa40f58b1a1594288847d028502f618c905e81633fb47fa8ff10a32067a047c5ff08ce02c2040c99b149501f60ea8ff280c3097c1e2400182fe00040408061021a043c03e82cf00de3d8c10f82a70f6e2e143d488d3064d01f6086806b00fa06d43d9808f06da2d6c7d4408f8d4202f48d44061800202040878f5b021e01ac0da87b322da01840cc4081800203d404080c11ecd020600080f500de14c43d9808f0102466c1b68b5b18e10206037800510160204142806f000a202c04091a8811f000407a8061233e000407a806100de0a443c0853110aa1ecc3508547011e07bc49e832b02b60d5c91d821f19ae1ed4134826505da0cec3ec820f98da1f420f7c06122ea042c107406180de0014405808105f2119c13680610e9503d607a807d1f12087c78f8a8d06c103d67af919300d60be41d591d1021641dc17d921e818301bc2b440bd80de0a449658005101614c443287b304da119c2ff835505d2111c19680c1017a1904321821906ea11fc458873310d603d40f7828c865b119c2ff9320864f3ccc7bb8bdd1f350c2e546803485a3134c1f042cf9e3e3cbc7c48bdd1ee10b2601580ed0a0e154c25b804f036636541d88694856301bc03240018562000416442cd86ee3192164cf5b1ec63c641b88f6a85630ac4000806f00ca3d8a158c0011ebd0a161b68ff684ef45e4632905682c7058c8b6420f8866417a000c00100d6083c8d6836d1ff5083e0358295249e0bd4634832f043e1a3a0f2c2c3065d07867f789891dcd070e223919682c701948c74001800201ac14a924f02c645c48658cd68333432c66b91e682c701ac959806502c64ac4175841c830b0854966828482c7417c8d682fb0839021e10f839c800300040438f6080cb06d403240878002466c1f1919e80cb1ecc043400180ca00047af860b0ad9012e0d58163158100060008065030a012c0cc8f5d0a8e3d8c7ad81c31ed21eec25f82c51439070e01984bd151a1d7a0cccf5d16d210247b141859ebe0196032806b000a202c03e8081062e46c20a6c12b1cf102d600a834880cb00040a6801d08aa0fbc25e81c900d624043e687b3016a061403240b580d624043d980b5010e486a0a6c07d0a320722043c21f033101f68c783e32325012e00e8455009501968b691970fca4652025c04b07dd000603e800100ca3e1c7ca8ea708763e4c10f83c91f2d0196000807d00ca4674774918d0876021c03983a31ced000603e80011d423d942b98f5e800301f40748005101600040a681c301023c4c34b80348387070c781414d92021e9c0a68573000a202c04089010f4e47a491c821f170a40aa0a6c14d03870be41729218800302d477689010f4e070c2b991a7043e00041b341c3a3222af410f918e829b488c212921a816b00144058081016901f60a68f61029a0194074807d03863c3c77a82f5065e06d41d582c50f9a083c78641c380fa03a40e181b50f9a10820e1c4ef066a06d40e187cd23c249f491b41c385f20c2c8ee82f5246901f6074919f231a119c2ff826d025602443898c4900f90536074814d03ca3abc0e18ea31d52087c0678e9e83873abc752854719a6334430180e91d523aac0f0821f0bfe3ab4390872702d61d7c23e846503850796002880b03ca0204776420f89de0cd477b927d1e29079605a8f02829b03a40a68f5f03ca083c01a85ff1f3e3e6c7bb85551f41))))) (q (q (q (ReplayFast.packedGroup 6 0x43428381b080b700ac0868507003e027c25d805b0ba506c625d8219096d06161be83da82a30aec182411ba1964922047c27b006900be0f2811b02de3cfc0f2811b03960544047811b256607940b7849f209200bc0ae853705d606120a8c1e50236078c0d8806d05224b2c0a881cb82de43ea0a8c06d08ce4352047c1e5023605bc036815103964134895808f01d9072e0b790ef00da0bd40e5415183ca046c0b7806d02a20bec0e5c0f321f5054688383a7225504be300918a823704bc79f812f1ed604bc08d828704ca054408d850708d212f40768537021e4974015826303ca2da40fa8f7d1f0a3dfc0e5820482a3098c0f2810f02a23cc2132c28d2566086c132428d83ca3cc47998f35043e0e7c78b4287825e098c0f282fb15d604ca13bc43702c108de13d83c4825f04bc1e281d98bfe1804922412f83ca046c13d8237021e09dc17582fb056a0ae415d81d904f21ea40974237a1f608dc88041d981da07640ae427b8bfe18048dd427784aa04cc927821f042a46a2132c10f0a0e00ac324814a8237046c7ad82770237079408d82651e963d3413f82f5048a0ce4844426583ca09ec10f82650f521cb45c28c691e5509ee2e08f9d05ea0e2c791411b83ca09ec143806d043e0db401a811b0c0240c2143c3c504ff17fc300912c84f717041e242778f7a0f12137c61304b1099646982790c023e8a06ac0d520d1098e3008ed4849b3d1c4258f42846f119c136827a800720fc00142299cf60c24740421b8a0e11a40768c89013e038a10cc4bd0a6e07d6393826108c649b467a83fe83e3043c10d405b869a134c03b805a83cf1bbc1b240ad815a1b2a0f2cf4f050e44ea0efc10d013e0b220ebc0ed02ba38440ec86b88253043c09441d388ee08a20dbc069123d038e28380e2833b04e42df408b89a6022a0cdc10f033906362d0882682e301bc769416f83ea009a0b1c3210499053e0ef8170819310e4064414d85ee07920a1c803228d04fe30085ff22d104b62a582aa81f33df42339202818b06d414040a1814203141ff40f7804e43ca05ec027087a13bc2538335189d029e01390f0810717fc87d4065801e002c07b4037a1ea009e013918f006e009c032800102fe01bc0da82930f4e1d6c7f982c3085602f408680ed0a0e15442a99305097a4a0c0a480f8806f020c013c037004e3fba03ec5ff044900de03e8065000202bc01b817f00de07c2021c7c10289009e0a6807d00ca000409680430286009c10f837117360bac09f84b7029e12f4053414382860192021c04300ca0dc48d1414d80fa010c6388065008604b48c6810d028504b60bf806500de0db204cc1b7234101f60328125028601945ee821f054e01bc7db406580ca45c4032807d02fe3e64096406580ca05fc087807d0086327410f918d00de06d43d98c6523450196032809900fa00040a6833b1dc649dc00e8feb22d63ca417d9178829b019404c807d05de45b2096c21f024a09da032c07d02fe000404c80650432019c773802915ee4a147f78e7522fa1ad48cb4099a2e201f4041817f0002463c0378ff3052606d43a287b302c649948d3812d230246a404c85ff0299058e059821d18ca46b2096c06f06f610e48d5816f24ad020e021919a80fb010c03e8c21021e0cb203ec07d010645d40bf806f00ca46a2041c17f025a020c03e800102c6063482b806f0a0e12dc25e817d067645ac14c819a831b01f4096816320ae01bc2ff80010a0e03b425b8537097a05f4112916a82fb03b42a8850702820b420b1c083056201f2096c08300fa010c158916e810701f42ff80430106000207cce9d15ee3c4202bca250262015c1ff408380de466c8b8905f004e141c0768537096e12f4149872724da118c1ff840102620f6c13e8141230101f68c78043000205fc8cb82e9231a45b482d850701da12dc2a88553097a3fbc1898163232a018c03384db09aa0f1c773917d078603e457b81d71cea098c0754043808601f4041817d02fe087c092849f00de151c0f3811106ce074c14582bb249e1e0c3da82eb05660cd40c6818f023204b425141e783ce3fda0fcc4f318ca1eb442241e78a8e01bc33d800b0bfe079c7f640f5897a2b12041c07d000202bc07a817d02fe01bc04181f082fb01f402190a5001605f433d918081eb0004021807d01ea02bc3508607043e0bb40da828b06ce1e9c3d988b70f060b2c0fc8cd704262eec13f83850a8e072413781190f861f6c0c6420f8a8e079e3af8a3d0e4103d633d80f51fce002c0bec1c9097a0fbc058842e81eb41cc08591c680fb01f407a918e810b0b0c1c8407d8086463c7f78c4700fa087c0ab919680fb010c8c782cf188e3fbc0bf8125043e010c000817d00fa019c7128e751dce1054642823680fb087c0da87b318ca465a021c07d000249e404181e70086087c0428001015e07c40348eb5019e3bba0f8c21f06ce06d415e82c10f4e1ecc42a88b703f2335c109827f05e209bc3c4820e83cf021402180f5843e3fbc0679196808701f40428001231e010c93c8ff3058607c40348eea80870004042807d231e010c03182df016317fc8d4407d816201f410f81e7010a3fb41978360816301f40f380f5093e00040ea8265080e133c058407da30201f40f3c0f5010a00048be918f1dce2bdc7f78e750586130456e41e195ee3fbc6d38e7481eb) (ReplayFast.packedGroup 6 0x97c0c38eed036e3fda02dd13b230a42a4140919302de01bc87d80351b2600cc0c384bd046a3bb200ac01500ce016c89f90ad238217f4102405b802a019c17b805b010e03148cc828d2141021e17b85ff04ce030437790a506ca42aa02dc05b2281019e0339197227e46f42ff82f305c23fea033c6a105ee0af40b782c104ce4654850918f21e61a34043801705fa097c0c38ee700ce203418f88810c761a12133c2f70bfe090c099827504aa044c18a876d249e0d4c7da8a4b04d6099c0608d6306c50b068be80c1213d0af689e913305ee0aae2ff82e11fb508263778dfe812b08b41044015802a17fc8cb825f018a44cc85082f7006605bc25e90f3059e005c09d818701dd005600a8095227e0a1e85691ad232e39fc0378221054d025617b82ab0ada44cc8c781fb1ce900561439133231e45f4850809504f204cc47c821f1dce00548794287850e15b48564287806a01bc0b880c7211e061c14342b1895e28aa155d0a5211e07ec727429da15a4704102c2f30409005600a82fc850f0bdc08982bb002e083417e823d226e44c489c843705450a068c990a9237646e413d828c83cf465c0a6d1bd1dde06dc7fd4103818a416c82b906720d20ce4377854b068903fe8b68f990ad103a617b827902261f3c5d18fcf113a43f2062c5ff16190236506918b22fa152c14e405b8bfa44dc89f81e72279013e14c8278805f45ec062917480030ba40468001009e016c017905a811b00bc8cb80ff0002013c046802f003e041408785d3097a036c15d8b0d01d103fe000804f011a043c00f85d301b612f415d8105005e03fc12f80e984f21cb407482fb029903a68ac804922a50236027808d0002007c0178103246648b48ec85fd05fa456a046c02f232e00bc160916d005e0bec027814d0f623444000808d01d108567f782c7232905b619c82de809f013c182414d842a464a079cd17203103a68ca889d1fdd021e8b6919502b239d2035c0170511013e01782c1009e01ac0878001161a053413a87552332416c8c986ef010d01ae01782c1009e45b417a91990666464a027c2c1005e013c035905b02da464a035c0f30001013e017810301d2475483590a1009e01ac17291d281d30b0417a80e8820700bc081916c82db0be4850410385820bec074c001005e464c10a87b30f62493c6888255248e097c15d80df01d1038e91882e12041021e08182d902d9000617482ab058200bc000816f2466487c10f8091245900060178001058205bc071821b02de0a0483d90770c12021a140c16f029b464c15e919881c70b040b78001005e0534283810d013e12dc07680e319110536063816f029a41ac83d908105ea0ac20a6c06b05f2053209ec4db05fe104c09e414da3aa406c0a6907a81d30c947734001800200bc0748281223600bc8718f452566031c185815c85030004017828123ea455c90d816f043e2c343364281800203a40768537021e00bc1408f8f050e3d547c88f89053a17f420d428181d20004959815d05d6141c23484bd0056043c017831305de1c8c1ff840107b61fcc3fc924f050208548ae4313a29205bc19991fa860b00bc8cb40e9805e031c074911b1e8a0c1488f430b85d60eaa182d04b21c60be617d83aa81d3031c01780e91f1e031c035922d22b60be490f40e98002043c01783051f163dec79782871eaa3e4417d85fd02ee361c71c8063016a03a2182c02f05de01ac178cb0d00690bbe017816f22650ba60178f5e85bf0f2c93e42d1897a0b3e8be8e7504db42548c74231866a08c2048c26d0bfa0242157c37120350aae01790f280030abc8ba82af1eb60abc87782af000245ec155826d0bfa0b3c048821f216d0b3e2fe82e6855745ec1559090855f00041578f67237644ec854806b06720a2c688927d23710b26161804c810b0ce404242af80020abc7b685fd1e9e3cdc08d8f6a855f0b242fe82790e5a0b3c157843e859f0abc84742cb876e004a164c001215e47048a082f507550b060179132857b0bec19942b18bfa0ccc08982c31fbd070e0e19192855717f41698278851b0ce41e742879eaa05bc7a24001805e43cc000913284fb0c3436441ad8cca06b2132c10f0c9d06b60d682b484c7430485e90c305f60d42072c22b01ca11a211dc2c721d108de7e682c51fc908462fd9182840b0ce412241f585ea07960998c310225077e300811a83af0bd40f9411b8672090a030c467240d00be0178aed005e0c2a02ec10f17de0b645bb838f061a0ee45059242805f08dc0178061078a01740798ba080bb018411b83c50bfe0794017812504be46a41b780ff237208447fb918505f614c42768f290f6608ac2348e7b04261544094819b09d6009400b82170a56017207fc10f003e0dac2e9807309a607141fe83f901fe09f2079d2b3021e141c01581df01da052c23485510252251c2754061846e01b401781e500c20f142ff804f0236421407991ea823717fc0eb811b20dd075e2ff82f503ea2e82027c507021a00ac0768553009e251c0eb81df1449075e369816303ad07d603682a70632085c29882bb0f6646a41058b5d002e39ea079c2f301e646e208dc2fb0235054615381510631058e0b18512823714c43d9811a811b007c5a984db0fe22f8424883f70119078e105823b0419040e0878507005611a45128a6f0a56040c1ff41b18056)) (q (ReplayFast.packedGroup 6 0x112c38a838c80bb414c024905480830054087800d0072007c2e984d30002135c1e18029038a018c942804101760d3c04740418822050464384ed0896125412f808705f606d407e87b3035e210c9244039802a043c0008029001a4a1401c805d04ca1a2c1a1834104fa0f0412b827300d6154c2a88089061e134c0204089800200a4236814103ee0382035c00125b608ac26b808b0a060fec03584428073003400a8039025901ae14780dc80bb003400a810f000200a420584db0186497402080890a060fdc207849507cd008600a800100520034560841509ae134c0cd83c30042022c1ff402d83b200d2006c00100520054087805d17a600b400681e723110176035805d005a00348d68ffb1cfe419c8de90ff09962c6a035c00d232e0054016800d00ba043c0008af7029901760069188805b01740164045808a465a016c00d20ce00348cb800d005a01bc856402d801a00b48c482930e763fec87f91ad161e39fa016c01500d600b2022c0691ddd00b600a810f00022bdc006913f231243fc8cb816f002a00340ec81f11ddd00360068045005a031402e8001005200540878bd3016642840718e4d20ee3eb4968907c81c703bc17d81b50f66038c07484ed05a211a2074c1b511020a6c3ac810681c748745ae8e90816700b402e8045000200a400a810f17a605c40598ba1002a000401480e309da046a071c10f01d102ce0008029002a043c0168bd302e2003402280c500ba0bec05984ed045611a45128537097a04c41ff84630e4e17fc05880e3145e39ea059c2fb02e2005405985ff1dda038c0db82971cf9038e7208ff925d63fca059c1f101c60a5c084405d802a02cc02e400d800200a400a802d002e00340e28063024f023c17840e983e23b1c7588ec901d2132c65c804882133af41a88ec081ff01a476f40c581fe01140008029002a043c0168bd3018902ce00a8129016608aa07fc045002a00b40069133000200a40878bd3027e07c476f40fda07a0a2a02ec10f05b201745f78b770a260e3c0934045808a45f202dc06f07a1011600a802d00b60394276804520b10396115812901c90116022805b22620bec084405b800200a400a810f005a2f4c0b8805b045614dc0948a2502620ffc231832f0e4d016e0168015000200a40878bd302e2011489884ed0166416417d805a816700540008029021e0a2416c8bef018600245bb838f0ace022418680e1078209ca02dc6a9052e39ca022d131002a00b400b8289001a03942769059025e098c09782fb000648141a8920a801b00040148015002e0714144810f01b60b5453b800d08d2289409880a0801b005c06d82d5021e31040008029038a13f41fb8045001a0c0407e834f027100b601680b3028a03fc00a810f000200a409e805b09da08ac234812b831a322202dc05b04f604ac72582fb045103fe07f80b2828b00b4059816f01fe04f67e78e5921ee1ad482440ff814e03fa084d18b1fda461482c81091ce504b608781ad04c9046e115821908d103a676383511d91038e71b83511c6902ce86f904f226200b405980c6818b398489b8edf09f244ca059d13300de02cc73d91a90e2e3fda059d1330bfe09643a080b3231e39d45878fee81670de412c405ba332416c8c982fb061100b60718015021e000457b80e9005a3b5c879808303e100b60b78015021e000457b802d0166031402d811b0d5e464a08dc2fb002a043c0008af702de040c3da87b302361804586411b840e4662081c6391de102ce08782790e5a02cc0d3905b167e463a059cec3167e02ca074c0e301d203fe8c0918b20b243c410f82fb026617f48c240e9814e038e89980e3002a03a48988fdb01fe04fc0f840ffa1be043c063906d227a1b4c0198163097a0ad415d8b2881d3000400a810f15ee3b7a071c015021e000457b913122723b7c22080e3226e0a8c89d40e38482437a05fc6bf16b902b613f8a4081270ce40714087828a3b7a033c237058608ea02dc5c1231d005600a917501fe427200ac05b002a019c8dc90632152464c0378087237609ec08d408782de054487d4067802a016c03380c50126021c14e4093820640e2043c0c5010e463c8d790a5067204b2043c0c505ea044c1e781330576085c10f92dd259e031a01cc001046602fc100800b07e60fdc5a983e925ee156c09e85a708aa00e2033c05b002a05bc049806720ce465c05690fe80cf0bd4043905b20ca17fc033408782de021c8c790f7015b17fc1a3408782de056c04380ad0bfe007c8ca8e7501d210040a3415b82de006420a80e9815a1fc417e84bd0bfe46540d08fee815b43cc2ff80e8812708cc282825f01260a1c8334093812640e482d85b520c1024e0b78087231e429487b806f02a1021e17a811302660aec10b822125ba396202dd13b209e005489f82f700b644f4155913280b744fc847913300de024c1728339227214148a04015802a45d400a916b213a45b47cc83be802b005402d906280cf0b847d4405b802a419c827805b05ea416482f906502b2000424f905b0bfe22dc1a882e117ca13b463884bb02b614dc929405b85ea40e482c905f20b617fc03788b711a6091408987f917ca1cb419a83390576057c8348e4b02de412411780ad20c21b4c0198d53056219d200ac015230a44ec8dc91a900b646dc274815921f639ec00b82fd2326) (ReplayFast.packedGroup 6 0x15c00b879300be0bd46c981e480bf0fd492040578f2644e202acf5d042201542a3801700de079439382f500c101561fa914e80a3001c00b8025000200340c8801300a2015459d801480ab00540f9825300e50146000802111c5008e06f8072804317ec8ce40078002001c01180210b32015402880570c0201bc02f8f511eea1d7c10f84810c2a0f5c03f8f7880bf0b9c0a1405780de00144108bb9200d0156000914523ca3dcc30082e6805b00048b74021804600b430083390c96008479e82431e95008630082e721d60084873402d8046001c0168055039213047ec405592623b540168931027e14c43d981d5206a31a410f9028805b01bc000802d21ca449c0b69124805b192c00091a48047000400392e100463dbc40191ca8047008c8898f4321c244440e8910c8047008c7a98f8303be3e12011c02d00de04bc011833900aa063c18e827908ce03e405c872d19ae453a02ac78104b500b60378001240247148a5816d23fd008e40192088043119c3bc40078042001c2a3802d00a2008c041861504b214c47a44051a20a200c7a040238a8e1e4c01180010bfe439c89580bd2251008e3c9854700de0984390875f004649b425e83d705ce00cc126402d8a8e05bc016804f82863d42016c16f0a8e01bc3c9802d007212fc3dd82c50c2a205c2ff8a1b22c100e67ac880322cd00b60b7805d00471c9c3af84bd006645942338f56800f0004003816f229e0fd47a940218002008401b90e4804305bc00ac00122690036000917e800f443488483f51e850006003800d0046141c234822b002a0004014804e800f00340118507045611a425e8021002a0004014810d013e2bdc3918c8921422c341ff81cf0802052c02880dd00f60adc15d8261030a1d6c003402380424284016800d021a000401480230072007c03580710025008e0168021002a003408685070072497401191db2206475c8ea91d11d063ffc2fe822303b5008e006810d0a0e49740108015004601540108015243e3a4c88f922d245e48cc2fe83b4807300b401c405580aa02b402b85fd055e486a02bd02106e2488202ac2f50126090a016c001001a141c014810d00bd008600a8001005200342838021045611a4016804f843604aa016c04f001a141c0108015013e0394063402180420f540168038809f0054033402d80020034086801515ee008401688b500a900b60068015004201bc13d81b08043008400a8001005200340868057005a1ef4027806b00e2004c00f80c7019a09e2027c021005a42c403780150f7a013a038c00d0a0e0004068807709a61ee2035c00d021a141c0008029029601c407d8c8b013900b600a800100520034086802d00d6007c0098063011d01ae0008029001a04345e98015025e016c01a402d80ae008400a80c700de00b401a86010bfe02b48188383019d019e037808e80bf005407684b70e4632241ff81cf067a05740b3805101ae0c1a02bc00d013e45ac0068021002a027c13d8a0d009b090c8c4402180420f5401c8001001a04340108af7002a2e4c07f81b0804300540068021009a086c01c404d802a44bc847804184f6096c95e9141227e44ec19c820880730054006810d0a0e000401480ed025612da011c0151726008c13082750f3e344402690ed22c613dc7374023801a141c086925d00cd0086006809f22610056000800d0a0e043425b84bd02fa0054010917d232a463c8999197012e05bc73a803921e500860068507000200a4086802117a605c400a8039008212dc25e84bb0a6e008c02b85ff016246e48db80971cf5015e0108001001a0434020802917a601560b881b0804744ec03e8ede804301040118015001a043428384b7097a0004010816f21de43dc87d90ff21fa17fc04b81f11cb22bdc76b4041801a141c0008029021a12dc0be8015004601545e98171097614dc8c2916b0bfe015a011c06b000200342838029021a12dc0be801500462f4c01c805f02e201042ff80b1237246dc0ac8e7a80d7000400685070052043425b817d00462f4c02f817100ba010202fc1710ad24612011c2a5002a0004006810d0a0e12dc0be8055004205bc01190f721fe43f40ac8e5880470004006810d0a0e12dc0be8029144a008c0b4841902960ffc0e680cb060e0c8c02f402180020034283810d096e05f402a802100bb17fc89d4055814e44c2020c1b1001900e6000800d021a141c25b817d0052005c0098a2508320282010c00d018e01bc0d84015800200340868507096e05f425e84bb0aa200a426a83e107860ffc2008497092233ec12f8015030a45f200ac001001a141c014810d097614dc25b817d0aa213541e183ff07c2125c2488cfb04be00545e981710362460c772843b067d005600a80f7226500560008029001a141c08684bb0aa212dc26a83c307c20ffc24c8491082e06cc0e6849719f600540be84bd0a6e031c037825f004205bc8788af5044a278476e4021a262089476f40159796015413980a907762252006c015001a00e400f802100d6000401481c500c60bc2010c00d002a00e4087801f0ba6036c15d84bd000200a40e28063004201048338e7f06b23fea020c015001a00e4035827b021e007c2e980db057612f40008029038a018c0828041009e0172035c015021e003400f85d309a6036c082800101b210440a08c870506))) (q (q (ReplayFast.packedGroup 6 0x19d429684e30b9e0ab2013c0271ce2009c0008e771c8213047178e7500d210e473f80a103d1009e0228feb1dc600048b784c122ea45c411084071b4e00ec013826e808b030c00080451d6a3ba40ea8ee6808b031c0658069008a3fbc17a84c104d9032e063800107aa00d40658fef011214640bc40cb8982369c0bc918e818f00041ea918d00d205e401a851900b9031615f86ce8187030c75a80011dd21304081826f1dd5030e061917b1fd645b4034800122de001426085451661030e00080c3024d00b67fe802d1fdd030e034918d1fde13048cb82f504d900ee110803a81833ff43008fee817b023401a40bb87760da45cc40b9825e45f205bd18920b20c9c84f40b39dca460c2b9909e816346b473f8f6b083e46e2057c80510b2185c2f886c1254102b633d905c8153463c2fd91a6814f284c5c58cfc814302842ff91a9047e39ea050ce75047e463a04fc45504a605ec925862903d608e204ecf5f2326463c20f8e7481330a8411c409780de43ca049d16d011f07f484e408d81e205c4850408b9e620bec7ce4089a5aa03ca043c0ff226500fe000803e810700040c8407f882a1b8203ec861104232aa03dd08b036901e677385ff1dd901de108917c80e32ccc8b6403b880e1d043fc803b00f2443a035c01d1429019e7208c171fe5019603284df038d0186197917c809f013c7f7405f80d23b8a02ecb27233d0026004910c80af09ec5864055a1f6002600090f500aa43d40048f3f21e60fd40dd404b8442055a004d0f50376437c87985ff06220022014c2d30e7100267e78d8f00de00a487b804b1cb207f40da8291016e0a2c0ee832b0392002400e87b30f021db42b584630a1e3b5c87f825d1a5e06a40c9818a80ab3f3c87981d521e10146037800b041d009e075885502690066013816f00a218048e0860102de0bd400c821d0c7e3ff200cc16f054a0064740405180a2009c1528019006a01bc02a821d06c23f2202ace9d043e0d847244051804e0bd40bb8027054a006473c83711c81009e7ed802700ba0d841119136809f01a475a404d80de2402020c0691c5d009e15280191cc1001e0138007213900de0dd90b8804f001c00c90a08043463c1b88fee8033009c01b80210032001c1b7803983ea42b201bc00702fd00b62a29252804f00b40138007006e05fc0008191004a005c0098063006a067c30086d6806f000400390a2805b001c013802d06de00940008191002e0b2a016c02102de001c8444027800e427a011c1bb217d0086003908e801b13043b94007801a001c8b6400d806e0084003800d004e105400c8025005a2c348cb825f0a520fac01183ec805b105400c802507da12f413c86c50f9e13b41ff8141232e11bc62683bd0429009e01b8021082a00340038025004e2c3407b87f1190e465c12f85290047008c8c78fef09164652013c007006e09e439681c31ebd008e2bf84dd03fe1b4c1de83ff0b420e32010c00722da001c010803722fa008c0068007231e009c01c9194804f00040c890f30302416c58680250002097c01686d30a6e058c1c686b70742054a011c007004200dc0b78b0c8043008c01b8021001a001c8c790f3004e00e60068007232e0bd40ba8fee804f00040c88025002e004c0319195004e465c8c982790f9e095492780010322090c2238c4d066a3d7c15d84ef03c208348c88ee7047a11041514037800e44ca013d1990a920662011c02119d200040c880071ebe2bdc0778d868043001c8be400d800e00048c64007804200340038b330095008600680070042151c00c841500de009400083ed009606ac25e85ff1b2609ec21a84a7237246a40b7881910360bd487d871d254e00b421691b708c62fc43ac402180ba012a006c00122de001c20a8025004600048cf8001190e10d400681612349003600085ff226a321c21a806f000209d439087131a221d5c29b91a308c649f417a83ff09da08c2003c00d000e00840138b330a8e185433d806f050a10e41128481097a05548bd40278002003406091e0804345ac006c00d0a8e001c000802103222bdc01385ff1b2609ec776843903dd009e000819115ee151c037875f0e42130421c8eb480430cbc0108007001a005c0578025004e44c2016c05f00661b4c15d8d80804f151c037800105fa096413a875f0e4e1c840268785103e344423184750ad60eb46de9181230a462419b84a908ca3134276850f0fd20aec1ff814f104a082c200818b042e04640b584d08043008447185ff04f643ec013913a804344c48789185231205bc046400d800e0084011800d000206443e080170c0601bc89a919b005a096413a82fd1b9a0eb48d184390ff21d5c17a81e90e261c840b083d9097a14ec8d281d30eb20262016c00104d1008e000856d0bfe2cf401b915e80430004010856c800f001c0118039166600b42a382e70ebe130478d4039800e45aa016c547009d008e0168007800e005c02a802500ae014401c805d0002005c01281910026008c2ff82bb0a8e01bc03091b9236e01048d440618bfe180415d805f08564912020c4bf1ab900e600081910026008c01c82e70576151c3af811309820bd479540398002064400980230576151c30a80390082017e01980f509dd015e0288f5d2262015c405813680af1cb48c2844723110156028800700aa015c3c98f6480af) (ReplayFast.packedGroup 6 0xc400b801b004a00ee05f917e806714c47b24031805200147f5917722d6132c000819f22dd00a600b836b000a00a48b68215232a3fbc000918d005a465c24580a8805b465426180a704a206e413a83350a6e20e43ea4029802e0014003809f004f097c00b801b004e09e414c81e500de0bd48564027802e0014003809f0002006c5a4808f22dd00960419276802f009c002c001005200c400282d90da619d40198b7d09de0d0c1a08017018a40bc055803b14e1005e96e833107990016012802900620004002801700fa0e0401680df02f60aec16b822d012a0d0c01e80450cf606f48be80610171011615d819d057214dc022402d809202340148031000a00b401280010082003c0088381009a19ec92b8ee908724632026d17f22fa01848c480b70a3a0202024c02900620014012800100fa310404a834302720adc15c8537057601160b286c1070200f46b2875f1c524652016c07d021602ec6208094800b00940008381008a00c401680df05ae094c0bd801b18220a8414f8629086a028c0318005034a20848c3909f0ac63fb2022c02500020e04049918c805b00940008381011a00143fd803500f201840bc83db1cea101c8c74025805200c400f8001005a01f4294836b03562b0420a8025097a045c270852f0b960ffc224824706860c6c35e86c10c46214c15d803d008a02f40e4836e808b42847f78ee70312465201ed18d234646848cd87c1009100b60298031013e02340028821052a1da40da88810f66007c000802d0022003c085805b0576082c42981e3042e092c0f683b1042609cc60980450162027402c81fc805b00a40188053013e007c000803d03c60aec016805b0056004c026807280b702340028821052a1da40da88810f66016c73a80a1232d016e044805903fa02b202cc5ff06de1f145d040538062027c0008043a31a010c774404d803e004c62080bb0602093c0f586270db201fc35183ed0a0206cc06883fe807b0b542de82b4806300a4152804d0bb20b6402d825f0062005c03e803d14e20834008810b042e030c12483431b62144c2c480af044e1b1c61f806500a6026c1ef805880a7029402983ea815f19ec2ab8195231100c612f804d05b200040189197231e39d405087e703f500c612f804d00b600c400f801b011a23c4059403185b200f4538820d03c6085c11e83310d8e12f40d181c90cf6427c85280312151016e02682d900020a9402e919d2336467c323805b002e00f4538820d1842085c11e91a318ca02bc3d5405b809a00048c6919b214601bc16c82a51cee016c11091a3007a0b3461040bfa30e3fb42c5909e8127466c8518e7722fe01bc23d404d80520134049801700fa0834105825f042e030c12483430181024e026800104be024c12a8823017e465c8c99191232a463c73a8221018d02fe12f8255104609e405f88610036365c037820b215642948548cdf2159031e3238c808187315c08083af14d20aca060c39b0565016e000800b003e006c15a8e7705d6016a05cc06f017102ee1a18303109102e612c881f041e0e0467e40ad815a3eda044ceef215a3fec05d91bc809b03047f780c1011202e412c804d1f6d030612f80b9057603048508279006a1d9471281b909862c2a060c0b9057600d403780ada156130c05640bf84be02f205dc5471bf502e60008093a31a000402e80ba80b745fc02d8439018d022e03785de80b738cc7848f0b086e02fa022ca3b19523ce40458f3b19e63cb2016cda102e609c41f74029800200b48c6805b1fde130433d91990186006c93b8f5f00524282016c05b008a024c33d803d003602e475a804f01820e5c01640b9808a016c049867b007a006c26080b901923bc205cc4c10cf62fbc175803d002e006c30085451302206440d924f254e494c7178b5d1dd5024e022805b000246940498b7d233a09dc851409380023fc4022805b1dd210e404984bd1406226405c800b002e2fbc73b82eb018f02fc8cd40b9a34a0b6410690a303820e940c9854b1671024e154805a808b016c0498001008a0e040cf409380022d8c05d405b80020114152917f231602e48be80c700b6006c01e8a710aae085c84f81f92311016e063917d000245fc2a282a500b6024c2ab893d2311024e16c800122fe151415b833510c2208444d80931301031e000917f07021dcc8be4093897a309c356407d85aa08ba022c045003e29c416c809310a50116022800100fa465465e86191fde46348cc81b90a92428203ec045011a0bc2022c0c7003e01f465e8619008a032c0fe90ae819715140fe81b9215501f6063808d00fa030401a407d811a032c85791bf0a8e01f2065c6010179031e0008b63000209e406690a28127048433a83a503560b6400f81e3076216f40498db0817715b485140a7a32a46640539190815b429402490ac814f1b0c2fc888f04c10256180824f0129027e00d809e81270d2c1dc834b05ae02ea013c007004d01160fe8fb6808302b482c4027808a009c73980011cea39dc00f80411cf617fc1078e4e80e32d2401a405b80b645f2022c045000245bc013916b003e01c40494045804e011404680051016208400f813b0002468c8dc91970bfe029c85640459dca2f9c0da87b30089030e0468126814346347f7905b0096463a022d18102be462201dc6d3006603148178cfb0406)) (q (ReplayFast.packedGroup 5 0xec6888009001e04340b782c92349002e007810d226a0026009908f0012002c009c0050012000c009801b00a200da00dc013000645b2009c003000e00ac002817f004e01bc04b8fef00520e1c2c840098cf60ea4002855700460024037917c8013001433d80090cf60014011801902de402404291fa801f00040018110801701448994003801619ec0019131000644cc84780510017000c08791348007043c00590a3231a006c0b780032349002e002817f001e0104005801b054a042c023905b00260132023c00b0092463c10f8047232d0106020810f0cf64634087867b005a428a020d09f021e45fc0858041005e06fc8c4402580be45b2008c0250021005e012801680a30094028404d804a083a025c0250305012601281fc808f00940ca4045804a045201fc02502ed00f601283608077009413a4039804a09e201ac025026500ce1ad8f5a80630094130402f804a0962016c0250ad900ae012803480530ce48cc40258052015c002816f21e60094014d13b0bfe44ca013c16f0035009600285ff039609ea00dc00500a9005e08e879f0023087c2118182800b001400b8253003600940eb80111ff500160088fef004e005c00d802500220014003802b201e00a4792806d027640b2015c5fb04b21fe40338fec804b00440028fea80230014008916d0056005c01282530036075a012c02b004a005c00d825f03e900ae0089196804b00c4008c033000a001c012801100c6005c00d80df02f6094c16e8c11053e028a008c033000a001c012802d0056005c00d836b01be05ec129924b05ba085c608829f0766028c008839905d6143408f84fb14bd00b60198025002e05ec0168217005e0a9c06a402f800a00ba019c03b00de005c00d8033032e00e201dc017003600cc09d8317236900ce0028017003600cc092802b00e2004e03182ed002500ce0028001000e39c48b7917122f2012c82b4031800a45b2016c6d301be05ec129802d0c4e0b6c04c402d8da605ec12980470c4e08b432b4029807e49da012c01700520094002916d04a6006c0eb919680530014012916d042a3fbc000918d04be00b2012c02900020e040128fed033e3fc2012c02900020e04002801700ea009430180df02f6094c15d832905c60dcc01886010c5610d4019803b033e468201dc3dd0ff61d9409187f7107219a404580d2806700c4014832e8063005c0148001000a009406f817b06520b8c1b983810062094c3a781e8806300a4000803a804b00a400083810062009401480010702098412c926d007a217c019403d8052096401285311eb90096014800107020094018c05d033e01da012c0290002) (q (ReplayFast.packedGroup 4 0xc0048eeb0016005400b802b00d2463a005c0010012010a001c00300290026004801d002a05bc009800b1ffa3fcc78c821f0019002e004801d002600540058007070e00f4019802a801700ac00a806300360e1c00a803500160bac013400d81223fda004c001001a468c017918d001239dc007807a8013000400a80390e5a1ea410e803f029231a417582bb001245ba006c01502de00348c591c1005e00b48cc917b0a620bd47b6803f005100360188015005a00348cb802122d90036016800d00323faa016c015005a000c8c7402d83aa00b2018c0151fda460410f804b007a002c175916b004f0aec0044015808a00ec89c8015226601040188027002a0a2c9478edf15a601aa022c015226200de01b8fda804f01d40134041a266151c847403b80763b7c89b913b0c062e7c2279132807700ec898801d00263d3c0178531226500ee0009133226a20bc7ed403783aa44ca018c0871f720074009402d806200b47f74031a11e00140bf4029801e3a02013c0870055008e0228e7480233ad471780e71ddd000e01c87a90006004200bc003002d006e00180b48027000c93b400f80062bda004c2b5000700040018d830011002e680803080130024007810d21460024007810d1fe2000c004800f021a45bc00580050012003c08690f50016) (ReplayFast.packedGroup 2 0x3000a001c01b80008007000c02a400180020022003c001000e002600190f5000a44d2003c007000643c40029130800f000c02a801f000a44cc024908e8007000c003802b0012000c0128015009e008c0048003004a005403480108007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33308 : (runProg 6 (evenMask 217) (s33308,get4 s33308 0) p33308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h57 h74 h77 h85 h99 h101 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have good : Claims4 f s33308 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3660,(R Z7241 u74 74),(R u1 Z13 1)⟩,⟨Z923,Z4737,Z7753,Z923⟩,⟨Z1818,Z5435,Z1818,Z1818⟩,⟨(R u49 Z2698 49),(R Z6618 u101 101),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z267,Z3856,(R Z7376 u101 101),Z267⟩,⟨(R u32 Z1206 32),Z4923,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z5785,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3009,(R (R Z6828 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z400,Z4113,(R (R Z7511 u21 21) u85 85),Z400⟩,⟨Z1389,Z5091,Z1389,Z1389⟩,⟨(R u99 Z2224 99),(R Z6104 u74 74),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z3260 u123 123),(R (R Z7010 u101 101) u116 116),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z632,Z4429,(R (R (R Z7646 u21 21) u85 85) u116 116),Z632⟩,⟨(R u32 Z1575 32),Z5241,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R (R Z6341 u77 77) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3445,Z7134,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,(R (R Z7271 u74 74) u101 101),(R u65 Z115 65)⟩,⟨Z999,Z4769,(R (R Z7807 u101 101) u116 116),Z999⟩,⟨Z1873,Z5501,Z1873,Z1873⟩,⟨Z2776,Z6680,Z2776,Z2776⟩⟩,⟨⟨Z293,Z3875,(R (R (R (R Z7426 u21 21) u77 77) u85 85) u101 101),Z293⟩,⟨(R u96 Z1245 96),Z4969,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,Z5868,Z2084,Z2084⟩,⟨Z3105,(R (R Z6889 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4167,(R Z7545 u101 101),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5127,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z6168,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3322,(R Z7046 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z695,Z4511,(R (R Z7670 u21 21) u85 85),Z695⟩,⟨(R u96 Z1608 96),Z5266,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),(R Z6410 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3489,(R (R Z7168 u119 119) u123 123),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z173,Z3763,(R (R Z7301 u77 77) u116 116),Z173⟩,⟨Z1114,Z4817,(R (R Z7844 u119 119) u123 123),Z1114⟩,⟨Z1943,Z5586,Z1943,Z1943⟩,⟨(R Z2810 u51 51),(R (R (R Z6752 u21 21) u74 74) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z326 u3 3),Z3991,(R Z7450 u77 77),(R Z326 u3 3)⟩,⟨Z1312,Z5011,Z1312,Z1312⟩,⟨Z2145,(R (R Z5981 u21 21) u85 85),Z2145,Z2145⟩,⟨Z3158,(R Z6914 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z548,Z4241,(R (R (R Z7577 u21 21) u83 83) u85 85),Z548⟩,⟨Z1499,Z5172,Z1499,Z1499⟩,⟨Z2308,(R (R Z6220 u74 74) u119 119),Z2308,Z2308⟩,⟨Z3357,Z7084,Z3357,Z3357⟩⟩,⟨⟨Z743,Z4609,(R (R (R Z7687 u21 21) u85 85) u123 123),Z743⟩,⟨(R u96 Z1652 96),Z5306,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z6461 u21 21) u85 85) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3536,(R (R (R Z7196 u74 74) u77 77) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z193,Z3821,(R (R Z7338 u21 21) u85 85),Z193⟩,⟨Z1147,Z4892,Z1147,Z1147⟩,⟨Z1976,Z5704,Z1976,Z1976⟩,⟨Z2962,(R (R (R Z6806 u21 21) u83 83) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z352,Z4071,(R Z7491 u83 83),Z352⟩,⟨Z1355,Z5063,Z1355,Z1355⟩,⟨Z2183,(R (R Z6053 u21 21) u85 85),Z2183,Z2183⟩,⟨Z3204,(R (R Z6963 u83 83) u101 101),Z3204,Z3204⟩⟩,⟨⟨Z588,Z4319,(R (R (R Z7619 u83 83) u116 116) u119 119),Z588⟩,⟨(R u32 Z1533 32),Z5209,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2348,(R (R (R Z6302 u21 21) u77 77) u85 85),Z2348,Z2348⟩,⟨Z3417,(R (R Z7111 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4681,(R Z7714 u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1751,Z5375,Z1751,Z1751⟩,⟨(R u49 Z2500 49),(R (R Z6481 u21 21) u85 85),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3613,(R (R (R Z7221 u74 74) u83 83) u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R (R Z7249 u74 74) u101 101),(R u65 Z20 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4745,(R Z7765 u119 119),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1839 u35 35),Z5439,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2743,(R Z6628 u101 101),Z2743,Z2743⟩⟩,⟨⟨(R Z272 u2 2),Z3861,(R (R (R Z7399 u21 21) u77 77) u85 85),(R Z272 u2 2)⟩,⟨(R u32 Z1216 32),Z4929,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z5815,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6856 u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z405,Z4121,Z7524,Z405⟩,⟨(R Z1409 u123 123),Z5097,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u99 Z2233 99),(R Z6118 u83 83),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7016 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z639 u9 9),Z4457,(R (R (R Z7650 u21 21) u85 85) u123 123),(R Z639 u9 9)⟩,⟨(R u32 Z1580 32),Z5250,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),(R Z6350 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,(R (R Z7146 u101 101) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3716,(R (R Z7282 u74 74) u116 116),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1014,Z4775,(R Z7811 u101 101),Z1014⟩,⟨Z1885,Z5524,Z1885,Z1885⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6698 u119 119),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z297,Z3879,(R (R (R (R Z7430 u21 21) u77 77) u85 85) u119 119),Z297⟩,⟨(R (R Z1279 u9 9) u57 57),Z4981,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5872,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3121,(R Z6895 u116 116),Z3121,Z3121⟩⟩,⟨⟨Z519,Z4187,(R Z7557 u119 119),Z519⟩,⟨(R u96 Z1450 96),Z5138,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3326,(R Z7050 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4543,(R (R (R (R Z7674 u21 21) u85 85) u116 116) u119 119),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1636 32),Z5272,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2432 112),(R (R Z6428 u83 83) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3496,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z181,Z3769,(R (R Z7308 u21 21) u85 85),Z181⟩,⟨Z1133,Z4828,Z1133,Z1133⟩,⟨Z1950,Z5624,Z1950,Z1950⟩,⟨Z2861,(R (R Z6762 u74 74) u123 123),Z2861,Z2861⟩⟩,⟨⟨Z334,Z4023,(R (R (R Z7462 u77 77) u101 101) u116 116),Z334⟩,⟨Z1322,Z5028,Z1322,Z1322⟩,⟨Z2155,(R Z6006 u116 116),Z2155,Z2155⟩,⟨Z3179,Z6929,Z3179,Z3179⟩⟩,⟨⟨Z559,Z4251,(R (R Z7589 u83 83) u101 101),Z559⟩,⟨(R Z1515 u77 77),Z5184,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2314,(R Z6236 u77 77),Z2314,Z2314⟩,⟨Z3378,Z7092,Z3378,Z3378⟩⟩,⟨⟨Z748,Z4631,Z7692,Z748⟩,⟨(R u96 Z1656 96),Z5314,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3555,(R (R (R Z7200 u74 74) u77 77) u123 123),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3828,(R (R Z7342 u21 21) u85 85),(R u1 Z201 1)⟩,⟨Z1165,Z4906,Z1165,Z1165⟩,⟨Z1997,Z5724,Z1997,Z1997⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6811 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z357,Z4083,(R Z7498 u83 83),Z357⟩,⟨(R Z1359 u74 74),Z5067,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2187 u74 74),Z6062,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3208,(R (R Z6975 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z600,Z4347,(R (R Z7629 u83 83) u119 119),Z600⟩,⟨(R u96 Z1547 96),Z5221,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),(R Z6310 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3424,(R (R Z7115 u21 21) u85 85),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4697,(R Z7723 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1760 u97 97),Z5397,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2646,(R (R (R Z6486 u21 21) u85 85) u123 123),Z2646,Z2646⟩,⟨Z3617,(R (R Z7226 u74 74) u83 83),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R Z7254 u74 74),(R u65 Z28 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4754,(R (R Z7799 u101 101) u119 119),(R (R Z959 u3 3) u51 51)⟩,⟨(R u99 Z1845 99),Z5453,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2750,(R Z6648 u123 123),Z2750,Z2750⟩⟩,⟨⟨Z282,Z3866,(R (R Z7412 u77 77) u83 83),Z282⟩,⟨(R u96 Z1229 96),Z4935,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z5837,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3073,(R Z6860 u101 101),Z3073,Z3073⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4135,(R Z7529 u123 123),(R (R Z455 u74 74) u77 77)⟩,⟨(R u32 Z1419 32),Z5106,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7025 u116 116) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z671,Z4485,(R (R (R Z7662 u21 21) u85 85) u101 101),Z671⟩,⟨(R u96 Z1600 96),Z5257,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3458,(R Z7151 u101 101),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3739,(R (R Z7289 u74 74) u119 119),Z159⟩,⟨(R Z1036 u83 83),Z4784,(R Z7816 u101 101),(R Z1036 u83 83)⟩,⟨Z1896,Z5541,Z1896,Z1896⟩,⟨Z2791,(R Z6723 u101 101),Z2791,Z2791⟩⟩,⟨⟨Z302,Z3884,(R Z7434 u77 77),Z302⟩,⟨Z1286,Z4994,Z1286,Z1286⟩,⟨Z2122,Z5956,Z2122,Z2122⟩,⟨Z3134,(R Z6901 u74 74),Z3134,Z3134⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4211,(R (R (R Z7568 u21 21) u83 83) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5144,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R (R Z6201 u74 74) u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3333,(R Z7062 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z735,Z4563,(R (R (R Z7678 u21 21) u85 85) u119 119),Z735⟩,⟨(R u96 Z1644 96),Z5287,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),(R (R Z6444 u83 83) u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3503,(R (R Z7186 u74 74) u123 123),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z185,Z3793,(R (R Z7324 u83 83) u101 101),Z185⟩,⟨Z1139,Z4861,Z1139,Z1139⟩,⟨Z1967,Z5666,Z1967,Z1967⟩,⟨Z2882,(R (R Z6785 u77 77) u101 101),Z2882,Z2882⟩⟩,⟨⟨Z341,Z4043,(R (R (R Z7466 u77 77) u101 101) u123 123),Z341⟩,⟨Z1329,Z5046,Z1329,Z1329⟩,⟨Z2162,Z6029,Z2162,Z2162⟩,⟨Z3184,(R (R Z6938 u77 77) u101 101),Z3184,Z3184⟩⟩,⟨⟨Z563,Z4279,(R (R Z7605 u83 83) u101 101),Z563⟩,⟨Z1519,Z5191,Z1519,Z1519⟩,⟨Z2327,(R (R Z6248 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3393,(R Z7096 u83 83),Z3393,Z3393⟩⟩,⟨⟨Z770,Z4647,(R (R Z7706 u101 101) u116 116),Z770⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5332,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2479 112),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3564,(R Z7205 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3842,(R Z7354 u101 101),(R u65 Z221 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4911,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2027 u101 101) u119 119),Z5744,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z2991,(R (R Z6818 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z377,Z4097,(R (R Z7502 u21 21) u85 85),Z377⟩,⟨Z1371,Z5071,Z1371,Z1371⟩,⟨Z2199,Z6074,Z2199,Z2199⟩,⟨Z3223,(R (R Z6981 u21 21) u85 85),Z3223,Z3223⟩⟩,⟨⟨Z616,Z4375,(R (R (R Z7637 u21 21) u85 85) u116 116),Z616⟩,⟨(R u96 Z1557 96),Z5227,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),(R (R Z6320 u77 77) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3430,(R Z7120 u101 101),Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4717,(R (R Z7742 u101 101) u116 116),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u99 Z1796 99),Z5417,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6526 u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3632,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3699,(R (R Z7267 u74 74) u101 101),(R u65 Z65 65)⟩,⟨Z990,Z4761,(R (R Z7803 u101 101) u116 116),Z990⟩,⟨(R u99 Z1853 99),Z5488,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2757 u50 50),(R Z6664 u116 116),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z288,Z3871,(R (R (R Z7419 u77 77) u83 83) u119 119),Z288⟩,⟨(R u96 Z1238 96),Z4946,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z5852,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3099 u116 116) u123 123),(R (R Z6870 u116 116) u119 119),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨Z478,Z4155,(R Z7541 u101 101),Z478⟩,⟨(R u32 Z1426 32),Z5114,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),(R Z6154 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3318,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z679,Z4499,(R (R (R Z7666 u21 21) u85 85) u101 101),Z679⟩,⟨(R u96 Z1604 96),Z5261,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3464,Z7155,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3759,(R (R (R Z7295 u21 21) u77 77) u85 85),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1040 u83 83) u116 116),Z4800,(R (R Z7833 u116 116) u119 119),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1931,Z5563,Z1931,Z1931⟩,⟨Z2801,(R Z6740 u101 101),Z2801,Z2801⟩⟩,⟨⟨Z320,Z3975,(R (R Z7440 u77 77) u119 119),Z320⟩,⟨(R (R Z1306 u81 81) u121 121),Z5000,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z5964 u74 74),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z6909 u74 74) u101 101),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z541,Z4227,(R (R (R Z7573 u21 21) u83 83) u85 85),Z541⟩,⟨Z1485,Z5160,Z1485,Z1485⟩,⟨Z2302,(R (R Z6210 u74 74) u116 116),Z2302,Z2302⟩,⟨Z3341,(R Z7079 u77 77),Z3341,Z3341⟩⟩,⟨⟨Z739,Z4579,(R (R (R (R Z7683 u21 21) u85 85) u119 119) u123 123),Z739⟩,⟨(R u96 Z1648 96),Z5302,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2459 48),(R (R Z6453 u21 21) u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3512,(R (R Z7191 u74 74) u77 77),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z189,Z3810,(R (R Z7333 u21 21) u85 85),Z189⟩,⟨(R Z1143 u85 85),Z4866,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1972 u101 101),Z5692,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2892 u116 116),(R (R Z6794 u21 21) u85 85),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z348,Z4057,(R (R Z7485 u77 77) u119 119),Z348⟩,⟨Z1342,Z5059,Z1342,Z1342⟩,⟨Z2168,(R Z6042 u77 77),Z2168,Z2168⟩,⟨Z3192,Z6949,Z3192,Z3192⟩⟩,⟨⟨Z568,Z4301,(R (R Z7609 u83 83) u101 101),Z568⟩,⟨(R u32 Z1523 32),Z5202,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2344 u77 77),(R Z6272 u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3399,(R Z7104 u83 83),Z3399,Z3399⟩⟩,⟨⟨(R Z774 u77 77),Z4663,(R (R Z7710 u101 101) u123 123),(R Z774 u77 77)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5362,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2483 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3589,(R Z7214 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z251,Z3849,(R Z7372 u101 101),Z251⟩,⟨(R (R Z1199 u83 83) u119 119),Z4918,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u48 Z2038 48),Z5751,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R (R Z6823 u21 21) u85 85) u116 116),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z383,Z4105,(R (R Z7507 u21 21) u85 85),Z383⟩,⟨Z1378,Z5082,Z1378,Z1378⟩,⟨Z2212,(R Z6086 u119 119),Z2212,Z2212⟩,⟨Z3235,(R Z6993 u101 101),Z3235,Z3235⟩⟩,⟨⟨Z622,Z4407,(R (R (R Z7641 u21 21) u85 85) u123 123),Z622⟩,⟨(R u96 Z1561 96),Z5234,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R (R Z6328 u77 77) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3437,Z7125,Z3437,Z3437⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4727,(R (R Z7746 u101 101) u123 123),(R (R Z906 u2 2) u50 50)⟩,⟨(R u115 (R u99 Z1801 99) 115),Z5431,(R u115 (R u99 Z1801 99) 115),(R u115 (R u99 Z1801 99) 115)⟩,⟨(R u49 Z2686 49),Z6560,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3639,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R (R Z7242 u74 74) u116 116),(R u1 Z14 1)⟩,⟨Z926,Z4741,(R (R Z7755 u116 116) u119 119),Z926⟩,⟨Z1830,Z5436,Z1830,Z1830⟩,⟨Z2734,(R (R Z6621 u101 101) u123 123),Z2734,Z2734⟩⟩,⟨⟨(R Z268 u2 2),Z3857,(R Z7377 u116 116),(R Z268 u2 2)⟩,⟨(R u32 Z1209 32),Z4924,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z5788,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3018,(R Z6831 u101 101),Z3018,Z3018⟩⟩,⟨⟨Z401,Z4115,(R Z7514 u101 101),Z401⟩,⟨Z1398,Z5093,Z1398,Z1398⟩,⟨(R u99 Z2226 99),Z6106,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R Z7012 u101 101) u119 119),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z633,Z4445,(R (R Z7647 u21 21) u85 85),Z633⟩,⟨(R u32 Z1576 32),Z5242,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R (R Z6343 u77 77) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3446,(R Z7135 u123 123),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R Z7273 u74 74),(R u65 Z116 65)⟩,⟨Z1005,Z4770,(R (R Z7808 u101 101) u119 119),Z1005⟩,⟨Z1879,Z5505,Z1879,Z1879⟩,⟨Z2780,(R Z6684 u123 123),Z2780,Z2780⟩⟩,⟨⟨Z294,Z3876,(R (R (R Z7427 u21 21) u77 77) u85 85),Z294⟩,⟨(R u96 Z1247 96),Z4971,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2105 u9 9),Z5869,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3108,Z6890,Z3108,Z3108⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4175,Z7549,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5132,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R (R Z6182 u74 74) u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3323,(R (R Z7047 u74 74) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z697,Z4527,(R (R (R Z7671 u21 21) u85 85) u123 123),Z697⟩,⟨(R u32 Z1629 32),Z5267,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),(R (R Z6418 u83 83) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3491,(R Z7169 u119 119),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z174,Z3764,(R (R Z7303 u77 77) u119 119),Z174⟩,⟨Z1115,Z4818,(R Z7845 u119 119),Z1115⟩,⟨Z1945,Z5592,Z1945,Z1945⟩,⟨(R Z2813 u51 51),(R Z6754 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z329,Z3999,(R (R Z7451 u77 77) u123 123),Z329⟩,⟨Z1315,Z5015,Z1315,Z1315⟩,⟨Z2146,(R (R Z5982 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3163,(R (R Z6920 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z550,Z4243,(R (R Z7580 u83 83) u101 101),Z550⟩,⟨Z1505,Z5181,Z1505,Z1505⟩,⟨Z2310,(R Z6224 u74 74),Z2310,Z2310⟩,⟨Z3359,Z7085,Z3359,Z3359⟩⟩,⟨⟨Z745,Z4611,(R Z7689 u101 101),Z745⟩,⟨(R u96 Z1653 96),Z5309,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z6462 u21 21) u85 85) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3538,(R (R Z7197 u74 74) u77 77),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z194,Z3823,(R (R (R Z7339 u21 21) u85 85) u119 119),Z194⟩,⟨Z1148,Z4900,Z1148,Z1148⟩,⟨Z1977,Z5706,Z1977,Z1977⟩,⟨Z2965,(R Z6807 u83 83),Z2965,Z2965⟩⟩,⟨⟨Z353,Z4073,(R (R Z7493 u83 83) u101 101),Z353⟩,⟨(R Z1356 u74 74),Z5064,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2184 u74 74),(R (R Z6054 u21 21) u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3205,(R (R Z6971 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z590,Z4323,(R (R Z7622 u83 83) u116 116),Z590⟩,⟨(R u32 Z1534 32),Z5211,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z6303 u21 21) u77 77) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3418,(R (R (R Z7112 u21 21) u85 85) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4683,Z7715,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1753,Z5381,Z1753,Z1753⟩,⟨(R u49 Z2501 49),(R (R Z6482 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3614,(R (R (R Z7223 u74 74) u83 83) u119 119),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7250 u74 74),(R u65 Z21 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z4746,Z7767,(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1840 u35 35),Z5440,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2744,(R Z6632 u116 116),Z2744,Z2744⟩⟩,⟨⟨Z276,Z3862,(R Z7400 u77 77),Z276⟩,⟨(R u32 Z1218 32),Z4930,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z5816,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R (R Z6857 u101 101) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z446 65),Z4123,(R Z7525 u116 116),(R u65 Z446 65)⟩,⟨(R (R Z1410 u83 83) u123 123),Z5100,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R Z2238 u123 123),(R Z6120 u83 83),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7017,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z640 u9 9),Z4459,(R (R Z7651 u21 21) u85 85),(R Z640 u9 9)⟩,⟨(R u32 Z1581 32),Z5254,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,(R (R Z6353 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3454,(R (R Z7148 u101 101) u119 119),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3719,(R (R Z7283 u74 74) u119 119),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1015,Z4777,(R (R Z7812 u101 101) u119 119),Z1015⟩,⟨Z1891,Z5526,Z1891,Z1891⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z6700 u119 119),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z298,Z3880,(R (R (R Z7431 u21 21) u77 77) u85 85),Z298⟩,⟨(R (R Z1280 u9 9) u57 57),Z4984,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2110,Z5879,Z2110,Z2110⟩,⟨(R Z3127 u57 57),(R Z6897 u119 119),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z522,Z4199,(R (R Z7562 u119 119) u123 123),Z522⟩,⟨(R u96 Z1451 96),Z5139,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3327,(R (R Z7051 u74 74) u123 123),Z3327,Z3327⟩⟩,⟨⟨(R Z721 u77 77),Z4547,(R (R (R Z7675 u21 21) u85 85) u116 116),(R Z721 u77 77)⟩,⟨(R u32 Z1640 32),Z5277,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2433 112),(R Z6432 u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3498,(R Z7178 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z182,Z3771,(R Z7312 u101 101),Z182⟩,⟨Z1134,Z4848,Z1134,Z1134⟩,⟨Z1962,Z5649,Z1962,Z1962⟩,⟨Z2864,(R (R Z6767 u21 21) u85 85),Z2864,Z2864⟩⟩,⟨⟨Z335,Z4033,(R (R Z7463 u77 77) u101 101),Z335⟩,⟨Z1324,Z5036,Z1324,Z1324⟩,⟨Z2156,(R Z6008 u116 116),Z2156,Z2156⟩,⟨Z3180,(R (R Z6933 u77 77) u83 83),Z3180,Z3180⟩⟩,⟨⟨Z560,Z4255,(R Z7590 u83 83),Z560⟩,⟨(R (R Z1516 u77 77) u85 85),Z5185,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2315,Z6238,Z2315,Z2315⟩,⟨Z3380,(R Z7093 u123 123),Z3380,Z3380⟩⟩,⟨⟨Z749,Z4635,(R Z7693 u119 119),Z749⟩,⟨(R u96 Z1657 96),Z5323,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3559,(R (R Z7201 u74 74) u77 77),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3829,(R Z7345 u101 101),(R u1 Z205 1)⟩,⟨Z1166,Z4908,Z1166,Z1166⟩,⟨(R Z1998 u35 35),Z5731,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2984,(R (R Z6814 u83 83) u119 119),Z2984,Z2984⟩⟩,⟨⟨Z359,Z4087,(R (R Z7499 u83 83) u123 123),Z359⟩,⟨Z1360,Z5068,Z1360,Z1360⟩,⟨(R Z2188 u74 74),Z6063,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3210,(R (R (R Z6976 u21 21) u85 85) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R Z612 u74 74),Z4355,(R (R Z7633 u21 21) u85 85),(R Z612 u74 74)⟩,⟨(R u96 Z1548 96),Z5223,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),(R Z6311 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3425,(R (R (R Z7116 u21 21) u85 85) u123 123),Z3425,Z3425⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4705,(R (R Z7728 u119 119) u123 123),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5406,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2647,(R (R (R Z6488 u21 21) u85 85) u123 123),Z2647,Z2647⟩,⟨Z3618,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3677,(R (R Z7255 u74 74) u123 123),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z960 u3 3) u51 51),Z4757,(R Z7800 u101 101),(R (R Z960 u3 3) u51 51)⟩,⟨(R u99 Z1846 99),Z5459,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2754,Z6652,Z2754,Z2754⟩⟩,⟨⟨Z283,Z3868,(R (R (R Z7415 u77 77) u83 83) u101 101),Z283⟩,⟨(R u96 Z1232 96),Z4936,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z5841,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3075,(R (R Z6861 u101 101) u123 123),Z3075,Z3075⟩⟩,⟨⟨Z471,Z4141,Z7530,Z471⟩,⟨(R u32 Z1420 32),Z5107,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z6126,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7027 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z676,Z4487,(R (R (R (R Z7663 u21 21) u85 85) u101 101) u119 119),Z676⟩,⟨(R u96 Z1601 96),Z5258,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),Z6362,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3460,(R Z7152 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3741,(R (R Z7290 u74 74) u123 123),Z160⟩,⟨(R (R Z1037 u83 83) u116 116),Z4785,(R (R Z7817 u101 101) u123 123),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1897,Z5543,Z1897,Z1897⟩,⟨Z2795,Z6724,Z2795,Z2795⟩⟩,⟨⟨Z308,Z3885,(R (R Z7436 u77 77) u101 101),Z308⟩,⟨(R (R Z1302 u81 81) u121 121),Z4996,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5960,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3141,(R (R Z6902 u74 74) u77 77),Z3141,Z3141⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4215,(R (R (R (R Z7570 u21 21) u83 83) u85 85) u101 101),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5145,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R (R Z6202 u74 74) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3335,(R Z7064 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z736,Z4567,(R (R Z7679 u21 21) u85 85),Z736⟩,⟨(R u96 Z1645 96),Z5293,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R (R Z6449 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3505,(R Z7187 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z186,Z3794,(R (R Z7326 u83 83) u116 116),Z186⟩,⟨Z1140,Z4862,Z1140,Z1140⟩,⟨Z1968,Z5671,Z1968,Z1968⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R Z6787 u77 77) u116 116),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z342,Z4049,(R (R Z7467 u77 77) u101 101),Z342⟩,⟨Z1333,Z5053,Z1333,Z1333⟩,⟨Z2164,Z6031,Z2164,Z2164⟩,⟨Z3189,(R Z6943 u77 77),Z3189,Z3189⟩⟩,⟨⟨Z564,Z4283,(R (R (R Z7606 u83 83) u101 101) u116 116),Z564⟩,⟨(R u32 Z1520 32),Z5192,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,Z6254,Z2333,Z2333⟩,⟨Z3394,(R Z7097 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R Z771 u77 77),Z4649,(R Z7707 u101 101),(R Z771 u77 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5336,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2480 112),(R (R (R Z6472 u21 21) u85 85) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3566,(R (R Z7207 u74 74) u101 101),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z3843,(R Z7356 u116 116),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4912,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2030,Z5745,Z2030,Z2030⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6819 u21 21) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z378,Z4099,(R (R (R Z7504 u21 21) u85 85) u101 101),Z378⟩,⟨Z1374,Z5072,Z1374,Z1374⟩,⟨Z2205,Z6076,Z2205,Z2205⟩,⟨Z3225,(R Z6984 u101 101),Z3225,Z3225⟩⟩,⟨⟨(R Z617 u74 74),Z4391,(R (R Z7638 u21 21) u85 85),(R Z617 u74 74)⟩,⟨(R u96 Z1558 96),Z5229,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R Z6322 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,Z7121,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4719,(R Z7743 u101 101),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u115 (R u99 Z1797 99) 115),Z5418,(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6528 u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3633,(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3701,(R (R (R Z7268 u74 74) u101 101) u119 119),(R u65 Z67 65)⟩,⟨Z991,Z4763,(R (R (R Z7804 u101 101) u116 116) u119 119),Z991⟩,⟨Z1857,Z5491,Z1857,Z1857⟩,⟨(R Z2759 u50 50),(R (R Z6666 u116 116) u123 123),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z289,Z3872,(R (R (R Z7421 u77 77) u83 83) u123 123),Z289⟩,⟨(R u96 Z1241 96),Z4953,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z5859,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3100 u116 116) u123 123),(R Z6871 u116 116),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4159,(R (R Z7542 u101 101) u119 119),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1430 32),Z5116,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),(R Z6156 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3319,(R Z7042 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z680,Z4501,(R (R (R Z7667 u21 21) u85 85) u116 116),Z680⟩,⟨(R u96 Z1605 96),Z5263,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3465,(R (R Z7159 u116 116) u119 119),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3760,(R Z7296 u77 77),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1041 u116 116),Z4805,(R (R (R Z7838 u116 116) u119 119) u123 123),(R Z1041 u116 116)⟩,⟨Z1934,Z5566,Z1934,Z1934⟩,⟨Z2802,(R (R Z6749 u74 74) u77 77),Z2802,Z2802⟩⟩,⟨⟨(R Z322 u3 3),Z3979,(R (R Z7442 u77 77) u123 123),(R Z322 u3 3)⟩,⟨Z1307,Z5001,Z1307,Z1307⟩,⟨(R (R Z2135 u97 97) u121 121),Z5966,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R Z3155 u117 117),(R Z6910 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z542,Z4231,(R (R (R (R Z7574 u21 21) u83 83) u85 85) u119 119),Z542⟩,⟨(R Z1488 u21 21),Z5164,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2304,(R (R Z6212 u74 74) u116 116),Z2304,Z2304⟩,⟨Z3351,(R (R Z7080 u77 77) u123 123),Z3351,Z3351⟩⟩,⟨⟨Z740,Z4583,(R (R (R Z7684 u21 21) u85 85) u119 119),Z740⟩,⟨(R u96 Z1649 96),Z5303,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),(R (R Z6454 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3515,(R (R Z7192 u74 74) u77 77),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z190,Z3813,(R (R (R Z7335 u21 21) u85 85) u101 101),Z190⟩,⟨(R Z1144 u85 85),Z4868,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z1973 u101 101),Z5694,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2946,Z6796,Z2946,Z2946⟩⟩,⟨⟨Z349,Z4059,(R Z7487 u77 77),Z349⟩,⟨Z1348,Z5060,Z1348,Z1348⟩,⟨Z2170,Z6046,Z2170,Z2170⟩,⟨Z3193,(R Z6951 u101 101),Z3193,Z3193⟩⟩,⟨⟨Z569,Z4303,(R (R (R Z7610 u83 83) u101 101) u123 123),Z569⟩,⟨(R u32 Z1530 32),Z5203,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6294 u77 77),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3412,(R (R Z7107 u21 21) u85 85),Z3412,Z3412⟩⟩,⟨⟨Z775,Z4671,(R Z7711 u101 101),Z775⟩,⟨(R (R Z1736 u2 2) u50 50),Z5363,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2484 112),(R (R (R Z6477 u21 21) u85 85) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3591,(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z261,Z3852,(R (R Z7373 u101 101) u119 119),Z261⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4920,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2039 48),Z5752,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2998 u114 114),(R (R (R Z6825 u21 21) u85 85) u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z385,Z4107,(R (R (R Z7508 u21 21) u85 85) u119 119),Z385⟩,⟨Z1380,Z5083,Z1380,Z1380⟩,⟨(R Z2214 u35 35),(R Z6088 u119 119),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3236,Z6994,Z3236,Z3236⟩⟩,⟨⟨Z626,Z4411,(R (R Z7642 u21 21) u85 85),Z626⟩,⟨Z1572,Z5235,Z1572,Z1572⟩,⟨(R u112 Z2377 112),(R Z6332 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3439,(R Z7129 u101 101),Z3439,Z3439⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4733,(R Z7747 u101 101),(R (R Z907 u2 2) u50 50)⟩,⟨(R u115 (R u99 Z1808 99) 115),Z5432,(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨(R u49 Z2687 49),(R Z6564 u123 123),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3641,(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3665,(R (R Z7244 u74 74) u119 119),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R Z930 u81 81),Z4743,(R Z7758 u116 116),(R Z930 u81 81)⟩,⟨Z1832,Z5437,Z1832,Z1832⟩,⟨Z2737,(R (R Z6622 u101 101) u123 123),Z2737,Z2737⟩⟩,⟨⟨(R Z269 u2 2),Z3859,(R (R Z7393 u119 119) u123 123),(R Z269 u2 2)⟩,⟨(R u32 Z1210 32),Z4926,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z5810,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6840 u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z403,Z4117,(R Z7518 u119 119),Z403⟩,⟨(R Z1407 u83 83),Z5095,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2228,(R Z6110 u77 77),Z2228,Z2228⟩,⟨Z3264,(R Z7013 u101 101),Z3264,Z3264⟩⟩,⟨⟨Z634,Z4449,(R (R (R Z7648 u21 21) u85 85) u119 119),Z634⟩,⟨(R u32 Z1577 32),Z5247,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),(R (R Z6344 u77 77) u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3447,Z7136,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3710,(R Z7275 u74 74),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1008,Z4773,(R Z7809 u101 101),Z1008⟩,⟨Z1880,Z5506,Z1880,Z1880⟩,⟨(R (R Z2781 u114 114) u117 117),Z6686,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z295,Z3877,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z295⟩,⟨Z1254,Z4973,Z1254,Z1254⟩,⟨(R (R Z2107 u9 9) u57 57),Z5870,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3109,(R Z6893 u101 101),Z3109,Z3109⟩⟩,⟨⟨Z512,Z4177,(R Z7550 u123 123),Z512⟩,⟨(R u96 Z1445 96),Z5133,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R (R Z6184 u74 74) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3324,(R Z7048 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4539,(R (R Z7672 u21 21) u85 85),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1632 32),Z5269,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2430 112),(R (R Z6425 u83 83) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3493,(R (R Z7173 u74 74) u77 77),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z177,Z3765,(R Z7304 u77 77),Z177⟩,⟨(R Z1119 u21 21),Z4821,(R (R Z7851 u119 119) u123 123),(R Z1119 u21 21)⟩,⟨Z1946,Z5597,Z1946,Z1946⟩,⟨Z2840,(R (R Z6756 u74 74) u101 101),Z2840,Z2840⟩⟩,⟨⟨Z330,Z4011,(R Z7452 u77 77),Z330⟩,⟨Z1316,Z5019,Z1316,Z1316⟩,⟨Z2151,Z5990,Z2151,Z2151⟩,⟨Z3175,(R Z6924 u101 101),Z3175,Z3175⟩⟩,⟨⟨Z551,Z4247,(R Z7581 u83 83),Z551⟩,⟨(R (R Z1513 u77 77) u85 85),Z5182,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2312,(R (R Z6226 u74 74) u123 123),Z2312,Z2312⟩,⟨Z3372,(R Z7087 u101 101),Z3372,Z3372⟩⟩,⟨⟨Z746,Z4623,Z7690,Z746⟩,⟨(R u96 Z1654 96),Z5311,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z6463 u21 21) u85 85) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3540,(R (R (R Z7198 u74 74) u77 77) u119 119),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3824,(R (R Z7340 u21 21) u85 85),(R u1 Z195 1)⟩,⟨Z1154,Z4903,Z1154,Z1154⟩,⟨Z1991,Z5707,Z1991,Z1991⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6808 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z4075,(R Z7494 u83 83),Z354⟩,⟨(R Z1357 u74 74),Z5065,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2185 u74 74),(R (R Z6056 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3206,(R (R Z6972 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z591,Z4335,(R (R Z7623 u83 83) u119 119),Z591⟩,⟨(R u32 Z1535 32),Z5214,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z6304 u21 21) u77 77) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3420,(R (R Z7113 u21 21) u85 85),Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4687,Z7717,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1756,Z5386,Z1756,Z1756⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6484 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3615,(R (R Z7224 u74 74) u83 83),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R (R Z7251 u74 74) u116 116),(R u65 Z24 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z4751,(R (R Z7797 u101 101) u116 116),(R (R Z934 u81 81) u114 114)⟩,⟨(R Z1843 u35 35),Z5441,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2748,Z6643,Z2748,Z2748⟩⟩,⟨⟨Z277,Z3863,(R (R Z7405 u77 77) u116 116),Z277⟩,⟨(R u32 Z1219 32),Z4932,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z5831,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,(R Z6858 u101 101),Z3054,Z3054⟩⟩,⟨⟨(R u65 Z447 65),Z4127,(R Z7527 u119 119),(R u65 Z447 65)⟩,⟨(R (R Z1411 u83 83) u123 123),Z5101,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2242,(R (R Z6121 u21 21) u85 85),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7019,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z643 u9 9),Z4467,(R (R (R Z7660 u21 21) u85 85) u101 101),(R Z643 u9 9)⟩,⟨(R u32 Z1582 32),Z5255,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3455,(R Z7149 u101 101),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R (R Z7285 u74 74) u123 123),Z141⟩,⟨Z1027,Z4779,(R (R (R Z7813 u101 101) u119 119) u123 123),Z1027⟩,⟨Z1893,Z5531,Z1893,Z1893⟩,⟨(R Z2786 u114 114),(R Z6712 u123 123),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z299,Z3881,(R (R (R (R Z7432 u21 21) u77 77) u85 85) u123 123),Z299⟩,⟨Z1281,Z4985,Z1281,Z1281⟩,⟨Z2113,(R (R Z5907 u21 21) u85 85),Z2113,Z2113⟩,⟨(R Z3130 u57 57),Z6898,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z531,Z4205,(R Z7563 u119 119),Z531⟩,⟨(R u96 Z1452 96),Z5141,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R Z6194 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3328,(R Z7053 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R Z723 u74 74),Z4555,(R (R (R (R Z7676 u21 21) u85 85) u116 116) u123 123),(R Z723 u74 74)⟩,⟨(R u32 Z1642 32),Z5280,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),(R (R Z6434 u83 83) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3500,(R (R Z7180 u74 74) u101 101),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z183,Z3773,(R Z7318 u123 123),Z183⟩,⟨Z1137,Z4854,Z1137,Z1137⟩,⟨Z1963,Z5652,Z1963,Z1963⟩,⟨Z2865,(R Z6771 u101 101),Z2865,Z2865⟩⟩,⟨⟨Z336,Z4037,(R (R (R Z7464 u77 77) u101 101) u119 119),Z336⟩,⟨Z1325,Z5043,Z1325,Z1325⟩,⟨Z2158,Z6012,Z2158,Z2158⟩,⟨Z3181,(R (R (R Z6934 u21 21) u77 77) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z561,Z4259,(R (R Z7591 u83 83) u116 116),Z561⟩,⟨(R (R Z1517 u77 77) u85 85),Z5186,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2318,(R (R Z6245 u21 21) u85 85),Z2318,Z2318⟩,⟨Z3384,Z7094,Z3384,Z3384⟩⟩,⟨⟨Z767,Z4639,Z7694,Z767⟩,⟨(R u96 Z1658 96),Z5328,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),(R (R Z6467 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3560,(R (R Z7202 u74 74) u83 83),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3830,(R Z7347 u116 116),(R u1 Z207 1)⟩,⟨Z1167,Z4909,Z1167,Z1167⟩,⟨(R u99 Z2010 99),Z5733,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2985,(R Z6815 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z366,Z4091,(R Z7500 u83 83),Z366⟩,⟨Z1368,Z5069,Z1368,Z1368⟩,⟨Z2189,Z6064,Z2189,Z2189⟩,⟨Z3211,(R (R (R Z6978 u21 21) u85 85) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R Z613 u74 74),Z4359,(R (R (R Z7635 u21 21) u85 85) u101 101),(R Z613 u74 74)⟩,⟨(R u96 Z1549 96),Z5224,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R (R Z6317 u77 77) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3427,(R (R Z7117 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4711,(R Z7729 u119 119),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5413,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2648,(R (R Z6490 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3619,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3684,(R (R Z7265 u74 74) u101 101),(R u65 Z62 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z4758,(R (R Z7801 u101 101) u123 123),(R (R Z962 u3 3) u51 51)⟩,⟨(R u99 Z1848 99),Z5463,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2755 u50 50),(R Z6656 u116 116),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z286,Z3869,(R (R (R Z7417 u77 77) u83 83) u116 116),Z286⟩,⟨(R u96 Z1235 96),Z4938,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z5842,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3077,(R Z6862 u101 101),Z3077,Z3077⟩⟩,⟨⟨Z472,Z4149,(R Z7539 u101 101),Z472⟩,⟨(R u32 Z1424 32),Z5109,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),(R Z6146 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7032 u119 119) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z677,Z4491,(R (R (R Z7664 u21 21) u85 85) u101 101),Z677⟩,⟨(R u96 Z1602 96),Z5259,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),(R Z6378 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3462,Z7153,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3756,(R (R Z7292 u74 74) u123 123),Z161⟩,⟨(R (R Z1038 u83 83) u116 116),Z4794,(R (R Z7821 u116 116) u123 123),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1924,Z5561,Z1924,Z1924⟩,⟨Z2796,(R Z6725 u116 116),Z2796,Z2796⟩⟩,⟨⟨Z309,Z3886,(R Z7437 u77 77),Z309⟩,⟨(R (R Z1304 u81 81) u121 121),Z4998,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R Z2131 u97 97),(R Z5962 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3147,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4219,(R (R (R Z7571 u21 21) u83 83) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨Z1466,Z5146,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R Z6205 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3337,Z7065,Z3337,Z3337⟩⟩,⟨⟨Z737,Z4575,(R (R (R Z7680 u21 21) u85 85) u123 123),Z737⟩,⟨(R u96 Z1646 96),Z5297,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),(R (R Z6450 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3506,(R (R (R Z7189 u74 74) u77 77) u83 83),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z187,Z3799,(R Z7329 u83 83),Z187⟩,⟨Z1141,Z4863,Z1141,Z1141⟩,⟨Z1969,Z5679,Z1969,Z1969⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z6790 u77 77),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z346,Z4051,(R (R Z7468 u77 77) u116 116),Z346⟩,⟨Z1335,Z5056,Z1335,Z1335⟩,⟨Z2165,(R Z6036 u74 74),Z2165,Z2165⟩,⟨Z3190,(R Z6945 u77 77),Z3190,Z3190⟩⟩,⟨⟨Z565,Z4297,(R (R Z7607 u83 83) u101 101),Z565⟩,⟨(R u32 Z1521 32),Z5196,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2342 u101 101),(R Z6262 u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3395,(R (R Z7099 u83 83) u101 101),Z3395,Z3395⟩⟩,⟨⟨(R Z772 u77 77),Z4659,(R (R Z7708 u101 101) u119 119),(R Z772 u77 77)⟩,⟨Z1712,Z5342,Z1712,Z1712⟩,⟨(R u112 Z2481 112),(R (R Z6473 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3572,(R Z7208 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z247,Z3847,(R Z7370 u101 101),Z247⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4915,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2032 48),Z5746,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R (R Z6821 u21 21) u85 85) u101 101),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z379,Z4101,(R (R Z7505 u21 21) u85 85),Z379⟩,⟨Z1375,Z5077,Z1375,Z1375⟩,⟨Z2208,(R Z6080 u116 116),Z2208,Z2208⟩,⟨Z3226,Z6985,Z3226,Z3226⟩⟩,⟨⟨Z620,Z4395,(R (R (R Z7639 u21 21) u85 85) u119 119),Z620⟩,⟨(R u96 Z1559 96),Z5230,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R Z6324 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R Z7122 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z883,Z4721,(R (R Z7744 u101 101) u119 119),Z883⟩,⟨(R u99 Z1798 99),Z5422,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6538 u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3635,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3703,(R (R Z7269 u74 74) u101 101),(R u65 Z68 65)⟩,⟨Z992,Z4767,(R (R Z7805 u101 101) u116 116),Z992⟩,⟨Z1859,Z5492,Z1859,Z1859⟩,⟨Z2774,(R Z6670 u116 116),Z2774,Z2774⟩⟩,⟨⟨Z290,Z3873,(R (R (R Z7423 u21 21) u77 77) u85 85),Z290⟩,⟨(R u96 Z1242 96),Z4959,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,Z5862,Z2079,Z2079⟩,⟨(R Z3101 u123 123),(R (R Z6872 u116 116) u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4163,(R Z7543 u101 101),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z5122,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z6158,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3320,(R Z7043 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z692,Z4503,(R (R Z7668 u21 21) u85 85),Z692⟩,⟨(R u96 Z1606 96),Z5264,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z6403 u21 21) u83 83) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3467,(R (R Z7161 u116 116) u123 123),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3761,(R (R Z7299 u77 77) u101 101),(R (R Z165 u2 2) u3 3)⟩,⟨Z1095,Z4812,(R (R Z7839 u116 116) u119 119),Z1095⟩,⟨Z1936,Z5580,Z1936,Z1936⟩,⟨Z2807,(R Z6750 u74 74),Z2807,Z2807⟩⟩,⟨⟨(R Z323 u3 3),Z3983,(R (R Z7447 u77 77) u116 116),(R Z323 u3 3)⟩,⟨Z1309,Z5002,Z1309,Z1309⟩,⟨Z2136,(R Z5970 u77 77),Z2136,Z2136⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z6911 u74 74) u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z544,Z4235,(R (R (R Z7575 u21 21) u83 83) u85 85),Z544⟩,⟨Z1489,Z5167,Z1489,Z1489⟩,⟨Z2305,(R Z6216 u74 74),Z2305,Z2305⟩,⟨Z3352,(R Z7082 u83 83),Z3352,Z3352⟩⟩,⟨⟨Z741,Z4587,(R (R (R Z7685 u21 21) u85 85) u123 123),Z741⟩,⟨(R u96 Z1650 96),Z5304,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),(R (R Z6455 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3528,(R (R (R Z7194 u74 74) u77 77) u101 101),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z191,Z3816,(R (R Z7336 u21 21) u85 85),Z191⟩,⟨(R Z1145 u85 85),Z4875,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1974 u101 101),Z5695,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2958,(R Z6798 u101 101),Z2958,Z2958⟩⟩,⟨⟨Z350,Z4063,(R (R Z7488 u77 77) u123 123),Z350⟩,⟨Z1351,Z5061,Z1351,Z1351⟩,⟨Z2176,Z6048,Z2176,Z2176⟩,⟨Z3201,Z6954,Z3201,Z3201⟩⟩,⟨⟨Z579,Z4307,(R (R Z7611 u83 83) u101 101),Z579⟩,⟨(R u32 Z1531 32),Z5207,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z6300 u77 77) u83 83),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3413,(R (R Z7108 u21 21) u85 85),Z3413,Z3413⟩⟩,⟨⟨Z777,Z4675,(R Z7712 u116 116),Z777⟩,⟨(R (R Z1737 u2 2) u50 50),Z5368,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2485 112),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3593,(R (R Z7217 u74 74) u83 83),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z262,Z3854,(R Z7374 u101 101),Z262⟩,⟨Z1201,Z4921,Z1201,Z1201⟩,⟨(R u48 Z2041 48),Z5760,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3005,(R (R Z6826 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z386,Z4109,(R (R Z7509 u21 21) u85 85),Z386⟩,⟨Z1381,Z5087,Z1381,Z1381⟩,⟨(R u99 Z2217 99),Z6092,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R (R Z3258 u119 119) u123 123),Z6996,(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z627,Z4415,(R (R (R Z7644 u21 21) u85 85) u101 101),Z627⟩,⟨(R u32 Z1573 32),Z5236,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R (R Z6334 u77 77) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3441,(R Z7131 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4734,Z7749,(R (R Z908 u2 2) u50 50)⟩,⟨(R u115 (R u99 Z1811 99) 115),Z5433,(R u115 (R u99 Z1811 99) 115),(R u115 (R u99 Z1811 99) 115)⟩,⟨(R u49 Z2692 49),(R Z6602 u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3654,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R Z7247 u74 74),(R u65 Z19 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z4744,(R (R Z7764 u119 119) u123 123),(R (R Z931 u81 81) u114 114)⟩,⟨Z1834,Z5438,Z1834,Z1834⟩,⟨Z2742,(R (R Z6623 u101 101) u123 123),Z2742,Z2742⟩⟩,⟨⟨(R Z270 u2 2),Z3860,(R Z7394 u119 119),(R Z270 u2 2)⟩,⟨(R u32 Z1215 32),Z4927,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z5813,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6842 u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z404,Z4119,(R Z7520 u123 123),Z404⟩,⟨(R (R Z1408 u83 83) u123 123),Z5096,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R u99 Z2230 99),Z6114,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7014 u101 101) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z638,Z4455,(R (R Z7649 u21 21) u85 85),Z638⟩,⟨(R u32 Z1578 32),Z5248,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R Z6348 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R Z7145 u101 101),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R (R (R Z7279 u74 74) u116 116) u119 119),(R u65 Z125 65)⟩,⟨Z1009,Z4774,(R (R Z7810 u101 101) u123 123),Z1009⟩,⟨Z1881,Z5508,Z1881,Z1881⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6694 u119 119) u123 123),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z296,Z3878,(R (R (R Z7429 u21 21) u77 77) u85 85),Z296⟩,⟨(R (R Z1278 u9 9) u57 57),Z4979,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5871,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3115,Z6894,Z3115,Z3115⟩⟩,⟨⟨Z518,Z4179,Z7551,Z518⟩,⟨(R u96 Z1446 96),Z5137,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3325,(R (R Z7049 u74 74) u119 119),Z3325,Z3325⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4541,(R (R (R Z7673 u21 21) u85 85) u116 116),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1633 32),Z5271,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2431 112),(R (R Z6427 u83 83) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3495,(R (R Z7175 u74 74) u83 83),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z178,Z3767,(R (R Z7305 u77 77) u123 123),Z178⟩,⟨Z1121,Z4822,Z1121,Z1121⟩,⟨Z1948,Z5603,Z1948,Z1948⟩,⟨Z2841,(R (R Z6758 u74 74) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z332,Z4019,(R (R Z7461 u77 77) u101 101),Z332⟩,⟨Z1317,Z5020,Z1317,Z1317⟩,⟨Z2154,Z6004,Z2154,Z2154⟩,⟨Z3176,(R Z6926 u116 116),Z3176,Z3176⟩⟩,⟨⟨Z557,Z4249,(R (R Z7584 u83 83) u119 119),Z557⟩,⟨(R Z1514 u85 85),Z5183,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2313,(R (R Z6228 u74 74) u123 123),Z2313,Z2313⟩,⟨Z3375,Z7090,Z3375,Z3375⟩⟩,⟨⟨Z747,Z4627,(R Z7691 u116 116),Z747⟩,⟨(R u96 Z1655 96),Z5312,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z6464 u21 21) u85 85) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3553,(R (R Z7199 u74 74) u77 77),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3827,(R (R (R Z7341 u21 21) u85 85) u123 123),(R u1 Z199 1)⟩,⟨Z1155,Z4904,Z1155,Z1155⟩,⟨Z1993,Z5720,Z1993,Z1993⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6810 u83 83) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z356,Z4081,(R (R Z7497 u83 83) u119 119),Z356⟩,⟨(R Z1358 u74 74),Z5066,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2186 u74 74),Z6060,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3207,(R (R (R Z6974 u21 21) u85 85) u101 101),Z3207,Z3207⟩⟩,⟨⟨Z599,Z4343,(R (R Z7627 u83 83) u119 119),Z599⟩,⟨(R u96 Z1546 96),Z5217,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),(R Z6306 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3422,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3422,Z3422⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4691,(R (R Z7719 u116 116) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5389,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2645,(R (R (R Z6485 u21 21) u85 85) u123 123),Z2645,Z2645⟩,⟨Z3616,(R (R (R Z7225 u74 74) u83 83) u123 123),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R Z7252 u74 74),(R u65 Z25 65)⟩,⟨Z941,Z4752,(R Z7798 u101 101),Z941⟩,⟨Z1844,Z5442,Z1844,Z1844⟩,⟨Z2749,Z6644,Z2749,Z2749⟩⟩,⟨⟨Z281,Z3864,(R (R (R (R Z7411 u21 21) u77 77) u83 83) u85 85),Z281⟩,⟨(R u32 Z1221 32),Z4933,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z5834,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3067,(R (R Z6859 u101 101) u119 119),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z452 65),Z4131,Z7528,(R u65 Z452 65)⟩,⟨(R (R Z1412 u83 83) u123 123),Z5104,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R u48 Z2243 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7020 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z644 u9 9),Z4475,(R (R (R (R Z7661 u21 21) u85 85) u101 101) u116 116),(R Z644 u9 9)⟩,⟨(R u96 Z1599 96),Z5256,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R (R Z6355 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3456,(R (R Z7150 u101 101) u123 123),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3735,(R (R (R Z7288 u74 74) u119 119) u123 123),Z158⟩,⟨Z1029,Z4783,(R (R Z7815 u101 101) u123 123),Z1029⟩,⟨Z1894,Z5537,Z1894,Z1894⟩,⟨Z2789,(R (R Z6719 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨Z300,Z3882,(R (R (R Z7433 u21 21) u77 77) u85 85),Z300⟩,⟨Z1283,Z4992,Z1283,Z1283⟩,⟨Z2116,Z5934,Z2116,Z2116⟩,⟨(R Z3131 u57 57),(R Z6899 u123 123),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4207,(R (R (R Z7567 u21 21) u83 83) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5143,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R Z6196 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3331,(R Z7060 u101 101),Z3331,Z3331⟩⟩,⟨⟨Z724,Z4561,(R (R (R Z7677 u21 21) u85 85) u116 116),Z724⟩,⟨(R u96 Z1643 96),Z5284,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R (R Z6436 u83 83) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3501,(R (R Z7184 u74 74) u119 119),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z184,Z3774,(R (R (R Z7320 u21 21) u83 83) u85 85),Z184⟩,⟨Z1138,Z4860,Z1138,Z1138⟩,⟨Z1966,Z5658,Z1966,Z1966⟩,⟨Z2866,(R (R (R Z6781 u21 21) u77 77) u85 85),Z2866,Z2866⟩⟩,⟨⟨Z340,Z4039,(R (R Z7465 u77 77) u101 101),Z340⟩,⟨Z1327,Z5045,Z1327,Z1327⟩,⟨Z2159,Z6020,Z2159,Z2159⟩,⟨Z3182,(R Z6936 u77 77),Z3182,Z3182⟩⟩,⟨⟨Z562,Z4275,(R (R Z7593 u83 83) u119 119),Z562⟩,⟨(R (R Z1518 u77 77) u85 85),Z5189,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2319,(R (R Z6246 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3385,(R (R (R Z7095 u21 21) u83 83) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z768,Z4643,(R Z7705 u101 101),Z768⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5330,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2478 112),(R (R (R Z6469 u21 21) u85 85) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3561,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3831,(R Z7349 u119 119),(R u1 Z212 1)⟩,⟨(R Z1172 u21 21),Z4910,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u99 Z2021 99),Z5743,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2988,(R Z6817 u83 83),Z2988,Z2988⟩⟩,⟨⟨Z375,Z4095,(R (R Z7501 u21 21) u85 85),Z375⟩,⟨Z1369,Z5070,Z1369,Z1369⟩,⟨Z2192,(R Z6070 u101 101),Z2192,Z2192⟩,⟨Z3222,(R (R (R Z6980 u21 21) u85 85) u123 123),Z3222,Z3222⟩⟩,⟨⟨(R Z614 u74 74),Z4371,(R (R Z7636 u21 21) u85 85),(R Z614 u74 74)⟩,⟨(R u96 Z1556 96),Z5225,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R (R Z6319 u77 77) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3428,Z7118,Z3428,Z3428⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4715,(R Z7741 u101 101),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5414,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6492 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3620,(R (R (R (R Z7230 u21 21) u74 74) u85 85) u101 101),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3697,(R (R (R Z7266 u74 74) u101 101) u116 116),(R u65 Z64 65)⟩,⟨Z989,Z4760,(R Z7802 u101 101),Z989⟩,⟨(R u99 Z1851 99),Z5480,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2756 u50 50),(R (R Z6658 u116 116) u119 119),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z287,Z3870,(R (R Z7418 u77 77) u83 83),Z287⟩,⟨(R u96 Z1236 96),Z4940,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z5849,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3078,(R Z6863 u116 116),Z3078,Z3078⟩⟩,⟨⟨Z475,Z4151,(R (R Z7540 u101 101) u116 116),Z475⟩,⟨(R u32 Z1425 32),Z5110,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R Z6148 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3317,(R Z7037 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z678,Z4493,(R (R (R (R Z7665 u21 21) u85 85) u101 101) u123 123),Z678⟩,⟨(R u96 Z1603 96),Z5260,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),(R Z6380 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3463,(R Z7154 u119 119),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3758,(R (R Z7294 u77 77) u83 83),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1039 u83 83) u116 116),Z4799,(R (R Z7828 u119 119) u123 123),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1930,Z5562,Z1930,Z1930⟩,⟨Z2797,Z6728,Z2797,Z2797⟩⟩,⟨⟨Z310,Z3973,(R (R Z7438 u77 77) u116 116),Z310⟩,⟨(R (R Z1305 u81 81) u121 121),Z4999,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z5963 u74 74),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z6907 u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z539,Z4223,(R (R (R (R Z7572 u21 21) u83 83) u85 85) u116 116),Z539⟩,⟨Z1478,Z5147,Z1478,Z1478⟩,⟨Z2295,(R Z6208 u74 74),Z2295,Z2295⟩,⟨Z3339,(R (R (R Z7070 u21 21) u77 77) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z738,Z4577,(R (R (R Z7682 u21 21) u85 85) u119 119),Z738⟩,⟨(R u96 Z1647 96),Z5299,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R (R Z6452 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3510,(R (R (R (R Z7190 u21 21) u74 74) u77 77) u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z188,Z3800,(R (R Z7332 u21 21) u85 85),Z188⟩,⟨(R Z1142 u85 85),Z4865,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1971 u101 101),Z5686,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z6793 u83 83),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z347,Z4055,(R (R (R Z7484 u77 77) u119 119) u123 123),Z347⟩,⟨Z1338,Z5058,Z1338,Z1338⟩,⟨Z2167,Z6040,Z2167,Z2167⟩,⟨Z3191,(R (R Z6947 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z567,Z4299,(R (R (R Z7608 u83 83) u101 101) u119 119),Z567⟩,⟨(R u32 Z1522 32),Z5198,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z6270 u116 116),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3397,(R Z7102 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R Z773 u77 77),Z4661,(R Z7709 u101 101),(R Z773 u77 77)⟩,⟨Z1723,Z5357,Z1723,Z1723⟩,⟨(R u112 Z2482 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3579,(R Z7212 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z249,Z3848,(R (R Z7371 u101 101) u116 116),Z249⟩,⟨(R (R Z1198 u85 85) u119 119),Z4916,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2035 48),Z5749,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6822 u21 21) u85 85),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z380,Z4103,(R (R (R Z7506 u21 21) u85 85) u116 116),Z380⟩,⟨Z1376,Z5078,Z1376,Z1376⟩,⟨(R Z2211 u35 35),Z6084,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3234,(R Z6988 u119 119),Z3234,Z3234⟩⟩,⟨⟨Z621,Z4399,(R (R Z7640 u21 21) u85 85),Z621⟩,⟨(R u96 Z1560 96),Z5231,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R (R Z6326 u77 77) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3436,(R Z7124 u119 119),Z3436,Z3436⟩⟩,⟨⟨Z894,Z4723,(R Z7745 u101 101),Z894⟩,⟨(R u115 (R u99 Z1799 99) 115),Z5423,(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R u49 Z2682 49),(R Z6548 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3637,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3704,(R (R (R Z7270 u74 74) u101 101) u123 123),(R u65 Z71 65)⟩,⟨Z993,Z4768,(R (R (R Z7806 u101 101) u116 116) u123 123),Z993⟩,⟨(R Z1870 u116 116),Z5497,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2775,(R Z6676 u119 119),Z2775,Z2775⟩⟩,⟨⟨Z292,Z3874,(R (R (R Z7424 u21 21) u77 77) u85 85),Z292⟩,⟨(R u96 Z1244 96),Z4960,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z6884 u74 74),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨(R Z482 u9 9),Z4165,(R (R Z7544 u101 101) u123 123),(R Z482 u9 9)⟩,⟨(R u32 Z1432 32),Z5126,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),Z6160,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3321,(R (R Z7045 u74 74) u101 101),Z3321,Z3321⟩⟩,⟨⟨Z694,Z4507,(R (R (R Z7669 u21 21) u85 85) u119 119),Z694⟩,⟨(R u96 Z1607 96),Z5265,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3488,(R Z7167 u119 119),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3762,(R Z7300 u77 77),(R Z166 u3 3)⟩,⟨Z1112,Z4816,(R (R Z7840 u116 116) u123 123),Z1112⟩,⟨Z1941,Z5583,Z1941,Z1941⟩,⟨(R Z2808 u51 51),(R (R Z6751 u74 74) u83 83),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R Z325 u3 3),Z3987,(R (R Z7449 u77 77) u119 119),(R Z325 u3 3)⟩,⟨Z1310,Z5007,Z1310,Z1310⟩,⟨Z2144,Z5974,Z2144,Z2144⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z6913 u74 74) u119 119),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z545,Z4239,(R (R (R (R Z7576 u21 21) u83 83) u85 85) u123 123),Z545⟩,⟨(R Z1490 u21 21),Z5171,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2306,(R (R Z6218 u74 74) u119 119),Z2306,Z2306⟩,⟨Z3355,(R (R Z7083 u21 21) u85 85),Z3355,Z3355⟩⟩,⟨⟨Z742,Z4603,(R (R Z7686 u21 21) u85 85),Z742⟩,⟨(R u96 Z1651 96),Z5305,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2463 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3533,(R (R Z7195 u74 74) u77 77),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z192,Z3820,(R (R (R Z7337 u21 21) u85 85) u116 116),Z192⟩,⟨(R Z1146 u85 85),Z4878,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z1975 u101 101),Z5697,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2959,Z6799,Z2959,Z2959⟩⟩,⟨⟨Z351,Z4067,(R (R (R Z7489 u21 21) u83 83) u85 85),Z351⟩,⟨(R Z1354 u74 74),Z5062,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2179,(R Z6052 u83 83),Z2179,Z2179⟩,⟨Z3202,(R (R (R Z6959 u21 21) u83 83) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z587,Z4311,(R (R Z7614 u83 83) u119 119),Z587⟩,⟨(R u32 Z1532 32),Z5208,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R (R Z6301 u21 21) u77 77) u85 85),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3415,(R (R (R Z7110 u21 21) u85 85) u101 101),Z3415,Z3415⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4679,Z7713,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z5372,Z1749,Z1749⟩,⟨(R u112 Z2487 112),(R (R (R Z6480 u21 21) u85 85) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3596,(R (R (R Z7219 u74 74) u83 83) u101 101),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z263,Z3855,(R (R Z7375 u101 101) u123 123),Z263⟩,⟨(R u32 Z1203 32),Z4922,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z5777,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3006,(R (R (R Z6827 u21 21) u85 85) u123 123),Z3006,Z3006⟩⟩,⟨⟨Z392,Z4111,(R (R (R Z7510 u21 21) u85 85) u123 123),Z392⟩,⟨Z1385,Z5089,Z1385,Z1385⟩,⟨Z2219,(R Z6102 u74 74),Z2219,Z2219⟩,⟨(R (R Z3259 u119 119) u123 123),(R Z7009 u101 101),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨Z628,Z4419,(R (R Z7645 u21 21) u85 85),Z628⟩,⟨(R u32 Z1574 32),Z5240,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R (R Z6336 u77 77) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3443,(R Z7133 u119 119),Z3443,Z3443⟩⟩,⟨⟨Z920,Z4735,(R Z7752 u123 123),Z920⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5434,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u49 Z2693 49),(R (R Z6608 u101 101) u116 116),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3656,(R (R Z7240 u74 74) u101 101),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33308 ok33308)
