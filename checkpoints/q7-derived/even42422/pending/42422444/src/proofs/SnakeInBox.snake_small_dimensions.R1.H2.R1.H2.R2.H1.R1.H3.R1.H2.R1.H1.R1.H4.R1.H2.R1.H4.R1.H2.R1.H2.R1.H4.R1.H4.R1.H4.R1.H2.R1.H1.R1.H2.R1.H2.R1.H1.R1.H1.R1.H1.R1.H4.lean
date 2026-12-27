import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s19546 : Store4 := (node (node (node (node (node (node (lf 17314168838) (lf 10805641224) (lf 17314168838) (lf 17314168838)) (node (lf 137451571470514) (lf 137447141048346) (lf 137451571470514) (lf 137451571470514)) (lf 2105561) (lf 3195219)) (node (node (lf 113261375783055) (lf 17248337958) (lf 113261375783055) (lf 113261375783055)) (node (lf 14295867589) (lf 108864805060676) (lf 14295867589) (lf 14295867589)) (lf 139654084772014) (lf 9371783738148436525072)) (node (node (lf 52228882915351) (lf 1098959682066612232) (lf 52228882915351) (lf 52228882915351)) (node (lf 5436465225) (lf 1126010965705162826) (lf 5436465225) (lf 5436465225)) (lf 1702428837122097210) (lf 9372080982320913285148)) (node (node (lf 168228903354419) (lf 9002812826777043746830) (lf 168228903354419) (lf 168228903354419)) (lf 67626206978075) (lf 3408145) (lf 9150666023434607001652))) (node (node (node (lf 4765048839) (lf 1157559254048997388) (lf 4765048839) (lf 4765048839)) (node (lf 4228341807) (lf 115455700910106) (lf 4228341807) (lf 4228341807)) (lf 974919) (lf 3539297)) (node (node (lf 117108525703317) (lf 17248698450) (lf 117108525703317) (lf 117108525703317)) (node (lf 119310502125705) (lf 13556842570) (lf 119310502125705) (lf 119310502125705)) (lf 16577880243) (lf 6198817663272125448220)) (node (node (lf 1319069) (lf 134149546344456) (lf 1319069) (lf 1319069)) (lf 185823505580115) (lf 114852675792889672658419804) (lf 7527109338470707314718)) (node (node (lf 134702322573461) (lf 13557203018) (lf 134702322573461) (lf 134702322573461)) (lf 9224371956933029675210) (lf 3277083) (lf 9298077849736501100602))) (node (node (node (lf 110512261243017) (lf 141298385453094) (lf 110512261243017) (lf 110512261243017)) (node (lf 516153) (lf 108862791794726) (lf 516153) (lf 516153)) (lf 16846250187) (lf 3506553)) (node (node (lf 1253401) (lf 1157533969039278148) (lf 1253401) (lf 1253401)) (node (lf 128657491869899) (lf 137454792163436) (lf 128657491869899) (lf 128657491869899)) (lf 136905641074869) (lf 8043537106642709839900)) (node (node (lf 101716168335497) (lf 9396092940) (lf 101716168335497) (lf 101716168335497)) (lf 134704470204565) (lf 14093889002893308837950) (lf 9372026940224896368670)) (node (node (lf 135801968418967) (lf 7231871356900223533078) (lf 135801968418967) (lf 135801968418967)) (lf 16980353243) (lf 3522861) (lf 9298140907827865796680))) (node (node (node (lf 112710479126669) (lf 91270269943834) (lf 112710479126669) (lf 112710479126669)) (node (lf 2105533) (lf 9224263840848648126502) (lf 2105533) (lf 2105533)) (lf 139104127590605) (lf 3473791)) (node (node (lf 50031738740763) (lf 1157562556744679498) (lf 50031738740763) (lf 50031738740763)) (node (lf 8117504253868195217548) (lf 9076861031641613434930) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114783927) (lf 7822257242551085383708)) (node (node (lf 12819226791) (lf 7453232281387094294542) (lf 12819226791) (lf 12819226791)) (lf 1108007568621060294) (lf 3293443) (lf 7379535393577343860780)) (node (node (lf 12416639129) (lf 801723204023762966) (lf 12416639129) (lf 12416639129)) (lf 778321) (lf 3506497) (lf 9372063002007264231514)))) (node (node (node (node (lf 1220749) (lf 1157533965012746248) (lf 1220749) (lf 1220749)) (node (lf 4094124061) (lf 13288128538) (lf 4094124061) (lf 4094124061)) (lf 9445732885817342951584) (lf 3342675)) (node (node (lf 26939175854093) (lf 945847192018108454) (lf 26939175854093) (lf 26939175854093)) (node (lf 1468216364308684806) (lf 129755526299716) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 13577380161132188794928) (lf 6862891440528599253016)) (node (node (lf 52231030431767) (lf 7305586267904576503816) (lf 52231030431767) (lf 52231030431767)) (lf 5436448785) (lf 140204578791611) (lf 7527046288075924013086)) (node (node (lf 133602945179827) (lf 909805197034340366) (lf 133602945179827) (lf 133602945179827)) (lf 67626072694859) (lf 3522833) (lf 9371846809433940754486))) (node (node (node (lf 40133852274697) (lf 1157532865903755278) (lf 40133852274697) (lf 40133852274697)) (node (lf 8523341879) (lf 13288128548) (lf 8523341879) (lf 8523341879)) (lf 7584161865) (lf 3441009)) (node (node (lf 117110136348821) (lf 16375881844) (lf 117110136348821) (lf 117110136348821)) (node (lf 972891882211803272) (lf 137452510462026) (lf 972891882211803272) (lf 972891882211803272)) (lf 2007157) (lf 6715326497336932417564)) (node (node (lf 160532187643941) (lf 9224281838754483224584) (lf 160532187643941) (lf 160532187643941)) (lf 1744981) (lf 114852675792886373586534460) (lf 8855274911780210950174)) (node (node (lf 1098981675520925844) (lf 16375775348) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1126020867820241098) (lf 3391773) (lf 8855419042361449857082))) (node (node (node (lf 5033271307) (lf 107762945261636) (lf 5033271307) (lf 5033271307)) (node (lf 499761) (lf 129753513033766) (lf 499761) (lf 499761)) (lf 62129722466349) (lf 3244411)) (node (node (lf 84122774184073) (lf 1157559257807093828) (lf 84122774184073) (lf 84122774184073)) (node (lf 59928551710733) (lf 7748515314347014651954) (lf 59928551710733) (lf 59928551710733)) (lf 9298276040563618513076) (lf 9297933718055750565916)) (node (node (lf 59926403915789) (lf 137448349712396) (lf 59926403915789) (lf 59926403915789)) (lf 9003002018649834291348) (lf 1056895) (lf 8043618178033072422952)) (node (node (lf 7010591510958326464662) (lf 9224119716864478986262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376087583) (lf 3227955) (lf 9298140910026889052236))) (node (node (node (lf 13758734477) (lf 141300800765978) (lf 13758734477) (lf 13758734477)) (node (lf 2105521) (lf 1062940778773151782) (lf 2105521) (lf 2105521)) (lf 9298240007368016167084) (lf 6862891436130552741904)) (node (node (lf 10404369013426501148682) (lf 141303082745960) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 43435743043599) (lf 9224480020227832070194) (lf 43435743043599) (lf 43435743043599)) (lf 66528440393785) (lf 9297996768450533867548)) (node (node (lf 3288702993) (lf 97866064740366) (lf 3288702993) (lf 3288702993)) (lf 1108007568620961942) (lf 3416479) (lf 9371864818334892130348)) (node (node (lf 12416524441) (lf 9224173760060007530518) (lf 12416524441) (lf 12416524441)) (lf 1056857) (lf 3293509) (lf 9372081028500401651824)))) (node (node (node (node (lf 1543577607) (lf 1157507577001721868) (lf 1543577607) (lf 1543577607)) (node (lf 4094009373) (lf 15838576666) (lf 4094009373) (lf 4094009373)) (lf 16242262244) (lf 3359067)) (node (node (lf 82209907429036952849072140) (lf 11946696754) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 57729259987013) (lf 111063962566726) (lf 57729259987013) (lf 57729259987013)) (lf 16175177905) (lf 6641584554839210524696)) (node (node (lf 999903581619609742) (lf 91268592222216) (lf 999903581619609742) (lf 999903581619609742)) (lf 14027448525) (lf 9372081034555501002938) (lf 8043564129339985739806)) (node (node (lf 133053390700723) (lf 1125977980356329486) (lf 133053390700723) (lf 133053390700723)) (lf 104576584825608357357895706) (lf 3375385) (lf 9372026953419035902006))) (node (node (node (lf 11342585993) (lf 141296774479886) (lf 11342585993) (lf 11342585993)) (node (lf 12819325111) (lf 15838576676) (lf 12819325111) (lf 12819325111)) (lf 66528037642281) (lf 3539313)) (node (node (lf 30238650343447) (lf 16778535034) (lf 30238650343447) (lf 30238650343447)) (node (lf 1486237360290619402) (lf 135254024044626) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1675407239156768852) (lf 7822131141761518780444)) (node (node (lf 100617059377319) (lf 9395453964) (lf 100617059377319) (lf 100617059377319)) (lf 12544200349672429731908) (lf 139105067180221) (lf 8043681222930297585694)) (node (node (lf 65424633159703) (lf 10066542614) (lf 65424633159703) (lf 65424633159703)) (lf 8389369947) (lf 3408159) (lf 9298239979323086733370))) (node (node (node (lf 1155085) (lf 134151224328308) (lf 1155085) (lf 1155085)) (node (lf 96718788214909369626001440) (lf 7748434242956652068902) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 132507057873069) (lf 3416479)) (node (node (lf 17044376608779) (lf 108862456528966) (lf 17044376608779) (lf 17044376608779)) (node (lf 114912724082829) (lf 909824988243640370) (lf 114912724082829) (lf 114912724082829)) (lf 2023543) (lf 7822230220953321111580)) (node (node (lf 103365905588364) (lf 7748308128972945932302) (lf 103365905588364) (lf 103365905588364)) (lf 14967005383) (lf 2105599) (lf 9371846801737359360040)) (node (node (lf 8120639543) (lf 111060741341206) (lf 8120639543) (lf 8120639543)) (lf 14967070927) (lf 3391797) (lf 9372026966613175435342))) (node (node (node (lf 25840603766799) (lf 17247830042) (lf 25840603766799) (lf 25840603766799)) (node (lf 46734412161093) (lf 107764085456946) (lf 46734412161093) (lf 46734412161093)) (lf 9298240007367613317292) (lf 6862900443329807499280)) (node (node (lf 10478164998020239958042) (lf 141304022384744) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14027448523) (lf 9076743947946906239044) (lf 14027448523) (lf 14027448523)) (lf 9445854497302812229816) (lf 9371864809538799108124)) (node (node (lf 7583703057) (lf 115458251046926) (lf 7583703057) (lf 7583703057)) (lf 8120901705) (lf 3547567) (lf 9372080991117006307372)) (node (node (lf 67624193450011) (lf 9076707893861119770646) (lf 67624193450011) (lf 67624193450011)) (lf 1827033) (lf 3162443) (lf 10805739649)))) (node (node (node (node (lf 2617368583) (lf 88520082128908) (lf 2617368583) (lf 2617368583)) (node (lf 12685107373) (lf 1125997771565187098) (lf 12685107373) (lf 12685107373)) (lf 134156258156740) (lf 3440993)) (node (node (lf 7674638256168252850316) (lf 13288874054) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 99135754527527676485861384) (lf 134153707094086) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16443662547) (lf 7527172385566955733016)) (node (node (lf 270365) (lf 111059801817096) (lf 270365) (lf 270365)) (lf 16174948553) (lf 2072701) (lf 6863008537417445982238)) (node (node (lf 64324987412517) (lf 11141283878) (lf 64324987412517) (lf 64324987412517)) (lf 122610245066955) (lf 3490073) (lf 8043681238323460374586))) (node (node (node (lf 13490266249) (lf 17248190490) (lf 13490266249) (lf 13490266249)) (node (lf 12819292319) (lf 945866977925742628) (lf 12819292319) (lf 12819292319)) (lf 16846266603) (lf 3408249)) (node (node (lf 10671562903) (lf 1157540564901183538) (lf 10671562903) (lf 10671562903)) (node (lf 1053962173398221003) (lf 16509747304) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 139104933028069) (lf 9297870667660967264284)) (node (node (lf 1384489) (lf 107761535320076) (lf 1384489) (lf 1384489)) (lf 121510330785989) (lf 9445872510601273245884) (lf 8855419026968287068190)) (node (node (lf 101717107859607) (lf 909809593067274262) (lf 101717107859607) (lf 101717107859607)) (lf 8389369933) (lf 3309861) (lf 9372080998813587701818))) (node (node (node (lf 42334217805837) (lf 141297310711830) (lf 42334217805837) (lf 42334217805837)) (node (lf 2105535) (lf 9076599816266155704358) (lf 2105535) (lf 2105535)) (lf 132507057823917) (lf 3539325)) (node (node (lf 50029725442059) (lf 1157562556476244038) (lf 50029725442059) (lf 50029725442059)) (node (lf 121509793849485) (lf 9224317890641246437426) (lf 121509793849485) (lf 121509793849485)) (lf 17114800375) (lf 9371765730346996776988)) (node (node (lf 11142112670088899641358) (lf 801718802353258510) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 16577618071) (lf 3162371) (lf 9150666016837537234984)) (node (node (lf 8120639529) (lf 134150485868566) (lf 8120639529) (lf 8120639529)) (lf 14966972575) (lf 3375425) (lf 9150666044325327929434))) (node (node (node (lf 81605370651179753903570950) (lf 2105380) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 117111747322053) (lf 11946229810) (lf 117111747322053) (lf 117111747322053)) (lf 17114685647) (lf 6862963493724590800912)) (node (node (lf 8117414157133615890572) (lf 76974940848136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893197967) (lf 7748542346939895201862) (lf 13893197967) (lf 13893197967)) (lf 69827377979483) (lf 9150566931048665137180)) (node (node (lf 11879653521) (lf 135249460641806) (lf 11879653521) (lf 11879653521)) (lf 1777865) (lf 3244301) (lf 9371864822732938641460)) (node (node (lf 104466222637234) (lf 9224480004834669281302) (lf 104466222637234) (lf 104466222637234)) (lf 1810649) (lf 3490125) (lf 725157614459142152))))) (node (node (node (node (node (lf 1155209) (lf 882794046778015752) (lf 1155209) (lf 1155209)) (node (lf 137451705688242) (lf 11140382746) (lf 137451705688242) (lf 137451705688242)) (lf 1777825) (lf 3227987)) (node (node (lf 927837191354318991) (lf 891803996489564198) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 15369609413) (lf 111063828348996) (lf 15369609413) (lf 15369609413)) (lf 131957100495022) (lf 9372026932528314974224)) (node (node (lf 34636696870927) (lf 1125981279830884360) (lf 34636696870927) (lf 34636696870927)) (node (lf 7583965263) (lf 9224480033421971603530) (lf 7583965263) (lf 7583965263)) (lf 1702429936633724986) (lf 6641584558137745408030)) (node (node (lf 168229171789875) (lf 9076599803072016171022) (lf 168229171789875) (lf 168229171789875)) (lf 52232909905947) (lf 3440913) (lf 9372026952319524274228))) (node (node (node (lf 1122313) (lf 88520619311118) (lf 1122313) (lf 1122313)) (node (lf 4228341791) (lf 11140382756) (lf 4228341791) (lf 4228341791)) (lf 974887) (lf 3342701)) (node (node (lf 12147957909) (lf 1319016) (lf 12147957909) (lf 12147957909)) (node (lf 972891882211819716) (lf 129755928952906) (lf 972891882211819716) (lf 972891882211819716)) (lf 16846315731) (lf 6346391615862070296604)) (node (node (lf 1319065) (lf 135249057988616) (lf 1319065) (lf 1319065)) (lf 22683533395) (lf 114852675792889672658419772) (lf 7600896314765679738910)) (node (node (lf 846777897163571348) (lf 14094073938) (lf 846777897163571348) (lf 846777897163571348)) (lf 999920078253867210) (lf 3293467) (lf 8043708259921224646714))) (node (node (node (lf 900812294652559497) (lf 1319060) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 516145) (lf 111061815083046) (lf 516145) (lf 516145)) (lf 1941613) (lf 3539321)) (node (node (lf 10330573028833030774806) (lf 107762944901188) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1679437) (lf 135256305746036) (lf 1679437) (lf 1679437)) (lf 139104664461525) (lf 6862963500321660567580)) (node (node (lf 101166882300070) (lf 129751768203276) (lf 101166882300070) (lf 101166882300070)) (lf 9003002018649834406084) (lf 17114816759) (lf 9372080983420424912926)) (node (node (lf 105015642742935) (lf 7748380190965030502422) (lf 105015642742935) (lf 105015642742935)) (lf 14832804045) (lf 3457327) (lf 9371927884122838220872))) (node (node (node (lf 112711552868493) (lf 1318938) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515681) (lf 9076707902657212792870) (lf 1515681) (lf 1515681)) (lf 139104127590573) (lf 3506559)) (node (node (lf 50031738707979) (lf 115459526295634) (lf 50031738707979) (lf 50031738707979)) (node (lf 8707854109071898132620) (lf 9224434984231558283314) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1144050661371822262) (lf 8043618171436002656284)) (node (node (lf 11745419407) (lf 7748380186566983991310) (lf 11745419407) (lf 11745419407)) (lf 999917878626533526) (lf 3318163) (lf 8043618180232095678508)) (node (node (lf 16711622839) (lf 8707664925995200561174) (lf 16711622839) (lf 16711622839)) (lf 761945) (lf 3522881) (lf 9372081016405773746266)))) (node (node (node (node (lf 1613965) (lf 88519813693448) (lf 1613965) (lf 1613965)) (node (lf 8389107771) (lf 13556596762) (lf 8389107771) (lf 8389107771)) (lf 1925349) (lf 3391829)) (node (node (lf 26939175854089) (lf 141298385092646) (lf 26939175854089) (lf 26939175854089)) (node (lf 13893181639) (lf 134153572876356) (lf 13893181639) (lf 13893181639)) (lf 13577380161131920359472) (lf 8043483061248158040088)) (node (node (lf 86441664369572614550765582) (lf 9224047651573859532808) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7583965257) (lf 138005018534075) (lf 8043555122140730982430)) (node (node (lf 1089973376620331187) (lf 9076707889463073259534) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 50033349713947) (lf 3211543) (lf 9371864823832450269238))) (node (node (node (lf 40134926016521) (lf 945844441963970574) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228243487) (lf 13556596772) (lf 4228243487) (lf 4228243487)) (lf 8121032777) (lf 3457393)) (node (node (lf 14295670933) (lf 17248977012) (lf 14295670933) (lf 14295670933)) (node (lf 1663051) (lf 14093713490) (lf 1663051) (lf 1663051)) (lf 68727597867093) (lf 6862900449926877265948)) (node (node (lf 160532187676709) (lf 78074720927756) (lf 160532187676709) (lf 160532187676709)) (lf 51132995625029) (lf 139105067245805) (lf 9150422816960100646942)) (node (node (lf 1499191) (lf 16509993078) (lf 1499191) (lf 1499191)) (lf 1126021967331868874) (lf 3440925) (lf 9150566947541339553850))) (node (node (node (lf 1812062219) (lf 111061480144970) (lf 1812062219) (lf 1812062219)) (node (lf 466993) (lf 134151559610406) (lf 466993) (lf 466993)) (lf 68726792233005) (lf 3309947)) (node (node (lf 7969822190145161576596) (lf 1126007669787672644) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 44535388872717) (lf 891810589734125618) (lf 44535388872717) (lf 44535388872717)) (lf 9298276040563618382004) (lf 6862972507520915324956)) (node (node (lf 11068532865974057410572) (lf 801717706465624076) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 14564352199) (lf 1056893) (lf 9297996775047603634216)) (node (node (lf 9076653869361651925158) (lf 97866601611286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6375989279) (lf 3277107) (lf 9372026965513663807564))) (node (node (node (lf 112711552966797) (lf 115459526115354) (lf 112711552966797) (lf 112711552966797)) (node (lf 2105505) (lf 1125991174495862822) (lf 2105505) (lf 2105505)) (lf 8855504637150434525356) (lf 7379400270195359711248)) (node (node (lf 1286173) (lf 141303619682408) (lf 1286173) (lf 1286173)) (node (lf 52232104534031) (lf 7748542345840383574084) (lf 52232104534031) (lf 52232104534031)) (lf 113643749955258445950812216) (lf 9371783744745506291740)) (node (node (lf 7583703085) (lf 107761669537806) (lf 7583703085) (lf 7583703085)) (lf 1108007568218308758) (lf 3449251) (lf 9298140892434703007788)) (node (node (lf 16711622825) (lf 7748515298953851863062) (lf 16711622825) (lf 16711622825)) (lf 1056849) (lf 3342661) (lf 9372081032898448162936)))) (node (node (node (node (lf 2617319431) (lf 141296639623180) (lf 2617319431) (lf 2617319431)) (node (lf 8389107757) (lf 16375513114) (lf 8389107757) (lf 8389107757)) (lf 16443613413) (lf 3318163)) (node (node (lf 82209907429036952849072136) (lf 17248436274) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 40136939708425) (lf 115462009143366) (lf 40136939708425) (lf 40136939708425)) (lf 1153054011597390000) (lf 9371765728147973521432)) (node (node (lf 8191210140627843072142) (lf 97865662087176) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 16174948559) (lf 9372081034554964132026) (lf 6862999530218191224862)) (node (node (lf 1482805) (lf 10067542038) (lf 1482805) (lf 1482805)) (lf 121510733439179) (lf 3408153) (lf 9372062982216054931510))) (node (node (node (lf 13490069641) (lf 1157559254183215118) (lf 13490069641) (lf 13490069641)) (node (lf 12819325103) (lf 16375513124) (lf 12819325103) (lf 12819325103)) (lf 62129453998121) (lf 3178869)) (node (node (lf 30238650327047) (lf 17249026170) (lf 30238650327047) (lf 30238650327047)) (node (lf 120410416455883) (lf 137453047332946) (lf 120410416455883) (lf 120410416455883)) (lf 1675405039931916340) (lf 8043492070646436053020)) (node (node (lf 11678318759) (lf 9395535884) (lf 11678318759) (lf 11678318759)) (lf 12544308438262711230546) (lf 139104664527037) (lf 8043699237328807100446)) (node (node (lf 93694038668630720082395158) (lf 747680004066017302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6241869853) (lf 3490079) (lf 9372026955618059157562))) (node (node (node (lf 24740957921293) (lf 141303619944564) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564861) (lf 801732000116785190) (lf 1564861) (lf 1564861)) (lf 139104127639757) (lf 3441021)) (node (node (lf 32437673631771) (lf 141300532576326) (lf 32437673631771) (lf 32437673631771)) (node (lf 121509793849541) (lf 9076707909254282559538) (lf 121509793849541) (lf 121509793849541)) (lf 8523817079) (lf 8043591149838238384156)) (node (node (lf 129754989985965) (lf 9529671694) (lf 129754989985965) (lf 129754989985965)) (lf 14967005335) (lf 2105597) (lf 9371864816135868874792)) (node (node (lf 3825639449) (lf 115458787917846) (lf 3825639449) (lf 3825639449)) (lf 1827023) (lf 3359031) (lf 9372081009808703979598))) (node (node (node (lf 43432789811215) (lf 141303619682330) (lf 43432789811215) (lf 43432789811215)) (node (lf 178125984563269) (lf 108863597101106) (lf 178125984563269) (lf 178125984563269)) (lf 17114734799) (lf 7526983229984559317008)) (node (node (lf 85837127663781805736280076) (lf 1157559260491448428) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027448519) (lf 9224317900536851087428) (lf 14027448519) (lf 14027448519)) (lf 1153058410315055288) (lf 8043708243428550230044)) (node (node (lf 11879702697) (lf 9530310670) (lf 11879702697) (lf 11879702697)) (lf 5973286937) (lf 3383707) (lf 8043618181331607306286)) (node (node (lf 67623924949019) (lf 945838392099880982) (lf 67623924949019) (lf 67623924949019)) (lf 1827025) (lf 3244363) (lf 17247830049)))) (node (node (node (node (lf 4764852231) (lf 141296640262156) (lf 4764852231) (lf 4764852231)) (node (lf 12685058221) (lf 909835981346619418) (lf 12685058221) (lf 12685058221)) (lf 974953) (lf 3473761)) (node (node (lf 7674638256168252850312) (lf 17248600134) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 114912455614661) (lf 135253218738246) (lf 114912455614661) (lf 114912455614661)) (lf 16443662515) (lf 9371864807339775852568)) (node (node (lf 270361) (lf 115457848393736) (lf 270361) (lf 270361)) (lf 14027399313) (lf 68727732084845) (lf 8043600158137004769310)) (node (node (lf 11363716799950966136882) (lf 11946590258) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 138003676356819) (lf 3522841) (lf 8855337977568157040698))) (node (node (node (lf 92919001391241) (lf 10805739556) (lf 92919001391241) (lf 92919001391241)) (node (lf 17114325175) (lf 1126010965704917028) (lf 17114325175) (lf 17114325175)) (lf 15906726091) (lf 3424633)) (node (node (lf 12282175639) (lf 141299190399026) (lf 12282175639) (lf 12282175639)) (node (lf 119860593524939) (lf 16778215528) (lf 119860593524939) (lf 119860593524939)) (lf 139104933028053) (lf 9371657643955939688476)) (node (node (lf 22542605918217) (lf 108861046964236) (lf 22542605918217) (lf 22542605918217)) (lf 134704470319301) (lf 14093889002893577470014) (lf 9150566932148176764958)) (node (node (lf 105015642841255) (lf 82470351699990) (lf 105015642841255) (lf 105015642841255)) (lf 6241755165) (lf 3326245) (lf 8855355999663247949896))) (node (node (node (lf 9887797121270329483274) (lf 10805755926) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1548473) (lf 9224173768856100552742) (lf 1548473) (lf 1548473)) (lf 139104396091597) (lf 3359103)) (node (node (lf 50031738724379) (lf 1157540566511796298) (lf 50031738724379) (lf 50031738724379)) (node (lf 130305886871693) (lf 1062947375842918450) (lf 130305886871693) (lf 130305886871693)) (lf 140204444672183) (lf 7379535384781250838556)) (node (node (lf 1360121175480778766) (lf 91268994875406) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 16577716423) (lf 3195139) (lf 9372026945722454507560)) (node (node (lf 8120639513) (lf 135249997512726) (lf 8120639513) (lf 8120639513)) (lf 17114587295) (lf 3408193) (lf 9298239996915272777818))) (node (node (node (lf 81605370723245044522893318) (lf 108862456250404) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 125907840344261) (lf 129754318340146) (lf 125907840344261) (lf 125907840344261)) (lf 17114685615) (lf 7379472327789397770256)) (node (node (lf 1302559) (lf 78074452492296) (lf 1302559) (lf 1302559)) (node (lf 13893165199) (lf 9224281872839343685702) (lf 13893165199) (lf 13893165199)) (lf 69827377979451) (lf 9298140883638609985564)) (node (node (lf 16174686377) (lf 137448483930126) (lf 16174686377) (lf 16174686377)) (lf 2040025) (lf 3211535) (lf 9150566944242804670516)) (node (node (lf 1126004373065261234) (lf 294938) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1810641) (lf 3359055) (lf 88520619261960))))) (node (node (node (node (node (lf 1220745) (lf 1157532865501102088) (lf 1220745) (lf 1220745)) (node (lf 4094124085) (lf 11945787418) (lf 4094124085) (lf 4094124085)) (lf 2105553) (lf 3277139)) (node (node (lf 113261375897743) (lf 1157533967026012198) (lf 113261375897743) (lf 113261375897743)) (node (lf 1026937276964864197) (lf 115461874925636) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 139654084542638) (lf 9372080975723843518480)) (node (node (lf 52228882915343) (lf 6124994647185017716744) (lf 52228882915343) (lf 52228882915343)) (node (lf 5436465169) (lf 1108000964973756498) (lf 5436465169) (lf 5436465169)) (lf 140204713140467) (lf 8043537107742221467678)) (node (node (lf 168229171806259) (lf 9224173755661961019406) (lf 168229171806259) (lf 168229171806259)) (lf 52232909840411) (lf 3457297) (lf 9372080995515052818484))) (node (node (node (lf 13745036271623) (lf 10805690382) (lf 13745036271623) (lf 13745036271623)) (node (lf 8523341883) (lf 11945787428) (lf 8523341883) (lf 8523341883)) (lf 581671) (lf 3285391)) (node (node (lf 14295441557) (lf 2105448) (lf 14295441557) (lf 14295441557)) (node (lf 7969930299079227113608) (lf 134153975529546) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846315699) (lf 6420178592157042720796)) (node (node (lf 1319057) (lf 137448081276936) (lf 1319057) (lf 1319057)) (lf 14698586323) (lf 114852675792889672658288700) (lf 7822257243650597011486)) (node (node (lf 1098981675520925874) (lf 1212520) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1126021967399051474) (lf 3326235) (lf 9371873833230728282170))) (node (node (node (lf 1006739467) (lf 2105492) (lf 1006739467) (lf 1006739467)) (node (lf 1056831) (lf 115459861659686) (lf 1056831) (lf 1056831)) (lf 68727060930637) (lf 3187075)) (node (node (lf 84628054252200188107210760) (lf 141300398358596) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 59928551710789) (lf 137455329034356) (lf 59928551710789) (lf 59928551710789)) (lf 139104664461493) (lf 7379472334386467536924)) (node (node (lf 828759099802173576) (lf 134149814779916) (lf 828759099802173576) (lf 828759099802173576)) (lf 8117540287063797563540) (lf 9445881521099733975230) (lf 6862963506918730334248)) (node (node (lf 135802505322663) (lf 8707610882799672016918) (lf 135802505322663) (lf 135802505322663)) (lf 6376087631) (lf 3506479) (lf 9372026963314640552008))) (node (node (node (lf 11611119757) (lf 2105370) (lf 11611119757) (lf 11611119757)) (node (lf 2105529) (lf 945847188192903206) (lf 2105529) (lf 2105529)) (lf 139104127393965) (lf 3539327)) (node (node (lf 10404224882845128286218) (lf 1108000967859552338) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8707854109071898083468) (lf 9076897060438632464434) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528440393833) (lf 8855274910680699322396)) (node (node (lf 855780697969049742) (lf 747675610448707598) (lf 855780697969049742) (lf 855780697969049742)) (lf 1108007568621060246) (lf 3326211) (lf 8855274919476792344620)) (node (node (lf 12416622761) (lf 9002812831175090257942) (lf 12416622761) (lf 12416622761)) (lf 761937) (lf 3547567) (lf 9298276037806919712880)))) (node (node (node (node (lf 1613973) (lf 141296371826696) (lf 1613973) (lf 1613973)) (node (lf 4094074909) (lf 14093533210) (lf 4094074909) (lf 4094074909)) (lf 1990885) (lf 3424597)) (node (node (lf 44531361882121) (lf 1107976778603741222) (lf 44531361882121) (lf 44531361882121)) (node (lf 13826064583) (lf 135253084520516) (lf 13826064583) (lf 13826064583)) (lf 111225898279994892218925104) (lf 6862900447727854010392)) (node (node (lf 999887088878010510) (lf 9127018504) (lf 999887088878010510) (lf 999887088878010510)) (lf 5436416017) (lf 9372081034555501134042) (lf 9371720695450234617886)) (node (node (lf 133053122248883) (lf 9224281842053018107918) (lf 133053122248883) (lf 133053122248883)) (lf 67626072694811) (lf 3277079) (lf 9371900852629469298742))) (node (node (node (lf 40134926082057) (lf 1157540562485264398) (lf 40134926082057) (lf 40134926082057)) (node (lf 8523341871) (lf 14093533220) (lf 8523341871) (lf 8523341871)) (lf 7047028777) (lf 3482023)) (node (node (lf 954862087519273109) (lf 16510099574) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1486230763086635018) (lf 129756465823826) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 68727597867061) (lf 7526983236581629083676)) (node (node (lf 1368103) (lf 9933258764) (lf 1368103) (lf 1368103)) (lf 64327135158341) (lf 139105067245789) (lf 9297996769550045495326)) (node (node (lf 30239992635415) (lf 16778428538) (lf 30239992635415) (lf 30239992635415)) (lf 6241869909) (lf 3473693) (lf 9298140900131284402234))) (node (node (node (lf 5033287691) (lf 10805739624) (lf 5033287691) (lf 5033287691)) (node (lf 1056825) (lf 135251071254566) (lf 1056825) (lf 1056825)) (lf 1639378441399271468) (lf 3375485)) (node (node (lf 7969822190145161576584) (lf 945864784204152902) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 59928551661581) (lf 9076689894855773044786) (lf 59928551661581) (lf 59928551661581)) (lf 9298262528114529304756) (lf 8043564128240474112028)) (node (node (lf 130304007577741) (lf 9076599801972504543244) (lf 130304007577741) (lf 130304007577741)) (lf 16577667283) (lf 1056889) (lf 9371783751342576058408)) (node (node (lf 9076653869361651925142) (lf 107762206408726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8523603999) (lf 3309875) (lf 9372062994310682837068))) (node (node (node (lf 918828892453732493) (lf 141301337702426) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9445588753034933305504) (lf 9076861025044543668262) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 9298240007368015970476) (lf 8043483056850111528976)) (node (node (lf 33537051025421) (lf 135250735710312) (lf 33537051025421) (lf 33537051025421)) (node (lf 100948774286038799349235726) (lf 9224281871739832057924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 113643749955258445145505848) (lf 8043681221830785957916)) (node (node (lf 3288670225) (lf 108861181181966) (lf 3288670225) (lf 3288670225)) (lf 8120901717) (lf 3482023) (lf 9371927868729675431980)) (node (node (lf 1531963) (lf 909809595080851478) (lf 1531963) (lf 1531963)) (lf 106390194915959185433296928) (lf 3342663) (lf 88520082333708)))) (node (node (node (node (lf 4764803079) (lf 10805673996) (lf 4764803079) (lf 4764803079)) (node (lf 8389107741) (lf 16509747226) (lf 8389107741) (lf 8389107741)) (lf 15906676933) (lf 3375457)) (node (node (lf 82209907429036952849055752) (lf 13154656324) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 57729259986953) (lf 13288407110) (lf 57729259986953) (lf 57729259986953)) (lf 16577896691) (lf 8043618169236979400728)) (node (node (lf 1318945) (lf 107761266884616) (lf 1318945) (lf 1318945)) (lf 14027432137) (lf 9298289549712696230074) (lf 7822230222052832739358)) (node (node (lf 31339638579237) (lf 1212442) (lf 31339638579237) (lf 31339638579237)) (lf 138003542139091) (lf 3424537) (lf 9372080996614564446262))) (node (node (node (lf 11342651529) (lf 1157560353694859278) (lf 11342651529) (lf 11342651529)) (node (lf 17114325179) (lf 16509747236) (lf 17114325179) (lf 17114325179)) (lf 66527500509225) (lf 3309941)) (node (node (lf 1252017190694215686) (lf 1157533967831318578) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 129207314784459) (lf 15838576744) (lf 129207314784459) (lf 129207314784459)) (lf 139104664576213) (lf 8855148809891132719132)) (node (node (lf 12215189671) (lf 91268860657676) (lf 12215189671) (lf 12215189671)) (lf 12544308438262711230532) (lf 9445872513900345000124) (lf 8043708244528061857822)) (node (node (lf 93696104730989123407757334) (lf 10066624534) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8389369941) (lf 3178789) (lf 9298276008120105762874))) (node (node (node (lf 42333143965709) (lf 141303754162294) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564857) (lf 8707664934791293583398) (lf 1564857) (lf 1564857)) (lf 139104127639725) (lf 3473789)) (node (node (lf 50029859676187) (lf 1107994370789785670) (lf 50029859676187) (lf 50029859676187)) (node (lf 130305886871749) (lf 9224281861844227407922) (lf 130305886871749) (lf 130305886871749)) (lf 140204444672243) (lf 6863008536317934354460)) (node (node (lf 1062952877965025420) (lf 891790796242763790) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16577618119) (lf 2105593) (lf 9298140890235679752232)) (node (node (lf 8120639541) (lf 10067181590) (lf 8120639541) (lf 8120639541)) (lf 2089183) (lf 3506487) (lf 9372026969911710318676))) (node (node (node (lf 43433863553039) (lf 141304022384666) (lf 43433863553039) (lf 43433863553039)) (node (lf 178126521434181) (lf 111062620389426) (lf 178126521434181) (lf 178126521434181)) (lf 17114734767) (lf 8043492064049366286352)) (node (node (lf 10478164998020239958028) (lf 1126029660020228204) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13893198023) (lf 1126007667170279492) (lf 13893198023) (lf 13893198023)) (lf 1153058410180837560) (lf 8043735265026314502172)) (node (node (lf 16174686383) (lf 129751902421006) (lf 16174686383) (lf 16174686383)) (lf 8120901657) (lf 3211529) (lf 9371765743541136310324)) (node (node (lf 138001394393267) (lf 1107967979624923158) (lf 138001394393267) (lf 138001394393267)) (lf 2105567) (lf 3260747) (lf 137449759055994)))) (node (node (node (node (lf 2617434119) (lf 1157554856002420748) (lf 2617434119) (lf 2617434119)) (node (lf 16980091061) (lf 945864778902454298) (lf 16980091061) (lf 16980091061)) (lf 860231) (lf 3490145)) (node (node (lf 7674638256168252833928) (lf 13557309514) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 110514274869385) (lf 137452242026566) (lf 110514274869385) (lf 110514274869385)) (lf 16846348531) (lf 9372026936926361485336)) (node (node (lf 270353) (lf 9127657480) (lf 270353) (lf 270353)) (lf 1728595) (lf 68727732084829) (lf 9371765731446508404766)) (node (node (lf 134702591025331) (lf 13154549828) (lf 134702591025331) (lf 134702591025331)) (lf 138003676356811) (lf 3195163) (lf 9298059835337991585850))) (node (node (node (lf 110511187435657) (lf 17248190500) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226783) (lf 1126015363751493668) (lf 12819226783) (lf 12819226783)) (lf 2056427) (lf 3449251)) (node (node (lf 12282224791) (lf 1157562555134066738) (lf 12282224791) (lf 12282224791)) (node (lf 128656686547147) (lf 134156257230956) (lf 128656686547147) (lf 128656686547147)) (lf 139104933028021) (lf 6641584557038233780252)) (node (node (lf 57727112224777) (lf 111060070252556) (lf 57727112224777) (lf 57727112224777)) (lf 117112149942421) (lf 115457138711704186634616894) (lf 9298140884738121613342)) (node (node (lf 100617327796375) (lf 91269531746326) (lf 100617327796375) (lf 100617327796375)) (lf 8389369885) (lf 3391789) (lf 9150503904843137646664))) (node (node (node (lf 9887797121271134789642) (lf 17248206870) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1548465) (lf 891803992664358950) (lf 1548465) (lf 1548465)) (lf 139104396091565) (lf 3383707)) (node (node (lf 32437673615371) (lf 111061479784522) (lf 32437673615371) (lf 32437673615371)) (node (lf 130306960629901) (lf 1098976173398753330) (lf 130306960629901) (lf 130306960629901)) (lf 16712130743) (lf 7527109337371195686940)) (node (node (lf 11879702695) (lf 6567788565847425204238) (lf 11879702695) (lf 11879702695)) (lf 14966907031) (lf 3227907) (lf 9372080988917983051816)) (node (node (lf 12416639157) (lf 137449020801046) (lf 12416639157) (lf 12416639157)) (lf 778333) (lf 3440961) (lf 9372026973210245202010))) (node (node (node (lf 95668115996815) (lf 17247830052) (lf 95668115996815) (lf 95668115996815)) (node (lf 14295834821) (lf 135251876560946) (lf 14295834821) (lf 14295834821)) (lf 17114456239) (lf 9371765723749927010320)) (node (node (lf 17044242358287) (lf 801722106659618824) (lf 17044242358287) (lf 17044242358287)) (node (lf 14966972559) (lf 9224317901636362715206) (lf 14966972559) (lf 14966972559)) (lf 68727731871803) (lf 9371927859933582409756)) (node (node (lf 1466419) (lf 801718805977251854) (lf 1466419) (lf 1466419)) (lf 14564368585) (lf 3244303) (lf 9298140896832749518900)) (node (node (lf 1126004373065261234) (lf 111055640756250) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 2105565) (lf 3457359) (lf 141297177395208))))) (node (node (node (node (node (lf 1613961) (lf 891801246032773128) (lf 1613961) (lf 1613961)) (node (lf 4094124077) (lf 13153894426) (lf 4094124077) (lf 4094124077)) (lf 1712289) (lf 3293523)) (node (node (lf 9346855575561) (lf 909818394999078950) (lf 9346855575561) (lf 9346855575561)) (node (lf 1630279) (lf 13154189380) (lf 1630279) (lf 1630279)) (lf 139653681889454) (lf 5829873772398985314328)) (node (node (lf 52231030431771) (lf 82472499068936) (lf 52231030431771) (lf 52231030431771)) (node (lf 7583965261) (lf 1126035154961088616) (lf 7583965261) (lf 7583965261)) (lf 140204713140459) (lf 6862963501421172195358)) (node (node (lf 102816619602099) (lf 7748515294555805351950) (lf 102816619602099) (lf 102816619602099)) (lf 67626341195803) (lf 3490065) (lf 8043618185729653817398))) (node (node (node (lf 22541666230281) (lf 17248141326) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228309023) (lf 13153894436) (lf 4228309023) (lf 4228309023)) (lf 8121098345) (lf 3408241)) (node (node (lf 117110136316053) (lf 17248911468) (lf 117110136316053) (lf 117110136316053)) (node (lf 972891882211819656) (lf 135253487173706) (lf 972891882211819656) (lf 972891882211819656)) (lf 16309182643) (lf 6641539521041959993372)) (node (node (lf 160531650773029) (lf 9224173752363426136072) (lf 160531650773029) (lf 160531650773029)) (lf 133055538430163) (lf 114852675792889672121417788) (lf 8043618172535514284062)) (node (node (lf 9002857885867424759956) (lf 15838904428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1126021967399051466) (lf 3375389) (lf 8043735281518988918842))) (node (node (node (lf 1812045835) (lf 141299190759474) (lf 1812045835) (lf 1812045835)) (node (lf 499769) (lf 11140923430) (lf 499769) (lf 499769)) (lf 68727060930605) (lf 3219847)) (node (node (lf 10330573028833030774792) (lf 1157554859760517188) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 42336231399437) (lf 137455463252086) (lf 42336231399437) (lf 42336231399437)) (lf 9298276040563618513108) (lf 8043555121041219354652)) (node (node (lf 101166882300040) (lf 135249326424076) (lf 101166882300040) (lf 101166882300040)) (lf 9003002018649834406036) (lf 2105473) (lf 9371765736944066543656)) (node (node (lf 135801968320663) (lf 9002758787979561713686) (lf 135801968320663) (lf 135801968320663)) (lf 8523604059) (lf 3162419) (lf 9372081006510169096264))) (node (node (node (lf 13758603405) (lf 141299189956634) (lf 13758603405) (lf 13758603405)) (node (lf 1450145) (lf 9076743931454231822374) (lf 1450145) (lf 1450145)) (lf 9298240007368016167116) (lf 5829873768000938803216)) (node (node (lf 10404369013426366930954) (lf 1157562557281550418) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1695823) (lf 9224471013028577312818) (lf 1695823) (lf 1695823)) (lf 66528440393817) (lf 9150422815860589019164)) (node (node (lf 3288719377) (lf 9076545759876487626766) (lf 3288719377) (lf 3288719377)) (lf 1108004269683425430) (lf 3350935) (lf 9371783753541599313964)) (node (node (lf 16711622837) (lf 9076599807470062682134) (lf 16711622837) (lf 16711622837)) (lf 729169) (lf 3178821) (lf 9372063014101892137072)))) (node (node (node (node (lf 1006706695) (lf 88520619294732) (lf 1006706695) (lf 1006706695)) (node (lf 8389107765) (lf 851994) (lf 8389107765) (lf 8389107765)) (lf 1990891) (lf 3539285)) (node (node (lf 44533509398537) (lf 1157562554328760358) (lf 44533509398537) (lf 44533509398537)) (node (lf 1646665) (lf 137452107808836) (lf 1646665) (lf 1646665)) (lf 16175177937) (lf 8043492068447412797464)) (node (node (lf 999903581619609750) (lf 9127100424) (lf 999903581619609750) (lf 999903581619609750)) (lf 7583965201) (lf 9372081034555501134010) (lf 6862972508620426952734)) (node (node (lf 133053390684339) (lf 1107963581578412046) (lf 133053390684339) (lf 133053390684339)) (lf 67626072629275) (lf 3293463) (lf 9371927874227233570870))) (node (node (node (lf 9740205152083120300038) (lf 88520216346638) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8523341855) (lf 852004) (lf 8523341855) (lf 8523341855)) (lf 66528037642313) (lf 3506545)) (node (node (lf 1237015) (lf 17248993398) (lf 1237015) (lf 1237015)) (node (lf 1486237360156401674) (lf 134154512400466) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 66528305913909) (lf 7600770212876601507868)) (node (node (lf 3691307015) (lf 82472767504396) (lf 3691307015) (lf 3691307015)) (lf 64327672045637) (lf 139105067180253) (lf 9371783745845017919518)) (node (node (lf 65424633258007) (lf 1126008768426885190) (lf 65424633258007) (lf 65424633258007)) (lf 6241869901) (lf 3490077) (lf 9371927876426256826426))) (node (node (node (lf 5033385995) (lf 17248190568) (lf 5033385995) (lf 5033385995)) (node (lf 1056817) (lf 137450094542886) (lf 1056817) (lf 1056817)) (lf 132507057873101) (lf 3391869)) (node (node (lf 7969822190145161560200) (lf 1157540566243360838) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 100344827939109294114947084) (lf 7748542335944778924082) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298276040562678857908) (lf 6862999529118679597084)) (node (node (lf 130304812884109) (lf 82472901722126) (lf 130304812884109) (lf 130304812884109)) (lf 16577667271) (lf 1056881) (lf 7527172394363048755240)) (node (node (lf 3825655833) (lf 108861718052886) (lf 3825655833) (lf 3825655833)) (lf 1827035) (lf 3326259) (lf 9372081008709192351820))) (node (node (node (lf 1171471) (lf 10805379098) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 9224480013630762303526) (lf 1613893) (lf 1613893)) (lf 9298226494919463764140) (lf 6346391609265000529936)) (node (node (lf 51129237069837) (lf 141303753916520) (lf 51129237069837) (lf 51129237069837)) (node (lf 12322848423588720590862) (lf 945863680867319876) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 113643749955257345633878072) (lf 8043699236229295472668)) (node (node (lf 7583703081) (lf 111060204470286) (lf 7583703081) (lf 7583703081)) (lf 5973385241) (lf 3514795) (lf 9372026947921477763116)) (node (node (lf 67624059232283) (lf 9002920917566147346454) (lf 67624059232283) (lf 67624059232283)) (lf 1827037) (lf 3539273) (lf 88520216551438)))) (node (node (node (node (lf 1543626759) (lf 17248124940) (lf 1543626759) (lf 1543626759)) (node (lf 12685107381) (lf 16778215450) (lf 12685107381) (lf 12685107381)) (lf 16443547845) (lf 3408225)) (node (node (lf 79724190736521) (lf 17248583748) (lf 79724190736521) (lf 79724190736521)) (node (lf 57729259970569) (lf 129755660517446) (lf 57729259970569) (lf 57729259970569)) (lf 16846332147) (lf 9371783742546483036184)) (node (node (lf 270367) (lf 108860778528776) (lf 270367) (lf 270367)) (lf 14027432081) (lf 9372076526007534436538) (lf 8043591150937750011934)) (node (node (lf 33538661834789) (lf 1212452) (lf 33538661834789) (lf 33538661834789)) (lf 138003542139083) (lf 3473689) (lf 7527172404258653405242))) (node (node (node (lf 13490135177) (lf 10805739546) (lf 13490135177) (lf 13490135177)) (node (lf 12819292335) (lf 16778215460) (lf 12819292335) (lf 12819292335)) (lf 1941739) (lf 3252619)) (node (node (lf 1252030385236402182) (lf 1157536166854606898) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 129207314800843) (lf 16375513192) (lf 129207314800843) (lf 129207314800843)) (lf 139104664576181) (lf 9150296715071022415900)) (node (node (lf 12215238823) (lf 97865930522636) (lf 12215238823) (lf 12215238823)) (lf 119311307530437) (lf 9445872513899808129212) (lf 8043735266125826129950)) (node (node (lf 101717107957927) (lf 801723200399769622) (lf 101717107957927) (lf 101717107957927)) (lf 6241820701) (lf 3260709) (lf 9372062984415078187066))) (node (node (node (lf 42334217707533) (lf 137449759211642) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564833) (lf 9002812839971183280166) (lf 1564833) (lf 1564833)) (lf 139104396091621) (lf 3506557)) (node (node (lf 32437539397643) (lf 1157560357452955718) (lf 32437539397643) (lf 32437539397643)) (node (lf 112713566560397) (lf 945853785262669874) (lf 112713566560397) (lf 112713566560397)) (lf 136905775538359) (lf 8043600157037493141532)) (node (node (lf 1433647) (lf 9529753614) (lf 1433647) (lf 1433647)) (lf 14161600663) (lf 2105585) (lf 9371927866530652176424)) (node (node (lf 3825541145) (lf 129752439291926) (lf 3825541145) (lf 3825541145)) (lf 1826975) (lf 3350935) (lf 9372081013107238862932))) (node (node (node (lf 43432789794823) (lf 1318948) (lf 43432789794823) (lf 43432789794823)) (node (lf 178126521466949) (lf 115460666966066) (lf 178126521466949) (lf 178126521466949)) (lf 16174932143) (lf 6641584550441164013584)) (node (node (lf 990895282853224588) (lf 1157562559697469558) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 113813078204559) (lf 9224480030123436720196) (lf 113813078204559) (lf 113813078204559)) (lf 2056315) (lf 8855419025868775440412)) (node (node (lf 11879686313) (lf 134149948997646) (lf 11879686313) (lf 11879686313)) (lf 1777877) (lf 3178765) (lf 8043618184630142189620)) (node (node (lf 138001528610995) (lf 1125982378402840598) (lf 138001528610995) (lf 138001528610995)) (lf 1826977) (lf 3342667) (lf 1157502079175065608)))) (node (node (node (node (lf 4764917767) (lf 1098966829160628236) (lf 4764917767) (lf 4764917767)) (node (lf 4228341815) (lf 1126008766681628698) (lf 4228341815) (lf 4228341815)) (lf 860199) (lf 3514795)) (node (node (lf 99516339658901) (lf 17248632906) (lf 99516339658901) (lf 99516339658901)) (node (lf 114912455614601) (lf 115462277578826) (lf 114912455614601) (lf 114912455614601)) (lf 16577880275) (lf 9372080980121890029592)) (node (node (lf 1319071) (lf 129751499767816) (lf 1319071) (lf 1319071)) (lf 22683484243) (lf 68727732084797) (lf 7379535385880762466334)) (node (node (lf 134702859460787) (lf 13288767558) (lf 134702859460787) (lf 134702859460787)) (lf 138003407855819) (lf 3244315) (lf 8043699252721969889338))) (node (node (node (lf 110512261177481) (lf 91270270844966) (lf 110512261177481) (lf 110512261177481)) (node (lf 516157) (lf 107763280150566) (lf 516157) (lf 516157)) (lf 1925323) (lf 3473785)) (node (node (lf 100066162573463) (lf 891820489163980868) (lf 100066162573463) (lf 100066162573463)) (node (lf 128657491853515) (lf 135255768875116) (lf 128657491853515) (lf 128657491853515)) (lf 136905641205941) (lf 6862945485923151052828)) (node (node (lf 97318121824393) (lf 115458116829196) (lf 97318121824393) (lf 97318121824393)) (lf 134704470319253) (lf 14093889002893577273406) (lf 9371927861033094037534)) (node (node (lf 135801968418983) (lf 6567788570245471715350) (lf 135801968418983) (lf 135801968418983)) (lf 14832853197) (lf 3506477) (lf 9371864833728054919240))) (node (node (node (lf 13758505101) (lf 141297311350806) (lf 13758505101) (lf 13758505101)) (node (lf 1548449) (lf 9076689888258703278118) (lf 1548449) (lf 1548449)) (lf 132507057627309) (lf 3408255)) (node (node (lf 50029859659787) (lf 1157559258209747018) (lf 50029859659787) (lf 50029859659787)) (node (lf 8707854109071898132676) (lf 1125997771565629490) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577880247) (lf 7600896313666168111132)) (node (node (lf 105015105872015) (lf 7231871352502177021966) (lf 105015105872015) (lf 105015105872015)) (lf 16577519767) (lf 3260675) (lf 9371765739143089799212)) (node (node (lf 12416639145) (lf 7453286328980669349910) (lf 12416639145) (lf 12416639145)) (lf 778329) (lf 3473729) (lf 9298276025712291807322))) (node (node (node (lf 113260302041231) (lf 11141390374) (lf 113260302041231) (lf 113260302041231)) (node (lf 15369576645) (lf 137450899849266) (lf 15369576645) (lf 15369576645)) (lf 139654084772046) (lf 8043618164838932889616)) (node (node (lf 34636696870935) (lf 945837294735736840) (lf 34636696870935) (lf 34636696870935)) (node (lf 8191291231262545068174) (lf 1107996566927245386) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69827243499579) (lf 9372026939125384740892)) (node (node (lf 32439284441139) (lf 8707664921597154050062) (lf 32439284441139) (lf 32439284441139)) (lf 1794139) (lf 3375377) (lf 9371927873127721943092)) (node (node (lf 137451705696443) (lf 115454224138266) (lf 137451705696443) (lf 137451705696443)) (lf 1810593) (lf 3162451) (lf 88519813054472))))))
set_option maxRecDepth 524288 in
private def p19546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc33e80410d261e3c31383fd04d609845bd8b85171a1d7c0298b6e971b027c5c5c26904c205525c2c5530aa21e5404f85570f2209a4130881d088e05543af4b7b8aa2155c3c8830f0aaa1e4c1ba811b00a22dde04a84e98b0615ac2ca80c6821302bc2a985510f2a151c1fa826b04b20ef410a83ed04a20424087871c8147027c2a885570f22154c3ca840507fa2dcc22384450ebe1e2c0518b7709d20b94028806300d619f436c811d02e20ef410a80f90b0215a42d480f4814715442aa8793080209ac13281db03aa1e3c34987750146033a5bbc80d0aa215543c9878d06da154c3ca84ab0a8e13bc31d856b0b06155c3c88b73088a1e2c223875f013e09a4130862702aa03e602880630cfa047407c4b73813e23a23c7c1d903b61d1c02086928c4f05bc0b88747007e19f2274c09f0aa2155c3c885530f2a09e4233c78b088a23a207cc30f0129027e2a885550f26154c3ca854708020ff4132826104b2110c5bb809f081a105420984e30fe623bc47584e9095612b4273878d0eea0d2405481a5014e1b640c88693077a085407c80c70b2615a4327852705ab13dc0ff40f98aa2154c3ca85550f26027c5bb841311d612ac3c684ad0eea105420083fd0692029c349840504d209940118b72813f2ddc21b84430aa215543c985570f22154c3ca854708020ff41fa846908ce2dec04f83e307ce0db41b883750f1a1e24349827906860d1425480a1014e1b642648215092a14a41b2864f019215a45be86270cfa05c4246409f96f6155c2a9843708ce2ddc22185510aaa1e4c3ca854708020ff41fa80f9013e12a425584ad0f1a1dd41a180a701520b5434986d902360ef410a8b850ad216a432780f10a4e0e8c3c7838d071e236a5c2c5510aaa1e4c0ed811b0a8e10041fa85930c72030c27680af09a20d9204fcb77088615442aa87930aae1e442a987950a8e10141358269013e1b6408c83bd042a2e0c294824b03b2076c32786570e8e1a4c2b4856f0c4e16bc24680f506160c3c02887890cfa010404e409f81f2155c2a9843708ce11a45bb84430aa215543c987910a8e2e1427786390c7619042b4856b0ade193c3148599013e1a4c08d80c700462df433e8b8982e20c3c246409f8aa615443ca85470142027c3c68775076a2e1e1078528970b076c0ea8693013e1dd207ccb7b0aae154c21b846708d215441fe826b04c22e145c386d900d603e25c3cb77088615442aa87930aae1e442a987950a8e10041358265077a08542948b830c9e092c0ec81db0ad21d1c3498627019e1234020830b0f112e162a885550f26154c3ca840107fa12a425583470f192e0e10a83bd09de14a45c0c63916ff19443274b7d880a09ac1348063013917a62dc86130bd12dee2ab8553086e11a42a885550f261e541328b7b0822129c5a08775095a22aa5bdc49908212de62b8859a96ef15442aa87930aae109c3c8485590aa13944274b7589fa21d25b9c2a9028e1e24016874696e30ff4135826101ed2dbe07b86d88a2710f42894b6d881a06425b5c04d05592da62ab8553086e119a5b3c3230c0b000430286250abd2d9620284010016000c15446c996ca082c10386c896cb1b0c10986e896c30c545b04b5196a203d25abc3f50aa22d5a5b1c25907ea04420b9c173026205125b0c27905492d262ab8b4896bf09e41e182e08927155c2494b5d893a2cca5adc5db04a12d365a6825096b31254271410d823e04325abc2ff087e12025aac5710c41072609881c896a715ac31d4b5187da16a432886168b7b19442de4b4f8ca2182a30ec56f0c3a0fb22fcc61f0bf12d362ec865b8cba196a51ec2b30745162e323858a947728f41c58a3a8ba319442e84b4b81d2180c2cfc6370b3d2d2618c8492968f10e423741f7868206920ddc1f7037612940c8421b82ee086c0a84b4582462cec200826c968712742084b4184360692420c279055120fe41f884104d92cfe449889104d9220643f888104d917ce19185f30b152116421884504d92cf625284109677048c0664b39855e2cde2dd86028afb18dc2be4b35894a2cce21e84109663150c21e847e8a8315242a04b2f8a960ef412880f50bb62cb632885a89657153c24582510c5618b42ef4b298c06192631b8648963b12842084b178cba17ea2c6c6250b192c5620283fd000e000c17248cf84d209840058154916b04b42ab85530aa209a412c843d116a1294286837f119e11fc24082e702ca0be4432889f009e2c5c158455d8aba00022b1cb150b3d158600085630ac1233e010843d0aa204b42ab826904b211fc240816505f6226a45ac43d025a155c2aa85530aa20ff41fa8b29093a14342878b1d08fe138c1bf81ed074606ac17a88b51642109446748b5884a22d2594c4231651167607e80e900f616742bdc6470af52ca620f88ee8c0310141fa839f06ae0bfa2f9c6470c0116ee31b85f28acf159c2dd4b278bce17fa586c001161a04aa592c4ad09562c7e0c18b1f0641181e3098606964718943024b218646061458fc6070c26173258ec5550aa2099412c84e306b207222e3c5c70b6b19142da45778c8a15da58dc5550aa60cfc26345cb8c4a172a58cc2af162f00042f98b158c6e1572588cb1104e52c4e16282ae962317c42f3c6450bcd2c3e0008b0d8b6a19142ac4b0b84d20994098814296131014200828b0545) (ReplayFast.packedGroup 6 0x2743418027006d00d6200826b04d209941308259006a2014065403b8192213a01ac5510aae176c2a987e9042a046430585550fce151c202826b04d202e405d874100d607441138251006a032404e868302da00de313875a806b15442ab80350f0615543f3840104d60994067803b0d0600dc427403b8c16155c2a8816d02d21d6c10d876e806b176c2d885930aa615442ab87e9042a046430585550fce151c202826b04d207543e5869d006a0f7c1b683710faa1f1404580b901761d04035822704a2042c03780990d06022401d408b880209ac13280a5019502262ab855108020994121816d01121d6c08580410e8202e459d403b8aa2155c2aa87e7006a0dc43e283df0b261f2c34e81d50bb616c42a987e9042a04643058547102202e405d874100d6089c128810b02da022c3ad80410fed00de01d803d0cf900d62a885550aae1f9c0ea85530fd212b42a3863909de164c3e5869d080209ac13287cd019e00dc01a867c8f9b09a4132826104b21f34402c00516891f362a885550aae1f9c134826501921f340a3867c8f9b1014200800d05511f2e0ea811906ea030a3dfc0d516e91e5642a8852814315542a881bf014109f608d827c8f270d540e647918046051a3c6c5550aa22d6231ec5550aa60cec24c84c68bbb094406285dd0b2b18f42ca460b8ed209a4132800316ca051c305478b8bba09423c4c06502d6112c45347798aae15442028b5709091dd608d8b768b07165431e85828cbb10141fe80f31636104c20b82de814f154c2a885570fd215543f384ab095a1f5405387828ba719742e94769880209ac13280090006033a3afc3a509ee14923a9c44305c91d4632086518c3e1662219c4330ca11d1e2ab855102c6120238ec5570aa210dc23f46f1842a03d2314c4ad170d02a631480a911820a5446246938aae15542a98413098e103c234467d8aae154433e842f0d2519f62ab85510cfa1f12265c431099518ee1f685858b2a18f430c456d8ada1612233c437090109f6063827d01e903ce233806501e6229a314c0a9052e18a2225c5570aa61544225863b0fd11b662aa855309360684264469b813a1a0a079c5530aa21a6c222844901e61dc234dc5570aa615443f480f308951a4e21a875a805b1d74217802c8cfb10c43a846518056203231dc4490ee1112e2ab8551089518a614988d28c17155c2aa85510fce1a743ad87c5086a00b6016880c88971114225876e83ef099413081f7034517a613b85e9025115c62b88588899f04ec44544cb804e2032032c06501e601942a885550f9a154c3e785570f9609a41328769088e23a421784310f7e1d4c01c8146891b10c44524471880a09ac134803f013911b613985e9024d119e2098b6884fb16a43288592821315b431540658aa6155c0b584430aaa15443e687cf0a8e1004135826504c203e403280090de209f400180cf02121a6c3bc837503b62e0c25481a884fb15542a887cd0aae1f2c2178b650f7d05ae238840b08d904262aa85510f9a07542a987cf095a110c2a3840104d6099407c806500121bc40678b8306ea1a6a07cc26904c20542079c26904c2054a054c809100a0a4440640a3899e103426540a18942138a04fc007028d01ae2a885570f22028c3c4830b0aaa1e4c21785530f2a01ac3af84470a8e05ac246862b0ada186c2ef86290ad6165431d809f11e612b43ba80a10d26076c08d827d06e2099413081a90152030c08486d880d715442ab87910aaa1e4c0518789085e027c2a9879508ce15442aa879301421a4c0ed811b01461e241b885570f220c2c0798b8d00d6018c36c867d02e203e42c185850ad615b42ca85df0c36042406240f38aa2028434980a30f12008c0148b7d0cf9028613e85510aaa1e4c04f826904c2182c38e8747014e02843ba86d903aa03cc0aa47478c76214c38ec63b04fa15442aa87930aa61e541328261095a1dd405381a88c1715442ab87910aaa1e4c0518789085e027c2a9860b0f2903ce02885510aae1e442aa879301461e2421783710aa61e542a38b8301e6111433e80630f1518ee254827d0aa2155c3c885550f26028c3c4842f06e2027c2a98795080a0ff44748447088a1d7c3c5863b05ca0144031806b0cfa1b6407981db03aa1a4c3ba80a7109d18ee13e83410aa2155c3c885550f26028c3c4842f109d09f62a885570f2215543c980a30f1210bc04f85530f2a09f4467860b8ebe111c474427d8aa21e341fe8405013e15442a987950aae1e44051878904fa1e2c17285550f2610bc474844700d21d7a13ec44504e2231a051c09f0aa215543c985570f22154c3ca84050802028c011860b0f16111413e878d095623cc15485550aa609941308417099e131c24d800d034509f613e80a30046100420282a88c17028c0118405080221042a885570f2215543c98b6f0e8e10c40ec809f0aa61e542a3840507fa1e34255836d076a13bc31c85690c1618ec223875f066a09bc03482e48c7715442aa87930aae1e445b7874708622dca079c5530aa21e5410a83bd0aae1e441878171023a15543c9854704d613bc31c863b0ad215ac2d485830c3203cc04883ed020a01bc5b1871c96df028c011862784d209940a340a38aa215543c985570f2209a413280a308621d1c31381468f1f15bc31784888c4f15442ab87910aaa1e4c05184310e8e)) (q (ReplayFast.packedGroup 6 0x96413581130e8620c442f833d81fa21c2180c61f0b0d07de0b8830f012103e634284cb0eb903ce0a3875c8177010434f406b8aaa154c03585510fd600d4213884e805b154c2a885550fd600d4134826516ca1da400187c70d3e051c016406b81e603e4035840b081a002405d406b8aa615440fb806b0aaa1fac01a840508020a8c171c7c7085e22920fbc06b0aa6155420083f503ee0d04263849506c103e600480f88507187c317848a80d70024035421b877a1bc40b58528806f155c2a9803700c907de20b863c83a3046c0ed837501861d44277416b8cae03de30f85ae81131254208406b84c20964035808903fd032e14082e4811310141fe849701e6022405d844108720b8a05dc40507fa02ec208841705c9022624b8b8b0872022420840ab882e1042045c08b0dfa1bac07086ba811702ac39780d50f5d0226134826108260552035c3fd07ea01ac04480cb074e0b2c04540cb80d60ff42aa85530aa20fd424b80ca811301ac1fe85550aa615441fa849b0112032e287840b0882131c19283a281130984134815107fa0fd41d383a5011210141fe82b501760b94141863c811709841348151006a154c2a887b90ece111c04488a7056a02ea035c3fd04c209ac07b80350aa6154420083f504d20964045806b02a2219406587b90f5e1bac3b380d5088e022439788a7021e104c34983570db20a041a240cb84c209a40a883fd04d603dc01a85530aa2101406587e30dfa1db4055844701122d8c45383010d260a0417040cb8aa6154406d81d10e01022e2a98551092e1442035c3fd04c209ac07b8551080a09a410d82cb0f5e01ac04c8b630d021cbc06a881300a605440b5406b8aa20b2c3d783fd04c209ac07b821b08020fd4132825903ee21d4180808b10d20e2443683570196043c42c86970e5e02c43c9806a860315542a9840507fa0bdc15d82c10816103c21d828d098e0b5613c82e483ef01bc2a885530f7208541de87af09520a1c01a854707ea09ac12c80d50e5e043c1ab81f711ce14941c583830c9a23842b982f70bf61e9418182ec83ef15542a9840507fa0e3c1c688db05ee0aec160840b081e10ec26484c703ee0b92165c865116607cc449421b8aa6154438086fd0dd6074627e88b2830f154c2a883fd07ea0e9c1d184390946143a0b5c5530aa21dc4386876d0f7e1d9a05dc5570aa6104c23440b9806a15542a887b708621d32055c0db01a61cfa053c1f3164102962ab855108fd022e20283fd04d2098407982e305c20d040a88692806b155c2a883fd04d60984305803501ee1bfa01bc16b0896207201ac5510aae022c3ea8865006e00d4057860b0aae1544202840107fa0fd4135826504b2043c3a080d301aa1ecc3ee83a70746142c05c869d0196029c32e833d1042232446f82e1058e0192045c037006a02bc2a985510aae1fa410a83bd0aaa1f9c2a383fd07ea09ac12c84ab06da022c087874101aa1f741d383a309ee0c7429286530ad60292045c5510aaa155c3f3836d0aa61fa42558037042a0ef408c860b0a8e10141fe80f10b5616bc2b5856f0c1a195c19a852904de0b8403280f3059a208201bc2ab006a02bc30585570aa20fd41358259021e1d0401b87dd01aa0f24409808b0d3a15442aa85570fce076c1ba85530fd208541de81190c16151c202826b04d203c42d485690b26185c06383ed0046023434d408b8aa2155c12c83f5006a02bc135810f0e820f2406a85530fd208541de81190c16151c202840107fa099413080cb014e03c443985a70b5e03cc2b9856f0c22195c1c8852909ee13f422187b305ca07f420b86d8806f00d405785530aa2155c3f48215077a04643058547080a10041fe826b04ca022c055869d0196029c07888730b5e03cc2b786570a5200dc3a940ab811615442ab825907ea00d4057826b021e1d042a987e90aaa1f9c20083fd016201ac05d80ab0faa0c941d283650882137c28740ab83b60dd410a83bd023215542a9854704ca096419484ab10e603c441c80a3034216a405581cc817700d42a8855704b20fd4057826b021e1d0405885550fce0dd4045837f0aa61fa410a83bd023207b405c87d5095621cc0788839014606842d588670ad62c84052c60d0665022e2ab8551014a1f5412c83f5006a02bc135810f0e82034c3d9810104c20b5404540a58aa2155c12c83f5006a02bc135810f0e82034c3d9840104ca02e434e80cb0aa2155c12c83f5006a02bc135810f0e82034c3d980b9014a1a7205cc5510aae09641fa8035015e09ac08787410aa61fa42aa87e70a8e10041fe837503b602c4035832506ca0e9426884f7017212a425683430f06061c0fb40b9842a0ef42928b8109d502ae2b484d10c7213aa045c5530aa2155c3f48215077a046430585550fce151c202826b04d212ac1b685250c9e194c32b85690ad615bc2c986170c1a16bc1f683350de20b2c03282b30fa20c1418086830f8a0274238803d00461d6c34e81d9018d0226130826902a2155c2a98788806f08541de854707fa0fd425484170c7a1d7a01ac5530aa2155c3f483bd006a15a413285470aaa1f9c3278037088618a43c18261042a14a425481a9095602ac3ea40378c16205c45385510aae182c130826902aa1dbc0a48878806b15442ab81190c1615543f3840504d609a42c980350d3a0dd40ed80c50046) (ReplayFast.packedGroup 6 0x159614784cf85ce0a3202dc00f010e1574267805a825706640c085c70255158e0de81368abf12940de81908ab7125c0554559865a0c7a2a2c4f50bed14fe1c583228a7b122408dc1090985046608c8b5081cb0c34072402d823600b210dc119043514ee08c8b2e81e70dbc07941d18a9a074204cc54b013114e62a686288393077c0e444ef8a9a13ba078c11901e103d608c80f48a6f152429e45358a9214fa291c5490a7513ae2a684ea823b152c2914095823a0252048c11d0121031e08d80c68187046c06140c582360312292c54b0a4914a62a585288a43152c29045278a96149a244c54f091114462f285c08a17187c2d9448b8bae122a27ac5d70b9d13ce2eb85a489e3184c2d144ed8c26163a274c62d0bf9139e31685c289bf18942d044cf8c6e15e2265c6470ae91326322863287db18841f644c38c360fb225ac61907d912be30b83ec895718541f642518bc20942246c5df04a100062ac80008917159400041178ab60002049c11d0125042e08b810a83ef04740fb44718a9e2e221bec37d16c1112e18a8b5e87cf07945a0409d824a0272087c11f021d0e462a985388707155427a43718aaa13ca1b6c55509e1044608f8110868b15442a2433f8aa614da19ec5530a690cbe12883ed16aa178a185c5d904a10c1e12885e50bc50c0e27181c706c50b8e00382a685af157c00042a5884a236201bc5530aa200da14cc5530aa20e7c28642838aaa154401a87e108621d5a135c5570aa600d43ed84fb0f51032e20283fd01950766027838f056106a627f84fd005505be2a980650f4213e43cf41138ec613ec3b540f980e601d438840f38232075c06340e5805205a40298774819f12d42618410819b0c541df84088177153c245409b8aa6079c25e84f081330854293406b886e121a031c11d00aa0eec07a40618232084402980f4807b00042b180e48073126419f8326805b076c1ba83ed0b0a030a015c02d007201ac0158005065e22aa01bc49d0a1d00ae2a9855104d610141348261013a1a1401581510aa2154c3e7877100ae00da015c405007200ac1fe82e105ca10ec01e82f7014900f62a88553080a018c01cc02b00de154c2a885550fd600d42028401007200f43eb836d00c210bc21887c70eba0a9c01f8041004605bc342869f023a0c3c04981db09d100f601e8061801a213a01ec039005601bc2a985510aaa1fac01a8405080210bc21887c70eba0a9c13c803f004605bc02087cf0d0a1a7c183803b823a076c1ba84e9012500e601c80350aa615442aa82e30fd500e614e85530aa215543f5803504d209940a3848d0eb900ae2a985510aaa1fac01a826904ca00e4015803b106210bc21887c70eba0a740a3403b805600e403585530aa215543f5803b06aa033a01dc02b105201ac41985530aa210041fe8099105900ae2a985510aaa1fac01a826904ca00ac42784310eba01840a1402b8056154c2a885550fd600d404d84310eba00d41348265028e00e414e85510aa600fc342816f007a008c2aa87eb00821a7c1ba81db0eea00ec2a3811d018e1e3c2cc409b8056154c2a8826b080209a4132887d01361a7c079880d019a051c05d84cf0eb9026e2a985510aaa1fac1ba809a817703e403588eb0aa615442aa87eb04d2099405081bd11de04d42738147013602ea07cc06b11d621f42a9855104ca09840d288bb03321e12079c5530aa209ac1fa82590192044c42f833d0e85026e04d8023007a03ca04dc5530aa215543f5803504d6101413482650136051c07c40f38aa615442aa87eb03b61fcc01a8547101a031c0b782830b3100ae01580350aa615442aa87eb0f8e10bc4068005109d00ae2a985510f8e09ac202826904ca008c04d8685005603ca067c8331062139441a409986860cb43eb403b80a2154c2a8840507fa110c5b882e50e0201543e74039880a00e420082a7007615442a9840504d209ac01c809b0d0a15543f580350f8e10bc418880d010e206a031c40100c500ee004803a80c70a9405487c68077154c2a88051080a09a4135803901361a142aa87eb006a100413280cf0d3e00ec1378063054e1f1a031c375061e05c408e842f0052025414c85890bca17ba01dc5510aa609ac1328401019e1a7c20282a50f8e00a43fe4039806a15442a985550fd600ec21787c7086200e43ae406180d6154c2a885550fd60994130879510a606a441e80a10f0a0664423403d8046154c2a885550fd600d4135840504d20f9c1f2830f060e1a143e78099007e00f4031806100a21d7434f87710e020764108827c80770c2c0b780350aa615442a3826b080a10041fa8269054600ec245830f06060c1c34287d30f9e026416b82fe8077008c2a985510c5618b41b8869f00760d121b8c5970c7e1fcc2a985510aaa1fac2a3840107ea076c1ba84ed018a1344057836882df00d42a9855102de05c43ae803f0d090c2e2a98551068a0c2c01d869e865f01ac2a985510aaa1fac20083fd04ca09840d483490f0a12bc3eb430b8aa615442aa87eb0a8e076c3e3837100460d14057811b018a00d4185859b0bca188413583f504b20cbc1f6838302221d0a1c1c831020a21c2197c0350aa615443e3830b004615543f58371015e046c0ed80c50b3617942f7829904de151c2cc861f0c8213bc035840107fa0cbc3eb800506910d162a9855107ea))) (q (q (ReplayFast.packedGroup 6 0x12940c6426189ba176212cc37b06e1094e0f58382847716f40a541d583aa12b4275423987aa08ea05ec08307ae02f411c810e847708ec2708344843b087402a80590cf5087636280570cd5084e25b821d082210f419f4203873e0afa100c3bf07860c9a015c02b0bbd06a60158394819b00ac06641a3805610220c3c02b04d900de1008253040500ae01b802b081e1884314416f80ce1cf20abc0d50dd100ae01b802b022710fc20840cb8c0e18d205cc22f0a69029632d853481471bbc39980d30f3d0196351870b01b61c1a01bc02b07fa0fd401b806508ce0e8a032c02b0aa6154413082590a262cd40fc4037916618a401b83550c7a229201bc8a5006e229c015818707fa13dc1fa83a1113e18a401b840511420e2431f80b904d618cc051844500ca0b7c14e86268147155c2aa85530145019e3d680d30df500ae033802b113d028e3ef84270fb500ae015806707fa0fd41308259014a219445983a703fe0e3c1358065014618cc21488a480cb154c03287c909f605ba015c037114e019c2ab855307fa0fd4134826104b20b140158897082e054c45580a51166146c1d381ff10ca0e3c3ed8449022502962a885530816103428781ed0a1a0dfc2ab848102ae11fc173806707fa0fd4134826504c2096445a83a310ca22043a38827014a1802054c1bd017d029e1c583208147019c01b840507fa09ec16f40a1809e0ac2034c5cb0301019e033840d0816155c2a886210902226c3158069084222ba034c5550aa210041fa8302806b0e34053402b806a1114015406780d2028c1bf840b05ce019c14c840107ea02a403782f50ef2055c06580a106d1032e42e8865014b012c00b859c8147019c20582990aa615441fa826104b2043c0ff80a5014202a4459886510ba03f405140a18aae154416580a1035102a603482f9104d0296052806707ea10041b440a588161882051c7270e5a027e27c872e80d3102c0524067881602941ab826104b2102c14c835905fe07ec01b85570aa6151c20083fd013e028c19282bf01962c541be806900ce01440048349059612a4054879b0f3a1d8436d84470426086a051c09f08160a642068327056600dc2aa855304ca0984584827f015200140d180a3083109fe165826104b207ec01b85570aa61e6c3ce8797088a18b4474409f84c20964205829903f600dc2ab840504d2002c13f809f119e001c04e82a505961d843b2867908661d1217fc40b0532155c2a8826104b207fc5b681bd035318ac24041878aae154420283f5030e06a421e847f05fe1d1c20e841f110906a60c381a9083a23620c3c1a90aea10ac1aa8186885706a42ba88e707fa0fd41d088e10856155c2aa84290fb20e2c43a45759666127431e4469809e15d2233c4a3166510b62688536854b229c43c8149102d06a627b8429006a06a427c842b0aae15541fe83f5074e1f620d4c4290aae15542a9842b0fc9027e1348265013d00de45280370aae155431e842b085210b43ac84670aae1554134826504c209640a18b0b01421e3443c88ab167e06940cc8780830f19144784037914a189444f863d086e06a4152803708ce061c32e846911662c2c05c4469854a00dc32785570aaa154c2a884e3081a127c23488b302fa02e41f388ab114215542a983890c321eac25687ac8c3315542a985510ef61df430c877e8cbb06a40be863d086e0a9401b82ca830f06a41528625030d0a960be826104b207e20d4c63d04c209640d481ff04d209941308259054a028445a8880854b09a4132826104b22cfa0d4c63d086e00dc152862507fa0fd438e865d03520d5405083a1117222dc1c4828b0c65197638e863d086e00dc152865d0c4a119c20283f504d2099417f816302850a9645e80a1111e06a4152465d8c4a061c05c464f886e191e24a82828c8b106c47b46018c022172141c413082102e632280b88353119c2ab855104d209640b2843705f611fa05cc0b903520a0a322c5570aaa154c32281a909f21ec43da84310e9519162a9826b0c8a10c43aa84fb0e9119162aa85530fbe13ec3d5463f84c209640ff463d883622ba31bc437082118ce2a985510f321f0c27d87c08c5b106c20e88d68c2f185c244462b8aae1544134825902ca0be423f46258c4a18a644d841d1149189621d86208533128c14c45e9833217a2310c5570aa20bd423f461f8096158230dcb7f095d016e022805a8c3313ec592461782121982233c5570aa2119a30ac1e306e1044611e81108027004c00e89088af3055c2bc461396fe2d6a308c2c504ee0abc194837f064d18360d581348c17003c15645fd90da21ac13645fb86260a322f7cb4d0a69179614b85888bc700442ae42ad8aba173c2dd82ac8bc306142e582d68bbf128c193834b0729176e17985b08bb3078c1b645a3835e0612258c519096115961bf83270652168c13b439b84e60ab62b282ac872b0e541cd84088baf179c13945cf8b4609ca2e3c2b1166e0c822e1c43d0ab515ce1c585728b83181418f41b18362007405b45b383b60cba2d8c29b051916be00a89048b53142c12845a786fe0c8a2d2c1990301168e2f380008b431394259459b801e15822ccc5610b9a06022c7c5050821162616282728b0f0c4c0bd84928b0b04f40934579835604da2bac38b051a0b9c2b9c2b10adf2cdc29f456b802215822b4c1630265) (ReplayFast.packedGroup 6 0x130412944d98806098c08f86650cb214dc268836d095212ec29144858806098c26c837081af047c090821f044a1c6c26d808a8107047c27580d3024a19d410486250242035c382802702da075c242808b01061ce41878775023e048412f826700a2014c0aa80648107049408f8675022a11cc23a873501061c4418280f904421fbc30c44858c4a075c092811f01a619d410481150a92089424240d7823e13ac069862501ae073c0ed871b0e761a0626e867a8cfb12f41c8467b8806098c1b844db8806098c26d837081af13ac069811f01ae088410f87110e3604c6098867984c6099c0a140d789d6034c092811f0cea035c198c1710661148e292873c81af045427580d30a4608243c585950c4a035c063466b818e018c19a80250b9d1986223815300c9197601480c68a47047c2a783318c421ce206bc11f09d6034c203826701ae153c249873881af13ac08f80d30c4a049433a802501ae122c30480290e62008c1048403022a0484203830704a2183c07b806301460cc442087368663101c1ff83b701ea0144172826f06460cc2275c62504c6049408f81150242097c1ff826702461acc336822309d61bec1c88523097a12ec36980ad0dea08140e9836f0fe2121436086210dee05c43c585950c5b1e440634485804e05b424280c68a470ffc12f812109d61bec19f8391092e047c35982230c4a101c13386f909261bdc29185070c5a081436984c5082118b609081250cda05c41ba81db0a9a12a408a83070c86109c277454180460a9a291c12109d61bec1ff825f067e0e4424b843d0a2d147e269853689d7047c09086b30446189410584eb0df2076c09081250cda0454203826709261bdc0b8830f1656048413384070926109c37b44eb8416152c08f81210d66088c092866d0c4a09142018263022a101c13384eb0116124c1b883830dee134425481710a46197c3328b7f060e14940e983b50da6146626086f489d7146420183f704c6095c26c834506da10f424b8514848b0fdc12b84f70a820d1426c8244870f047c0908386848b15041ff825f09ee0cfc08f81210c5a09141c3c0e101b613f435c424589ee0fdc12b834509a204940908645048a0e1c31980d50cd20c3c18286e508e61b7a1c3c51b06ea076c1ff825f09ee0cfc0ab854b070e0e0409281150242101c133861d0c82124c275851f065e18fc06a866902e21b9231fc125023e19c40b88728848b0ffc12f84f7067e055c28d83f704ae0d14268863f0489191608f81210e5603543734157823e04840ab463f824a048431980d5045619a4365830f08ea1b92319c125023e19c418783050e5211cc391451b823e0484091868901aa1a32122c243048209141c38381023e0454090840704ce0dd430e86410c5e124c275851b09121ca406a86e48c5b13dc1fb82570a820d1426883ff04be0cfc092811f022a101c1338123092618f431987270cfe1eb434a87ab0f52152c10a81db06ea05c4187862d16f20c1c07f80c28c67049408f811503de07c431280d30e761cf433a86330e7118f609281150242048c37186fb0df219b434586f703de07c4319c54b03b60dd40b8830f060e18b6321863109d6146c244462b8df2034c39d462781a60ef439e4625823e0484091868f01a61a2a2a0c3ff04be13dc19f8125023e048420382670116185425f867f0a8205c4314454182421b8c1ff825f09ee0cfc3d683bd042a047c39383cd045e152408a840704ce189418386650a821344313862989261ea2313c11502461a54092867f0806098c187832f06ea0dc43d5462582461a542018263039e076c3c387ab09ba0dc2310c40704ce124a30cc0930ada12322d4c0b1039e16a40854615823e048427f84fb02dd12fe08f812109f2055e0ab872c859706fc250818d094206fc21e854309c6079c16584bf08210b2e0df84a10a860b2a300c28d051e0ff22fdc1e709820e0a2efc04b091517660e382de8ae7013c2b945bd893a10e428b45a1881e0e345a5459d857e0c4416045878872125c295851484f70c442518201094609ec193458386422ca42804575911a107c47641278292049a2abc125023e01fa2aac4251111154e092811f0aa30bdc03f454790c6011c24144d791320a4c40044b79112109446644ad818612162ca878a8907205423fc0090893098c12f826704ae2112222c25f04ae07fa219c2150a4910ae17c807e8853098c133814683cb126c0c641dd83ca077409a440f871a0c8a14ec01b05d20a742ae43f182e20c3c05d436b83b60dd4062858301250d9e1b583f106cd05ce0ef81728813076c2754405871a0c82200c4e3069e0e0a1fec31f07eb2c9c13a43db85ee0af21ebc483090a10f411c43d5969217ec24943c3851a0de415443a18a56143a1cac44116850a4621f82f90579070e0e1813683c3078409a4273852209ca13fc32d04fd0dde2898517092e0e421a4c48702ea124a066c28d079e0332192c2c704e504461eb81108607186c29240cb8642032c2d042ff810e00ba16fc163026d0b2e271837b07050ace149827285630e2415840cd86f20332158c2b1054b2cdc19141e383c618541c184d705050a762dd8b6a85330f641ed848682ef05dc10c81868153047c09180a884ff09dc5938320821b0f5c086427b86ee09b61e981a284d712042438587026509a6252818e84cb)) (q (ReplayFast.packedGroup 6 0xeb41b781d310ae0e3c1c6884b066610ec098860f169e203c5bc84af011a031a1f3c11f02421aac11783c902ae12fc1d883e70a410e4603385870952218c221811f0242036c0708331011613fc1e3822507221ae4105811d07cf029432643918246048425d84bd015a215a0cdc11f0242218c03385870662022c35982230c4a12a408a81ef0c2a07cc25e86d303a62d6c2e8819a86ef047c09086f701a61ce21b9c67b067f125431b433187ee095c3278344854b218c15287aa82df218c08f812102dd0a9608f81210c550916431811f02421e1c38c80d50da908a62a18516842710e4230858e841f05c424441f782e20c3c29e41d586ea16ca098c2db057d019e033886281770a94157409f813e13f427d873e813f027c39340678806098c092811f022a048412f83ff0246091403380bb01c2036c34386670c421ad42a7830f026207540458377044a0cfc29a86b90cbe196c1d8820b16fe12ac292837509520e0c35b41d58262048403380bb01c2049408f80db0cce188435a830f0a9e045412f83ff03ee07541f8862f0c3a0ec41d686b90d620cfc1c88507019d075603380bb01c2036c0fb81310242049408f86670c421ad418781710a9e048c34382450806098c08a825f07fe099c10784d10a860cfc47a86b90762082c22384af096a18740328b7f16a6149425483830d6e076c21881d504a21a84353821f07ce1aa40df8142841f048408f840304c60dc421386b683ef048408f81230d0e0dd424286b68263048403380bb01b6038408f825f07fe04c410582050d721a9c1c884c5042504c605d806701c2036c08f8121078e022c1e286af08fa1a9411081230d0e121435b81db024a199c31086b5061e05c408a8427165502ee092811f080e099c098867108f61884033851b03ee19141ba8115023e048409886ab076608a405d808b078e187431781250ce21ca41f8811f0262019c0fb8645084e1ca205dc40704ce124c08f81310452019c28d81f70c8a0dd409086ab07660454107861d0c5e1ca431f842701750c0e5bc80c6841f019c0fb8645023e0484098824504be0ffc1338385078a1c8c239872908f20b54107833f11ea19840ab420f8a86083a16ac11f05160bd438f842f11b9083e20183f704be0ffc1b084a30a2a0c0c19341f78452047c0988067024212b410781f7078e12140454229823e04c420382670a9e0cc2107c11f0262048435580670a36100c131836f06e61c9438f84850116188431f82d506e20e0c2fd84dd09761c4c38c8157041e074c114853a85ab047c092867102421aac20383ff00a2015416a8720895b047c0928671080e099c23dc30f066107de033811f024204c435583b3022a187425783ed0cae2cb45a78b7903ed0cc6249872883ef019c08f812102621aac06c83b30a360914201826303ee12a41c141f7823e049433881210d56097c1ff84330e5a0e4425d84bd0e4a1c4c0e9820d0cba19aa098c1250242019c06a86690c421b94187811f03ee022c2a481310792146c122840304c6045412f83ff0a6a198c1bb833f02ae0ec430e83750c8a0cc41c1437784be0ffc21e8376866312a432f8b7f0cc6045409083b10a4a1874107836f0d9e130437041f78242019c06a840704ce07dc24986e483ef04c403381f7095a049409080d50cd21b2c038830f02e2153c1e4851b022a0dd4198861d0b8a18bc0ac841f01750cc6090825f07fe0ec43748331067d07de0fb80668663141c19841f7824a048406a86690792146c23d847d0dbe01cc19881f7095b121432241f786ea07da198c12104be0ffc1d883ad0dd21b84181c0cf072107de09281210cd20c3c0b8854f08060454203861d09560fb43178b170ae202ec1778093085e0a1c01182a70db504c6092812100ce0354334851b023e090c117810301fe08ac113808b0d961b5423a84db0dca1914187836b004e04c435f4083845e08ac04584750ee5019e041840704ce019c31441538f4611dc3b940b9879a02e2033c12301061a5403387ab06ea076c19881210dc6049433f811f0e4e045412f826702e20c3c0fb81070422054c3b141f782461a54092867f023e1c9c08180ff0456089c1b587730f0e075e011802702e61d22083c107061e05c4197825101de0c0432881f701fa030a083c171020d03ce0b8837503b608540798107820e040425640f3842a0ef4187817106ea076c19780ff0059019e198808302461a5409081250cfe047c3938245080619f407981d7039e074c3a487870eee188426d87a901160c3c1e6825302461a5409086e3023e1c9c08a84a9098212f43d38067076e0dbc18143318106101c133854f0c5103ce04186830cfa0cc4091869502421b8c092867f023e1c9c122840304c604541288b5b0ca22dfc3328749004e03cc3d384eb0705199604186830cfa0cc4092867f048a1884332830f0f511a0e08f8727024208bc113808b09b61e1a33ec12101061b8c08f872704be0ffc10682150eee19f4033466582461a5409086e3023e1c9c201811504a22d6c3288b7f04a613ac3d383b706de0cbc08080c28c3319441b9865c89d712a425d8067077a1492198c1250cfe05c431087a881070914092811f022a048431284eb01a6082433a808307be0fa41f1836f06ea1cdc39d80d7090a022c26c852306620c1a291c403023e075c0e987050e2e) (q (ReplayFast.packedGroup 6 0x1840b780c3076a1bd408f88630772028c1ee86e30416152c04f86b30446048c34581250cda045403985a90dae136c15281db091a15b427480930122008c01480510dda112c1be82ab050e0bb2063c16f023e048403086e310c6019c1fb825709ee13ec28e808b068a10dc32388a88187048403086e302de082c2a5809f023e1acc11181230d1604943368863022a030c27d808b012a1bcc03983cb0b52075436b84db0549025627b83f704ae047c090886302de018437184fb01160d1426880670806098c04a84790c8e0e0c31e40c382420184371820b0a96027c08f86b30446048c345886300ce110c2018263022a149c32686570cb2196c18381cf03b6074c36b82a50da6136c04583cd0a6e1874268836f0a320db204fc12100c21b8c08f86b30446048c34581250cda218c0338443080604541f583e506120c3c18280a306ee1bcc22f844f08b605bc36480950a4e196418381cf03b61b5c0f182a4812b218c08f812109f6018e239808a80c3218c0338443023e018c31280d3013e030c030824103e2035c1528375012a05bc31380990ca61654063886300c6034c08f81250cea189404f80c300c20884388821f01ca1c6a04ac86300c61894069809f0186018406b82a506ea047c090822501160884388821f0e36049433a820900ce110c08a847506ee0c3c04a806508ca1ccc02a83bb01da18bc18085f90c3a024416782eb08fa1cd2076c125023e19d4187820e812b0c3c029814b0b7e0c0404a80e58046009c0b987048187049408f886300c6034c33a80670242153c2a583770e7a116c22e873300da01543f6409f824a047c431806301a619d40b381710e220ddc23a8125023e218c03180d30cea05c41bb8067024205a4032845d02de144c04f88b080c3047c431806301a6082431281150242097c1ff806107be0f8c1b783750e6e0a94242852301160c1c26c84f70c2a12ec19e4061823e218c03180d30c4a01840e781db0e361a04152408380ce100c12f83ff013612f42de833c80c3049408f886300c6034c33a82090c4a100c08a8121080e12341838b5b04a2042432c8b2d0ca2186439880830186018419783bb076e028c06381190e6d0186431806301a6047c09286750412019c22183dd09120ddc030816f0a4e027c239847501f21cd2030c125023e218c03180d30cea019c090845d00c20192061c11500c608245ad8083091a04242b68125023e218c069867500ce110c090809100a6015403280a308be083c1bb4083824a047c431806301a619d4104806708860484184830f01460ddc22f806500a608ea031c86300ce098c092811f022a048412b81230e4e1a5433f80ed01ca054c152854d06ea018c20985870666022c11783cd020e1ea421b80830f4611dc3b986470822059c038849b091a16a4273824502b204b40e54083822a218c08f8727024a19fc091869502a60a942a6837501ca03b4090806700c6104c2c38333011608bc08387a9079a030c221830500e6020c0b4876308ba05bc1de861d0cae14a2041c48d065e15b4077809080c7048c34a8153054a0dd42a680e501da049433f811f0e4e218c08a80630f5205c41878107020603fc115822706d61dcc0eb824480c7047c39388630242020c0a982a50a9a039406180ed024a19fc0338443022a0484126830700c619643b18053103e01b422d816f077a14a2126c1230d2a054c15283750a9a030c07681250cfe047c393886300ce110c08a812102d2059c3b1877307e2117c23a816f0f3e022c1de852906120f3430d41538806098c1c180f380ce104c1b940e5818603b4092867f02461a5408f872710c6019c2218115024209340e781db03a60914152877709b6022c1e680e5097a13040b787a7077a0dbc294821b0cae014c02a861d0ec6028c187845f0f510396091869503b60a940e7824508060982061c1230d2a100c25480c3039e076c12282610549030e092867f01e61d8c0b480ed02461a54431811501860fa41f1837500c20a9407b868304a1030e092867f01e61d8c029816902461a544318403023e048420380e50f32030c1f283bb076e1dd405187a70233008c42040c3824a19fc091869501e61d8c0298169095203b408f872710c6100c08a806104fa16ac07b80270b2a1d24061825301fe0a942a6825081e712a407681250cfe048c34a811f0e4e218c033840304c60fc40b7854b077a018c12581710f520e0c22f82a50f3e0dd4184805501ea04642d581010b2a030a031c3f102de049433f811f0e4e019c07987a908be1e7c184805500c615b4048807100e6054a031c1250cfe019c1f8816f01e61ea422f879f01da16b403140f38a96049433f81230d2a047c39388630806098c08a80f307060a921f8c0ed024a19fc033845d08ca1ea43cf805507760fc42d680f487e3049433f830f02e2019c221820d82121222076c86300ce091c124821101da083410a87630eee1eb422e87a907e2049433f830f02461a54201877506de0dd43d385fb05490fc6092867f02461a5413182670046009c0a3874887cf14a4184861a87230484092866d0dc6218c033816902e21b1c22e837686670fdc12b833f068904c622d84be82370c3c08d8470811b218c1c8851b00ce161c2548443024a047c08a8121024619a435583310792022c2a483e7097612f405686e10d9e) (ReplayFast.packedGroup 6 0x20a01dc86300ce00b42c38061070222c2016c12100c2218c01680d50a36024c1d783ad0dc20254033886300c200b406a8121024a19a403186e5061e05c4038851b03b60dd4221803b01fa03141068596812b048404a86dc807704940908669061e05c401d4095824a04843348403080e008c01488410db5024e092812100c2218c01680d50cd2018c37283c900e2146c1ba854d00ce110c08a842702350246090806110c60354092866901be01c428d81db04c6099c0118025028a05cc2b0812d048a173405881830365018e090806110c600b406a83c900e2146c1ba854d00ce045404a80630d7e02441f68b790a36076c1ba826304ce18b2048c06110c600b406a8121024a19a4038851b03b61534033811f06120c1436e86df08be1b0c2398169011608bc048807280c7019c431806101aa025409281210cd20f24038851b03b60dd42a6811f022a024c18483050dba1b7c22d8157013213e4031409981aa04840928669022a146c1e4809501260c2436e845b02ae117c364802702da110c039852701fe194c2ca80c4812b04841d883af02ae116c36e4093804e05b4041c08307da15c40494073824a04843348443022a0f9418486dd08be116c3648157060e1964293402d823e0494338886300ce0484039863f02d2059c032870f08be1c841848475005901ce030811f02421aac1d981250ce201c4431851b03b615340338443022a01cc0458091005a0c2418783050e421ca4391845f08b611dc03281570e1e0844293822d0c2500b64318061023e04840458091078e1aac1d980710a360dd42a680670886100c1fb811504be0ffc30e86570132055c19e84390b7a145c251802d015e0d92048c25f07fe13dc19e84be811b00a4186807586060fb2039c061023e048435583b300e2218c28d81db06ea15340338073023e04943388403022a101c046872908e618cc23a872309560fb43878b1716f20c0c03a82ef0cba008c14382a70e3d0236221811503ed01ce08f886300c2146c038806708860f841c283c50e4611cc394811f024a19c40ed83750806101c16a820f0c5e18c430c83030a821c7a038c06110c6100c131811f00e2035406d872b070601c4431806101b6035408f80f30e5501c603088630806098c038808d070501c608f81210c8a038435b406190c6019c2018263024a048403086e30cda01c40b481710d8e0ddc22c8073054a0e0c19f837080e7019c030807110c6048437181250cda05c41bb8073072205bc0b486c708be1bbc1dc830908b211440b686c102ce1b34125824f023e1acc091868b0886045412b83750122031405780b102021b5c30e81c90cae14e406186d281230184038839102de0484092866d02d21b1c03388630dc605c41bb845f0dde0ee41848249049e047c3598443022a164c2ca8b7f096a149c1e580950de5020e07e81050c760312039c121024a19b40b680b880e3047c09080610d66048c34581250cda1b8c431826304ce024404d80fd00e201cc36686f308fa028c12382050da6020c1528375013e035c062409f8242018404d811f0d66049433680710d9a01cc379847d0dc6218c045809f020a088c05285908147047c090886300c2024404d86b3024a19b403886cd00e61bcc23e808b0a92027c08280fd0dc6088c091868b0806098c08a80c701da0a94051830b0f16196c2ca8537018a13441b7836d09761bd2076c37503b61772063c12100c204943368123018e1a2a06bc023004e051c360409f8242018408f86b310c60244371822302461a2c033811504be0ffc04f409b8122048403086e310c6047c359822302461a2c033811504be0ffc04d809f89ee07bc19e84a908260ccc045854903360a941ba81db0f162d4c04f409b82460484030868b024a19b404d80c7804e02e636080230851027e204841b09dd026e048809f02420184371811f0d66088c092866d00ce100c131811501260c0405c80c7054a0db4051809b0b0e1b4c3fa820504a1031e090812500c219b404f809306020244371811f0d66088c091868b00ce098c08a82570a9a076c1b58251015e02c410382050dae1b1c36981cd08aa118c061c189082102e6090812500c219b404f80930afe196c18086e3023e1acc11181230d16218c26880b9054a0dac05881010dae14dc270808a8173024409080610dc6047c359822300ce045405180b904a2081c10286c70da61154231808309aa104205cc12100c21b8c4318067023e153c2a487f506ee022c21c850508ae1042051c1230242018434581cf03a61b5c36984db0105024604f812100c21b8c431811f0d66037411181250cda05bc06183dd07720ed405186f5018e02440458513017203b4049857f01ae196c21640ed8246048434581250cda00a401286ed0b9e039613c88ca81af030c063812100c21b8c0b7820b0a96047c359822302461a2c03384430806098c08a858106022dfc128811d03b612a41b682a481730184090811f0d66049433680730de601c436688630122022c06180c7013e1b8c033844308ee02e430b83768123048408f80610d66049433680910de6035c038847d0d99035e030812101221bcc0b780c3076a1bd408f88630772028c1ee86e30416152c04f86b30446048c34581250cda04542d486d709b60a940ed848d0ada024c01180290dda0a2c1be40918242))))) (q (q (q (ReplayFast.packedGroup 6 0x13c1c58b1281b7013c06d4225858a087a111c413156d08861c58b66843f013c1c58b39014f0cb4053421b8a86143a109c41d1541084620e89d4841f0f64087420d808e122a105c16304d508262a1826a840f066406c4205833226a2101c0470ac107de5248149126907c619689a883df03a427885cc83c7107453c41db83560b7a0ebc41d156d075620e8a2083a710744d241cf8036187a0e6c41d150d072609b81df0265063e0bc818e836707cc2d0407b81fa01ea0cdc41d141d01ee2bd858b00f615e405b418f826604dc0ef814683130a5c09e846c82e702cc5904171838e04d20b7c01f017105b620e8aaa82d30cb4045c38b009e022a0b3c41d145d0566209840b0a860d245984157847a043a0a9c4b90a1d053e1f783f906c5053602789528223044405f414b858a0ab20a2c01f0ac1039620680e482630a4c2e7411b8462046a08ec2c10b3a09b208dc233026d04662a1850c822b050409a410985e6123c1eb410792fa106c4c1410592e6040e20d897880d304a403485b68203108420e898e81ff053c0a68186819b159c27a80cc81f30e2c2348321051e0fd2079c5ff063d03be0cc80cc81db16d42f384c9025209d421a84b281cb150c27140db87160aba06cc5b901af1734066c0cd0251033e20e8972819b04e43068180818f06fc0c640c58c120c7a061c29f051902e605280b18c1214fa052c04f091502861c580a08147028c211841b12c9028e4b3841f131d027e17882d10579026e1cf807104f60b0204cc961083e262204ac6050809024e20f897c81230e94013408f85ea0af4046c0cd0581022e30283208107013414e4075842a086a039c3bd086501c6220820280cf129c0c84065894e063a031c3ab07de0ea2030c15d026d00ee0e38136805b12840e0818c804f047c09080670886218c030802701b6038401d808b00e200b41ee83e1078a1abc03186b90416149c32a81090242049408f866708e6083c35a4063823e0484431803b0116018401380e101b6019c092866700c610e4282821308221ab4231806500da015c40a406384be0ffc031407184be0ffc27b838700c70cc419e402d823e0484431803b011601c4030802701b6048c070868706ea0494333854d00ce110c08a8063047e08843528073005a1ae429386570c3a0c3c23a86b4805b019c038854d10c6018401380db01c2047c09181210d0e0dd4031823f0076022c03980830a22090c09286670886045401684c302120234356808f00ea0192047c057029502360168443023e04840464073823e048412f83ff07620ebc1d686b90d5a1ac42298213019e0cf2031c11f0242218c0388061004e036c09180e10d0e0dd409286670a9a019c22180630c6201cc032820702d2020c1f283b1075e1ae4356808d88b6122435a40838cb2110c08f811502420fb4293802d0d7101ce0908125023e199c08a807307da0c2418786ad08be1ad2039c11f0242020a031c07110c6018401380db023e048c09080e10d0e076c09286670a9a019c08a807300ca018c041c3b1075e1ae423286ac80c7218c090811f00c2009c070811500e2153406d81250cce048c34381db00e601941ba80670886018c35c807588ba07dc35a4073840e05a4183406380e2218c030802701b6047c091812101c21a1c0ed8375024a199c2a68067088604541058527060e195c0b881690c3a1ad4032830908be1ab201dc07110c6018401380db023e048c09080e10d0e076c1ba81250cce15340338443022a13fc1e3822500761ae41d8820b0a4e195c32c861d060e0c2418781690d5a1ad422f80648077009c1128061078e13fc038886301b6047c091812101c21a1c0ed81250cce1534033811500760ebc356845b08ca1ad40328171040e17ba01dc06710c6018401380db01c200b411283c709fe01c408f812302421a1c1ba854d022a12ac32d851e805b0484092811f0cce0c2418786ad08b61ad2013c0710a9a01844318067024a047c08a81210a360dd40ed802d0826161c01380d5076619c4199808b078e0234030811f0242218c033802d0826161c01380d50666022c1e381250ce20ecc25480710a360dd42a6811500760c2430e864100c500ee0308863004e035408f812100ce00b420985870666022c1e381250ce203641d984a900e2146c0ed83750a9a1c8401d807308be0194108805304f901ce08f81250ce20454394830f00e900ee08f87210e3e049433883750806101c01180250b9e01cc154863904f22d3c19a8724804f019c016858710c6018428d8125023e048433486ab01be00ec01480250db6009c1d783ad07021b742e780e50dc1009e0308863023e048435581250cd2146c033802d0826161c199808b045e0f24254807103b60dd42a68115004e01cc32086430c3a0c1c184830f0dba1b9422f845b0d9101ce1ba806389a61022013c121024a19a443180610a3600ec01386bf023e1aac033802d0826161c199808b045e0f2403883750a9a110c08a817102d2059c04786e50d861b2c255861d08ba174c32b81570a72024201dc11f0242218c033802d0826161c199808b00c21aac1e481250cd212a4038851b03b60dd42a68443022a00ec03186e500e609240b486c308be117436e83e702ad01ce09081150a360494334811f0d560f2403186e5045e020c184807302621b72031c171061e) (ReplayFast.packedGroup 6 0x28ec1c7838d147104662538326821f0efc1d340e380fa083c04040df894e0632063c499064d02e621e8118816f012416382ae81670dc4520409f865a268a04dc441013501d62a58074811b127c063408b887e027a019c033083a022c019816f1541022e019841d0066007c04586090bd6103c1918abb06fe269422082bf000a0b0c159891c811708344a08009134900f62128a46806700cc05c803d009e063c046808b016602dc0528abf075225d205bc0df0206005c05b80e281bf2ae41d4897281170234045803d05aa09bc06f81af021209344bd408d811600f40c7808d03da043c059817303de25d20b9c49d063a10e42a1835b0b7a05a6125850e821f063c16a826f1582042421b864712f62b1400b816882130b442b4810901f305ec1ea403d807a03ce1978aa0814b125c21c8282807b02cc052896f04821824062843d1342043c01e40b3817a022a052c0a506062aa2052c96f011602940598047127a00244d040a584de0d141778023051a0f0c18c82d08117090c04580a501bb293420d8a46814b090c06e808b811a07cc0f6808b149e127407c832d1496029412085f7045a10f42a183a11491029624e887f06b603cc21e8543051a2cc41a785170a1e0c641e081a2811702340f9804f003a0a64052808b032617dc194832d045a107c55d8ab704462ad424e833c82a7298c20f8afe821f07b424e85430b4e145a076c21903f102e61c080b904820c0c30485f7021e0234053822d03da2a7454c8a97093a14ac21c821a81730db4087896d145202340f98a9d152a07b40768a99093a10f40b180b8821f00cc54840b98a86143c295826a811b02e41c5804f02e603a4042c59f0c0614fa019c033010a02340258017016e28d40468241018a05d40258017016e2ae2046c26f063a02bc082808d05ee110421d828d06f20c041b282a907de0f3c00182e5057502161c0803382a602141cf843f021e00cc0ba824482ff0bd414641758096005c00085b5035a00f40028175027a04a40bf824c835b210c04741759002023a0b2c297027a0bfa019c26f063a02bc0198825011d043e128826f063a02bc0198973156e191c4d280050012250448e823d156900ce04682f706b6057c220828d069e043c18082a900661542042ca29010a0594025896c82cb10fc0428a9501da25b400b824512da2a644cf8303092a00f454e81ed0a86145c1bf8b66810b10fc0a9815f015e058c17c823b0109054e0a9816502ea06b452681af049a028a0d6c553011d05d60b2815314ba106c52f416582a6037606e833281ef107c58340f581ee03d20a9c3ad035a0db4205808d081a054a01ec01700960b5c2e5858d065203f401e415385ea150c598848702ea059412a8237046610040a980e4875b0e540d643ab86fe091a0d6c36d035a293c0d6831d04de0c0c1d540b3871a00d40598b668757256c4cc82f7051a0d3c0028301055106b61d581ad00690eae20f8aba8753005c05b42b985d215ca0d8c42112450306173843f057100f601e80c10305038e5618169154d037e56382d5154d037600e80df016e17342d180dd01c617ca06ec01d0362037405b43a5803a02e216ac38b009e07cc05884f309ea0b540524299803a0a62066c0cd01890e7e43b808e8737011c16a820c872314ac5a34387884229f21c2c421154d0e0e210841d15710e0654d837d88362a520e2c4211571057e0e2815f026d0dde2108a1486eb1074535437388422b1a1b8c41d148d0dbe566841b15950db61278a4086d70e3457d40df803a037c2b0436388362622182c32d0609042617d82df02c600fc146837902120aa21a4c41b15a106ce026856081c3106c53340df89da181c06f40b7835e0b5c5b3858d0b9602dc07085a2816702cc0d94345925200fc4c64343802e0c260268308867f28d420d8a2e84a30cb412880c4867b14ac266433588460cce20f8ab88663108c521432f88362a9a190c3a3004d0c3e00780b884f709ec52241a588060ffc1a181a4861b0ffc1d2430b81fa03a213cc01d04f10536026814c860b0c14300430987122d9a183c41f13e507f619683f5014d024612b83ff04be07f4048430587120b9c2e342eb8bd617dc17540df81be06c2126c04b002e0932181c38d03e6091e025801701fa091c16b430187f60fcc18a83a505750bc60f9818485df0bec4c642ed88462c12175c2c5009e0e6a16ac0e901660612168c2fb02c60f5c16f4259809a0ab20f3c4cd098e079c12c42cf801e177a047c43f011d0b0620d8a14854b106c4ed429f956206e620d8aaa822b06e408a429d83da061214cc1ad0b3109f620d8a7c84f7107c5554279835a1782136ca5308362962130c2970022173a129c41f15ad09462b384f501dd088e1118ab4849f107c54a424d81fa0b5c2c680b681e70bec4ad40ed865a066407680f284970f041d141ef848202c2075c1ef030903060c980eb015a030405a41a58246097c0908263034a02b2124ca03083e283a122c2410189063e1628244817b0bec0b182df0ad200fc0c780bc807f0bec0b182df0ad202f401f828c81b70b142b780da848f137c074424581b611a42f8828f0bad090e1218aa0811b154c0464243883e290a120c0170bbd01ee025801700f6045a11fc1f31539037e06f8322847b0b3402dc14900b502361ed82f7011908ee14c810e845b)) (q (ReplayFast.packedGroup 6 0xda41fc83a682af06740cf80528283181c2ac40e3858e09fa04bc09701c501fe03f8157010102ee2098140813f027c05d8aae8347129c0de80670319037e06f80678236019a0c3c33b018d046e10b811b00c2061a0d0c923083624720c9c2c516220aba0c3c1dd00a506060d5824c8123105c19d849901220a120bfc293002a0a22016c1a1005905ee303853e82ef0f3c1d3416b883a24720aac41b15410546563841b1575050e2108ab0828311ac2378533027f05ec0ef80528277150c21e8480824b0ce409d83fb07f20a2c0918339024904ee1428125881a0c9a078c339066e03c2091c2e3050901b6118806c82430c5402b411f94522a5c0a4893a823b27bc4dc819913bd03fe0f9892481e30d4402b40d587a60bcc02b40d382d603c2068ca71151e07cc503409f813e267205dc1f1151502d609f814100a502be47e8199120102b624e843d0451026e02682e90561022e045839700ad023e0c8818d0236085c029401d803a047203dc01d013501e600e80fe80db00740bb402b803a00aa02cc01d0351015e00e81a280a700740c34043803a023a014c3890175009e24585ed05110076421800d0039009621f8b1c803b009c426800500b2009402b805300da154c013882f002e007401482db103215742be80fd0806101c154880b010e01e2013c025112a0074161805904c22004056828f004a015c03681250246010c33c828d05ce01ec01340ad80a601b42a9802501a2007402c88950586173a02bc0570ffe001441b4079899e01e202bc895004a0074161805900ad00a602c801d112a0b0c012840707fe0b9400180290ffe015e130886e8053225402983ff080e00741728003001201b42a9805700b20b0c2e7828f022e162c2ae857d004a02b441180fd051a02bc173802900f102be05a8024815b007420383ff05ca002400187fa80db226402c8025003e007444a82c3091617ac13988a280b3218c0258027904a009c029c0590466007402c889500a60b0c01287fb04c2213202cc3ff080e007400482e080af02bc0124053880e0ffc00e800305c1009e17c8556803b2254012825f04ce120c0288057003a03f40a88052803b009c00e8071004e007402b8483088201140128017057e0dfc12b825f04c6099c5b385fc80af218c013801d00e2015c148882a80af00740138441057a0bd400e802708820afc1bf8483008e009444c8055803e2d9a029c05300a9007600e886280a7049408f812100ae1ab4029867280af049408f812100b2015c333401d9086007403682030b72048409180d5015a064c43b80050252034c40040d5803a01b410685eb065209dc163889c80fb104c1c8401d804a007443f807d004a034600b80110ff2001441140af8022005c3fc406d824a04840368814804f009c10d4065871e091a013c29110c60194012825f04ae07fc41283ab004d0156092811f02421c2435180550cdd019605781ed01a201940c98547089221dc0028025100215ac2dc812901a704f445140d1804e0fdc18640af84be095c0fd88910436009c1bf8025024a047c458886303e6091c21588248153104c31b4025804a216a017c245005d009601280a90382090c43f4025912203440128357023e048c05780bf038e0952057c02502fa098c08f8257024602ba068c02506b2092a036c23500d902be05f8359039502461408326804b024401280af01a61552048c0af012200940be811f024602fc0d581c701a2098c12f826704ae20fc010854716ce15841bf85cd053a009a069c11f0246071c05f40af804a0a1c0694091815e05f410c8090815f009414380d3080e100c0128287054612a40578263024a047c1338123017e071c26e80d50826050c249804304760494091812104be101c1ff8267090601441728155043a1ef434c87bb0e9e10c40e840d582fa02441ca811f024602fc0e383f707fe0e8c01381ed0246047c05f81ab004a0a5421282371641034e20183f706c10096421802504d2100c08f84070246034c05f81ab01aa0ca41a0831f0c1213d4002818503da0a0c154817e81ab05f4090825f04ae048c05681930302173430380d50645034e20183f7023e0484091887b01a602b40028193017e0d8440381ab038e01a409d888281a700941348329068222fc002823b07f900960be802501a300340d2402584d2100c1ff8347106e21440be825f04c6069c092811f0242099c091883b0332034c1968849000e1fec4268147027a1c0c35e86770d2204a40688025161d03561bf81f881a7047c09086d10e2a03540698b1e84d323341af82688433156c220821881230fdc0484295823e048c05f81c706be12da141c3f707fe0c820e0c11f0246070211dc23b09ae22fa134c8e50836238a12ac8d508362342125c4211159091626581168487108c2ba41c1838202fa11dc4d711860a54401421987ee0ffc10c4237910e22241c5886084330e8c10c423584ce097c23f815084370fdc1ff83a7043508ce425804f106d02e624e80b884371114013407d824a047c0b1807c82630054098421984be095c0fcc1f9004d083e11a81fe83eb0fec15341ef837e01820e1c1f504d106b60d68a1b06d62be20d6c1ad15fa0e3c50e41ad87160e2450f416182c2070a0c7c04b061505d60ba838b071a2bb20bacaf3071e2baa0b9c173140227fc1c489fc82e7) (ReplayFast.packedGroup 6 0x2144ac4159806626d2061c1a903a203341c5809f0056030c4ae8b5d015a07b4123835f137d030e0fe80cd035207441c5809f069e00ac0198b5d06b6030c05683fb03da043c1af8b5d02b2271a0fec1a9019a027c0e8895f071600ac5ae80ad03da091c1af89c0835303341c5809f069e00ac1af80db16ba0d6c06180ad07f607b40d489cb048e25a20f8c9e30c9e27920d4cb5d06be00cc12889d902b30564173857281b7027c1af80cd071600ac5ae80ad03da2734123896a819b027c1a7802b16ba0d6c05680c3040602e41bf835f03da032e0158971048e274a04fc1b3013e08541c580cd01b6032a066ca3301c6000c49940cb892e02a4518409f836608541c5804f03a2027c234828f03260334065826c819b125c05481a914d1032e5268a470196292a04fc1b3042a0e2c0278469051e064c066809f03fa07be56e841b15c9027e0d98215009e0e2c234828f0326027c066c43d0952125c0548411040e088a04fc0050056027c10280cc836700ac558802b03710426015820d15e1032e1968199019502d602780b480570d54015833501b903e64ed805788362752015c10900ae0bec16f80f90056058c11c806a8213042402b41af958a169451b40f181e2279a0a9c0b70bea17dc26f85cb0735040e1638b11016d03de022893080af010c02b4099883627da02bc10301ee015c04c805700ce06ba07bc05701ee06cc1aa8152836703dc02b833081ef015c0818357094e019c0c881ab01ee06044f840f780ae040c253819103560d5c0c080f68207015c021810306aa2b4c02183488207015c021810306aa262c021805706c506be1b1898a834f010c07941219606106c58041038206015c021835713a1040e021814d00ae0d541268043035e2a9a07bc41b13d903c620d89e081d7108c07b40df94de106c53540b583e60e3c075405783a20aac078805706ae0d54090814d0206037c152405380a6057405a40f186aa0372015c5db01e200aa0c0c24d0299015e1aa8057020625cc02bc057002e048420d835713b5015e02b827d0241015e0f88181024206cc0f78057034d081e20d8abe83e306040908207009a12640f8841b043a2afa103c27d036607be20d8ac3040e28d20d4c41b014a29b20c0c355149a106c09040df8302037a02cc4a300b1024620b80908347013c0d4405f85a6017a090c1a303de0d5c53c805706aa04820f7c3570346083c10e8973150e07bc1148ab4841f0d5453c8121824207be4b9801713a904864b98a2f13aa2ae40908ab68347291c15581a301be06ac0a6820f12e50746212841f03a207bc54a41d1883e0742124caaf014a2ab2121c22114e107460e88aaa847f013c0a6423b883e2504001891c83a308ec20f823f03a20e940a6423f83a22a8211dc425066a107c54a835f13a908de0248220846b06644ec4047808e24f2110c48b0bee0b1c2b280b680e72a640528a9680bb00042bb848b0c460b240a4844d161a01740cc8072841f09344ea41ef86aa108c55c40e5961e049a045c019044100762208b5d01ca0dec04582bf05b200720f5c04314510746212841f00862a520d4c0491261067e0e88146829b282c0cf820f035209244d881eb142e07bc1c480bd029a254c00b8b6683df0d54506419f93f6083c0f78235141626c40cf8049001624c20cfca0f033e001c486419f833e06642e18a12846b06a412482cb1409083e0d4835f03d507be503819b03dd082e21e8543041507be5048a0b03de092411a81a883df09240f781a913f6060c327820e846b0d7c4d880f9029a254c00b82ad058a2842119c00f046301345b340d585ba03520e0c199038108a6162825881f30b4407c856880b70b1402d420f940a094450941ef941a06a40cd8355141107ae0cd8a08823712940de811b0abd04860cc81af009a166206ac0d5024107a60568b5c83cf0fec1d3410f83320cb458f40598816115c18980590a19024619d8091050a0f3c08741dd882a18da0bbc33b030e079c0bb41c3893602a20c5c08f167904960df84a103d204d40f78007163a051c12d81dd03d604940c5418d8376070a0c1c4a1037e06420bcc29304e904962718509041d015e1aa83510696105c19d81e70452015a061c05701aa030a08dc11b0319042e285810a813b07cc0c1405f8726049415d403182f20c5c02f8031013908be539823f1411079e20b849903ce0f040c3422985360a1418885b0843b12640544215842a2a3210dc017002223ea10ccaf708362bd210bc3071385038610b841f01c1085e1768a64842b106c543420d88362bba090c28d06ba0482101c52f0a5a10620ffc32d0b81070e0ab81c2818b009c13880c483f706f404741f9881a07c62ae848b0b7617ac30841918322063205ac0b5026507a60df808f80c2103404781dd0319070e0e18265036e014a0f0c41f1365077e56d841b15c107460f481e08397072c56c838f159d072e1c5838d15a9070600780d683530b045074085810a063a0d3c41b1519035e00085610b6a035a0cfc19f0ad616e20b4c19f0b3616e2056c40d08160d6c2a181690159069620f8a868323046c0c8419f827a04a20b2c00f02c901ce10a807281170e74045410b845e042a036c1df00d900f620e803c82170f3408540d386f20c6c02b407380e60ef4069408d877e0f4451e4067811a06fc033419d879e))) (q (q (ReplayFast.packedGroup 6 0xd6400189cb003e00c453a8059093e0124121803114ea01242b48139093e07740728a7a80b32894001c06f002a000c0b1843d16ba04ec2a1826b00d60d3402c4003800601bc03e80970012074a04bc01506b200c416f81ab0422007c0a681a303e6178203ec0310425000e00a807d000615a409c82df035600c4037835902ce2aa44ee8949003e01242b085b90b9a049c0d7864f158101f600a806f06b2032c018849f1552020403e808d801226b2040c00d135901f65478237129101be00a802b07060e02036ca8b001a26a2023ca83007700344d04015817a005201ac28f0325005601d80148053028c4d04015805200545498143041600c40238014805300c400a8029006a011c1c3836e808f15a416f8163087212740af85d90276150c09f806b0a620bf4286814f074500d6014801514e6082c1c34029802a00a401a82df0ad206ac09c80a514522a640cc8068806b00a40188015029a0e0451485d9139e00d40198a80806b0b7c0d5800b0b86047c0958a98805300c400a8167005210e401a814d070612740af816305be15a42ec813b0a8606ac09c813f00d614c405c850f011a03b40b7806900fa08d201ac015005210e40b3803102c60b7c2b481c9035604e40a68385093a057c2ec813b0a86124409f806b028e14c404b80b90a1e011c1bf808d00da015405d811d00d100a600a8163087a08241c14015817a0052011ca7700522a7a00ac0150062053406680230306050c549402380c600dc00482df0356058c037812d008e2acc53b8a93153e07cc05a838f030a1dcc2e685c904560514324815b0a06042c2e24015817a00540668031006a060c16f814d037a00240408a9d1522008c49d4081808e03441c6805501010346554816f13b900d60188015019a0b7c0d58035035a08bc0048a9114e624ec0c28545016d00d6018814d05be06ac06680d1006a1764004838d008e01544e581f3030a17340bd89d0806b00d4210817b0b9a0bc453e4035806a29d2068c015006205341b985d91552034401989dc81a305bc4e54015817a005401dc18305be06f41b34015817a0054018816305be05340d5803514e629d40b789cb00760e1a023c04f008d00560188a8f153a285c5548a7f0716013c16f81ab16ce2c8400a800701fd033605e899f134600c41c1814d03060b7c0d589ad006a266a040c4210101032e00a801f1215020620e89f480630be40b18291010200c409940c3838e00ec0b88061017f067c08840b18bda05fa056c1f3031d029e0ab81e4813f0e345b34011855608fc0084093840a170c4d640118556053405e809300ca0d7c014838b04662d9c008894e812702f403280290556053405884f307160d7c0be8019005623ec483818f03da07a407f404189160102032c065066600fa032c423007f00fc0328a4c807f00fc05e810480cb0374049802900ca106c04f40a3809224b204fc0bd12e5024e20d82ab02fa006448e408b871208ca042c94512ee0b1c03bc04d0c1501d654580a5151100fe01f802900cb0134007848b05560106058814c807f0aac0be8019034100a6015827b005600a400689a280530aac0be812d00320104015814d148a246c014893f007e0b1c027860a805300ac5168051005200fe05e89708053013c015859b001e0704167864b0aba2abc175859f155a0294559838f03e6140403a80e6804701241638028803305340038023003229d2011c01900462a0c01989d106be03ca011c01900562a7a00cc0070032019401f8077000614fc30185bb007e0e2c01180b7047624d2032c019007e07440324077834a28fa032c02b148901060158a84803300ac04280ad0082072c0328077009e027c045830508d202c4147848b0326028c00c80928147295c3278a548117041c027808b04d9027e027898514b600645b3407780562944015825280cb02140158041039602b4032807706be013c04f830508d22d9c147819301462604327897e8147005c0f8409f930a27a4120860905d6029c571864f15cd01de04280ad0082019401581cb009e01dc23480b1051e0a8408381930482077c1828103086e07bc20980f1022a05840298533019a253420d894a80ef2ba420d8ade80cb00ac53b4041815a02140208065006601dc05181f308d202c414784f5030a0d7c04f804f07160d7c019810f0326122c09789c50c9e271a051c033009e02c424580a30032107c4c840a386be272203bc0850082019405f80a303e60e2c02780b109e6177c03b80e8817f021402080eb01bd019605f80c306be07cc027802b00ca258c13c895080cb00ac0328216817f00ac0704041810a02b406580d10716013c51b81f308d202c427984f501d2061407d81ab026a010405f815881a300cc1c5812d009e094406884d106be27740f9846901620a3c27984f50326040c07380e9013a06140cb8195044e01d40da85830baa0cac07a40d180660e2c027815103e611a40588b6709e613d4074818501f606ac09a804100ee02fc4a74077809e01dc15840cd80f203542374099813227e2065c0cd03660d7c06181f3019503361c780c380562aca056c02b010a05d403180ad042a25ac1af80b1139a13cc068818e815b00ac5798987159207cc084835f021a27ac07e80370e4d027e0f089ba810b030c066838b013e00ac1af80db16ba02b40f68159136e) (ReplayFast.packedGroup 6 0x3c00d80110002005c0c1802f13b62a6c0de816100c2029c1828024802f060c0008343158d000602681bb059610f408d89db002e062c16b8001036e2c8c2f3855915862ae40c681c304ba2afc02985e512450076007801d0022060c553400f8842004400d801d006e00ec00789cf153a06f40b08061026e029c54c832d00460532007c0110036007401b803b007e0534026838b0082003c02380450936070c0c881bd08d200d44eb404787160cb41828225028209fc071894913ba249455d8ac10c6a0b0c0fd8161022a139421b8079096211ba022c41b156d01061c58230807f00740aa403b8076005c5488309153900ee00b8155009a0d0c0ff8ac50386052c5604037806e004408d8056806f004400e843d031606ac0c0403383062ac2017c183158d00960c18ac2803b0074008841d03060712011c0230222003c0228916803b00440c180430701006e00e816d0035007600d8025003a033c00882cb005e084a00ec01b0202006c012801d070900961c18011037e023c012401b803625ac00881250209006e00d81830021006e1c0801103060a7c00d81a7042a00cc00689aa80670e24119841b000e247200dc01b0066086400880370132158c0de815d026a001c05f40378086013400b80408067010c090401b80360044165811b01f20a7c165801701e60134020401b8022010c16583808033013400d4011802200640b3402f883a026c55d401b85d2006c24580c5010500660088019000a074a00ec2b90299006600c81e30021006600880cf002200640a6802f003a006c2ef85eb0bee012c0198037042600ec49282930b12087456040378036084c17480b1043a119c0fc891e8067006c2ef85f70066011c01d8081151d00ce2e181cc803b00bc0088019003605342ef85f70c1200cc00e8a9f081e2aa2019c14d006e12a400d85df0bd600cc15c891b052616241244033829a2a7c2108033154e030c4e840378036177c2fb8037007e007601d801c807f2a7c0248aa8806f006c2ef85f7006e0ba42e180a1150900de2e18a82805f004400c80370299007615c8ab2803300640cd80108033004400d804b05ae137c2ef85eb003205ac00e817902620ca41618071005e031c1bf841d07062aec1ac80ad13a900be0b5804b02620b0c0388293039e17342dc80ef158a07cc0c289a9035604d40048139005e251200ec011003a0734013c499082e044a00ec1cf0b9a16e4077806c8033004400c81d5002200fc00c8a07121a00744d884210186285200ec2930036265400480f70262015401382c306fe030200cc011007e019400e8a8500b224fc00c8aaa80b300244d1401d8036177c304805d003a10ec2098089014a10842078ac6803b006c2ef860900c6007400480590842030c55f823d128d016621080c3151900764ce89a7084208f420789ab125a01640e3801c80c7012c03181cd006604c44eb8009059a24ba031c99d0066264a02ec01b0096177c304806300d6110c207800903822a2c4a284210032088c02e406b809600240e08a8b157a08f44a240659236004401f89150066241c06181b0807f003401f4037806e06640eb403f802200fc032806b082e004421f808906ed01ae01f80651426070400580f680cb018c4d184170036177c3048065081e024a032c1cf0b9a012c0b4809d08420194563843f0111018e025801b00c501962208b431571018e10280d680bb2b141ca8ac2807f0034486801b009600fc2e188ff013e240a01fc0af01ad00ee17481d8806f073c06c4011802228a401b8011144900de00889570022010c0a6803f006e00ec0f9802b00c605cc02e835f067d01760a6810d0e4e03f44da403b802200fc51b4011802225b401d801100b700244cf40498096027a022c0c9133d00ee008803b008a00144cf4045922e24ec54a8019150100ee008800d133d0066022807a8023004400c89688047012c04a40198056010c01180110076010c00c8913011629d201dc03f0022010c56a8019124e00ac56c830f1431004601d8043002225ba01dc0430076016c024801113422a8414b813d005e002449e402f801e00ba024c0190091016e0088a82805f01140174059811a252201dc043002200ea017c087005d00fe01f8a73007e25a40218a750056028c4898a77061e053201fc03f1452255c0158a2d00b2289c0f58a2b00320134487800f091618242ac8a33014a052c5184059807e00344cb403f807e01644cf80111341016601f8043133d01260088918807f003402c803f0092016c0518009127224ac47c8251128a02944a1805d008624f202ec2c500ed016e004893e809301ac01fc05900fa02d401f896b122a01140e0859b00ea16e40a48585150d00fe02184f70046094401f80330436016c052806512de25d4024805c80cb011403280b91231019600085e700ba0c9448f82971569016e0288aa5010a248201fc03f014a016c1af8065123225bc05cc23d1545016e4e8894f120e016c4eb403f825a2a944ec835f007d02d603e80a38086006203eca8112da01140028917001e045c2658165152901ee007824502c9016602c802b00f62a4202cc07d00b200ac54d809780560df202cc059094600ac0068a8112da00ac1ac8221002e273a03ec02b00d7002449d40598056013402789548007000c02c89370012266a02cc01500de)) (q (ReplayFast.packedGroup 4 0x16d40948127033201ca00ec5690001006e015805a80270074005c03d00150046108802b139d002e00d802b1481001e01280070016004401182c3004e0034010802d005200ac009802f16322682009c013003e2902017c14d071e07cc521827913a100b60118027002213dc24c8353030e08041d3401f8026007a010c021001a00ac001899e80470cec20b828506f2061c1e780270045009600680211335008e00884f7082e0cec015818703ce048a00fc01f0b5d0086013833b02320f3c003801109ee00ac0bb8091074e0d340fa4011801a00ac2e18021004600440c3819d0056019c00189ae8023004402f80230042105c19d8187056a0e6415b8001050a034c03f402380420d6400b402183a2170c015837514c1001606e8a43058e008424a80a91446291c18e82c704de01440fb81891222001405140219496010c521821f140500160108a49147e2914501804f045a16ec4cc802d137a178c00289108043292451f8a451496008452182251405008602180b2803b00c400040138042004a00dc02b0033109412740038006000200bc06f0001005600a800080231264055400f805628a2000c0110002019c1c180110002003c033802b1535003e04b80018002003c0198010801f06e4000c0110306041400d800100320072000c01d009a) (q (ReplayFast.packedGroup 2 0x1600c80b28007001400489348003002c015801700ce0d640018a73001e002c000802b00222a040038a990332004c09c81db00d1004e00e800a802300ac4cf802b0016004c00d801102fa005c24f893b15220b1c0a6801d027200841bf801f045e054a010c02b00720c9c54c83290bd1007e01580b70be2) (ReplayFast.packedGroup 1 0x1002a07444cc8001002a07440008007000a291400180430009001e0e8800d147d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19546 : (runProg 6 (evenMask 217) (s19546,get4 s19546 0) p19546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h66 h67 h77 h82 h85 h107 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s19546 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R Z5982 u21 21) u85 85),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1517 u77 77) u85 85),(R (R Z7410 u77 77) u82 82),(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,(R u112 Z2482 112),Z3699⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6404 u21 21) u85 85),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u66 Z1756 66),(R (R Z7643 u21 21) u85 85),(R u66 Z1756 66),(R u66 Z1756 66)⟩,(R u119 (R Z2835 u115 115) 119),Z4858⟩,⟨⟨Z737,(R Z6761 u10 10),Z737,Z737⟩,⟨(R u48 Z2035 48),(R Z7807 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3130 u53 53) u57 57),Z5192⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7125,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2305,Z3393,Z5647⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6092,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1574 32),(R (R Z7468 u77 77) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u51 (R u49 Z2589 49) 51),Z3764⟩,⟨⟨Z498,(R (R Z6468 u21 21) u85 85),Z498,Z498⟩,⟨Z1853,(R (R (R Z7661 u21 21) u85 85) u116 116),Z1853,Z1853⟩,(R u113 Z2934 113),Z5057⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6826 u21 21) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3179,Z5259⟩,⟨⟨Z1343,(R (R (R Z7230 u10 10) u21 21) u85 85),Z1343,Z1343⟩,Z2342,Z3446,Z5723⟩⟩,⟨⟨⟨Z187,(R Z6184 u10 10),Z187,Z187⟩,⟨(R u32 Z1628 32),(R (R Z7569 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2724 113),Z3863⟩,⟨⟨Z565,Z6536,Z565,Z565⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7681 u21 21) u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2988,Z5083⟩,⟨⟨Z1023,(R (R (R Z6976 u21 21) u85 85) u116 116),Z1023,Z1023⟩,Z2182,(R Z3236 u55 55),Z5309⟩,⟨⟨Z1402,Z7322,Z1402,Z1402⟩,(R u112 Z2377 112),Z3534,Z5781⟩⟩,⟨⟨⟨Z288,(R Z6298 u77 77),Z288,Z288⟩,⟨(R u96 Z1651 96),Z7604,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2777,Z3884⟩,⟨⟨Z634,Z6628,Z634,Z634⟩,⟨Z1972,Z7725,Z1972,Z1972⟩,(R u107 Z3044 107),Z5141⟩,⟨⟨(R u119 Z1192 119),Z7099,(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u107 Z2236 107),Z3325,Z5454⟩,⟨⟨(R u96 Z1445 96),(R Z7347 u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2458 48),Z3618,Z5867⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5996,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u32 Z1522 32),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2487 112),Z3706⟩,⟨⟨Z356,Z6422,Z356,Z356⟩,⟨(R (R Z1787 u33 33) u43 43),(R (R Z7647 u21 21) u85 85),(R (R Z1787 u33 33) u43 43),(R (R Z1787 u33 33) u43 43)⟩,(R Z2864 u55 55),Z4910⟩,⟨⟨Z743,Z6770,Z743,Z743⟩,(R u48 Z2045 48),Z3146,Z5213⟩,⟨⟨Z1284,(R Z7146 u116 116),Z1284,Z1284⟩,Z2312,Z3399,Z5671⟩⟩,⟨⟨⟨Z159,Z6132,Z159,Z159⟩,⟨(R u32 Z1579 32),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u51 Z2634 51),Z3828⟩,⟨⟨Z504,(R (R Z6482 u21 21) u85 85),Z504,Z504⟩,⟨(R Z1870 u116 116),(R (R Z7666 u21 21) u85 85),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2946,Z5061⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6862,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2136,Z3184,Z5264⟩,⟨⟨(R Z1359 u82 82),(R (R (R Z7235 u10 10) u21 21) u85 85),(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R Z2346 u77 77),Z3452,Z5743⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6194 u10 10),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1633 32),(R (R Z7573 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2750,Z3869⟩,⟨⟨Z593,Z6560,Z593,Z593⟩,⟨Z1934,Z7690,Z1934,Z1934⟩,Z2994,Z5100⟩,⟨⟨Z1114,(R (R Z6981 u21 21) u85 85),Z1114,Z1114⟩,Z2188,(R u48 (R u32 Z3274 32) 48),Z5368⟩,⟨⟨Z1407,Z7331,Z1407,Z1407⟩,(R u48 Z2405 48),Z3557,Z5809⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z6320 u77 77),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u96 Z1656 96),(R Z7618 u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2782,Z4757⟩,⟨⟨(R Z644 u9 9),(R Z6656 u116 116),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1990,Z7732,Z1990,Z1990⟩,Z3056,Z5146⟩,⟨⟨(R u32 Z1215 32),(R (R Z7107 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u107 Z2240 107),Z3331,Z5480⟩,⟨⟨(R u96 Z1456 96),Z7352,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2466 48),Z3639,Z5871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z6040,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1533 32),(R (R (R Z7429 u21 21) u77 77) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3733⟩,⟨⟨Z377,(R (R Z6450 u21 21) u85 85),Z377,Z377⟩,⟨Z1821,(R (R Z7652 u21 21) u85 85),Z1821,Z1821⟩,(R u119 Z2870 119),Z4939⟩,⟨⟨(R Z774 u77 77),(R (R Z6806 u21 21) u85 85),(R Z774 u77 77),(R Z774 u77 77)⟩,(R u112 Z2058 112),Z3154,Z5230⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z7162 u116 116),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2319,Z3432,Z5704⟩⟩,⟨⟨⟨(R u66 Z179 66),(R Z6148 u116 116),(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u96 Z1599 96),(R (R (R Z7507 u21 21) u82 82) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2646,Z3832⟩,⟨⟨Z518,(R (R Z6490 u21 21) u85 85),Z518,Z518⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7671 u21 21) u85 85),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R (R Z2967 u50 50) u57 57),Z5066⟩,⟨⟨Z967,(R (R (R Z6934 u21 21) u77 77) u85 85),Z967,Z967⟩,(R Z2158 u10 10),Z3193,Z5272⟩,⟨⟨Z1380,(R (R (R Z7295 u21 21) u77 77) u85 85),Z1380,Z1380⟩,(R u48 Z2351 48),Z3462,Z5748⟩⟩,⟨⟨⟨Z247,(R Z6222 u10 10),Z247,Z247⟩,⟨(R u32 Z1642 32),Z7581,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2764,Z3875⟩,⟨⟨Z620,(R Z6578 u116 116),Z620,Z620⟩,⟨Z1954,(R Z7706 u116 116),Z1954,Z1954⟩,Z2999,Z5120⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z7061,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u107 Z2226 107),(R u112 (R u96 Z3300 96) 112),Z5381⟩,⟨⟨(R u32 Z1420 32),(R (R Z7335 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2429 112),Z3564,Z5834⟩⟩,⟨⟨⟨Z308,(R (R Z6328 u77 77) u116 116),Z308,Z308⟩,⟨Z1723,(R (R Z7633 u21 21) u85 85),Z1723,Z1723⟩,Z2786,Z4773⟩,⟨⟨(R Z694 u10 10),(R Z6672 u116 116),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u119 Z2006 119),Z7752,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3101,Z5164⟩,⟨⟨(R u32 Z1221 32),(R (R Z7111 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2259 48),Z3339,Z5508⟩,⟨⟨Z1482,Z7375,Z1482,Z1482⟩,(R u112 Z2473 112),Z3661,(R Z5887 u10 10)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z6078 u116 116),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1547 96),(R Z7443 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2574 u82 82) u116 116),Z3760⟩,⟨⟨Z403,(R (R Z6458 u21 21) u85 85),Z403,Z403⟩,⟨Z1844,(R (R Z7657 u21 21) u85 85),Z1844,Z1844⟩,(R u113 Z2927 113),Z5012⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6821 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2073 112),Z3158,Z5247⟩,⟨⟨Z1316,(R (R (R Z7215 u10 10) u21 21) u85 85),Z1316,Z1316⟩,Z2332,Z3437,Z5712⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R Z6176 u10 10) u77 77),(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u96 Z1604 96),(R Z7539 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2712 113),Z3859⟩,⟨⟨(R u107 Z545 107),Z6508,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1918 u97 97),(R (R (R Z7676 u21 21) u85 85) u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2983,Z5071⟩,⟨⟨Z989,(R (R Z6972 u21 21) u85 85),Z989,Z989⟩,Z2167,Z3210,Z5303⟩,⟨⟨Z1394,(R Z7312 u82 82),Z1394,Z1394⟩,(R u48 Z2362 48),Z3495,Z5752⟩⟩,⟨⟨⟨Z267,(R Z6236 u77 77),Z267,Z267⟩,⟨(R u96 Z1647 96),Z7586,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2773,Z3879⟩,⟨⟨Z627,Z6600,Z627,Z627⟩,⟨Z1959,Z7717,Z1959,Z1959⟩,(R u107 Z3031 107),Z5137⟩,⟨⟨(R Z1173 u55 55),(R Z7084 u82 82),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u107 Z2231 107),Z3317,Z5412⟩,⟨⟨(R u32 Z1431 32),(R (R Z7340 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2436 112),Z3614,Z5863⟩⟩,⟨⟨⟨Z322,(R (R (R Z6356 u21 21) u82 82) u85 85),Z322,Z322⟩,⟨Z1749,(R (R (R Z7637 u21 21) u85 85) u116 116),Z1749,Z1749⟩,(R u119 Z2827 119),Z4802⟩,⟨⟨Z723,(R (R Z6719 u21 21) u85 85),Z723,Z723⟩,⟨(R u119 Z2019 119),Z7769,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3108,Z5184⟩,⟨⟨(R u96 Z1244 96),(R (R Z7116 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 (R u107 Z2273 107) 112),Z3375,Z5624⟩,⟨⟨(R (R Z1513 u77 77) u85 85),Z7397,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,(R u112 Z2477 112),Z3677,Z5958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5990,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R (R Z1518 u77 77) u85 85),(R (R (R Z7411 u21 21) u77 77) u85 85),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,(R u112 Z2483 112),Z3701⟩,⟨⟨(R Z351 u67 67),Z6414,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u66 Z1757 66),(R (R Z7644 u21 21) u85 85),(R u66 Z1757 66),(R u66 Z1757 66)⟩,(R u119 (R Z2836 u115 115) 119),Z4900⟩,⟨⟨Z738,(R Z6763 u10 10),Z738,Z738⟩,⟨(R u48 Z2038 48),Z7817,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3131 u53 53) u57 57),Z5195⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7126,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2308,Z3394,Z5649⟩⟩,⟨⟨⟨Z141,(R Z6102 u10 10),Z141,Z141⟩,⟨(R u32 Z1575 32),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u51 (R u49 Z2590 49) 51),Z3817⟩,⟨⟨(R u66 Z499 66),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R Z1865 u116 116),(R (R Z7662 u21 21) u85 85),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u113 Z2936 113),Z5058⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6827 u21 21) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),Z3180,Z5260⟩,⟨⟨(R Z1354 u82 82),(R (R (R Z7231 u10 10) u21 21) u85 85),(R Z1354 u82 82),(R Z1354 u82 82)⟩,(R Z2343 u77 77),Z3447,Z5727⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z6186 u10 10) u21 21) u85 85),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1629 32),(R (R Z7570 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2734,Z3864⟩,⟨⟨(R Z588 u10 10),(R Z6546 u116 116),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1924,(R (R Z7685 u21 21) u85 85),Z1924,Z1924⟩,Z2989,Z5091⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z6977 u21 21) u85 85),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,Z2183,(R u119 Z3248 119),Z5312⟩,⟨⟨Z1403,Z7325,Z1403,Z1403⟩,(R u112 Z2385 112),Z3540,Z5782⟩⟩,⟨⟨⟨Z289,(R (R (R Z6302 u21 21) u77 77) u85 85),Z289,Z289⟩,⟨(R u96 Z1653 96),Z7610,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2778,Z3885⟩,⟨⟨Z638,(R Z6630 u116 116),Z638,Z638⟩,⟨Z1974,Z7726,Z1974,Z1974⟩,(R Z3047 u115 115),Z5143⟩,⟨⟨(R u119 Z1193 119),Z7100,(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u107 Z2237 107),Z3326,Z5459⟩,⟨⟨(R u96 Z1446 96),Z7348,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2461 48),Z3619,Z5868⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z6006 u116 116),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u32 Z1523 32),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2507 113),Z3708⟩,⟨⟨Z359,(R Z6428 u116 116),Z359,Z359⟩,⟨(R u107 Z1796 107),(R (R Z7649 u21 21) u85 85),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R Z2865 u55 55),Z4916⟩,⟨⟨Z749,Z6778,Z749,Z749⟩,(R u48 Z2047 48),Z3150,Z5217⟩,⟨⟨(R Z1302 u81 81),Z7150,(R Z1302 u81 81),(R Z1302 u81 81)⟩,Z2313,Z3424,Z5679⟩⟩,⟨⟨⟨Z160,Z6142,Z160,Z160⟩,⟨(R u32 Z1580 32),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u51 Z2636 51),Z3829⟩,⟨⟨(R u66 Z505 66),(R (R Z6484 u21 21) u85 85),(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1871,(R (R (R Z7667 u21 21) u85 85) u116 116),Z1871,Z1871⟩,Z2958,Z5062⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6889 u21 21) u85 85),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2141,Z3189,Z5265⟩,⟨⟨Z1360,(R (R (R Z7236 u10 10) u21 21) u85 85),Z1360,Z1360⟩,(R Z2347 u77 77),Z3454,Z5744⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6202 u10 10),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1636 32),(R (R Z7575 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2754,Z3871⟩,⟨⟨Z614,Z6566,Z614,Z614⟩,⟨Z1937,(R Z7699 u116 116),Z1937,Z1937⟩,Z2995,Z5104⟩,⟨⟨(R Z1119 u21 21),(R Z6986 u116 116),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u107 Z2217 107),(R u48 (R u32 Z3280 32) 48),Z5371⟩,⟨⟨Z1408,(R (R Z7332 u21 21) u85 85),Z1408,Z1408⟩,(R u48 Z2410 48),Z3559,Z5813⟩⟩,⟨⟨⟨Z293,(R Z6322 u77 77),Z293,Z293⟩,⟨(R u96 Z1657 96),(R Z7622 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2783,Z4758⟩,⟨⟨Z671,(R Z6664 u116 116),Z671,Z671⟩,⟨Z1992,Z7741,Z1992,Z1992⟩,Z3075,Z5147⟩,⟨⟨(R u32 Z1216 32),(R (R Z7108 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u107 Z2241 107),Z3333,Z5501⟩,⟨⟨(R u96 Z1457 96),Z7355,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2468 48),Z3641,Z5872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6044 u77 77),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1534 32),(R (R (R Z7431 u21 21) u77 77) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2553 113),Z3756⟩,⟨⟨Z378,(R (R Z6452 u21 21) u85 85),Z378,Z378⟩,⟨Z1822,(R (R Z7653 u21 21) u85 85),Z1822,Z1822⟩,(R Z2892 u116 116),Z5001⟩,⟨⟨Z775,(R (R Z6818 u21 21) u85 85),Z775,Z775⟩,(R u112 Z2064 112),Z3155,Z5236⟩,⟨⟨Z1307,(R (R (R Z7176 u10 10) u21 21) u85 85),Z1307,Z1307⟩,Z2326,Z3433,Z5706⟩⟩,⟨⟨⟨(R u66 Z180 66),Z6160,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u96 Z1600 96),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2647,Z3842⟩,⟨⟨Z529,(R (R Z6492 u21 21) u85 85),Z529,Z529⟩,⟨Z1899,(R (R Z7672 u21 21) u85 85),Z1899,Z1899⟩,(R (R Z2970 u50 50) u57 57),Z5068⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z6947 u21 21) u82 82) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R Z2159 u10 10),Z3202,Z5280⟩,⟨⟨Z1381,(R Z7307 u82 82),Z1381,Z1381⟩,(R u48 Z2352 48),Z3465,Z5749⟩⟩,⟨⟨⟨Z261,(R Z6224 u10 10),Z261,Z261⟩,⟨(R u96 Z1643 96),(R Z7582 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2768,Z3876⟩,⟨⟨Z621,(R Z6580 u116 116),Z621,Z621⟩,⟨Z1955,Z7710,Z1955,Z1955⟩,(R u51 Z3004 51),Z5122⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R (R Z7070 u21 21) u77 77) u85 85),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u107 Z2228 107),(R u112 (R u96 Z3306 96) 112),Z5389⟩,⟨⟨(R u32 Z1425 32),(R (R Z7336 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 (R u107 Z2432 107) 112),Z3572,Z5837⟩⟩,⟨⟨⟨Z309,(R Z6340 u77 77),Z309,Z309⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7634 u21 21) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u119 Z2821 119),Z4775⟩,⟨⟨Z695,Z6680,Z695,Z695⟩,⟨(R u119 Z2009 119),Z7753,(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R Z3103 u116 116),Z5167⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7112 u21 21) u85 85) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2260 48),Z3341,Z5537⟩,⟨⟨Z1485,(R Z7377 u116 116),Z1485,Z1485⟩,(R u112 Z2474 112),Z3665,(R Z5930 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z6080 u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1556 96),(R Z7453 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u51 (R u49 Z2577 49) 51),Z3761⟩,⟨⟨Z404,(R (R Z6460 u21 21) u85 85),Z404,Z404⟩,⟨Z1845,(R (R Z7658 u21 21) u85 85),Z1845,Z1845⟩,(R u113 Z2928 113),Z5028⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6822 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2074 112),Z3163,Z5253⟩,⟨⟨(R Z1330 u10 10),(R (R (R Z7227 u10 10) u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2333,Z3439,Z5713⟩⟩,⟨⟨⟨Z184,(R (R Z6178 u10 10) u82 82),Z184,Z184⟩,⟨(R u96 Z1605 96),(R Z7545 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2713 113),Z3860⟩,⟨⟨(R u107 Z548 107),(R Z6512 u116 116),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z7677 u21 21) u85 85) u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2984,Z5072⟩,⟨⟨Z992,(R (R Z6973 u21 21) u85 85),Z992,Z992⟩,Z2170,(R Z3233 u55 55),Z5304⟩,⟨⟨Z1397,(R (R Z7314 u82 82) u116 116),Z1397,Z1397⟩,(R u48 Z2363 48),Z3496,Z5757⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z6246 u21 21) u85 85),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1648 96),Z7587,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2774,Z3880⟩,⟨⟨Z628,Z6604,Z628,Z628⟩,⟨Z1960,(R Z7718 u116 116),Z1960,Z1960⟩,Z3032,Z5138⟩,⟨⟨(R (R Z1174 u21 21) u55 55),(R (R Z7095 u21 21) u85 85),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,(R u107 Z2232 107),Z3319,Z5414⟩,⟨⟨(R u32 Z1432 32),(R (R Z7341 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2437 112),Z3615,Z5864⟩⟩,⟨⟨⟨Z326,(R Z6366 u82 82),Z326,Z326⟩,⟨Z1750,(R (R Z7638 u21 21) u85 85),Z1750,Z1750⟩,(R u119 Z2828 119),Z4803⟩,⟨⟨Z724,(R (R Z6736 u21 21) u85 85),Z724,Z724⟩,⟨(R u119 Z2022 119),Z7775,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3109,Z5185⟩,⟨⟨(R u96 Z1245 96),(R (R Z7117 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 (R u107 Z2274 107) 112),Z3384,Z5644⟩,⟨⟨(R Z1514 u85 85),(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u112 Z2478 112),Z3680,(R Z5962 u10 10)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5992,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u32 Z1520 32),(R (R (R Z7423 u21 21) u77 77) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2484 112),Z3703⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z6416,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1759 u97 97),(R (R Z7645 u21 21) u85 85),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u119 (R Z2838 u115 115) 119),Z4903⟩,⟨⟨Z739,Z6766,Z739,Z739⟩,⟨(R u48 Z2039 48),(R Z7821 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3132,Z5203⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7127,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2310,Z3395,Z5652⟩⟩,⟨⟨⟨Z146,(R (R Z6122 u21 21) u85 85),Z146,Z146⟩,⟨(R u32 Z1576 32),(R (R (R Z7501 u21 21) u82 82) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u51 (R u49 Z2591 49) 51),Z3823⟩,⟨⟨(R u66 Z500 66),(R (R (R Z6472 u21 21) u85 85) u116 116),(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1866,(R (R Z7664 u21 21) u85 85),Z1866,Z1866⟩,(R u113 Z2937 113),Z5059⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6828 u21 21) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u107 Z2110 107),Z3181,Z5261⟩,⟨⟨(R Z1355 u82 82),(R (R (R (R Z7232 u10 10) u21 21) u85 85) u116 116),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R Z2344 u77 77),Z3449,Z5731⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z6188 u10 10) u21 21) u85 85),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1631 32),(R (R Z7571 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2748,Z3866⟩,⟨⟨Z590,(R Z6548 u116 116),Z590,Z590⟩,⟨Z1930,(R (R Z7686 u21 21) u85 85),Z1930,Z1930⟩,Z2990,Z5092⟩,⟨⟨(R Z1040 u116 116),(R (R Z6979 u21 21) u85 85),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2184,Z3260,Z5316⟩,⟨⟨Z1404,Z7327,Z1404,Z1404⟩,(R u48 Z2403 48),Z3542,Z5785⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R (R Z6304 u21 21) u77 77) u85 85),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u96 Z1654 96),(R Z7612 u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2780,Z3886⟩,⟨⟨(R Z639 u9 9),Z6646,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1976,Z7730,Z1976,Z1976⟩,Z3054,Z5144⟩,⟨⟨(R Z1195 u85 85),(R Z7101 u116 116),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u107 Z2238 107),Z3327,Z5460⟩,⟨⟨(R u96 Z1450 96),Z7350,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2462 48),Z3620,Z5869⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z6008 u116 116),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u32 Z1531 32),(R (R (R Z7427 u21 21) u77 77) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2508 113),Z3710⟩,⟨⟨Z366,Z6442,Z366,Z366⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7650 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2866,Z4926⟩,⟨⟨(R Z772 u77 77),(R (R (R Z6781 u21 21) u77 77) u85 85),(R Z772 u77 77),(R Z772 u77 77)⟩,(R u48 Z2048 48),Z3152,Z5221⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z7151,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2314,Z3427,Z5692⟩⟩,⟨⟨⟨Z161,Z6144,Z161,Z161⟩,⟨(R u32 Z1581 32),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u51 Z2638 51),Z3830⟩,⟨⟨(R Z508 u73 73),(R (R Z6486 u21 21) u85 85),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7668 u21 21) u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2959,Z5064⟩,⟨⟨Z936,(R (R (R Z6905 u10 10) u21 21) u85 85),Z936,Z936⟩,Z2144,Z3190,Z5266⟩,⟨⟨Z1374,(R (R (R Z7237 u10 10) u21 21) u85 85),Z1374,Z1374⟩,(R u48 Z2349 48),Z3455,Z5745⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6210 u10 10) u116 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1638 32),(R (R Z7576 u21 21) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R (R Z2759 u50 50) u53 53),Z3873⟩,⟨⟨Z616,Z6574,Z616,Z616⟩,⟨Z1943,Z7703,Z1943,Z1943⟩,Z2997,Z5110⟩,⟨⟨Z1137,Z6990,Z1137,Z1137⟩,(R u107 Z2218 107),(R u48 (R u32 Z3283 32) 48),Z5372⟩,⟨⟨Z1409,(R (R Z7333 u21 21) u85 85),Z1409,Z1409⟩,(R u48 Z2411 48),Z3560,Z5815⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6324 u77 77),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1658 96),Z7625,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2784,Z4763⟩,⟨⟨Z679,(R Z6666 u116 116),Z679,Z679⟩,⟨Z1999,Z7747,Z1999,Z1999⟩,Z3077,Z5152⟩,⟨⟨(R u32 Z1218 32),(R (R Z7109 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2254 48),Z3335,Z5502⟩,⟨⟨Z1466,(R Z7371 u116 116),Z1466,Z1466⟩,(R u48 Z2471 48),Z3651,Z5879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z6054 u21 21) u85 85),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1535 32),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2554 113),Z3758⟩,⟨⟨Z379,(R (R Z6454 u21 21) u85 85),Z379,Z379⟩,⟨Z1828,(R (R (R Z7654 u21 21) u85 85) u116 116),Z1828,Z1828⟩,(R u113 Z2921 113),Z5007⟩,⟨⟨Z777,(R (R Z6819 u21 21) u85 85),Z777,Z777⟩,(R u112 Z2067 112),Z3156,Z5240⟩,⟨⟨Z1309,(R (R (R (R Z7190 u10 10) u21 21) u77 77) u85 85),Z1309,Z1309⟩,Z2327,Z3434,Z5707⟩⟩,⟨⟨⟨(R u66 Z181 66),Z6164,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u96 Z1602 96),(R (R (R Z7510 u21 21) u82 82) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2648,Z3848⟩,⟨⟨(R (R Z534 u9 9) u43 43),Z6500,(R (R Z534 u9 9) u43 43),(R (R Z534 u9 9) u43 43)⟩,⟨Z1905,(R (R (R Z7673 u21 21) u85 85) u116 116),Z1905,Z1905⟩,Z2978,Z5069⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6959 u21 21) u85 85),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R Z2162 u10 10),Z3207,Z5287⟩,⟨⟨Z1385,(R (R (R Z7308 u21 21) u82 82) u85 85),Z1385,Z1385⟩,(R u48 Z2360 48),Z3488,Z5750⟩⟩,⟨⟨⟨Z262,(R Z6228 u10 10),Z262,Z262⟩,⟨(R u96 Z1644 96),Z7583,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2769,Z3877⟩,⟨⟨Z622,Z6594,Z622,Z622⟩,⟨Z1956,Z7711,Z1956,Z1956⟩,Z3026,Z5127⟩,⟨⟨(R Z1147 u82 82),(R Z7073 u77 77),(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u107 Z2229 107),(R u112 (R u96 Z3309 96) 112),Z5410⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z7337 u21 21) u85 85) u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 (R u107 Z2433 107) 112),Z3578,Z5849⟩⟩,⟨⟨⟨Z310,(R Z6348 u77 77),Z310,Z310⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7635 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u119 Z2822 119),Z4779⟩,⟨⟨(R Z697 u10 10),Z6686,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u119 Z2015 119),(R Z7758 u116 116),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z3104 u116 116),Z5173⟩,⟨⟨(R u96 Z1236 96),(R (R Z7113 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2261 48),Z3352,Z5597⟩,⟨⟨Z1499,(R Z7386 u116 116),Z1499,Z1499⟩,(R u112 Z2475 112),Z3666,Z5951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z6084,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1558 96),(R Z7454 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u51 (R u49 Z2578 49) 51),Z3762⟩,⟨⟨Z405,(R (R Z6462 u21 21) u85 85),Z405,Z405⟩,⟨Z1848,(R (R Z7659 u21 21) u85 85),Z1848,Z1848⟩,(R u113 Z2930 113),Z5053⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2083,Z3164,Z5257⟩,⟨⟨Z1337,(R (R (R Z7228 u10 10) u21 21) u85 85),Z1337,Z1337⟩,Z2335,Z3443,Z5715⟩⟩,⟨⟨⟨Z185,(R (R Z6180 u10 10) u82 82),Z185,Z185⟩,⟨(R u96 Z1606 96),(R Z7551 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u119 (R u113 Z2718 113) 119),Z3861⟩,⟨⟨(R u107 Z557 107),Z6532,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7679 u21 21) u85 85),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2985,Z5075⟩,⟨⟨Z1005,(R (R Z6974 u21 21) u85 85),Z1005,Z1005⟩,Z2171,Z3234,Z5305⟩,⟨⟨Z1400,(R (R Z7320 u21 21) u85 85),Z1400,Z1400⟩,(R u48 Z2364 48),Z3528,Z5758⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z6248 u21 21) u85 85),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1649 96),(R Z7599 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2775,Z3881⟩,⟨⟨Z632,(R Z6606 u116 116),Z632,Z632⟩,⟨Z1970,(R Z7720 u116 116),Z1970,Z1970⟩,(R u107 Z3035 107),Z5139⟩,⟨⟨(R u119 Z1181 119),Z7096,(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u107 Z2233 107),Z3321,Z5417⟩,⟨⟨(R u96 Z1440 96),(R (R Z7342 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2456 48),Z3616,Z5865⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6380 u82 82) u116 116),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u66 Z1753 66),(R (R Z7641 u21 21) u85 85),(R u66 Z1753 66),(R u66 Z1753 66)⟩,(R u119 Z2833 119),Z4848⟩,⟨⟨Z735,(R Z6753 u10 10),Z735,Z735⟩,⟨(R u119 Z2023 119),Z7781,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3115,Z5186⟩,⟨⟨Z1254,(R Z7122 u116 116),Z1254,Z1254⟩,(R u112 Z2279 112),Z3385,Z5645⟩,⟨⟨(R Z1515 u77 77),(R (R Z7403 u77 77) u82 82),(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R u112 Z2479 112),Z3684,(R Z5964 u10 10)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5994,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u32 Z1521 32),(R (R (R Z7424 u21 21) u77 77) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2485 112),Z3704⟩,⟨⟨Z354,Z6418,Z354,Z354⟩,⟨Z1765,(R (R (R Z7646 u21 21) u85 85) u116 116),Z1765,Z1765⟩,(R u119 (R Z2839 u115 115) 119),Z4904⟩,⟨⟨Z740,(R (R Z6767 u21 21) u85 85),Z740,Z740⟩,⟨(R u48 Z2044 48),(R Z7842 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3133,Z5211⟩,⟨⟨Z1281,Z7130,Z1281,Z1281⟩,Z2311,Z3397,Z5658⟩⟩,⟨⟨⟨Z158,(R (R Z6124 u21 21) u85 85),Z158,Z158⟩,⟨(R u32 Z1578 32),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u51 Z2633 51),Z3827⟩,⟨⟨Z501,(R (R Z6476 u21 21) u85 85),Z501,Z501⟩,⟨(R Z1869 u116 116),(R (R Z7665 u21 21) u85 85),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u113 Z2939 113),Z5060⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6838,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R Z2134 u73 73) u97 97),Z3182,Z5263⟩,⟨⟨Z1356,(R (R (R Z7233 u10 10) u21 21) u85 85),Z1356,Z1356⟩,(R Z2345 u77 77),Z3451,Z5733⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6192 u10 10),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1632 32),(R (R (R Z7572 u21 21) u85 85) u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2749,Z3868⟩,⟨⟨(R Z591 u10 10),Z6552,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1931,(R (R Z7687 u21 21) u85 85),Z1931,Z1931⟩,Z2993,Z5097⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R Z6980 u21 21) u85 85),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,Z2185,Z3264,Z5362⟩,⟨⟨Z1406,Z7329,Z1406,Z1406⟩,(R u48 Z2404 48),Z3553,Z5788⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z6308 u77 77),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u96 Z1655 96),Z7616,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2781,Z4751⟩,⟨⟨(R Z643 u9 9),Z6652,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1977,Z7731,Z1977,Z1977⟩,Z3055,Z5145⟩,⟨⟨(R u32 Z1209 32),Z7105,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u107 Z2239 107),Z3328,Z5463⟩,⟨⟨(R u96 Z1452 96),Z7351,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2465 48),Z3632,Z5870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6034 u10 10),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1532 32),(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2515 113),Z3715⟩,⟨⟨Z372,Z6448,Z372,Z372⟩,⟨Z1818,(R (R Z7651 u21 21) u85 85),Z1818,Z1818⟩,(R u119 Z2869 119),Z4932⟩,⟨⟨(R Z773 u77 77),(R (R (R Z6794 u21 21) u82 82) u85 85),(R Z773 u77 77),(R Z773 u77 77)⟩,(R u48 Z2050 48),Z3153,Z5224⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z7161 u116 116),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2315,Z3428,Z5701⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z6146 u116 116),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u32 Z1582 32),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2645,Z3831⟩,⟨⟨Z512,(R (R Z6488 u21 21) u85 85),Z512,Z512⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7670 u21 21) u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2962,Z5065⟩,⟨⟨(R u51 Z956 51),(R (R Z6920 u21 21) u85 85),(R u51 Z956 51),(R u51 Z956 51)⟩,Z2153,Z3192,Z5267⟩,⟨⟨Z1376,(R Z7264 u10 10),Z1376,Z1376⟩,(R u48 Z2350 48),Z3456,Z5746⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6212 u10 10) u116 116),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1640 32),(R (R Z7577 u21 21) u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2763,Z3874⟩,⟨⟨Z617,Z6576,Z617,Z617⟩,⟨Z1948,Z7705,Z1948,Z1948⟩,Z2998,Z5116⟩,⟨⟨Z1141,(R (R Z7056 u21 21) u85 85),Z1141,Z1141⟩,(R u107 Z2223 107),(R u48 (R u32 Z3284 32) 48),Z5373⟩,⟨⟨(R u32 Z1419 32),(R (R Z7334 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 (R u107 Z2428 107) 112),Z3561,Z5816⟩⟩,⟨⟨⟨Z300,(R (R Z6326 u77 77) u116 116),Z300,Z300⟩,⟨Z1712,Z7632,Z1712,Z1712⟩,Z2785,Z4769⟩,⟨⟨Z680,(R Z6668 u116 116),Z680,Z680⟩,⟨(R Z2002 u55 55),(R Z7748 u116 116),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3078,Z5160⟩,⟨⟨(R u32 Z1219 32),(R (R Z7110 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2255 48),Z3337,Z5505⟩,⟨⟨Z1476,Z7374,Z1476,Z1476⟩,(R u112 Z2472 112),Z3660,Z5883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z6056 u21 21) u85 85),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1546 96),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2556 113),Z3759⟩,⟨⟨Z380,(R (R Z6456 u21 21) u85 85),Z380,Z380⟩,⟨Z1834,(R (R Z7655 u21 21) u85 85),Z1834,Z1834⟩,(R u113 Z2924 113),Z5011⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6820 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2071 112),Z3157,Z5242⟩,⟨⟨Z1312,(R (R (R (R Z7203 u10 10) u21 21) u82 82) u85 85),Z1312,Z1312⟩,Z2329,Z3436,Z5708⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R Z6174 u10 10) u77 77),(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u96 Z1603 96),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u119 (R u113 Z2708 113) 119),Z3854⟩,⟨⟨(R (R Z538 u9 9) u43 43),Z6504,(R (R Z538 u9 9) u43 43),(R (R Z538 u9 9) u43 43)⟩,⟨Z1911,(R (R (R Z7675 u21 21) u85 85) u116 116),Z1911,Z1911⟩,Z2979,Z5070⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6971 u21 21) u85 85),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2164,Z3208,Z5293⟩,⟨⟨Z1388,(R Z7309 u82 82),Z1388,Z1388⟩,(R u48 Z2361 48),Z3493,Z5751⟩⟩,⟨⟨⟨Z263,(R Z6230 u10 10),Z263,Z263⟩,⟨(R u96 Z1646 96),Z7585,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2771,Z3878⟩,⟨⟨Z626,Z6596,Z626,Z626⟩,⟨Z1957,(R Z7712 u116 116),Z1957,Z1957⟩,Z3029,Z5133⟩,⟨⟨Z1148,(R (R (R Z7083 u21 21) u82 82) u85 85),Z1148,Z1148⟩,(R u107 Z2230 107),(R u112 (R u96 Z3310 96) 112),Z5411⟩,⟨⟨(R u32 Z1430 32),(R (R Z7338 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 (R u107 Z2434 107) 112),Z3613,Z5852⟩⟩,⟨⟨⟨Z318,(R (R (R Z6354 u21 21) u82 82) u85 85),Z318,Z318⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7636 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u119 Z2823 119),Z4786⟩,⟨⟨(R Z721 u77 77),Z6712,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z2016,Z7768,Z2016,Z2016⟩,Z3105,Z5183⟩,⟨⟨(R u96 Z1238 96),(R (R Z7115 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 (R u107 Z2269 107) 112),Z3372,Z5603⟩,⟨⟨Z1505,(R Z7387 u116 116),Z1505,Z1505⟩,(R u112 Z2476 112),Z3670,Z5956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z6090,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1573 32),(R Z7460 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u51 (R u49 Z2579 49) 51),Z3763⟩,⟨⟨Z497,(R (R Z6464 u21 21) u85 85),Z497,Z497⟩,⟨Z1851,(R (R Z7660 u21 21) u85 85),Z1851,Z1851⟩,(R u113 Z2933 113),Z5056⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6824 u21 21) u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),Z3165,Z5258⟩,⟨⟨Z1340,(R (R (R Z7229 u10 10) u21 21) u85 85),Z1340,Z1340⟩,Z2338,Z3445,Z5720⟩⟩,⟨⟨⟨Z186,(R Z6182 u10 10),Z186,Z186⟩,⟨(R u32 Z1627 32),(R (R Z7568 u21 21) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u119 (R u113 Z2719 113) 119),Z3862⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6534,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7680 u21 21) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2987,Z5077⟩,⟨⟨Z1021,(R (R Z6975 u21 21) u85 85),Z1021,Z1021⟩,Z2172,(R Z3235 u55 55),Z5306⟩,⟨⟨Z1401,Z7321,Z1401,Z1401⟩,(R u112 Z2376 112),Z3533,Z5760⟩⟩,⟨⟨⟨(R u66 Z286 66),(R Z6272 u116 116),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u96 Z1650 96),Z7603,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2776,Z3882⟩,⟨⟨Z633,Z6620,Z633,Z633⟩,⟨Z1971,(R Z7722 u116 116),Z1971,Z1971⟩,(R u107 Z3041 107),Z5140⟩,⟨⟨Z1191,Z7097,Z1191,Z1191⟩,(R u107 Z2235 107),Z3323,Z5453⟩,⟨⟨(R u96 Z1444 96),Z7345,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2457 48),Z3617,Z5866⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z6402 u21 21) u85 85),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u66 Z1754 66),(R (R Z7642 u21 21) u85 85),(R u66 Z1754 66),(R u66 Z1754 66)⟩,(R u119 (R Z2834 u115 115) 119),Z4854⟩,⟨⟨Z736,(R Z6757 u10 10),Z736,Z736⟩,⟨Z2025,(R Z7806 u116 116),Z2025,Z2025⟩,Z3121,Z5189⟩,⟨⟨Z1255,Z7123,Z1255,Z1255⟩,Z2295,Z3392,Z5646⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R (R Z7404 u77 77) u82 82),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2480 112),Z3697,(R Z5970 u77 77)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19546 ok19546)
