import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s15381 : Store4 := (node (node (node (node (node (lf 17314627618) (lf 12819325111) (lf 1085497268139327664) (lf 7896017195049270280216)) (node (lf 14765490333) (lf 7315497029) (lf 3326211) (lf 107763145932836)) (node (lf 11879686309) (lf 122609976533143) (lf 3309923) (lf 135255768875116)) (node (lf 101717107957911) (lf 15906709733) (lf 783713201077731358) (lf 101717107957911))) (node (node (lf 147339658756112) (lf 1548465) (lf 140204310192311) (lf 91268592222216)) (node (lf 98967590600869) (lf 130856783569094) (lf 3326231) (lf 127554489745446)) (node (lf 1071961176731410598) (lf 16711885001) (lf 3187075) (lf 1071961176731410598)) (node (lf 9076653868811560468630) (lf 132506789159081) (lf 1080956277062393896) (lf 9076653868811560468630))) (node (node (lf 18522734644) (lf 125358554316997) (lf 139105067032763) (lf 137448081276936)) (node (lf 26940786663461) (lf 1522266157712302146) (lf 3359023) (lf 8707809056576439468082)) (node (lf 8855234388183685070992) (lf 14832853149) (lf 927820693310562320) (lf 8855234388183685070992)) (node (lf 16711622809) (lf 132507057627309) (lf 981884780365135907) (lf 16711622809))) (node (node (lf 117659959279767) (lf 114912455614661) (lf 14093884494345342271550) (lf 129752439291926)) (node (lf 101716168319113) (lf 118761551708356) (lf 3293509) (lf 137452242026566)) (node (lf 11363464596172608782372) (lf 17114587343) (lf 1080947480969371672) (lf 11363464596172608782372)) (node (lf 12685107381) (lf 139654084813006) (lf 981902372551442499) (lf 12685107381)))) (node (node (node (lf 1188989886728896521) (lf 12819292335) (lf 16846315731) (lf 6715425577628246376478)) (node (lf 12751986838) (lf 120960239378628) (lf 3227913) (lf 130852890460196)) (node (lf 130304007577765) (lf 9076798002144061571222) (lf 3342697) (lf 137454926381166)) (node (lf 105015642841255) (lf 15906676901) (lf 963857187447529502) (lf 105015642841255))) (node (node (lf 5301985297) (lf 581699) (lf 1144050111280234678) (lf 8560090965708674318344)) (node (lf 125356406571173) (lf 7583965201) (lf 3277083) (lf 135251071254566)) (node (lf 7583703085) (lf 6376087635) (lf 3383707) (lf 7583703085)) (node (lf 3825639465) (lf 1117020815994978472) (lf 981879282806915107) (lf 3825639465))) (node (node (lf 47832447000599) (lf 1468220762757849154) (lf 1135045111048782010) (lf 8781388851895389683734)) (node (lf 57727112241161) (lf 1089990970954121427) (lf 3277107) (lf 127556503011396)) (node (lf 1378133375302656034) (lf 14832738461) (lf 1116971880478433296) (lf 1378133375302656034)) (node (lf 12685107379) (lf 1080994217999302828) (lf 1080973869248479299) (lf 12685107379))) (node (node (lf 10330573028832560988168) (lf 128107132035271) (lf 1148555360443547838) (lf 137449020801046)) (node (lf 8560081976655523119240) (lf 65426781003847) (lf 3342663) (lf 129756465823826)) (node (lf 101167217918116) (lf 1827037) (lf 86871887863838) (lf 101167217918116)) (node (lf 12685058205) (lf 139654017433774) (lf 1144034160575987747) (lf 12685058205)))) (node (node (node (lf 92369178460297) (lf 17114325167) (lf 2023543) (lf 9298086841542593069086)) (node (lf 303139) (lf 1695823) (lf 3293453) (lf 129753378816036)) (node (lf 11142328850567662002214) (lf 8120901719) (lf 3285391) (lf 129756465823826)) (node (lf 135801968418983) (lf 66528037642313) (lf 1080950779504255006) (lf 135801968418983))) (node (node (lf 139273) (lf 1459212463588810818) (lf 2056315) (lf 107761266884616)) (node (lf 1324087980348203042) (lf 14027448465) (lf 3260709) (lf 107764085456946)) (node (lf 11879702673) (lf 122060556427474) (lf 711647908310794256) (lf 11879702673)) (node (lf 12416639145) (lf 8255299691) (lf 927837185984806947) (lf 12416639145))) (node (node (lf 1252047979033067543) (lf 13826064583) (lf 139105000063164) (lf 8707664925995200561174)) (node (lf 92919941079177) (lf 133055538446547) (lf 3424567) (lf 135253084520516)) (node (lf 133603213615283) (lf 8523603999) (lf 711652308504789016) (lf 133603213615283)) (node (lf 138001528610995) (lf 69826572574767) (lf 1135019264605519907) (lf 138001528610995))) (node (node (lf 972878684850667656) (lf 128106595147913) (lf 3187075) (lf 7305658340891777351716)) (node (lf 12550791341) (lf 119311441748167) (lf 3342675) (lf 137453047332946)) (node (lf 30239992635415) (lf 1810641) (lf 112160655638563) (lf 30239992635415)) (node (lf 16980091037) (lf 132507192107241) (lf 1144046255204073539) (lf 16980091037)))) (node (node (node (lf 900812294652559497) (lf 1564861) (lf 69826975031351) (lf 7896026217641687826484)) (node (lf 1315079681179164706) (lf 131406606491847) (lf 3277077) (lf 107763280150566)) (node (lf 12819226791) (lf 14564384921) (lf 3252619) (lf 12819226791)) (node (lf 9076653869361651925158) (lf 1621357445551554600) (lf 1144001175226966046) (lf 9076653869361651925158))) (node (node (lf 13960085649) (lf 125908377215173) (lf 67627146502203) (lf 129751499767816)) (node (lf 11678318759) (lf 16174948553) (lf 3227943) (lf 130853829984306)) (node (lf 16174686381) (lf 6241869901) (lf 774698303698001936) (lf 16174686381)) (node (lf 12416622745) (lf 68727060930605) (lf 981880382318559267) (lf 12416622745))) (node (node (lf 118209782210711) (lf 57729259987013) (lf 69827243729007) (lf 9076680872263355498518)) (node (lf 128105521160359) (lf 119311307530437) (lf 3375425) (lf 129755660517446)) (node (lf 133053390684339) (lf 14967070879) (lf 963853888912908312) (lf 133053390684339)) (node (lf 1548349) (lf 13503521126143666798638) (lf 1080977167783411747) (lf 1548349))) (node (node (lf 18925436986) (lf 128106595131529) (lf 3260675) (lf 9076545771971115532324)) (node (lf 12483674284) (lf 122609976631447) (lf 3162467) (lf 135255500439656)) (node (lf 93694038668630720082395158) (lf 876579) (lf 131951865233443) (lf 93694038668630720082395158)) (node (lf 4228309023) (lf 1085498367919587536) (lf 6641539518842936737816) (lf 4228309023))))) (node (node (node (node (lf 1122313) (lf 12819325103) (lf 16846348531) (lf 6715371534432717832222)) (node (lf 1302559) (lf 7315628109) (lf 3350935) (lf 8781541981979301953572)) (node (lf 12684992677) (lf 135804116066455) (lf 3342691) (lf 137454792163436)) (node (lf 135802102669491) (lf 15638241477) (lf 819741998096760862) (lf 135802102669491))) (node (node (lf 17985798188) (lf 1515697) (lf 1144050661371822294) (lf 7748380183268449107976)) (node (lf 1026919682631073957) (lf 1712209) (lf 3375385) (lf 129753513033766)) (node (lf 3288719377) (lf 14564270233) (lf 3219847) (lf 3288719377)) (node (lf 1515577) (lf 1117024664621449416) (lf 1116985074618228776) (lf 1515577))) (node (node (lf 1237015) (lf 1630279) (lf 140204578660539) (lf 8707809033486695284744)) (node (lf 31338833174565) (lf 1522266157846519874) (lf 3440943) (lf 127555295051826)) (node (lf 1466419) (lf 14832804045) (lf 981863889644052496) (lf 1466419)) (node (lf 1531963) (lf 139104127590573) (lf 1144014369366499382) (lf 1531963))) (node (node (lf 1253401) (lf 119310502125765) (lf 140204578889967) (lf 130851950936086)) (node (lf 128105521160357) (lf 120960574963908) (lf 3342661) (lf 8707809067571555745862)) (node (lf 101716973740197) (lf 14966972575) (lf 1116976278525206552) (lf 101716973740197)) (node (lf 12685107373) (lf 139654084812974) (lf 1080983764853276707) (lf 12685107373)))) (node (node (node (lf 1188989886728962057) (lf 12819292319) (lf 16846315699) (lf 7896017198347805163550)) (node (lf 14899470486) (lf 129756332400836) (lf 3326217) (lf 1343524)) (node (lf 130304812884133) (lf 9076770979996205891734) (lf 3244397) (lf 2015350)) (node (lf 105015642841239) (lf 15369543845) (lf 981871586225446942) (lf 105015642841239))) (node (node (lf 5301985311) (lf 680003) (lf 136905708339416) (lf 8707664918298619166728)) (node (lf 1368103) (lf 14027448525) (lf 3293467) (lf 137450094542886)) (node (lf 7583703081) (lf 8255135827) (lf 3473791) (lf 7583703081)) (node (lf 3825639449) (lf 1117024664621220008) (lf 1080958476085461027) (lf 3825639449))) (node (node (lf 47832447049751) (lf 118211393167559) (lf 1144052310303523002) (lf 91269531746326)) (node (lf 57727112224777) (lf 119861130461395) (lf 3309875) (lf 129755526299716)) (node (lf 1378133375436873762) (lf 16980353181) (lf 1134986279256350736) (lf 1378133375436873762)) (node (lf 138001394393267) (lf 1135037413527748780) (lf 1117002666804314179) (lf 138001394393267))) (node (node (lf 119307280507017) (lf 114912455614601) (lf 1148555359906676926) (lf 115458787917846)) (node (lf 8560118005452542083208) (lf 47834326425623) (lf 3457359) (lf 130855977467986)) (node (lf 103366241173668) (lf 1827033) (lf 94568469332003) (lf 103366241173668)) (node (lf 16980091061) (lf 1974385) (lf 1117024657037197379) (lf 16980091061)))) (node (node (node (lf 109961364504713) (lf 17114325151) (lf 69827109511255) (lf 9371873817837565493278)) (node (lf 319523) (lf 7449731143) (lf 3211535) (lf 9076870031144286797860)) (node (lf 11879702695) (lf 14564384981) (lf 3375473) (lf 9076861049233799479378)) (node (lf 135801968418967) (lf 66528037642281) (lf 1116979577059827742) (lf 135801968418967))) (node (node (lf 114910844559497) (lf 1459212463857246274) (lf 69827377979483) (lf 108860778528776)) (node (lf 100617059377319) (lf 14027432137) (lf 3309861) (lf 108863597101106)) (node (lf 16174686383) (lf 137453853442267) (lf 711647910458277904) (lf 16174686383)) (node (lf 12416639129) (lf 1941613) (lf 954858784151855150) (lf 12416639129))) (node (node (lf 1252047979033116695) (lf 14362935495) (lf 139104999932092) (lf 8781451902290172985366)) (node (lf 128104447402149) (lf 1744981) (lf 3359035) (lf 137452107808836)) (node (lf 133603213631667) (lf 14967070935) (lf 756688304778575896) (lf 133603213631667)) (node (lf 16845889723) (lf 62129856700463) (lf 963883575726948387) (lf 16845889723))) (node (node (lf 118759605084296) (lf 128107132035269) (lf 3195139) (lf 91270471270436)) (node (lf 1433773) (lf 135804250415303) (lf 3318163) (lf 129757942218856)) (node (lf 65424633258023) (lf 1777873) (lf 113260167282723) (lf 65424633258023)) (node (lf 9298010295745849426076) (lf 132507192107217) (lf 7895918111459421437968) (lf 9298010295745849426076)))) (node (node (node (lf 5167751185) (lf 1564857) (lf 1684415537855774774) (lf 6567716504954852261896)) (node (lf 1315079681447600162) (lf 122059751022790) (lf 3162391) (lf 107763280150566)) (node (lf 16040452263) (lf 14564368585) (lf 3277175) (lf 16040452263)) (node (lf 9076653869361651925142) (lf 1621361843598065704) (lf 900812289283219496) (lf 9076653869361651925142))) (node (node (lf 114361021636744) (lf 116561924391109) (lf 140204713140467) (lf 130851011411976)) (node (lf 12215189671) (lf 14027399313) (lf 3260711) (lf 1458226)) (node (lf 11879653521) (lf 14832853205) (lf 783705503086960656) (lf 11879653521)) (node (lf 16711622837) (lf 62129722466349) (lf 1080959575597105187) (lf 16711622837))) (node (node (lf 100066162573463) (lf 40136939708425) (lf 69827243728991) (lf 108861718052886)) (node (lf 128104447402121) (lf 121510330785989) (lf 3408193) (lf 130855172161606)) (node (lf 133053390700723) (lf 14967038159) (lf 981868287690563608) (lf 133053390700723)) (node (lf 4094124085) (lf 13503584176538449985582) (lf 1135020364117164067) (lf 4094124085))) (node (node (lf 155037179789342) (lf 8560262142083443769480) (lf 3285391) (lf 9224119724561060380708)) (node (lf 1417261) (lf 135804116164807) (lf 3195235) (lf 137454523727976)) (node (lf 93696104730989123407855654) (lf 194620672196642) (lf 138548935098403) (lf 93696104730989123407855654)) (node (lf 4228243487) (lf 1085498367919587504) (lf 6715371531134182948888) (lf 4228243487))))) (node (node (node (node (lf 22541666230281) (lf 12819325087) (lf 16577880275) (lf 7895963155152276619294)) (node (lf 253975) (lf 130306155323589) (lf 3178761) (lf 115459727441956)) (node (lf 15906218149) (lf 9076798002144061571270) (lf 3178857) (lf 1949806)) (node (lf 101717107859607) (lf 15638241445) (lf 837756396002107422) (lf 101717107859607))) (node (node (lf 3154370577) (lf 104466222612656) (lf 1117028513516011702) (lf 91268592222216)) (node (lf 125355869667493) (lf 7583965263) (lf 3195163) (lf 130853024677926)) (node (lf 7583703087) (lf 16711884953) (lf 3416479) (lf 7583703087)) (node (lf 3825655833) (lf 1117024664621449384) (lf 918828887084204067) (lf 3825655833))) (node (node (lf 30238650343447) (lf 1468216364308684866) (lf 1144052860663513306) (lf 6125057705276382412822)) (node (lf 22542605918217) (lf 120410953392339) (lf 3457327) (lf 108864805060676)) (node (lf 11289668611578937106466) (lf 16980353237) (lf 1080943082922598416) (lf 11289668611578937106466)) (node (lf 8254873651) (lf 1135039063399366860) (lf 981886979388424227) (lf 8254873651))) (node (node (lf 1677910025) (lf 128106595147973) (lf 1148555360443678942) (lf 1228822)) (node (lf 128104447385737) (lf 120960776315076) (lf 3162439) (lf 9224317901636362715206)) (node (lf 103915996995749) (lf 17114587295) (lf 1134990677303123992) (lf 103915996995749)) (node (lf 16980091067) (lf 131957436039342) (lf 1117012562409111587) (lf 16980091067)))) (node (node (node (lf 110512261177481) (lf 17114325175) (lf 16309182643) (lf 7527091324072197799966)) (node (lf 122058542669974) (lf 129757137731789) (lf 3178765) (lf 135250937036836)) (node (lf 1433647) (lf 9076798002144061472918) (lf 3211631) (lf 2048122)) (node (lf 135802505322675) (lf 1062977070777794724) (lf 981871586225709086) (lf 135802505322675))) (node (node (lf 148439304486928) (lf 1613893) (lf 136905708208312) (lf 97865662087176)) (node (lf 1324083581899038754) (lf 14027448521) (lf 3178789) (lf 115459861659686)) (node (lf 11879702701) (lf 138003542139091) (lf 684626310546522128) (lf 11879702701)) (node (lf 8120639513) (lf 7449976939) (lf 1135001672419213347) (lf 8120639513))) (node (node (lf 1252030385236410391) (lf 117661570236615) (lf 139105067180253) (lf 97866601611286)) (node (lf 97318121824421) (lf 133055269994707) (lf 3391797) (lf 130855037943876)) (node (lf 102816619602099) (lf 8523604047) (lf 1143993478645309456) (lf 102816619602099)) (node (lf 16845873339) (lf 1957999) (lf 927853678659469347) (lf 16845873339))) (node (node (lf 118757524684936) (lf 128107668906183) (lf 1148553160883421374) (lf 130851950936086)) (node (lf 8560118009301034123400) (lf 65426781003799) (lf 3277139) (lf 1720402)) (node (lf 103366442524836) (lf 1827025) (lf 95667981148206) (lf 103366442524836)) (node (lf 12684992669) (lf 62129856946281) (lf 1135039055815114787) (lf 12684992669)))) (node (node (node (lf 109962438246537) (lf 9371806279240076607646) (lf 69827109511223) (lf 8043744273325080887326)) (node (lf 417827) (lf 12322920488879407095878) (lf 3244303) (lf 97867675353126)) (node (lf 16040468655) (lf 14564384969) (lf 3482023) (lf 9076870068527682142312)) (node (lf 105015642742935) (lf 62129453998121) (lf 1134993975837745182) (lf 105015642742935))) (node (node (lf 11812348040) (lf 117111747322053) (lf 69827377979451) (lf 115457848393736)) (node (lf 100067236446375) (lf 16174948557) (lf 3326245) (lf 127555295051826)) (node (lf 11879686313) (lf 137453719216338) (lf 756683904920084496) (lf 11879686313)) (node (lf 16711622839) (lf 59930564993069) (lf 963865983540641827) (lf 16711622839))) (node (node (lf 100615985504407) (lf 14362984647) (lf 139104060407996) (lf 107762206408726)) (node (lf 97318121824393) (lf 5704933445) (lf 3391803) (lf 115462009143366)) (node (lf 102266796671155) (lf 14967070927) (lf 783709902542848024) (lf 102266796671155)) (node (lf 16845856947) (lf 69826438094895) (lf 963883575726948419) (lf 16845856947))) (node (node (lf 18925174814) (lf 114912455598217) (lf 3219847) (lf 8781397866791225835556)) (node (lf 1532077) (lf 119311441649815) (lf 3375457) (lf 130857453863016)) (node (lf 65424633258007) (lf 122060556402896) (lf 116558702215203) (lf 65424633258007)) (node (lf 4228341791) (lf 132507192107185) (lf 7896026197850478526480) (lf 4228341791)))) (node (node (node (lf 17985536016) (lf 1564849) (lf 136905775308983) (lf 82472499068936)) (node (lf 99517413531813) (lf 130855844044998) (lf 3211543) (lf 108862791794726)) (node (lf 16040583343) (lf 16711885013) (lf 3309943) (lf 16040583343)) (node (lf 9076626847213796245654) (lf 132506789388489) (lf 981877083783626787) (lf 9076626847213796245654))) (node (node (lf 5704687641) (lf 125358017413317) (lf 140204713140443) (lf 1114120)) (node (lf 12215238823) (lf 16174948497) (lf 3309863) (lf 135251876560946)) (node (lf 16174686377) (lf 14832853197) (lf 918813493921603600) (lf 16174686377)) (node (lf 12416524441) (lf 68726792233005) (lf 1144009971319816227) (lf 12416524441))) (node (node (lf 117658348617879) (lf 57729259986953) (lf 14093884496544902398014) (lf 115458787917846)) (node (lf 97318121808009) (lf 990910679573217476) (lf 3178821) (lf 1622086)) (node (lf 1482805) (lf 17114587351) (lf 981868287690825752) (lf 1482805)) (node (lf 8389107765) (lf 132507191861423) (lf 1144027563506122787) (lf 8389107765))) (node (node (lf 1540253) (lf 8560262142083443753096) (lf 3293443) (lf 97867541135396)) (node (lf 4094009381) (lf 118211661586583) (lf 3228003) (lf 130857722298476)) (node (lf 93696104730988573316399126) (lf 1990885) (lf 139648446742563) (lf 93696104730988573316399126)) (node (lf 8523341871) (lf 1085498367919390896) (lf 7895963151853741735960) (lf 8523341871))))) (node (node (node (node (lf 1188972293469110281) (lf 17114325179) (lf 16577880243) (lf 7895990176750040891422)) (node (lf 516127) (lf 130306960629957) (lf 3211529) (lf 127554355527716)) (node (lf 15906349229) (lf 8191327264458147414166) (lf 3309929) (lf 135255903092846)) (node (lf 135802102669463) (lf 15906676933) (lf 927828389891694622) (lf 135802102669463))) (node (node (lf 5301854225) (lf 565315) (lf 1144050661371592886) (lf 97865662087176)) (node (lf 125356406538405) (lf 7583965257) (lf 3244315) (lf 1359910)) (node (lf 3288702993) (lf 1794139) (lf 3359103) (lf 3288702993)) (node (lf 8120639543) (lf 1080992018976014504) (lf 927836086473162787) (lf 8120639543))) (node (node (lf 47830836387863) (lf 1468220762355195970) (lf 1144052860663513274) (lf 90170020102166)) (node (lf 57727112241189) (lf 133605361361107) (lf 3195187) (lf 115461874925636)) (node (lf 1378131176279400482) (lf 16980353229) (lf 1080943082922860560) (lf 1378131176279400482)) (node (lf 11585104751533025091634) (lf 1135039063399366828) (lf 981894675969933347) (lf 11585104751533025091634))) (node (node (lf 48929945346057) (lf 110514274869385) (lf 1148555360443678910) (lf 135249997512726)) (node (lf 6789194545579406164104) (lf 1761367) (lf 3211591) (lf 127557442535506)) (node (lf 103366442524850) (lf 1585318752055656528) (lf 1143997876692082712) (lf 103366442524850)) (node (lf 12685058221) (lf 1144046262788145326) (lf 1135026961187029027) (lf 12685058221)))) (node (node (node (lf 110512261243017) (lf 12819226783) (lf 1126035163082014898) (lf 7896026205547059920926)) (node (lf 14899724447) (lf 129757137707204) (lf 3244301) (lf 137449960325156)) (node (lf 7449468967) (lf 9076798001593970114710) (lf 3244399) (lf 137455463252086)) (node (lf 100617327796375) (lf 1908841) (lf 1080950779503992862) (lf 100617327796375))) (node (node (lf 148439304618014) (lf 1459208065542299714) (lf 136904768684216) (lf 9224173752363426136072)) (node (lf 1324087979945549858) (lf 16174948559) (lf 3195173) (lf 129753513033766)) (node (lf 11879702697) (lf 138003676356819) (lf 684626312694005776) (lf 11879702697)) (node (lf 12416639157) (lf 8255283307) (lf 810743594935025710) (lf 12416639157))) (node (node (lf 1252047977422454807) (lf 117661570236615) (lf 139105067180221) (lf 8560090973405255712790)) (node (lf 101716168335525) (lf 133055538430163) (lf 3359031) (lf 1605700)) (node (lf 133602945179827) (lf 6375989279) (lf 1143993478645571600) (lf 133602945179827)) (node (lf 12819325107) (lf 69826572574799) (lf 1080976068271767587) (lf 12819325107))) (node (node (lf 118759605084310) (lf 119310502125705) (lf 3162371) (lf 137449020801046)) (node (lf 8560118009301034107016) (lf 65426780905495) (lf 3293523) (lf 135254024044626)) (node (lf 1499191) (lf 1810649) (lf 102265050841123) (lf 1499191)) (node (lf 16980091053) (lf 13577312605488242360368) (lf 1144046255204073507) (lf 16980091053)))) (node (node (node (lf 109962438312073) (lf 1441185969646010416) (lf 66528440148023) (lf 7896026211044618059816)) (node (lf 1315075283132653602) (lf 131405666967751) (lf 3178773) (lf 8707664934791293583398)) (node (lf 131403519221927) (lf 16711885015) (lf 3211639) (lf 9224480049914646020200)) (node (lf 135801968320663) (lf 66527500509225) (lf 1144001175226703902) (lf 135801968320663))) (node (node (lf 13959831688) (lf 125907840344261) (lf 69827243499579) (lf 127552476479496)) (node (lf 100067236446375) (lf 14027432081) (lf 3211559) (lf 129754318340146)) (node (lf 11879686289) (lf 137453853434066) (lf 756683906732064784) (lf 11879686289)) (node (lf 12416622761) (lf 68727060930637) (lf 963865983540813870) (lf 12416622761))) (node (node (lf 118209782161559) (lf 1646665) (lf 2089087) (lf 107762206408726)) (node (lf 101716168335497) (lf 5973385285) (lf 3350935) (lf 127556637229126)) (node (lf 133053122248883) (lf 17114587355) (lf 918817891968114712) (lf 133053122248883)) (node (lf 1126004373065261234) (lf 13503584177088541573166) (lf 981897974504865827) (lf 1126004373065261234))) (node (node (lf 18925436958) (lf 119310502109321) (lf 3227907) (lf 91270471270436)) (node (lf 1532079) (lf 122609976631495) (lf 3473761) (lf 1900648)) (node (lf 65424633159703) (lf 876611) (lf 119857237147683) (lf 65424633159703)) (node (lf 8523341883) (lf 132507192074449) (lf 6198817661073102192664) (lf 8523341883)))) (node (node (node (lf 17985798160) (lf 1548473) (lf 140204310421687) (lf 90169080578056)) (node (lf 125906229502117) (lf 130856783577295) (lf 3277079) (lf 115459861659686)) (node (lf 131404458746023) (lf 14564368537) (lf 3449251) (lf 131404458746023)) (node (lf 9076653869361651826838) (lf 136904835899593) (lf 1080956277062172707) (lf 9076653869361651826838))) (node (node (lf 18522472472) (lf 125358554284229) (lf 139105067229371) (lf 135249057988616)) (node (lf 1384489) (lf 1522263958689046594) (lf 3326247) (lf 137450899849266)) (node (lf 16174686353) (lf 16980353243) (lf 927820693310300176) (lf 16174686353)) (node (lf 16711622825) (lf 13429734148749316948012) (lf 981883680853491747) (lf 16711622825))) (node (node (lf 117659959230615) (lf 57729259970569) (lf 14093884496544365527102) (lf 127553416003606)) (node (lf 128104984289445) (lf 120960776315090) (lf 3195205) (lf 135253218738246)) (node (lf 3557187621) (lf 14967038111) (lf 1080947480969109528) (lf 3557187621)) (node (lf 8389107757) (lf 140203773255855) (lf 981902372551442467) (lf 8389107757))) (node (node (lf 14765490333) (lf 1679437) (lf 3318163) (lf 9076599815166644076580)) (node (lf 7315234853) (lf 135804116164759) (lf 3260771) (lf 1933420)) (node (lf 101717107957927) (lf 1982692) (lf 783713199668355102) (lf 101717107957927)) (node (lf 8523341855) (lf 1085498367650955440) (lf 6715425574329711493144) (lf 8523341855))))))
set_option maxRecDepth 524288 in
private def p15381 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20de1e58835878e20ce15a83fe86f3046c05e437786f20ddc239483185720fe2417c35f011520b623184228a2b0f8c1f48515017120ae20581589053102c0ab4827812605c440147b9883a1ee2412c2ff080a0b32411c35d041a108423448218606095240fc325085d20761f883e48a4f0cf41a182ce8a170fc41e4416b89261274017850b00a505a60b5821f02d1117605f80a686a3089c23f41ff86a207fc22e445f8a4e117a39dc0930e750f6e06480ac85430a841ed481b89fe206639682a6902f0e5404b44a5810a01ec2528052902b024c25b80b090270b4c118401781a2005a408c0d10149203e0b7815d02ad1f5e05f87d6901b132c0a5480b821e02b2404c38906fd201e270822e900b12bc38d80ae90071c8c057480181a202e23ffc039006e04ec00b475986de0dac18f83190eb11ff619d83328ff7083c04747f9801e06f403947f786360c4c12647f5826200ea3f9c10d0a211fc618c80728fdf05bc05d47ed82e602ba3f5c177015d1fa616982cc8fcf088411181668fcb05d40a547e383ce04b411247e18896111c19f87ba8fbf05cc15347dd87161f3409e823d056a1002292c40b02ca14923edc31f00dd1f6609c83fc8faf057405347d58a3612ea123c2e9048d1f4e15782508fa3034c05c47cf836e03b23e6c38b0eaa04f409c80a48f970e140728271074d1f2615f825705ce094a3e3c2e704911f1617e875d04a60ab412987ad04da1ec23e1c409059e0b3417887b08f830a5c3d147278e4e025a3dfc449088e08343c547bd889611140f284548f7707ac22a47b9836a10b20d0c29704d209420cec1a1043606723dbc10d0e311ed61c1826504791ece0df842c8f630cb419783748f5f112422a821908d91eb620482d088e311c411740d981b2061405d47ab856a0ff23d4c2af07f91e9e13c874c8f4b099c11f47a384c209423d0c26504a11e7e06280968f3b0aac11e479b82ee1c62275c40b0f2d0d9e27583668f330994129479787060dfa3cac25705a608fa3c9c259048d1d0e12e82468e6b034405044ef89de0dea399c47d0e3b132c153452583960562291c37d015114861c580a88a3f033c0cd4519822e033405c40218062008228ac2af027a1002288c16f0179142e17387328a0b04341f583e48a03102c0c7815a89ef08ac00044ef89de0afa279c4730e42091a26bc1b70e8508ce11382328463089c118422f844e08ba04bc091012d091e11482468133024404c400189ae0002250c4d70941122e26b848a895713cc255449189e61242275c51509d5131628a84c489a3147c26844d58a4a1352254c51109511266288849889b31464285448f8a32123a243c523090d1206290850486f714041bd436789ee0d9a000c48100010afe11582be858708ac1614149812a0522057c093015d02b604980ac849308a412440e7836e039a10bc4d9042d143e049873485430dec38e850e853b0a841b6829c8a53043c149847687b70ec41ed44c18a5213023c8c40d06fd185617782488c1f0214307451b8a22146a04dc0910135183e19586148be700a401585f28beb17d4012860e829702540a54245845209123c7c5190a1d1cbe04a872e8f1b063c03044e78452139a39dc4b7015d0f6e22c83da8a1b148c28645038a060dea24ac0930e7511de042802f000211dc24a478b86ae11b23c4c2b3067a0dd23c3c2bb00711e161a284528f0706ec2164781880e0b423b2c3830ec91dfe1c3823c8efb0e1c120477b86d20db41464779862a0d6c15683748eef0c640374775847608fc1c3828c8a2f099428b477384ce08f23b8c267002d1dbe13380148edb099c00941d7829a075a3b5c38b04811da61c5823e8a2f0e0c1d144cf8a52133a263c41b098e148c28b41478126051a3b3c0910e4e02623b2c279047913e627c837a8ec7039405244e189e613823b0c32705ce0b423afc389078d121629084848ebb0bf412a44f586c20dd2040c3410101039e09a809d01cd11761b3845d0a4e13d23adc3410ead1d663a883308eaf0d541ba475386aa1d4c3a74755857210023a9c33b067a090226dc4db042d1d3e156874f06e91d4616582cd08120cca3a7c2630535149e2948526894b129424ec5230939133629284cc894f1464253474d870608fa3a5c1d103121d26205815a8e8f100c1bf474587020dfa3a1c1e7026a08923a0c40b06fd1cfe102808889a7118c21444618a52134a1a6c34d08c11cf6203837e8e7712dc05644fb89f60dea25fc4bb093f144424f4483890612fa39cc08500f600bc25284938a46124a264c2fd00c111ee264847b08f311e4000473788120dfa26ec23308e31374238846f88de0002398c0930e6112d624184b4858308ac160472580021c9404d44978a42125a058c093016113be27984ee89db144427644b786f612dc29184fa8163043c0584735818e02ba397c37b0e5e052a399c29104a911d607a80a8828f051c2638475096e02ba398c173029513fe27f837a895b1484256448d8a421232397c4ff0e5b144426444778a3211da395c47700011ca629084dc8e471c8c25b447f86f6140423ec47f08fa0002393c0010e4b12b4290846e89cf0924273872388ea11ce23980008e43148c27344fd89fa0dea38fc2fd05a11c7628c84fc8e37148c25b4719812602c20a2c09502890a9e04a814682570a9c095839507dd) (q (ReplayFast.packedGroup 6 0x194a008c0d10021206e04a881a89df08ac2774471844e11c243bc38910ed220604a8000828303440a0456b871615aa43fc09108f90fbe09283ee90b308a442c461584521852075c40d05a103a6075822301d1134e20184d2905b100c416444382360fa21b2c2070885084e1098364811b084c04642058452081240fc1c1103d1ee618b87b88bdf081c2f7487d881a056a43dc38b047921e6206815890ef0414054487584be08c2439c1bd00dd21c61588038866f20e40ab4335866e0da419a486f832e02f2235c33f08a510fe0f2843f08a50fbe1e983ee8887110c1ab846a90db0c0c129486b829e0dfa434c10501f110ee1c083f10e8a21a421d83c490d30fc41f14867880a0bec168478188b2106a286c11b01710f5e28683d68843101c0ad84210f012196203815a90c706bc0cf48618392056229ac2ad0a69217e253807690bb06e442dc31f00e521660498000855b094c156825490af099c129436586ca11a242ac26507060e9a429c0ff012d210608d83e488f711ec0a544478e5212b4118803d0131072e20581cb088d20fe15885d8907306dc0d780ba906f0df40f381eb07951f4e113847c874b0cac161430f84e209420ddc3a5074e0c840dd842d080e059a185c30f06d60c2a3aac31506090be60d8812f016603b2046c3650119081611386c480b3103402c815b0e7e081404782f90ea90166206820b00b2023c3aac35905a1194e19582c08ca30c6c18982528c9f0cd4199835505ee0952314c36906e20a7a30dc10b021208922d8c20d06ba108423645a583d61e122b5c24b0ad608f41a187688b3f17443e983fe8ae71d543e984008a8b04cc41c85d104a114ee18b842a8a6312140044195832a02f203fc34b00fd0fe615783f8851f0e2c05341418022005e0d980ba800b00144208095002e041435b4017851e2104052800510820e2404a86b6800b0a3c2d2814102360464089883710820ecc1fd80bb0a6208940d98005002300443c38016800b16940a0811302322104147883702360ecc1fd8531044a02ec29d81b3006a001229fc45108aa0da419f846d089514ee42085a50282044c08c828f106e046c1d983fb0a62089405d81af014d14d613e82528a63040c1d980a501420e2c0f5828b07790a3e2d281410232044c42080cf01660a3c112452d84260d940474141906e169442088010282040c0808105006a02e405e80cf044a082c0ca820d0a2a0fec29880950ca2186c329852d0c9d14c604a883f0c4d14b601883ed0a89050607c80f7028100162d28841019e0e2405d83fb036a06142968531006214d4002452d812a193c2968628800b1514002859e8a6302543164141908216940a080cf017105062d28841028202e406680d10069050607a85a5108205041c480a5015203340f08225040202f20a0c8370b4a0504298884b044a0fec10385148a6320dc2d2822108020fec15784cd0771050607a85a5108202542988201028208942b986b6828303340a04531817a16921dcc53b0b0e0ee4298453b8b6214ec015853e8b6300941dc85b0906f169406988408fa3046411240d381a60e1405280f30fa11ea608283890791176609880388b7b10d421b85e68b7716f43d485bb07aa17623d4c3d1079e16c22f7c357088611a22dec5dd0bde0f4c2de477986420c743b4469786c217b610684688aff0f841f48133080115ae3bc835b0ed20c4c1ba455f86a6157a2a5c10507120f2a29cc35f0ff50ee601480270afd0ede05481b70149038607080a686930c4c186428f8126025434a88410692173c11080351082040c1a480a903d60edc1bc822103c216ac1fd8095051e1adc1de81e904321dec29c808f0ad6009c2c783b90b2914e629c854b077215122edc0310011174615c83fe8b9f03442d643bb864210ba1a4c84107160e141c48221012a040c2d2837907f60a2c35b8349077517361a183748b5b02940f380a68b4f0c0c02f43b781a60292147c84102060a3c1c483b70b4e16ae1c481030442086407c80a9014a04840f580d3106d0ede420828f0712040c05481eb076e0f1a2d3c1e101510a3e04a8093051e0de434a45a5812a024c34a4573820603e40f081e501520ef41c5828a876f210408181e103d203e41ee8572851f21040818221051e1ea41fe85a7056a0af42e6801b0a7d0a3e420809501260edc05e869702060a3c0f280f8876f088410c81211082040c1db82211082025435c86b70b4a02a440881eb03d200d43138853006214e22d2c0950d6e21041c2838b0d6a0a2c1f685ce876f210408180950d6e0edc14081eb0a421ac2147c3bd0ef60a3c2bcc2ab053d0a3e2d385d90772176a145c28f06e20a2a1ddc56b0af20eec2b8434983e20ef41a4828e877b0edc2e785a5077217421dbc3bd07760edc2d643bd8b560ef42f648538af20ee42bd4851837a016a427c06500151fe619187f8909b0d541ad82d09097044c09e80b89093036c05c4847857a1e2609f80388abf0c543c44549836a10ba002c0050abd14d629a83930a910166105805906be0232422c359011d210e1058363053a0a7c04682ad00b2094a420c091012a19f2266c11b099a0de4105808e899b0d8c1b283e882c313340b041e3826a078c112452d80ca00c4296483f810a00c4298483d881a0b3241dc3c7079207ac1a3845290730abc1ee813307fd) (ReplayFast.packedGroup 6 0x1fc0b08225030203642c581f5012905860b2812b81ee03cc094c52302b104960aa8004824707240b28154812b0154104807f024623c400282250346058c2df809511d903661048088812b024404a81dd02c2136a03fc07f00aa23c40028091024e046c06c817f032208940e485c5024a053c0f5844908ce17a42de868e824b0014478807f024e03640bf822500aa02cc2ce8191031e046c09185bf0352022400281c90b8a076404a858b03ea136c26a81c70aee10c40f884670b7a17a206cc12700fe048c02a88f1000a170406c858b03f20494093807f11e204a400240d980fe23c400280d90253055441c822503d215da06cc00500fe170402a811b11e202440e4873f0a721fec296822501b2177c1b683630bd2017c1ff85d7083207042f18427079e1a4a093c091012619da092c1c903aa03c411285a9034605e4267821703be179c2bb834b08a501fe02a80050122024c10c81cf0412046410885c50bd215dc3a4807f0b7a19ea091c1230a86049c2d480f300a9048e02a82bd0bc604a407985a880ab16e402a81250246178c15e854280ab16e40fd812b0a86015447c41798346001404a809302f205ec02580450822177c2ad81c10bca10542f4835d11c904460f680f880ab16e40fd88f1012614b42f4805502220f341e883d50bc6175c15788be80ab001426184c109a207f40be820b0112023c112805503260dac0ec855b042e06b40d585e50f0616fa0bec4c309a207f4262852b0a5a17a42e0817d011620bc1b185df0bae10641ea834c82fb170404a8093008605e40be81a7034a10442f2855b064a10b20fec005012a024c10d81a30112010c0c088ea83f707f40fd85e90a5a162a095c2a50b72024c0958110857b23c447342a591e223ec2dc41ef800a102c0ea844b01f211240ac815b03de06bc1068224825716e447884c10a2621c401c87870bae0dcc15e85c70bc60f4c152812b071e0e442ce81bf0bc923ee47d88e70bc523ee1e683d107a617a42eb82b106c20a7a47cc0250b1523de0d4821691eb063c05a48f38cf219ec22c867491e30884477c07d0aed23b62f3807f0aed23ae0bc85c091d300140e781c9109613741bc48e7857a00e2472c1cf03aa11a2223c1130171002e24280c5088e002a468c20902660892190c3210855226617a807300b51c8e1c088d08abf08fc120855f059d173611f823d06261732294c0930e4513de04984f68447024c29441bb86fa06ea0a0c22302810fbe2028898854b0a941f741478152051c05248e3821a21a2470c1150449237e09e857291bb208c28a45db84be032c2ed48db84e20ea23ecc2b90fb10c261798381061e0b8c13880db06b60ea418b830891b3036c05d48d7870a0dfa399c0950e6523561d686d891a70b5432948d187e20e8a44fc15d113d0ff609e83fc857f0ba415f48cf86561b82466c13b0075146e1ae8464828f057405f814689bf0ec428d40b189be1c6c05848cb82e602c2391c723016105ae042816a9193019402848c78e060ec437e447b812a11ea462c6690762198a461c3ad0e111e06042878108f101ee042807b08f11e0624f80528a3713fc28d87808b9f0b543e4412d8b9e200406888110176029c0968209118320e411247d790721f8a25bc095096e1f5a103c20708d91f5e0b8881b0fae02ba43ac09308fd13de16a887509ee138a45dc091018e22ea212c37d0606109245fc363053d18260c28608845f089c14080ff045d1cce0b88732917b024c1a8447b82e211ea409c257102522ee391880a895712ac0a548b985320952150c3b1054113760bf82248757089c26e42f387560b8a03dc4a900f509be179826f04a51f2627884e30f910d9e0b880b0852b0d9c14a408d86fa0232393c0c70e4d22de07883e28c030eb4382408d8c021cfc046844a916b1bdc1c186ce91671bdc1c086fe8923124425947c785221f1a26ec28109b922c61408470915f04e4200402d892600b2255c07b0956132a456c4cb029114a6114852891570eb423f48a9812213f611484fc914f057c04c4805900a0262452c22908f913f626c8502877f031c1df44e1817a06c405c44d9845200021dfc171015d03be05c80bd036203ba117c37b09fa13e427084d9095a0efc11744c782ea131a0cbc1970175228e18c806c90e7096c122481790e60052311c0c70196188a1dfc817077d1ee61aa87fc87570c3c06d80b901761ee41d547c98f9208c2450c2fd04a502de0bf80b6913f02fc04c489d8402089244dc26b0025080e100820290a30864110821f033603bc05d444186fa2142101c2030179079622081e490a30bc432882cc83cb07942294619830a214405d460b86d20dac172460981ae02ea2ffc6190c12011c2ff460186b2022a2a4c4290a92108a2fcc5f90c16011430045f9809601242fc4819859a20641684759852e0fcc1f243ab84961d6412583ab055e0f741fe481986760b92258c099103212c23acc133075501be3ac806e8fdf12cc26582a7813202fc3f782a6913306440ab486f823621ba0dfc1bf085d225e0c78156912b089c048847e9127070c43c489184b608c2136c26d05ea094a1cec26d073a0dd41ab83e08a13122c284488f83aa21e2446c1d502b1222e148830e91130cec1ba42e384e2094a170c2e306de0b82443c1c90449221642c850287bf0f7c214488389e2))) (q (q (ReplayFast.packedGroup 6 0x85e00282a08417001423941fd800a11ba0fdc0050e5507e6002847883eb001428141f3800a13fa0f8c00509f107be002837a83db001427d4001800a00020f4c00508ed077e00284e683bb0a4c12441db800a1f4a03dc00500f5076612d81cb800a11c20dcc00508f906b62038156835704d407641a9837a1dda078c34305bd037606780ba80330e2c06e80f10031069641f801883470d5c075419588a2115419683450101060e05d812f0179060608b80b9027a0f920bcc3e3053211a20b0c46d0f160d74075413786320c7c1664133870a1d8a095c20b00be022a094c1eb08a5049e46786d4824b0e24052411587160292088c10101eb037405240f1826e0292051c1af11390276115847c81270fd441d4091823e0652044c5f90bfd01f619d835706e9015608e88e0804f1b1c19586d2800b00140448126800b01540138327000a0754205844b013a0244224815b041a089408080f9022a04bc05283890a7e108402a800503aa027404480910816009c193844b012601f40ad820d044a040407c812f014a0e2c0d482e10ae902760448055000a0754093816310550226048800500aa102c0ea80890232044c112817f02b5024600280550816009c19381d5089207ac4304089800a009c193805503aa07bc07c81350171015604e8089017a00140448091004e0154051887d039e072403f809d0226230205ac84b07c502260028091004e0154051840d064e0b44411809d031e020404480b50c8e02142cb8437086616142ca81c90f0902d604880550d1d028e347832b0d09022604e8005014606240c780888147001404e80a306be0dac1b68369099a016402a8091016a0464089808900be03c41be80bb037a08940e4815501e607ac03987f905be23643ba83ff051220ec1de869081e3001444b815b0372221a05ac0bd0139028e04787fb032a022a050c84306c61fec05e409d824e015604e8055000a058c09280cf01410276002809d016a07240e7822501b2114c0138327000a024c1a280a2816b001405a810302ca04a205ac005013a009c193809308a2114c082834501e2028e04080a2813b03d40808103044a03cc00281cf004e024c088809f013a02d43c880a2816b062405a411190f205540c480a281eb001407a81c902ca07cc095811081eb0154078c00501b208940e7811901f1028e34f832b0d55020620682ce80ab024c3534027800a03c40ea81c900aa11ac002813300aa03c40ea802702f2028c0e4808102c2152c07a417982c21ff43b540f5812615c435782810d35028607a80a082c30cf41994133824e028e013800501e2073c04780a3000a03c402a83650bde04c608d81910179028e07880f701e2028c47483e28147009c00280f103aa073c0e48055017a05fc19980b9044a18a40b0402b86de0cca013c00501e207540e781c900aa02441b4835506ae0d641a98133014605e403f80270c9e110c3c6813102fe0894089802b030216ec42383b88303192434982ef0d05009e078805506aa0d5c1ac83530266028c1b6800503aa073c0e481c3034606041128115004d0606078805506aa0d5c1ac83530266028c002817900fe05bc0e18091012606040c181b50c8a19e425280850b2e104c2c941a383461e241dc4179800a04cc02a835301e205341aa8359014602440498179036e069405a8672834b03dc078417981e201541aa835706b20d4c09980a3000a07540e781c9038608940bc81a5022a044c01341a5816a068c09f83b88347024404983e70b7619d20bcc359025e04ec0d140a3800a10341b581cf0392028c0b18225103204041c581790149028e002840d06d6073c0e4807f01ea028c0d8822502f304bc0b0c13b0771028e051838b103104ce02a800501e2075419a4131880e0644214402b8b12174c01585b4804f02440498675000a04340908133026205e43228161004e17740d2819300c1009e04880930cea0a4c01386710a9a20840d241618b2e05842c34179810a1ce42cb8161879e163a091c87d10c621e2078c05501e2058404880930ce6001407881190226048c112817f10720552091c055000a048c078811b0232015400281910f1605e400281eb03d201540788161039606ac2bd857d086a15ba0d5c0910d1d05e60028179034f102c4304179800a21e419a805482c300140bc8119022604940b08224824b00140b1817f024905e60bc8005025600140b2846b034e048a0d4c69b05aa1ab20d3c00502c6059410488d1044a1f8c0978093014a0e241c5828b034d05e60028093081620ac292815b02c6082446882250fc604bc0528389071605e4145843d034f0ef435141a58122024c479417d86b21fea078c05501e200140be80f902f6135c0488093017219ca0d1c355077105f600281230416086407880050122024c04081230312062c32280850ad103c6002812302fa082c078417d800a05ec0b18165044a040407c417b90f220ac19a40f1800a048c43480f0824721f40ad840b066903c610e8005041a048c0bc833306da0d54078417988161f844154123800a0da41b8812307d20a6c1f18573070a0dfc3a0840d0669048e1b8862901e300e41dc40d9819a111a04ac1db11ed01fe206815680ab001403f8055024623ba02ac07f00aa23c4002820902c208940b181b1012a171407880a0812b23c402a8209000a) (ReplayFast.packedGroup 6 0xe8446f43db87b614142e244df82ee137c3cd465782ee1fac26fc7d5083507de0fb84de8b8b03241cc442d8b8a0892066c0cd019e089218bc31f00bd012e216804b062e017a328c23f01e208f2327c40b0fc1074620581d110fa21e410687e08777161c17e875d0e6e13521cfc39f0775192646383af1185191611586c6871b11341c6462d86fa21320f3c1c903cd18961b0846883cf079c07c4351875e0d4230fc37d077a1d8403d440186fa072420046178226221a1ebc45907ad1856063850f0b4f203c04c4425844e07c40fa84ad0906026405781af82ba05bc03f416d82b2056c09181af043205b20d3c137103106562d3881f084906060ca81eb034d05e64118614822f08940c08117017215d40bc46158d2e0952029c08505d6014a2b8c2fb0961106620c879e8a17063c0c144c38ae2055a0dbc1b1036e01fa01bc2b7006d0c1e18a830680430a0407f802110a50e061c0850a880303e426b8158866f212c200418383060df419b84c287bf02f41ef82548c0b0a4c30a44dd834e1374414460384c60bc4129452b810a01942954045808a032c06386248c03180437f4017837a005a1ebc3ad07ad087605e84e101de08740cd43f987f209422ffc0c70bfe229a179c38105e517fe43f84b28bfb03fc1a645718406056a1aac89900c10cc618d807c83830d540e08331067a1d42260c15903c606b21e7c37d098109261148248873b17f4290433f881615c205ac1130169070618d81c083cb0cfc0f242bb84520f3a134c2690739003615d800d119915162a280b88bfb0e2c3be85a507950e9e1d3887a8bf702fc42945f981fe1e7a107c20f0412016a1aec35b06ba0fa22efc2930df910863d887ac840f0d74103413982720ffa198c33d06aa0cc2124c2930762108412443ef85f6093213bc2770ed20c7c009435387de06442ef430d881a10a2015c35300560c322fbc40505a117be07d8132874f04942a687a884f3039413c83a68973102c44643a384ca0e0c1d1831d084d0f66149880b021e12e43c783d889b7099426d445f8cae0b5433541f7819613ea04ac1f708be02522f4c40d031e177c0ab45e786da0dcc18345e5818e20122ecc8210606101441285870e3e13e42ec45e380fe177e43e820383c2080c0c188c0859f0b4416785dd85ee16e616d837484630964118879289b70e0c129825109b60e0c2dc45d98ca213cc29a45d784a6003c05d45d3817e0a3a27fc29909fd171e15887f48a57082c24e804e814b0df405d80a7017214ac052411f823e145410680bc8a27096428945c581be029206ec17f01b9165e06d8596805b00c4016820a8b83020c17380608b7f0bec2dec2d1059a09541568355067619441ba41ef876207ba2ddc40505f620621b7c323063e0dcc1b787750511028e0f080a28b730d6c2e645b587060b8c3d38773061e0c4c1a1835b09b60dd2100c26505f6094a0f1c2010152029c0d881e28b530e2c096459d863a20b22cbc0b904f21d9400a82b70bb105360a6814f0f7d16560c581cf02a900a601480ac827704ec01a430184a20954131830106e9164e1288253055615aa01cc13b0071163e41b80a88b171fec0304589875e1c32118c2e70fd208c22c3c2fd096116162c2866705fa1b7a2c2c2fb05fe196a2bec11b11ba0de2014c029001112c61be84b105a115ee12a82ad09e915de0c780bc8aeb04f40d8822483af078410081d68ae30744225820d02b515be13382508ad30d5414f4211842211a22adc2db0ab609022afc21d08d1156e16d837d059d074e0e982248a9b04f41d085d0833305640cc432580e60dd40d9835b00c107061a182b306e9012e19281c1085901162a680450bfa012c2fd4045808a011c30b454d8c0a17dc02486028a8702e405d828f022a14ae10487d68a470bdc45c44c7898e1f92289c4210489140e12d800a89ff0a5c1ba412b8256023a27ec15f0d7513ee0af86c289f30d5419d82d906ea1d4c3ce44a580ba018418f84a489e71d7417e87c509a913be1d8881487af0fb41eb81ec81af035406b822489cf187c26fc15f0c59136e1558273047913661ad823d0556173226ac2cd0f720b42268c4090e89133e1388014860b0c4c18244c58abe0b32261c15b02ae080c0f0822489830cec1ba807d06aa10a4211824d036a0e7c21744b184aa0d5415682cd088222221e0c31d103e10bc0c3805e8327064c43243a7822a0e1443d83c1074d0426084813d022908ce119872903e10b7619d82dd05f60ab43ab8254894f0174252c1b300e5124613388a08043124401044a38372132c3f24461870e08fa0e3c4a308c2071a164c409059111fe24c803e839709640e5447d875e07ba23cc3b106a111de17682c283f7021442f81fa824b04140924473881607540ad447183aa21f2237c32b058511560dc84bc88a3027425e42c384560b0a210c72103d90b0e21082c280f301e425381fa888f06e438e443d81ee046c3df443782be12c215ec2290579104e062876683ff104c0ff442784ca1d32160c22b0582108600084f0883306e42594005800a200a04ec0050139105600288b087cf001426f43cf800a22121a8c00506a10ef600287808773001445543ab800a0eaa1bdc0050e4d08be002822e86bf001427e434d800a1c921a5c00509b10b8600288a4857b001427942a5800a11fa150c00509dd)) (q (ReplayFast.packedGroup 6 0x31411b401580761dcc2b78267002a0df415881c10475019e2578139004a2154115807100ce1b9a038c4af0272009442a8009045604ec373863500e2168209dc22b0dce0fb437440258276043405e803904a6095415684af04c600241e68843001a18a427a822107a2153c0128598844304e42a380250b2104ee004822b027604fe087869e827712bc01b803910ae1e64074887b04c609843b581390012043416d87f906ea0aac09d86210c9601942bd81bc8277043c0044139895e00241e68037027604e401c854d10f608a442b879901d104e623084af006e04e411e877f00120f341c183f8827312bc00483cd006e0ae418a8239063608a413282671062174409c8285027e0acc16d82210796108422942b3895e08ac1594229801204ec114810f0d3904ee09d8312862b09043be838310610c4e08680b8827712bc01b8009079a153409e831302760fea189c4af006e00241e6854d0efd0b7e20685bc8013002425742cb89621cda15ac36906d60b7a14bc105073904ee1c1823c8013118400482ce80cf099c3b8881f06890026004810d027600dc01d806704ce0a5c1be838b0472161c166803904960f9405986f4852f04340338009052d06d601d8321085e10140da824108520b6c2bd4297806e098401d829705b60dd4382829907c90aae25283630eb90a5e01b8240816701b434580b3019618f2031c03705ee018c1204067806e019c11e42958072094a033c00900cd07062ee842109aa0932033c13b04a615c401c829680770b64131823a8013002409d87050a461f0401d82670c0600dc1ba82db00ce20f414a82cb044e070415188450256086c03942a3894e01820e0c3270381089e2b8824083831994386870b0d76071415140678f8200ec142820704960bec2af403b8c0600dc12985dd0475002609d822b0dd608ac37383eb0f82019c14283f510ae094c01d863504ae070405f85650011070611582aa80cf1f0411586e7115e15cc19b813d027e04543b786850c46019a09dc0370f69019e2b28536806f08ac114822703821b54033879900ce08ac0e082290daa089c42b822b038218d437380370aca0ad409d400987321424004413b8456070409d8226856b07042b282b504ae08ac31a827f017e0024244848f003d0ad60e0822b00ce08a412986d480cf08ac11481c10daa089c01c8067056a0adc42a876f05671b9c155c6350aca04ee038853680cf089c09d826500cd0a8e04281750955070611486dd044e070415182b304ca04ea151c22703820bec01c8067056a215414bc53b05050a1e3a78252838309540e08226846b019431f40498092011c2c141c184a608d40e082ca844f089c14b82ab050d0a5e1518227050f0a5c11586c7050e0a22151c227052e08a436282b3049d0a5e142828a852b1ec41644287867a0d0c1654283868a1bda11bc0650aa5084e1ea83d30be1081630582ca837b15842b383d10aa906a6219855c827711840338235046e00e43d282cf05fa228c05986f7007218f406580c90d16150c35340b3872a154a038c0cb01921a142a1869e80cf019c128846080cf0b3c1ad80670a4e0df42e6406786b60dd4178846080c70c4c2dc4051872a1c2c103870d0a3618bc3824039859e02fc142822705ce06a410286cb05e20bf417d86550da200e403181bd00e20c54028849b093e12b425d88530fd61a0406886988073019c01c82cf0352081411382fd0caa02cc125813b002618c209dc0310c5502ce03381a9044e0b3c10282fb0da2081c36982850d9602cc28d86cd07fa0a1c22c85f100620fb4318830f0d9102ce0d4839305ce0a1410381a9059e081417b82fb044e0bf432a80b308ae0e841f040b3840a089c36880bf0cae1a6412883a1062a0f9410880b30b85019e0d48227059e081417d86d105fa1954142828b040e1b4c36582a3088a18c409d80310a5e14f40338283050e0f3414b8541052a116c1a7854f042614ca14ac22905290a1e11386d1040e1b4c28d8286888b081413583930562226a1c9c251040906a6167846105e20bf41c985dd035211143b682b10add111623082cf05fa11121c9c2cf08c20bf41c98445827606a41cbc63d072a00c429743958cca019431e439384ce19ac3d2823b0eea0df429342c586e20dcc1624207840e0b3e11586ec858b0b7c322420788c20bc417b8207058a0b3c1ba43918f820dd21a2c3450bd6172c1ca85a2868b0d142cd83910b410d161cb83930b910b3e3e084ae858b102423082fb05ee0bf4178822705ce0dc419687c3059e0d143688655088a112422b81c3098e2394358420788c20bec20482c506e20cb410383450f85081e224820708891916130823e858b118417b82fb050a102432282c505e20dd4257866b84c208ec15587a28c8b1ef410387ae8c5f11642b34285844e0a1436744af844e1b3a18ac2270c8a05bc0bb81750d32178c35842878a9e1164366428588c20c54115862f050e0a1433583748037019442785570aa6121c46684af0a5e006c04b462f870e09042308387047a098418a822b0c5e19ae17b86ec8c5f08ac1ba82db0dd918ae032852e8acb08ac018863488671594219856688c308a436e4315862a0c4c23082270456081417886c68b8b04142904021818a00822afc5730abe15fa282c62f075e18aa049c0930f9d107e20f85ec8743) (ReplayFast.packedGroup 6 0x23a0d9c17303650afe0638852848f0afc3ca824686eb0314439825b00510da6177836085eb0bd4035803a84c303fc130422f875a08ba1b2c0c50166202a1b0c17704f10d6e0ce809686b3225c44f88f4856f0adc3ff434f82e60d360af81b286270c4c43940ef82360244077884b016a1894420434186820cc2050c6030eba124403384cd01410d1603e82988683046c1c3822904390cfe08c80d6867b10241dd431d88160754239874b105605fc18e433982aa041c41d42a782be0a9a0c8c19108e50126205818f00921402198c57d0a1a0de408d8253074205e41f14117831205fc08d850d0802045a190c07d0fdd0c7618e80b9063f135c07c431d822610f42278224854f07c40f984ad0e5a0a9a18ac0db11b506060c0888f029a11c2057c71b0e42118c05780ad02de043426987c707d10c4e39081ec86230bec30182ad0f62219a186c10f00790c0e0b781a885f301f44564195880a1d120c3c30310da06544168187073d0026004851285b7002420c42cf80120f5a163c0090c3d0ae6004852a856700242ff42b180121d9a154c0090bf907be00481ee805b002401642a58012128a151c00909dd01e600480788533002423e41fb801207ea002c009000901ee004807a852b0024399428980120f9a143c00908f50a1600484b68507002445d427980120ef213bc00910e9098e00483b884c300241bd424f80120d32125c0091101085e00482168477002443f420b8012082a0fec00903f907e600481f883eb00240fa41f3801207ca0f8c00903e107b600481ec83d300240f4423980121cba10fc21f08e508de2b887368467215428b83a30f6508ae17482c28453215c13384d904a1089e004841283ff00240fa84b5018a169c0ff4221870e0dfa0cec0fb01f1048e39b84090776048c0ce421f82de102c0ea815902ba1792108c0fb0e361edc07c412383aa0df41dd821102461efc10483c301f1084e0ae88928423075439b840907761104091811d067e1d643d84207833a080e0ea81d1024507fe06281a883af21a40eb80a883cb060c3a0405b80b614e402f41e38b2621ea0e0c4070322130a000c009000106fe0048826837b0e0c39e40f18eca1e9c13c834301e206e61b9828c80330e2c13387a50ca20bd413b831f049e00644384135851e148409a80ed036211d40aa41b585da05dc46484bf0fd5039607287cb108e133a0d9c009088d06a6004873a833706841f881050f521d7c0ccc347051105f60048281046505a6075883d10fa0c341ab836508c61ff20abc10701f1051e004881a827f1494112413b801214a209cc40d077504ae20688d68243182c3fe40e9820a051a059c00908a901fe03f81e310f1022620285be80fb00240dc407185220f6a028c463105a0c742a440498406055a009c8170025011e14986d6808b05cc0b88666807b002424a403b8256017201cc361083d00de00482a4804b0954156801b853e15a41024015817604640cd4009801212ba006c38b0e6d002623082cf00120bec01e82cf0012101417d80370076003443383cf05990036167800905f6080401b8241047a06d40244009806e0b3c01d80090036003400a803900da0142004c255003618a401b82cf0076003400482f704960dd4157885508560a0a004c037059e00ec0068015007201b400d87b5085600f41ba84f50ad218b41b180eb0012150c2a280b910a2171c33280250e6e114c1ca85570ac2158c2a8852f0ace06a42ac833905520c440ff4009806e0b3c01d87b5001a005401c806d003600240ce8665008a0a3c2d687e702ce086c09085b70aaa011c2c0404580e20114345403d84c2094a01cc01b006e0b3c006801500760bf4033875d06c60a1c16786290eb9006e01b82cf0076006c27f8255006e0b3c01d801b05ee0e4200dc01b006e0b3c16d876b06e2003400a803b0072156c3ad803d07ba05f442a80630166019e17e82a280c701cc03681b3099100f6004856c807300dc16782db0ed6003400a803b00121d7403680390aaa16cc01e856d0b5e0d040408168807309541b4820704220a141b887a10afd006e286800d806e0b3c01c829504aa12c400682990e9e0b6c120400d80ce003401b82cf00721ed442b80e905be05a412a82950ff2098412b80bf0076018c021821d05f201f41ba83630112139c01b801b0d1501f601c862904a9019e01b80390f6a0a5413082cf007606fc024822680c700dc01c8857052a0b3c12a87f90076199402f8843054501262028423066217da006c037059e00ec01c885710f609843b582db001a0dd415587f9072d00962c685e1008e1572004c4610092009408680b9001208ac09f4049895e018c1c38139006e0f14257806704c200dc01d8063050a108401b84af00c60a1442b83870076019c130824105b60dd415580490bee01b400483cd08a6086423381c0809300dc2578063050a215c01d83870272019c130824105b60dd4155806d004a21540da810d017200243d882c709f201f41ac846b03ca04a41098423037a086410f81990baa01243324067806e12bc3bf8063895e00dc09d823d006e12bc09d824100ce00dc257813b004a0054130806300760b6c1ba82ab00da15ec0e0c139001204341ca81bc827700dc257802500ce005401d813910aa043405c838b0b0e01b4059c0b300e31a8434386370cbe)))) (q (q (q (ReplayFast.packedGroup 6 0x199420485bd05ee0bc4173808904f20c44042816f0522082c05e8251093a046407b846d08961ec4135804f02ea1aea191c0210d52084434a431d8c8e0084325431184f21fcc0f4416d881a05b2090c0eb024220f2050c2ad014214d215bc06300b900560688141002a2002031c2fd1172018a028c40911ae01420cfc181111e11cc0ea8163033e082443440e9871203a213ec1bf06220a520d5c0a7035602a2036c2670ee60adc3b6405d89220bf4156875d00c6180c314836300da0172007c03b06460494007827c836706cc3f6831182ba174a049c1050712171411484db01260452126c45d0fd5014617d8050846f008416582e7072e0d8433f404d85f6103439e84d5009908ce26a824c834f016420682fd034e01720e3c177081a071c13c421f82ee04ea047c8c5006d018e17e84910c0600ec031808f00e50136433840505f60b3419d804c82ff087c119414d82fe062411b822503d60532186c0d9044a05940e4887885eb19b4144866e85bb192401b413f8a3204fa091c40d0986022408b402f805e048c239424d907a204c126426f85fa20f4206871f0ffa124413742d9823e0b261bc851f0a19093e39b87c10962093c3e1429f82ea09e2102c255055a0a7c2b4860b059103be16b833081430dac14f40338eba0bf415680ef053e15a405082048027180c42b826705ee0944009829f006621c216bc0d90712075c082837f0b3e0f1c1e48347087e16ac22941d78712041408d81d706f10146202805105990b4624880c2858f020c01642bf8386238a159c2df0bc60b9c158c16f04f10abe39b817509620b9c13c42ab83220c72028c40300a109be17e82aa84d3101c260421984321002131c1190c2d093e16c85dc846f1d2c26e406d864a01b211ac089068103be45c82530a1a03bc007803a843f09941c183f70f320bdc2e6421182ea0d32012c2fd0049045e08b837e80370bf4156875d0f32006a101c07d03dd08063cc87a105ee0a7c1578232833b05bc09d400780ca001a0bdc48503f9051631d83ad0c71050e17482eb0cb103fe208814281fb096c00082bd09c60b9c3f488908187102438f82fd065e0b3401d84a510b6086c422409981661faa03bc4090e3e0bf419782f51031013613483ee805f08dc101402180ee00bc010804d00fa12cc04c80c5114d02661598636809b01f4259804d018a02640ae888f0d75013631b821f0c4d0086010802f00ee0e3c42c820b09d2121c38d8737116a0dd431e4021805e01dc01081f9093e102436e84f3018603f405782b1010a05c41ca804c81fb030c204803f01fa18fc1b2824e81fb082c38d84111196093a010c02f004201da061c4090f2d02be20482fb0b761674166403f85f6219c2dd82cd06e615a43fb402188121b7426884f3004200fc06186670402195201fc409044600fa010c40909e6134401080af018702140fc849f0b7a013e17382fb046a013a057c40909e61992010c4090862008201fc4110156080c326402180420d840bb82e7000a0b44062803f0c4d008633080210c3900be061807703f2082c396871b02f603fc017814301fa067405780c70cbe057c0b882110289067633183bf0de903f613180fc82870acc1a786f881ff05ec0a180ff033a1d1c3328171058e13f4108c1c30421067615883690e1503fe0ce82ff00fa12cc0fc872d08121d140af809b0fbe03fc380424f869e1c1a0cec40905a20cbc3cb824f103105ee105871b081209bc0ce82bf02f6196c1df86d6857f0ac40af8294833b09bc0ce8263067a1b6c14186d6833b082c38d833d0dbe067436b426f881209bc15f865b0b7e0ac215fc39705ce0b8c36e42b1869e199a137c1f90932010c0af804105a60b340d9858484c70bfc41283c11059093e09b803a81871aec06180768423082c108824e84c30c9c03d417b862205ea111c361038f0b9c2de41878b0e1d02061c88f08e60754105871b018505ee43382fb04de0b74166409d85ce0d8204ac64f10f1021e063830c80ef1bb403b809d010e082c0e3802f012a03f405780c70ded03f615986f4812b1ad435c80c7015d00be10584930526043c11182830276077c01780fd0cbd021e03b809d03f21264218809508061e5c04386ce812b1aec04a870a81fb05bc2e0409585c2147426584bd05d208ac1948094813b0b8407e4077813a05ec03b86d5030e1c4413086e6830f0e0c2da8741030e03fc16d8634830f1b0432180c500fa12f43a387ed0e2502760bd80770dba0ac416b809d097a12cc13182bf030e03fc429824f018e13ea0c3c1c70d6e1bcc3a38187077e1982131c28304c61bca16bc2b105ae01a607f8069049d0b5e10f86f2857f1bf415f86f48563027425e84b309d616d41c187470c7a03142fc86b70fda1c020bdc0770dba0ac41c3874102f6071a158c4030441071e03e84bd0d761bdc385819d818e1fb20bdc3870b6a1d1c11983f10c7a0d9438240fd897a102c0ea847302b2030e0b7815d0e32093c086819c80ef01dc36740c1833a093a04ac17311961fb439887df0836030404a40778dda01dc0fe8497010f0b5427e804080ef07f424b82d5008201a60ae84b8807f07e425481fd092e0c9c0fd807900ee070c043817b02ba089c12782b1008200fc07e80c305ae071c034439782e209e21c9c53103f90e460b8813a86f7095c20a408f8436) (ReplayFast.packedGroup 6 0x942ec8664804b00943334051805e043c0288033002a004c03b82a3042d0146019802f002a004c00780e50e121afc33485d900ee1c3a019c013001e0e143c8802f0026003c069803300a2017435c83b104d61af417d8405032a0b3435b82d302f901760288287005d0146009800f01a6005417286be80670a9c358402f8026003c06986a6802b004c00783850e6d003e0448033048600542c2802f0cce1c3c00782030e0d003e368801304a622e41568257001e030c3804015805e00cc00a801300a2103440480890e021b4438783af1179014600a802f00660224022c6bd050e1c3a01fc70704061c3a017c033002600bc0508033005e00fc02e402f881200cc00a80ab0026010c04280b100a21cdc4048207005e1b4404687010d7a011414582810c1902c60218033002a02ac009803f033e02c201fc409007d02c635e8707008a04ea050c05100bb0cf43334033802a004c019840d0272202402e812105ce0d840578276806700cc009805d014202c435886bf0c9a0bf412982ad1172095c00780ff8d6e030e14c8281100d02c6019801300ba028436780870cca0bf412982ad1172095c00780b1075e1bfa058c4150e0502be33483af0cc1028600a86bb013b004c111837d00fa0a5425e815d049902661d786ca80bb0cf43328015013a0b2a019c03300ba069c33240338066005402e809d0241017601980150026017435c86b50d7e043c19282cf017e049435b405d802a00cc0b9805d0025021e12581f480ef05cc465871b009a07b202ec037009b03a43244033802a104405580130066061c0cf40338066013419e864c809b00cc00a8173027601343314033802a0abc10f86b8802b0054196801300ba0224077803280bb00cc00a801308120144404833d0d52047c02e82c88067005401980890da21c1c04484790e1d00ce00a820505f61c2a00ac015006601dc3538013081a2024208833080ef00540098033081a202409c841103a200bc02ec0dd027d00ce00a80330d4e10440778012806700543538013067a1024404841105b10056019801502d21a9410186aa802b004c00a82fd0b0e1a9c0968076802b00cc35384110026005403b82e700ba199203bc0a104a9018e16b864880bb0a7c35886b908f21afa019c41100260134019819f002603743a5830c809b01dc06140338cca0814173829f0d75004e3458033009a0174206879700ba004c0268089010e018c04c8664810f013400980210112017413780210132198c32f88c5010d0266055816d0386027413080ea80bb0134044809902fe017204cc01301fe1aea02ec013009a017401080990c9a198c3348173028d026610f80988027004c12180af01121aa414482de815f1a9c009804d015e178c208840d022e178c0b785e905be0b9c15982f4815f10442068221049e0602009c68b002600ce044870a80271044026801302fe0802009c013009a00cc3828063046a1a9a019c04d049e02ba009c04d079a004c208820080270f3405786a7079a104402680330026087408680b10d7e08ec0f740b1879a09440ba816b041502be02682d1081216f400982e7015e193415c8626815f0a7c33240998d720844331404f8a36068c232404d809e02c4026809901121a3204cc099024619cc09c81c70c8d026609c8647056602bc09c802e809b02c4027819d03d20264119840d0e8a013438783450e0108ce20680890d521be40ffc1fd00fa12b425e8614813307a402780b1033a02640ff840d0e8a04e4141831d04660d44330431d850610343a282a5868a1a8a141c1390cd208cc355409983d2013c058819d03fe04e404c86a10cbe08ce000836109c60b9c119409982721a9c06380990cc907fe09c8655038e1a620f4c04f0162048c0cec02102d2067405786a8833b04e419441698566052e09c86648163013c09c804f01621a2432382b30ce6052c34682fb033a05a20a5c6470566087c33940b1809e052c0ff82a5048607a433186670b0a0c743258169046605bc05841e98002138c197823305f61c1c3548365021e0a0c31f81e911161be2119c40d04650cbe010832d81121aa2152c0890da107fe0a5804f054a1034194832d065e198c32588c5021e10940ff8217018e1874148830f0cbd0cbe03e8037097a07bc32486a50e8a05dc28786f4865b1c24334821f0d550ca6208802e854b1b3432a8699004209ac369414b809e090c16f814b05130acc2c2414b809e0b7c20684c30b6205bc17382790cc60a2433480958556075404a404f8d761a2c188814b009e0a94386833d06390a961bc850d02de02fc21b4237875e07d20a5c04f0652052c3398237050e1a3a11bc04f0652052c3398089046d052e196868f038a01f415284cb0d1a052c17d840502de0f7a196c737096215c4173829f0d190ca6194828700420224108870e86530c44044832904f20b9c25887370e190ca603e84b302de05d435480bb017e229a192c10f076200f2152c1c505490c8e1d888948623057c17bc1c505f10bc603e880c850f071414342e58d560e4438442a78d9a0e4434c42a385221d74326426b82ee0a8a0a3c3b102be051a027c04f026d094646282a6826f01f438681ef0e09013e204804f04a20c7417e871f065e00ec09b840905fa0b3438f832d05c90946044807d097a0c8c33e867306ce1a22027c4090776)) (q (ReplayFast.packedGroup 6 0x45c0b7863b11b21bd201cc00f05de00e406d8009010e00e4027800d00860a74007840d00b2021411085df0dfa1c0c22c8612807300e400740438012010c1d986491152003a021c3b30302021a01fc33b06660d5c221400f810e0024007813b001a00fc370840d001a046c1bf804d00861b643a2808d0172060c06a821900e101360db80b680870ebc44a403f810e0024007813b081a003437086c504420d1436c4027881a063c30c835904c621f200bc74b002d003e013800f0011009e0438009001a009c0c886de804f1d2c208801782c20252007c00d02950026043800f0012005c09886ee802f003c00b802700ce0d7a013c009001e021c0c886ee8013003c0438009004e05ac32e4027807e005c1778009001e009c08d804703be0af41488259103a1b9a01fc0870276002600b8087004e003c01f804300ce1974375818f05260c4c00480630c69010e043800f002e104404e403f801e030c00b403985de00e200bc087001e005c0e086ee802f005c208800f004e021c09f86d502360de4270818902f2076c05a84b3044a01340774017810e070409d812c801f04dc0078017004e021c01f870f0086199c0b583230e0d010e387824300860bac18582490e0e133419a860e807f021c09d803e801f005c043800f02621c2a00bc411010e005c1218051027605ac185808280a3005c208803f05d211bc065403f810e102c23981d502b205340ae81130181005e0138087001e046c0b580170cb605ac09d811b082208b405c80bd02f2138405f8189016a08940e480f901f6025c25a845f0f91005e176851104f1003e0078087038204b40e0803e801f005c0438051001e23640c781390cb5014600b8027010e0224028808f0dc2041c0f984ed11a50146013822d010e0174028805b0cca063c28586090aee043c131833880b7009c116808700ba1924040818f0aee016c2eb82e705aa0a82044c0d702960aac04440d7845a017407f408f8092196a00bc0d70242021c1558017011d04862088087025a0b7206bc0d701fd041e0a386e081ff0bb4237870c81af0bb401cc087056211ca013c0390d8e04dc091803901ae009c11586d081b71b3412486d281af021c09d808703aa14040a180330d99030e00084e90c0a1baa04ec1d50a02197437580c30ddd00e601c86ec808f000437882370dd100e60438047013a165c1bc850d0382046c09d818901ae07240f380f902b2041c28a85ed00720db419b8840813b048c04381c102420b741c380ff007d011e04381c10246090c043804702d60c2c04e816b0276046c17084b301b61e5c1bc850d02a602fc1ad40db869613c4274863f02da1d0c1d28716813b05ac09d808385d2046c266822b03be0cac1488669108202144238156808f011c0438121007d011e0918047070603fa023c12302d2021c31f824301b60b9c0b6878d0106027438a8047005905b6175866682d3048c17480db80660af406d863a82af17cc30341378382021a090c40b04420482091c1570daa04dc043813102ae04dc091808702d205ae0c7837882d3049c36f84770cb5055e09b8123010e04c408d850d06f215dc0b7818902f20f8c2ba81c901f2041c19883a109b6094c17382790ca9052e3708037028f0ec436d413f80ce00da09bc123026d04f61d8870c802f063c00b4123810e048c09dc74b02360754286831f0971048e09180870d8e012432a81910da211cc09cc2ed056104b615581208113022401b4123810e102c11081c10243102c0ea84730f7e062429f81eb1055045e27184e90461043e05d833f017903fe000802e81df14342fd86e881cb1ae41d886be805f13a401740db84ba1bd2065c0330e11030e1778032813b097404e40b1852621ca00bc0bd00b6005c039836b0632162a050c0330e0d006e0d0801a813b032c049409b89fe0c02049c0310725021e04986ba80ef021c03b40938d1613f4190408d8c661b5c0bd85da800f121c003408991aa1b6a043c23b09650206330865f045e198a03bc09703ee026a038c1890449019e37883b10dd5018e46c86e680bb102c0ea837f03ca070400787bf071a056415587ba80af000444140518a8a04f42cf404d8392055a022c081069203aa019c29303bd00be2788246804b0974038824480370fc40288380801f006c17188d9083a003a00dc00d05c609c4187830911b2036c42480570349005631d83b10c81004e35283b10d55003e1798314801b003400782b70cc90036009800f07161e44009800f001a022400a817f00361af4077827d0d51006e007800d0112004c00a817f071608a4077809300361afc35a86270d2a1adc0648177075e06a200dc00f001a0224009801502fe03bc049827d054a1aaa00ac00f001a0224009838b002a1c3c38386bd07620a140fa86a90916150c0f185a9017e095c427863e802b003c0068013002a05dc35d838b009a0a1200ac6bb09b605d4353801300c608e40e2870c801b003c0068012801f004c00783850f22003c00a801b004a1b3c009819b01ca00bc332826d0eba2284148825701fe021c1d78639058e019a017c6690e060dec45040258026003c1c28791005e005404480450026003c00d819b004a00cc1a286b680a306641e34033813a00ba012c015005e027435f401b8066052c019800f004a006c33140258066004c00780e500a2) (ReplayFast.packedGroup 6 0xe2443b8013076e0574019886900aa059401a82f70d2900d600a80110d5500ce00c803310ee07841c48105076e01c40e781c302ba005417c86948067188400ac011001200cc08283891022075c00a403380120044324811b1002034c286811f06f203340b7810301f2070c0e482f10a0900be41a854a8057162437f4015802a0046008802b00321a9a008c02b002200bc06781250a1a0512017c02b01a6004406c8017005e03e44348103028a047c112402f81b2046408d82250b56051200bc1cd03a5004606c80d1014a143400b8011100202ec08c80f301ee089439a81eb0f7e11240cb806e805b1a8c34a815f055100ae004868b00421a9a014c01900421a2a013c0090d4d009611381af0009008e1fa80ec8033008c01386ed0d9e0b5400c86bb004a0eac37f4025871204140314023804a009c01186ff01d205bc0b881730cca1c2c17f84050051008e01386cf001a1b7414081fd03b2072c246863d0dee17bc0114027804a00ac2e2815d004d00ae1c580250dfe00ac026807a80570d143864029904a0c5c40c4027824a02fc02740258d76006600c81d508161d04239815902de027c04040198032009c02080250dda0b540fc84ed0ca61c32013c389020a044404681330152059441d807100a2073c08e8868804b006401380250d9e006408283890b8a04541db8165017e01140e78869021a114405640258156009436740278082009c3638041020a0e242e28115010e20ec05f83eb07e2019c37583d90da9009e05586c7004b0e2408285c5022a20ec08487ce80330064020804705aa0eac02b8702803300641c5805d04ed00660128029008203c4020802d00f2023408880190ff6009c07980f70a42064c0b2802b044a082403040278082009c016c2670ee61e9432883430371009e020873d005900660208079004e02340178019005600ec035865104ea1f3414d83e505b900be01687a50fb601b2016c047006e02bc01c8033005e05dc2508052804f0234088840704d205940418224804b0094013802980ba00da013c38b004e045429083b7017e059401480df044a00f40e780f88053009c29080ab0059009e0808103004e02241128041010e0e2c04a807900520a3c2ca80bf00b600d401ec10d00aa192401e4035844a165416e82250116083414d80428053040c013808900fe0e2c013808900e6040408182250082021c03c805f00b61e5c0a7808a804f01041c580ab004e0a3c0d587dd043606c403c802905b9009e081816300fe0e2c0b180730202040c112804100f2009c0c5808f00bd009e1c5886b05ba02641c581030202058c11281cf0e7a012c01a8027042a22bc22b83e5006e15ac057803902ee0bb404b409980820e2c03c81030202058c112805b0117073c39e808b006a085422b8037006602bc01c82eb02ee025e2fa84de80ff015416e405f8202040c11281cf0716064c0c5802b00bd01ce42e807306de0902015c755060a08fa012c0410d8e00940158041010e01fa015c38b015604d4055802b005b04543e7812f071600b2015c04102ca00ac0b18025020208940c586d5011f0d5416e804b80aa15cc29683e280570b740b1816507160154015802d81f205441bf402b8082058c0b28055004a040431a807f0ae60f941488037015e02140164025804a012c044808f051e148406f8103044a073c05f8649005502561b982730ca1023e0b28041071601e40258025011202ac0478095022a037c11281cf031603e43fd820f0fe2018204ac16501120e2c08080e7044a073c0c5809702b5023e04a808e812f06ec3d587d9047902560de802480970094044838b00821e5c39e807900960a3c29080df020608942ca808e8097090c02080ab02ca053c0a8805501f2039c0dd83f70536010c296808f009601843aa83a8811f0aec01c8369015d00a639e8469116e0552012c041004a1924014405b8bce0c1c2e640298c6a1b9c0f6872103ea120c245825d019200a41224025808218d4373802500b61ba2012c1f503e207b42418481004902360b180e081130e140b180e3014d021e1c5802704ca109c3da8651056a0d0c3bc87f7051a1c8c2bc407f8dca0d143714079856a1dec1204071871201e2020c041071601fc0ae840d098a0b4c03881f8804b1c840124041801a010436e408181f20434040404182561b3c02082590ded01e6112861b01e901060fc82bd09320b9c41e80eb05a60c9c020821300f1020e0c681cf02b50206059871880f71d1c385407189320102031c125015202fc0ae804e80bb0264369405b875e1bc202cc1cf110d01461ff883306e204a42a5404f841607e438d872d015a0afc0a4404d84161c6c0d940458c3610b2021c05507d100fe1c3873c80731c3c1d7870080671b641d786e080570c0c0aa4027801a0b12008c0110011005e0a08008801f0b5402b40098d16021c0078131010e002400780170bd21034006811b006600ac013883c80670034075835d0089009e26a803e802f021c09d800f810e070404380090066003c2f48662801f021c004800f0066016400b80390f1a0b9c0ee84e5095a009a01cc8c506bd00ce004808706a60024006829d0066003c0438059002e0284173883d01d60c9c027808500f6070c43c85a50e1e1c1c1498613086a1842019c00f010e0024206803905de000413c803301fa))) (q (q (ReplayFast.packedGroup 4 0xddc000872101621b8400685cf00cd008600c868b004204f4382402b8712002200fc013020a00b2001c00304fe00440fe848d0062007a011c11b10d1000e0098387048200bc0138003052e004a001c0330046004c1c3874100561dfc18d80028057004c1c080f30875000e009877f005603ec008800300ee1a2a015c013070e004400183c907960fcc226809b04f5008e0098033070e0044001802b020a1ea409283b70702008a019c02f004e0e9c009402f80261dfc12b801900221a2c062809280570e2401588090216163a015c519012208940c2802a805b004c1c483b70152034c3f38167089e00ba015c091019a02ea00ec01104be096c36b4013805600b43008033002200c400986a303fa123400e83b5003d00760fe848d00620072019c11b01b2034c270811f002e089408180f8805b0024009802d0012004c351867300d200aa016c02d0ce5004e014802a8023004c1d780108027004c37f4015881a1d12009c63d00220054009868b06221aea00ac0130d160054019840d0e8a07fc37b40338dda00cc0098011002a1a2c19586dd00fa0b0c28382e705c6094c37b8257018e07fc002839b080e105c3854033802200cc376832b04561b3c01f870a8067004400084f111a61bb2008c0110e19005600a86a6802700540088019020a) (ReplayFast.packedGroup 3 0x1c2c0d686ba8007000c00880c50002197400883770062001a001c0030d7600440628024800700440af82268003003c00880190d160314000800303fa12b4453800b004a1ac2005c00f0022006434580c503fa12b44538001001a004c0058503003a00543594001800200a4007c6a7003e006c00940018dda000c36782d5001e004400082c109c62244093401b801203641bc8023014621da007c01f0026006c007802b02d621bc207837e801f000c34c800f0d55006e00186cf05aa007c00c868b0022000c00983b309ee0b0416d88b3065603ec00d86fa803f00843538009005a012400f402d8006004438283b10da6)) (q (ReplayFast.packedGroup 2 0x9a004c00b0012002c002801301ba0754003400b8002000c325801100ca001425c81f902ba11fa002c00500061a9a002c013001204141c480a9076e001c0e18004800f036401188690b561f42002c15d00120364051801706f20be4072400380321a2c00086650006004406281b5037e089c002815d02de) (ReplayFast.packedGroup 1 0x1b80130016002400280030002001c32586ab03f212a40fd8085087201d2003c0dd000e036402c400b8006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15381 : (runProg 6 (evenMask 217) (s15381,get4 s15381 0) p15381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h58 h69 h74 h85 h115 h117 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6617 u37 37) u58 58) u101 101) u122 122)
  have u80 := (R (R (R (R Z6618 u37 37) u58 58) u101 101) u122 122)
  have u64 := (R (R (R (R Z6619 u37 37) u58 58) u101 101) u122 122)
  have u128 := (R (R (R (R Z6620 u37 37) u58 58) u101 101) u122 122)
  have u6 := (R (R (R (R (R Z7013 u37 37) u58 58) u70 70) u101 101) u122 122)
  have u7 := (R (R (R (R (R Z7149 u37 37) u58 58) u71 71) u101 101) u122 122)
  have u10 := (R (R (R (R (R Z7269 u37 37) u58 58) u74 74) u101 101) u122 122)
  have u13 := (R (R (R (R (R Z7465 u37 37) u58 58) u77 77) u101 101) u122 122)
  have u14 := (R u13 (R u10 (R u6 Z676 6) 10) 13)
  have good : Claims4 f s15381 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R u96 Z1599 96),(R Z2892 u128 128),Z4985⟩,⟨(R (R (R Z721 u70 70) u77 77) u80 80),(R u6 Z1943 6),Z3327,(R (R Z7523 u37 37) u101 101)⟩,⟨(R u85 Z1122 85),Z2233,Z3773,(R (R Z7810 u37 37) u101 101)⟩,⟨Z1389,(R u113 Z2549 113),Z4199,Z1389⟩⟩,⟨⟨(R u6 (R (R Z270 u2 2) u5 5) 6),(R u96 Z1649 96),Z3044,(R (R Z6810 u37 37) u101 101)⟩,⟨(R (R Z930 u66 66) u81 81),(R (R Z2029 u71 71) u101 101),Z3430,(R (R Z7606 u37 37) u101 101)⟩,⟨(R Z1199 u71 71),(R u112 Z2285 112),Z3866,(R Z1199 u71 71)⟩,⟨Z1412,Z2673,Z4299,Z1412⟩⟩,⟨⟨(R (R u10 (R (R Z484 u2 2) u9 9) 10) u14 14),(R (R Z1763 u66 66) u97 97),Z3141,(R (R Z6862 u37 37) u101 101)⟩,⟨Z990,(R (R Z2108 u9 9) u57 57),Z3536,Z7713⟩,⟨Z1250,(R u112 Z2378 112),Z4019,Z1250⟩,⟨(R u96 Z1458 96),Z2776,Z4493,(R u96 Z1458 96)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z1845,(R Z3236 u64 64),(R (R Z7372 u37 37) u101 101)⟩,⟨Z1029,(R (R Z2186 u74 74) u122 122),Z3639,(R (R Z7775 u37 37) u101 101)⟩,⟨(R Z1329 u58 58),(R u112 Z2435 112),Z4107,(R Z1329 u58 58)⟩,⟨(R u96 Z1546 96),(R (R Z2834 u115 115) u117 117),Z4675,(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u96 Z1603 96),(R u113 Z2936 113),Z5235⟩,⟨(R (R (R Z771 u71 71) u77 77) u80 80),(R (R Z1972 u70 70) u101 101),Z3353,(R (R Z7542 u37 37) u101 101)⟩,⟨Z1134,Z2238,Z3800,(R (R Z7814 u37 37) u101 101)⟩,⟨Z1397,(R u113 Z2555 113),Z4229,Z1397⟩⟩,⟨⟨(R u7 Z310 7),(R u49 (R u1 Z1675 1) 49),(R Z3051 u115 115),Z6833⟩,⟨(R (R Z934 u66 66) u81 81),(R u48 Z2050 48),Z3446,(R (R Z7610 u37 37) u101 101)⟩,⟨(R u32 Z1216 32),(R u13 Z2308 13),Z3881,(R u32 Z1216 32)⟩,⟨(R u32 Z1424 32),(R Z2678 u115 115),Z4349,(R u32 Z1424 32)⟩⟩,⟨⟨Z522,(R (R Z1791 u3 3) u51 51),(R Z3156 u117 117),Z7316⟩,⟨Z999,(R Z2130 u97 97),Z3559,(R (R Z7742 u37 37) u101 101)⟩,⟨(R (R Z1279 u9 9) u57 57),(R u112 Z2389 112),Z4037,(R (R Z1279 u9 9) u57 57)⟩,⟨(R u85 Z1497 85),(R Z2783 u117 117),Z4575,(R u85 Z1497 85)⟩⟩,⟨⟨(R Z590 u16 16),Z1850,(R Z3260 u128 128),(R (R Z7376 u37 37) u101 101)⟩,⟨Z1038,Z2203,Z3651,(R (R Z7798 u37 37) u101 101)⟩,⟨(R (R Z1357 u74 74) u122 122),(R u112 Z2472 112),(R Z4121 u14 14),(R (R Z1357 u74 74) u122 122)⟩,⟨(R u96 Z1557 96),(R (R Z2839 u115 115) u117 117),Z4705,(R u96 Z1557 96)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u96 Z1607 96),Z2999,Z5290⟩,⟨(R u49 (R u1 Z840 1) 49),Z1977,Z3378,(R (R Z7558 u58 58) u122 122)⟩,⟨(R Z1170 u21 21),(R u48 Z2248 48),Z3823,(R (R Z7824 u58 58) u122 122)⟩,⟨Z1401,Z2645,Z4239,Z1401⟩⟩,⟨⟨(R u7 (R u6 Z354 6) 7),(R (R Z1736 u2 2) u50 50),Z3105,(R (R Z6840 u37 37) u101 101)⟩,⟨(R (R Z962 u3 3) u51 51),(R u112 Z2065 112),Z3493,(R (R Z7689 u37 37) u101 101)⟩,⟨(R u96 Z1235 96),(R (R Z2343 u77 77) u101 101),Z3981,(R u96 Z1235 96)⟩,⟨(R u96 Z1444 96),(R u49 Z2692 49),Z4389,(R u96 Z1444 96)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z3206 u122 122) u128 128),Z7348⟩,⟨Z1018,(R (R Z2135 u73 73) u97 97),Z3575,(R (R Z7746 u37 37) u101 101)⟩,⟨Z1287,(R u48 Z2411 48),Z4055,Z1287⟩,⟨Z1505,Z2796,Z4613,Z1505⟩⟩,⟨⟨(R Z616 u80 80),Z1854,Z3318,Z7492⟩,⟨(R u85 Z1070 85),Z2217,Z3706,(R (R Z7802 u37 37) u101 101)⟩,⟨Z1374,(R u112 Z2478 112),(R Z4153 u14 14),Z1374⟩,⟨(R u96 Z1561 96),Z2867,Z4719,(R u96 Z1561 96)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R u96 Z1643 96),Z3018,Z5592⟩,⟨(R (R Z907 u2 2) u50 50),Z2020,Z3417,(R (R Z7589 u37 37) u101 101)⟩,⟨(R u85 Z1185 85),(R u112 Z2275 112),Z3854,(R u85 Z1185 85)⟩,⟨Z1408,(R (R Z2651 u50 50) u51 51),Z4251,Z1408⟩⟩,⟨⟨(R (R (R Z403 u70 70) u71 71) u80 80),Z1752,Z3125,(R (R Z6858 u37 37) u101 101)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2073 112),Z3501,(R (R Z7708 u37 37) u101 101)⟩,⟨(R u96 Z1242 96),(R u48 Z2350 48),Z3989,(R u96 Z1242 96)⟩,⟨(R u96 Z1451 96),Z2749,Z4401,(R u96 Z1451 96)⟩⟩,⟨⟨Z557,Z1821,Z3222,Z7360⟩,⟨Z1024,Z2164,Z3614,(R (R Z7771 u37 37) u101 101)⟩,⟨(R (R Z1305 u73 73) u81 81),(R u112 Z2431 112),Z4099,(R (R Z1305 u73 73) u81 81)⟩,⟨Z1519,(R Z2810 u51 51),Z4633,Z1519⟩⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u14 14),Z1860,Z3323,Z7499⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z2228,Z3765,(R (R Z7806 u37 37) u101 101)⟩,⟨Z1381,(R u49 Z2501 49),(R Z4173 u14 14),Z1381⟩,⟨(R u32 Z1578 32),(R Z2887 u128 128),Z4924,(R u32 Z1578 32)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u96 Z1600 96),(R u113 Z2930 113),Z5196⟩,⟨Z724,(R u6 Z1944 6),Z3328,Z7535⟩,⟨(R u85 Z1126 85),Z2235,Z3774,(R (R Z7811 u37 37) u101 101)⟩,⟨Z1390,(R u113 Z2551 113),Z4207,Z1390⟩⟩,⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14),(R u96 Z1652 96),(R Z3046 u115 115),Z6811⟩,⟨(R Z931 u81 81),Z2030,Z3432,(R (R Z7607 u37 37) u101 101)⟩,⟨(R u32 Z1209 32),(R u112 Z2286 112),Z3868,(R u32 Z1209 32)⟩,⟨Z1413,(R Z2675 u115 115),Z4303,Z1413⟩⟩,⟨⟨Z512,Z1765,Z3147,Z6864⟩,⟨Z991,(R (R Z2109 u9 9) u57 57),Z3539,(R (R Z7720 u58 58) u122 122)⟩,⟨Z1254,(R u112 Z2385 112),Z4029,Z1254⟩,⟨Z1466,Z2778,Z4511,Z1466⟩⟩,⟨⟨Z565,Z1846,Z3248,(R (R Z7373 u37 37) u101 101)⟩,⟨Z1030,(R (R Z2187 u74 74) u122 122),Z3641,Z7777⟩,⟨Z1335,(R u112 Z2436 112),Z4111,Z1335⟩,⟨(R u96 Z1547 96),(R (R Z2835 u115 115) u117 117),Z4693,(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u96 Z1604 96),(R u113 Z2937 113),Z5241⟩,⟨(R (R (R Z772 u71 71) u77 77) u80 80),(R (R Z1973 u70 70) u101 101),Z3359,(R (R (R (R Z7543 u37 37) u58 58) u101 101) u122 122)⟩,⟨Z1139,Z2239,Z3813,(R (R (R (R Z7815 u37 37) u58 58) u101 101) u122 122)⟩,⟨Z1398,(R u113 Z2558 113),Z4233,Z1398⟩⟩,⟨⟨(R u7 Z320 7),(R u49 (R u1 Z1679 1) 49),(R (R Z3099 u122 122) u128 128),Z6834⟩,⟨Z936,(R u112 Z2058 112),Z3447,(R (R Z7611 u37 37) u101 101)⟩,⟨(R u32 Z1219 32),(R u13 Z2314 13),Z3884,(R u32 Z1219 32)⟩,⟨(R u32 Z1425 32),(R Z2679 u115 115),Z4353,(R u32 Z1425 32)⟩⟩,⟨⟨Z531,Z1796,(R Z3157 u117 117),(R (R Z7324 u37 37) u101 101)⟩,⟨Z1005,(R (R Z2131 u73 73) u97 97),Z3560,(R (R Z7743 u37 37) u101 101)⟩,⟨(R (R Z1280 u9 9) u57 57),(R u112 Z2390 112),Z4041,(R (R Z1280 u9 9) u57 57)⟩,⟨Z1499,(R Z2785 u117 117),Z4579,Z1499⟩⟩,⟨⟨Z600,Z1851,(R Z3261 u128 128),(R (R Z7380 u58 58) u122 122)⟩,⟨Z1039,Z2204,Z3684,(R (R Z7799 u37 37) u101 101)⟩,⟨(R (R Z1358 u74 74) u122 122),(R u112 Z2473 112),(R Z4129 u14 14),(R (R Z1358 u74 74) u122 122)⟩,⟨(R u96 Z1558 96),Z2840,Z4711,(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u96 Z1608 96),Z3005,Z5291⟩,⟨(R u49 (R u1 Z846 1) 49),(R u7 Z1996 7),Z3384,Z7562⟩,⟨(R u85 Z1175 85),(R u112 Z2269 112),Z3826,Z7825⟩,⟨Z1402,Z2646,Z4241,Z1402⟩⟩,⟨⟨Z398,(R (R Z1737 u2 2) u50 50),Z3108,(R (R Z6848 u37 37) u101 101)⟩,⟨Z967,(R u112 Z2067 112),Z3495,(R (R Z7697 u37 37) u101 101)⟩,⟨(R u96 Z1236 96),(R (R Z2345 u77 77) u101 101),Z3983,(R u96 Z1236 96)⟩,⟨(R u96 Z1445 96),Z2734,Z4395,(R u96 Z1445 96)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z3207 u122 122) u128 128),Z7349⟩,⟨Z1019,Z2136,Z3589,(R (R Z7747 u37 37) u101 101)⟩,⟨Z1293,(R u112 Z2428 112),Z4059,Z1293⟩,⟨(R u85 Z1507 85),Z2797,Z4625,(R u85 Z1507 85)⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z1856,Z3319,(R (R Z7493 u37 37) u101 101)⟩,⟨(R u85 (R u69 Z1071 69) 85),Z2223,Z3756,(R (R Z7803 u37 37) u101 101)⟩,⟨Z1375,(R u112 Z2481 112),(R Z4157 u14 14),Z1375⟩,⟨Z1570,Z2869,Z4778,Z1570⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u96 Z1644 96),(R (R Z3025 u51 51) u57 57),Z6768⟩,⟨(R (R Z908 u2 2) u50 50),(R (R Z2025 u71 71) u101 101),Z3422,(R (R Z7594 u58 58) u122 122)⟩,⟨(R u85 Z1187 85),(R u112 Z2279 112),Z3855,(R u85 Z1187 85)⟩,⟨Z1409,(R (R Z2652 u50 50) u51 51),Z4275,Z1409⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R (R Z1760 u66 66) u97 97),Z3132,(R (R Z6859 u37 37) u101 101)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2074 112),Z3503,(R (R (R (R Z7709 u37 37) u58 58) u101 101) u122 122)⟩,⟨(R u96 Z1244 96),(R u112 Z2375 112),Z3993,(R u96 Z1244 96)⟩,⟨(R u96 Z1452 96),Z2750,Z4405,(R u96 Z1452 96)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z1822,Z3223,(R (R Z7362 u37 37) u101 101)⟩,⟨Z1025,Z2167,Z3615,(R (R Z7772 u37 37) u101 101)⟩,⟨(R (R Z1306 u73 73) u81 81),(R u112 Z2432 112),Z4101,(R (R Z1306 u73 73) u81 81)⟩,⟨(R u32 Z1520 32),(R Z2813 u51 51),Z4641,(R u32 Z1520 32)⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z1869,Z3324,Z7500⟩,⟨Z1095,Z2229,Z3767,(R (R Z7807 u37 37) u101 101)⟩,⟨Z1382,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z4181 u14 14),Z1382⟩,⟨(R u32 Z1580 32),(R Z2888 u128 128),Z4940,(R u32 Z1580 32)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R u96 Z1601 96),(R u113 Z2933 113),Z5202⟩,⟨(R u13 (R u7 Z735 7) 13),Z1962,Z3351,(R (R Z7539 u37 37) u101 101)⟩,⟨(R u85 Z1128 85),Z2236,Z3793,(R (R (R (R Z7812 u37 37) u58 58) u101 101) u122 122)⟩,⟨Z1394,(R u113 Z2552 113),Z4209,Z1394⟩⟩,⟨⟨(R u7 Z308 7),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3049 u115 115),(R (R Z6815 u58 58) u122 122)⟩,⟨(R (R Z932 u66 66) u81 81),(R u48 Z2038 48),Z3443,(R (R Z7608 u37 37) u101 101)⟩,⟨(R u32 Z1210 32),(R u112 Z2287 112),Z3875,(R u32 Z1210 32)⟩,⟨(R u32 Z1419 32),(R Z2676 u115 115),Z4333,(R u32 Z1419 32)⟩⟩,⟨⟨Z518,(R (R Z1788 u3 3) u51 51),(R Z3152 u117 117),Z7307⟩,⟨Z992,Z2110,Z3540,(R (R Z7733 u37 37) u101 101)⟩,⟨(R Z1275 u9 9),(R u112 Z2386 112),Z4033,(R Z1275 u9 9)⟩,⟨(R u13 Z1485 13),(R Z2781 u117 117),Z4533,(R u13 Z1485 13)⟩⟩,⟨⟨(R u10 Z567 10),Z1847,(R Z3258 u128 128),(R (R (R (R Z7374 u37 37) u58 58) u101 101) u122 122)⟩,⟨Z1031,(R (R Z2188 u74 74) u122 122),Z3642,Z7781⟩,⟨Z1338,(R u112 Z2437 112),Z4115,Z1338⟩,⟨(R u96 Z1549 96),(R (R Z2836 u115 115) u117 117),Z4697,(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨Z186,(R u96 Z1605 96),(R u113 Z2939 113),Z5249⟩,⟨(R (R Z773 u77 77) u80 80),(R (R Z1974 u70 70) u101 101),Z3372,(R (R Z7544 u37 37) u101 101)⟩,⟨Z1148,Z2240,Z3820,(R (R (R (R Z7816 u37 37) u58 58) u101 101) u122 122)⟩,⟨Z1399,(R Z2574 u122 122),Z4235,Z1399⟩⟩,⟨⟨(R u7 (R (R Z322 u3 3) u5 5) 7),Z1712,(R (R Z3101 u122 122) u128 128),(R (R Z6836 u58 58) u122 122)⟩,⟨(R (R Z959 u3 3) u51 51),(R u112 Z2061 112),Z3488,(R (R Z7615 u58 58) u122 122)⟩,⟨(R u96 Z1229 96),Z2327,Z3973,(R u96 Z1229 96)⟩,⟨(R u32 Z1432 32),(R u49 Z2682 49),Z4361,(R u32 Z1432 32)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z1812 u97 97) u115 115),Z3192,(R (R Z7345 u37 37) u101 101)⟩,⟨Z1016,(R (R Z2133 u73 73) u97 97),Z3564,(R (R Z7744 u37 37) u101 101)⟩,⟨Z1281,(R u48 Z2409 48),Z4045,Z1281⟩,⟨(R u85 Z1501 85),Z2787,Z4589,(R u85 Z1501 85)⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z1852,(R Z3262 u128 128),(R (R Z7392 u58 58) u122 122)⟩,⟨Z1040,Z2205,Z3703,(R (R (R (R Z7800 u37 37) u58 58) u101 101) u122 122)⟩,⟨(R (R Z1359 u74 74) u122 122),(R u112 Z2474 112),(R Z4135 u14 14),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u96 Z1559 96),Z2841,Z4713,(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1624,Z3006,Z5298⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z1998 u37 37),Z3385,(R (R Z7580 u37 37) u101 101)⟩,⟨(R u85 Z1178 85),(R u112 Z2273 112),Z3830,Z7838⟩,⟨Z1403,Z2647,Z4245,Z1403⟩⟩,⟨⟨(R (R (R Z400 u70 70) u71 71) u80 80),Z1749,Z3109,(R (R Z6856 u37 37) u101 101)⟩,⟨(R (R Z983 u67 67) u81 81),(R u112 Z2070 112),Z3496,(R (R Z7706 u37 37) u101 101)⟩,⟨(R u96 Z1238 96),(R (R Z2346 u77 77) u101 101),Z3985,(R u96 Z1238 96)⟩,⟨(R u96 Z1446 96),Z2744,Z4397,(R u96 Z1446 96)⟩⟩,⟨⟨Z544,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z3210 u122 122) u128 128),(R (R Z7354 u37 37) u101 101)⟩,⟨Z1021,(R u10 Z2145 10),Z3591,(R (R Z7769 u37 37) u101 101)⟩,⟨(R (R Z1301 u73 73) u81 81),(R u112 Z2429 112),Z4067,(R (R Z1301 u73 73) u81 81)⟩,⟨(R u85 Z1510 85),Z2807,Z4627,(R u85 Z1510 85)⟩⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u14 14),Z1857,Z3320,Z7497⟩,⟨(R u85 (R u69 Z1076 69) 85),Z2224,Z3758,(R (R Z7804 u37 37) u101 101)⟩,⟨Z1376,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R Z4161 u14 14),Z1376⟩,⟨(R u32 Z1575 32),Z2870,Z4843,(R u32 Z1575 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z268 u2 2) u5 5) 6) u14 14),(R u96 Z1645 96),Z3035,(R (R Z6771 u37 37) u101 101)⟩,⟨Z920,(R (R Z2026 u71 71) u101 101),Z3424,(R (R Z7597 u37 37) u101 101)⟩,⟨(R u85 Z1189 85),(R u112 Z2280 112),Z3856,(R u85 Z1189 85)⟩,⟨Z1410,Z2666,Z4293,Z1410⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z1761 u66 66) u97 97),Z3134,(R (R (R (R Z6860 u37 37) u58 58) u101 101) u122 122)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2076 112),Z3505,(R (R Z7710 u37 37) u101 101)⟩,⟨(R u96 Z1245 96),(R u112 Z2376 112),Z4015,(R u96 Z1245 96)⟩,⟨(R u96 Z1456 96),Z2754,Z4417,(R u96 Z1456 96)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z1828,(R Z3234 u64 64),(R (R Z7370 u37 37) u101 101)⟩,⟨Z1027,(R Z2184 u74 74),Z3632,(R (R (R (R Z7773 u37 37) u58 58) u101 101) u122 122)⟩,⟨Z1307,(R u112 Z2433 112),Z4103,Z1307⟩,⟨(R u32 Z1532 32),Z2823,Z4645,(R u32 Z1532 32)⟩⟩,⟨⟨(R (R (R (R Z718 u70 70) u74 74) u77 77) u80 80),Z1870,Z3325,(R (R Z7514 u37 37) u101 101)⟩,⟨(R u6 Z1112 6),Z2230,Z3769,(R (R Z7808 u37 37) u101 101)⟩,⟨Z1386,(R u113 Z2508 113),(R Z4185 u14 14),Z1386⟩,⟨(R u32 Z1581 32),(R Z2890 u128 128),Z4946,(R u32 Z1581 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u96 Z1602 96),(R u113 Z2934 113),Z5229⟩,⟨(R u13 (R u7 Z738 7) 13),Z1967,Z3352,(R (R Z7540 u37 37) u101 101)⟩,⟨(R u85 Z1130 85),Z2237,Z3799,(R (R Z7813 u37 37) u101 101)⟩,⟨Z1396,(R u113 Z2554 113),Z4221,Z1396⟩⟩,⟨⟨(R u7 Z309 7),(R u49 (R u1 Z1669 1) 49),(R Z3050 u115 115),(R (R Z6831 u37 37) u101 101)⟩,⟨(R (R Z933 u66 66) u81 81),(R u48 Z2047 48),Z3445,(R (R (R (R Z7609 u37 37) u58 58) u101 101) u122 122)⟩,⟨(R u32 Z1215 32),Z2295,Z3880,(R u32 Z1215 32)⟩,⟨(R u32 Z1420 32),(R Z2677 u115 115),Z4337,(R u32 Z1420 32)⟩⟩,⟨⟨Z519,(R (R Z1789 u3 3) u51 51),(R Z3153 u117 117),(R (R Z7312 u37 37) u101 101)⟩,⟨Z993,Z2115,Z3555,(R (R Z7741 u37 37) u101 101)⟩,⟨(R (R Z1278 u9 9) u57 57),(R u112 Z2388 112),Z4035,(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z1488 u21 21),(R Z2782 u117 117),Z4569,(R Z1488 u21 21)⟩⟩,⟨⟨Z574,Z1848,(R Z3259 u128 128),(R (R Z7375 u37 37) u101 101)⟩,⟨Z1036,Z2189,Z3644,(R (R Z7797 u37 37) u101 101)⟩,⟨(R (R Z1356 u74 74) u122 122),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4119,(R (R Z1356 u74 74) u122 122)⟩,⟨(R u96 Z1556 96),(R Z2837 u117 117),Z4701,(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨Z187,(R u96 Z1606 96),(R Z2942 u122 122),Z5252⟩,⟨(R (R (R Z774 u71 71) u77 77) u80 80),(R (R Z1975 u70 70) u101 101),Z3375,(R (R Z7545 u37 37) u101 101)⟩,⟨(R u7 Z1167 7),Z2241,Z3821,(R (R Z7817 u37 37) u101 101)⟩,⟨Z1400,Z2628,Z4237,Z1400⟩⟩,⟨⟨(R u7 (R (R Z326 u3 3) u5 5) 7),(R (R Z1735 u2 2) u50 50),(R (R Z3104 u122 122) u128 128),Z6838⟩,⟨(R (R Z960 u3 3) u51 51),(R u112 Z2064 112),Z3489,(R (R Z7624 u58 58) u122 122)⟩,⟨(R u96 Z1232 96),Z2333,Z3975,(R u96 Z1232 96)⟩,⟨(R u96 Z1440 96),(R u49 Z2686 49),Z4371,(R u96 Z1440 96)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z1813 u67 67) u97 97),Z3193,Z7347⟩,⟨Z1017,(R (R Z2134 u73 73) u97 97),Z3572,(R (R (R (R Z7745 u37 37) u58 58) u101 101) u122 122)⟩,⟨Z1284,(R u48 Z2410 48),Z4047,Z1284⟩,⟨(R u85 Z1503 85),Z2795,Z4605,(R u85 Z1503 85)⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z1853,Z3317,(R (R Z7396 u58 58) u122 122)⟩,⟨Z1041,Z2209,Z3704,(R (R Z7801 u37 37) u101 101)⟩,⟨Z1360,(R u112 Z2477 112),(R Z4145 u14 14),Z1360⟩,⟨(R u96 Z1560 96),(R Z2865 u64 64),Z4717,(R u96 Z1560 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3009,Z5357⟩,⟨(R (R Z906 u2 2) u50 50),Z2009,Z3412,Z7583⟩,⟨Z1181,(R u112 Z2274 112),Z3852,Z7842⟩,⟨Z1406,Z2648,Z4249,Z1406⟩⟩,⟨⟨(R (R (R Z401 u70 70) u71 71) u80 80),Z1750,Z3121,(R (R Z6857 u37 37) u101 101)⟩,⟨(R (R Z984 u81 81) u115 115),(R u112 Z2071 112),Z3500,(R (R Z7707 u37 37) u101 101)⟩,⟨(R u96 Z1241 96),(R (R Z2347 u77 77) u101 101),Z3987,(R u96 Z1241 96)⟩,⟨(R u96 Z1450 96),Z2748,Z4399,(R u96 Z1450 96)⟩⟩,⟨⟨Z548,Z1818,Z3211,(R (R Z7359 u58 58) u122 122)⟩,⟨Z1023,(R u10 Z2151 10),Z3613,(R (R Z7770 u37 37) u101 101)⟩,⟨(R (R Z1304 u73 73) u81 81),(R u112 Z2430 112),Z4087,(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z1515 u77 77),(R Z2809 u51 51),Z4629,(R Z1515 u77 77)⟩⟩,⟨⟨(R (R u13 (R (R Z640 u5 5) u9 9) 13) u14 14),Z1859,Z3321,(R (R Z7498 u58 58) u122 122)⟩,⟨(R u85 (R u69 Z1082 69) 85),Z2226,Z3761,(R (R (R (R Z7805 u37 37) u58 58) u101 101) u122 122)⟩,⟨Z1380,(R u49 Z2500 49),(R Z4169 u14 14),Z1380⟩,⟨(R u32 Z1576 32),Z2872,Z4921,(R u32 Z1576 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z269 u2 2) u5 5) 6) u14 14),(R u96 Z1648 96),Z3038,(R (R Z6803 u58 58) u122 122)⟩,⟨Z927,(R (R Z2027 u71 71) u101 101),Z3427,(R (R Z7605 u37 37) u101 101)⟩,⟨Z1192,(R u112 Z2281 112),Z3861,Z1192⟩,⟨Z1411,Z2668,Z4297,Z1411⟩⟩,⟨⟨(R (R u10 (R (R Z480 u2 2) u9 9) 10) u14 14),(R (R Z1762 u66 66) u97 97),Z3138,(R (R Z6861 u37 37) u101 101)⟩,⟨Z989,(R (R Z2107 u9 9) u57 57),Z3506,(R (R Z7711 u37 37) u101 101)⟩,⟨(R u96 Z1247 96),(R u112 Z2377 112),Z4017,(R u96 Z1247 96)⟩,⟨(R u96 Z1457 96),(R Z2757 u50 50),Z4449,(R u96 Z1457 96)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1834,(R Z3235 u64 64),(R (R Z7371 u37 37) u101 101)⟩,⟨Z1028,(R (R Z2185 u74 74) u122 122),Z3633,(R (R Z7774 u37 37) u101 101)⟩,⟨(R u10 Z1315 10),(R u112 Z2434 112),Z4105,(R u10 Z1315 10)⟩,⟨(R u32 Z1534 32),Z2833,Z4673,(R u32 Z1534 32)⟩⟩,⟨⟨(R (R (R Z720 u74 74) u77 77) u80 80),Z1924,Z3326,Z7520⟩,⟨(R u6 Z1114 6),Z2231,Z3771,(R (R (R (R Z7809 u37 37) u58 58) u101 101) u122 122)⟩,⟨Z1388,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z4197,Z1388⟩,⟨(R u32 Z1582 32),(R Z2891 u128 128),Z4979,(R u32 Z1582 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15381 ok15381)
