import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s30690 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3211639) (lf 1171593) (lf 1171593)) (node (lf 104465350049934) (lf 10335035418) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436465225) (lf 945846087204503574) (lf 5436465225) (lf 5436465225)) (lf 201218144944206)) (node (node (lf 82209907429036952849055752) (lf 7822194189957278826520) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 1125974681820774408) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834291348) (lf 7748515301152875118618) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1121531563521802424)) (node (node (lf 119857371906203) (lf 8043735266125826129950) (lf 119857371906203) (lf 119857371906203)) (node (lf 1548449) (lf 9395585036) (lf 1548449) (lf 1548449)) (node (lf 120410684874907) (lf 14093533226) (lf 120410684874907) (lf 120410684874907)) (lf 3244303)) (node (node (lf 12282306727) (lf 8855401035659521736776) (lf 12282306727) (lf 12282306727)) (node (lf 1486246156383649867) (lf 7453367389375915655182) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15638257831) (lf 9224281871739832057924) (lf 15638257831) (lf 15638257831)) (lf 3211591))) (node (node (node (lf 13490069641) (lf 3539325) (lf 13490069641) (lf 13490069641)) (node (lf 11879653521) (lf 1318954) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 137447141097494) (lf 14027399313) (lf 14027399313)) (lf 7986913395)) (node (node (lf 1220629) (lf 6346391615862070296604) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 882780298319052808) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 9224470999834437779482) (lf 135804116164807) (lf 135804116164807)) (lf 16846119099)) (node (node (lf 121506572230805) (lf 9298059825442386935848) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 8707809035685718540300) (lf 1630279) (lf 1630279)) (node (lf 14832853197) (lf 1044946171204288554) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 128105521160359) (lf 88519813185544) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 9224416950041839468558) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803273) (lf 8707908148962381332554) (lf 136905372803273) (lf 136905372803273)) (lf 3490125))) (node (node (node (lf 112711552966797) (lf 7379454313390888255504) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675520925860) (lf 16375881844) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14363033811) (lf 1062977062656868374) (lf 14363033811) (lf 14363033811)) (lf 13724936101522781667380)) (node (node (lf 3691192343) (lf 9298059818845317169180) (lf 3691192343) (lf 3691192343)) (node (lf 16980091061) (lf 8707754990291166740488) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 134151425392676) (lf 8120901657) (lf 8120901657)) (lf 1139548161054703804)) (node (node (lf 86441664369572614550765582) (lf 8043618180232095678508) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 1062927584632946702) (lf 1646665) (lf 1646665)) (node (lf 14967070935) (lf 137452107808836) (lf 14967070935) (lf 14967070935)) (lf 3260711)) (node (node (lf 59926672416811) (lf 882782501436162060) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629957) (lf 91269397528596) (lf 130306960629957) (lf 130306960629957)) (lf 876587) (lf 3473761))) (node (node (node (lf 13892722831) (lf 7896134284241535614992) (lf 13892722831) (lf 13892722831)) (node (lf 135252682399910) (lf 7305550239107557474312) (lf 135252682399910) (lf 135252682399910)) (node (lf 121510330785989) (lf 945840589646413850) (lf 121510330785989) (lf 121510330785989)) (lf 16712130775)) (node (node (lf 828750302635262088) (lf 7527046288075924013086) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819292319) (lf 693631310174011404) (lf 12819292319) (lf 12819292319)) (node (lf 67626072629275) (lf 115459861659686) (lf 67626072629275) (lf 67626072629275)) (lf 3252619)) (node (node (lf 1351717) (lf 9298239972726016966702) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 7748380186566983991310) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827033) (lf 134154512400466) (lf 1827033) (lf 1827033)) (lf 3391803)) (node (node (lf 1062952877965025444) (lf 725164212334313492) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6375989263) (lf 137448886583316) (lf 6375989263) (lf 6375989263)) (lf 132507057873101) (lf 3244397)))) (node (node (node (node (lf 1630351) (lf 3449251) (lf 1630351) (lf 1630351)) (node (lf 3288702993) (lf 891797397272313882) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 891803990382395414) (lf 5436448785) (lf 5436448785)) (lf 1974385)) (node (node (lf 114908697043081) (lf 7822320290746845429784) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576050203) (lf 7748326140072920563720) (lf 34638576050203) (lf 34638576050203)) (node (lf 65426781003847) (lf 8560181047596826542106) (lf 65426781003847) (lf 65426781003847)) (lf 68727732068411)) (node (node (lf 1286173) (lf 9298140884738121613342) (lf 1286173) (lf 1286173)) (node (lf 855787295642878112) (lf 107761535320076) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 8191345281055680184474) (lf 16509747242) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3457297)) (node (node (lf 1035927981531660455) (lf 9298086866831360507980) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129207314784459) (lf 8560181040999756775438) (lf 129207314784459) (lf 129207314784459)) (node (lf 1108013067185733798) (lf 9224434994127162933316) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3342663))) (node (node (node (lf 110511187435657) (lf 7526956208386795044880) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 127554154201130) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 14093533206) (lf 50033618231379) (lf 50033618231379)) (lf 7986896979)) (node (node (lf 29139004497941) (lf 7379454319987958022172) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107771) (lf 1125974681820938248) (lf 8389107771) (lf 8389107771)) (node (lf 1108007568621101254) (lf 11006197796) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 68727732084845)) (node (node (lf 8117414157133615939732) (lf 6715425585324827770924) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 179225630408775) (lf 666610812995141646) (lf 179225630408775) (lf 179225630408775)) (node (lf 16980353237) (lf 1126010965704917034) (lf 16980353237) (lf 16980353237)) (lf 3440927)) (node (node (lf 128105521160357) (lf 882794046778015752) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082885) (lf 81366679207956) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621465800) (lf 9076861044835752968266) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3424597))) (node (node (node (lf 112161730035853) (lf 7379472327789397770256) (lf 112161730035853) (lf 112161730035853)) (node (lf 1499191) (lf 909835987185123398) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 7231862351899992031258) (lf 64327135158341) (lf 64327135158341)) (lf 139104664330421)) (node (node (lf 47832447000599) (lf 8855392004271011168284) (lf 47832447000599) (lf 47832447000599)) (node (lf 9298010295745849426076) (lf 8560235080896750436360) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384921) (lf 8707755005684329529380) (lf 14564384921) (lf 14564384921)) (lf 16846348511)) (node (node (lf 999903581619609754) (lf 8855337969871575646252) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 40136939708425) (lf 8559982882616152113166) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038159) (lf 129755660517446) (lf 14967038159) (lf 14967038159)) (lf 3162411)) (node (node (lf 59927477723179) (lf 738678859104550926) (lf 59927477723179) (lf 59927477723179)) (node (lf 8707854109071898132676) (lf 9932455956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846266603) (lf 3162467))) (node (node (node (lf 13892837519) (lf 9298239956233342550032) (lf 13892837519) (lf 13892837519)) (node (lf 8120639543) (lf 5682263782215928414216) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 1107970178647670810) (lf 117112149942421) (lf 117112149942421)) (lf 16577781975)) (node (node (lf 7969822190145161560200) (lf 7379481342685233922078) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564831) (lf 909804095509020684) (lf 1564831) (lf 1564831)) (node (lf 138003542139091) (lf 135251071254566) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 160532187676709) (lf 9150548930943806783542) (lf 160532187676709) (lf 160532187676709)) (node (lf 128106595131529) (lf 1062927584633110542) (lf 128106595131529) (lf 128106595131529)) (node (lf 1810641) (lf 134155988795496) (lf 1810641) (lf 1810641)) (lf 3408193)) (node (node (lf 8707709976289488437388) (lf 88520618491924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439695047) (lf 747682203089190934) (lf 122609439695047) (lf 122609439695047)) (lf 130307900154029) (lf 3244399)))) (node (node (node (node (lf 22541666230281) (lf 3244411) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703057) (lf 1107970179386490906) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 1125991174495322134) (lf 14027448525) (lf 14027448525)) (lf 132507057856721)) (node (node (lf 7674638256168252850312) (lf 7822338305145354944536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001394393243) (lf 9224065665972369047560) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426780905495) (lf 9224281848650087874586) (lf 65426780905495) (lf 65426780905495)) (lf 13946297033705831350330)) (node (node (lf 33537051025421) (lf 7379481348182792060968) (lf 33537051025421) (lf 33537051025421)) (node (lf 178125984563269) (lf 127552744914956) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241869901) (lf 1098986069003108394) (lf 6241869901) (lf 6241869901)) (lf 3424537)) (node (node (lf 57727112241189) (lf 9298239993616737894484) (lf 57727112241189) (lf 57727112241189)) (node (lf 128657491853515) (lf 9002920913168100835342) (lf 128657491853515) (lf 128657491853515)) (node (lf 62129453998121) (lf 8560199086184591867974) (lf 62129453998121) (lf 62129453998121)) (lf 3539273))) (node (node (node (lf 24740957921293) (lf 5829873768000938803216) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973625493) (lf 13154656324) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718215763) (lf 16509747222) (lf 7718215763) (lf 7718215763)) (lf 66528306159669)) (node (node (lf 117110136316053) (lf 9297915703657241051164) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009373) (lf 115457848393736) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 1062939679261016100) (lf 5973401673) (lf 5973401673)) (lf 114852675792889672121417788)) (node (node (lf 17044242358287) (lf 7600869300864496861228) (lf 17044242358287) (lf 17044242358287)) (node (lf 127007486189767) (lf 693632409685639182) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980353181) (lf 1126029657402867754) (lf 16980353181) (lf 16980353181)) (lf 3178789)) (node (node (lf 8560118005452542083208) (lf 1044923633363648520) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886871749) (lf 6125012668180596998164) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117024664621220008) (lf 8707908153360427843666) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3539287))) (node (node (node (lf 43432789811215) (lf 9150359758868735950864) (lf 43432789811215) (lf 43432789811215)) (node (lf 65425170161703) (lf 5239505895649074839560) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327672045637) (lf 9076536759274302636058) (lf 64327672045637) (lf 64327672045637)) (lf 136355885252788)) (node (node (lf 47832447049751) (lf 9298140883638609985564) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 639588115719241740) (lf 4228309039) (lf 4228309039)) (node (lf 16711885001) (lf 891803990382428198) (lf 16711885001) (lf 16711885001)) (lf 137455464071358)) (node (node (lf 270367) (lf 9150666019036560490540) (lf 270367) (lf 270367)) (node (lf 99135754527527676485877768) (lf 6125057700878335901710) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14966972575) (lf 115462277578826) (lf 14966972575) (lf 14966972575)) (lf 3309867)) (node (node (lf 97318390243469) (lf 10805690382) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 107762072190996) (lf 1695823) (lf 1695823)) (lf 1941613) (lf 3309923))) (node (node (node (lf 1187857) (lf 6198817661073102192664) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 9076464691784659927048) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771093) (lf 111061009776666) (lf 134704738771093) (lf 134704738771093)) (lf 66528440393833)) (node (node (lf 3959660571) (lf 8043618172535514284062) (lf 3959660571) (lf 3959660571)) (node (lf 1056817) (lf 84671790792716) (lf 1056817) (lf 1056817)) (node (lf 138003542139035) (lf 8707745999584586399782) (lf 138003542139035) (lf 138003542139035)) (lf 3211529)) (node (node (lf 11544101029) (lf 8855419042361449857082) (lf 11544101029) (lf 11544101029)) (node (lf 8560226109437932765320) (lf 111060204470286) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1712289) (lf 135255768875116) (lf 1712289) (lf 1712289)) (lf 3522881)) (node (node (lf 3154468903) (lf 10804871190) (lf 3154468903) (lf 3154468903)) (node (lf 999913480378728646) (lf 945840589646282774) (lf 999913480378728646) (lf 999913480378728646)) (lf 139104127393965) (lf 3408241)))) (node (node (node (node (lf 1188989886728896521) (lf 3416479) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686383) (lf 91270269976614) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 111055640805398) (lf 14027432137) (lf 14027432137)) (lf 132506990739632)) (node (node (lf 679957) (lf 8855392002071987912728) (lf 679957) (lf 679957)) (node (lf 1126004373065261210) (lf 91268592222216) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415315) (lf 9224416956638909235226) (lf 135804250415315) (lf 135804250415315)) (lf 139105067163867)) (node (node (lf 85837127663781805736280076) (lf 7600959370658021179432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561924391109) (lf 137448349712396) (lf 116561924391109) (lf 116561924391109)) (node (lf 6241820701) (lf 1062958370958917674) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 97318121824421) (lf 725156514947497992) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 8707809036785230168078) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803303) (lf 9224317901636362715206) (lf 136905372803303) (lf 136905372803303)) (lf 3260747))) (node (node (node (lf 1206988891270283277) (lf 7379409277394614468624) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 134702859460773) (lf 13557309514) (lf 134702859460773) (lf 134702859460773)) (node (lf 7718264915) (lf 945866977925742614) (lf 7718264915) (lf 7718264915)) (lf 68727329169461)) (node (node (lf 954862087519273109) (lf 7600959364060951412764) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107357) (lf 135249057988616) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 111061680865316) (lf 8120901717) (lf 8120901717)) (lf 139105067180221)) (node (node (lf 52228882915343) (lf 8855247897879028072492) (lf 52228882915343) (lf 52228882915343)) (node (lf 15503794375) (lf 882783596853772302) (lf 15503794375) (lf 15503794375)) (node (lf 6376087583) (lf 127556503011396) (lf 6376087583) (lf 6376087583)) (lf 3326245)) (node (node (lf 1342130966965354539) (lf 88520081621004) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 130305886871693) (lf 9002704743684521541652) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742795) (lf 9224471030620763357266) (lf 7315742795) (lf 7315742795)) (lf 3318163))) (node (node (node (lf 1216014782356914191) (lf 7600959357463881646096) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 135802505322663) (lf 7748263089678137262088) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400518164) (lf 9076545766473557393434) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1684412239321120854)) (node (node (lf 84628054252200188107210760) (lf 7895963155152276619294) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 8559928838321111941132) (lf 12819325103) (lf 12819325103)) (node (lf 51133398278219) (lf 1125991174495354918) (lf 51133398278219) (lf 51133398278219)) (lf 1056889)) (node (node (lf 1319071) (lf 8043618181331607306286) (lf 1319071) (lf 1319071)) (node (lf 110514274869385) (lf 91268994875406) (lf 110514274869385) (lf 110514274869385)) (node (lf 761945) (lf 135253487173706) (lf 761945) (lf 761945)) (lf 3506477)) (node (node (lf 130304812884133) (lf 945844441963970574) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989323) (lf 127553281785876) (lf 6375989323) (lf 6375989323)) (lf 13429788193594314408012) (lf 3228009))) (node (node (node (lf 44531361882121) (lf 7379454317788934766616) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622839) (lf 9126985736) (lf 16711622839) (lf 16711622839)) (node (lf 134704470204565) (lf 134150754304026) (lf 134704470204565) (lf 134704470204565)) (lf 136905775456473)) (node (node (lf 6107160603) (lf 8855337962174994251806) (lf 6107160603) (lf 6107160603)) (node (lf 1564849) (lf 7453223273088327909388) (lf 1564849) (lf 1564849)) (node (lf 138003676356811) (lf 8560235097389424853030) (lf 138003676356811) (lf 138003676356811)) (lf 3244301)) (node (node (lf 161631296618535) (lf 8855365006862502707272) (lf 161631296618535) (lf 161631296618535)) (node (lf 1663051) (lf 134149948997646) (lf 1663051) (lf 1663051)) (node (lf 1925351) (lf 137455463252086) (lf 1925351) (lf 1925351)) (lf 3227973)) (node (node (lf 855780697969049742) (lf 115459526115350) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378695822) (lf 1125984577425457174) (lf 999913480378695822) (lf 999913480378695822)) (lf 1135037413930401964) (lf 3473779))))) (node (node (node (node (node (lf 1368201) (lf 3252619) (lf 1368201) (lf 1368201)) (node (lf 3288719401) (lf 10805788698) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 91262283989014) (lf 7583965263) (lf 7583965263)) (lf 201218144944174)) (node (node (lf 79724190736521) (lf 7600842268271616311320) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 693629112224530440) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 8560172040397571784730) (lf 1761367) (lf 1761367)) (lf 1121531562716496056)) (node (node (lf 981886983952629915) (lf 8043744273325080887326) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515697) (lf 891789696731267084) (lf 1515697) (lf 1515697)) (node (lf 138003407855771) (lf 15570108458) (lf 138003407855771) (lf 138003407855771)) (lf 3293455)) (node (node (lf 15503532199) (lf 9298239987019668127816) (lf 15503532199) (lf 15503532199)) (node (lf 1486246157188956235) (lf 7748515294555805351950) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16577781959) (lf 9076843027138708570180) (lf 16577781959) (lf 16577781959)) (lf 3227975))) (node (node (node (lf 11342651529) (lf 3383707) (lf 11342651529) (lf 11342651529)) (node (lf 16174686377) (lf 108862456250410) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 13153894422) (lf 16174948497) (lf 16174948497)) (lf 8255348851)) (node (node (lf 3557007381) (lf 6862900449926877265948) (lf 3557007381) (lf 3557007381)) (node (lf 4094124085) (lf 909801896485928968) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068487) (lf 91270471270436) (lf 135804653068487) (lf 135804653068487)) (lf 138004481663163)) (node (node (lf 121506572230797) (lf 7600977385056530694184) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834058006599) (lf 8707908114877520871436) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353243) (lf 1062960569982205994) (lf 16980353243) (lf 16980353243)) (lf 3522845)) (node (node (lf 97318121808009) (lf 9127075848) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344237589254090412032012) (lf 9224434964440348983310) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 9003056054142271029322) (lf 136905372803241) (lf 136905372803241)) (lf 3539277))) (node (node (node (lf 94568470151309) (lf 6420241635954756255760) (lf 94568470151309) (lf 94568470151309)) (node (lf 1098981675520925844) (lf 16778535034) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14631469267) (lf 1126027458379579414) (lf 14631469267) (lf 14631469267)) (lf 139104933028053)) (node (node (lf 5838675991) (lf 7822338307344378200092) (lf 5838675991) (lf 5838675991)) (node (lf 12684992669) (lf 7748542312855034740744) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 135250937036836) (lf 14564384981) (lf 14564384981)) (lf 1139548161054572732)) (node (node (lf 105014032031887) (lf 8855274919476792344620) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535120453701) (lf 1107963581577740302) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967070927) (lf 111063962566726) (lf 14967070927) (lf 14967070927)) (lf 3309863)) (node (node (lf 33538124898341) (lf 891801246301208588) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793800333) (lf 7305658332095684329492) (lf 121509793800333) (lf 121509793800333)) (lf 8255266891) (lf 3490145))) (node (node (node (lf 96217938927759) (lf 9150512881256066826256) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 7453124191697502322696) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206611) (lf 1044919782924959770) (lf 134705007206611) (lf 134705007206611)) (lf 16712130743)) (node (node (lf 972865490711117960) (lf 8043555122140730982430) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564855) (lf 76968632696844) (lf 1564855) (lf 1564855)) (node (lf 104576584825608357357961242) (lf 127554489745446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3318163)) (node (node (lf 29140078370853) (lf 8043618184630142189620) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455598217) (lf 9529802766) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827025) (lf 135254024044626) (lf 1827025) (lf 1827025)) (lf 3506491)) (node (node (lf 1062946280693858444) (lf 693635715132768276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858300615) (lf 7748542319452104507412) (lf 114912858300615) (lf 114912858300615)) (lf 132507057873069) (lf 3309933)))) (node (node (node (node (lf 1630375) (lf 3506553) (lf 1630375) (lf 1630375)) (node (lf 7583703085) (lf 909811795781828634) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 945847186716147734) (lf 7583965257) (lf 7583965257)) (lf 7584194665)) (node (node (lf 6493974569610265067656) (lf 7896107267041817853976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67624193450011) (lf 8559982879317617229832) (lf 67624193450011) (lf 67624193450011)) (node (lf 47834326425623) (lf 8707755000186771390490) (lf 47834326425623) (lf 47834326425623)) (lf 68727731871803)) (node (node (lf 15944730714125) (lf 6641602578033813061672) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 108861046964236) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675162) (lf 16778215466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490065)) (node (node (lf 1384489) (lf 8855392031758801862734) (lf 1384489) (lf 1384489)) (node (lf 1053962173398221003) (lf 7748542316153569624078) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1908841) (lf 9076897070334237114436) (lf 1908841) (lf 1908841)) (lf 3408201))) (node (node (node (lf 110512261243017) (lf 7600743184681767469072) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325524299813) (lf 129753177489450) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839167571) (lf 15570108438) (lf 5839167571) (lf 5839167571)) (lf 8255332435)) (node (node (lf 46731190542357) (lf 7600815248872875294748) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074925) (lf 107761266884616) (lf 4094074925) (lf 4094074925)) (node (lf 1108007568553951430) (lf 891802890870800420) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 68727329366077)) (node (node (lf 8117414157133615939724) (lf 6862999537914772619308) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 179226167279687) (lf 81373390077966) (lf 179226167279687) (lf 179226167279687)) (node (lf 14832803997) (lf 1062964968028782634) (lf 14832803997) (lf 14832803997)) (lf 3473695)) (node (node (lf 128104447385737) (lf 891801246032773128) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323595) (lf 9932292116) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117024664621465768) (lf 9224434997425697816650) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3490133))) (node (node (node (lf 918828892453732493) (lf 7895981161854204739600) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339772698647) (lf 1044943976006484038) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 7305649328194964455450) (lf 46734814781461) (lf 46734814781461)) (lf 138555110105300)) (node (node (lf 3691241495) (lf 8855401011470265925660) (lf 3691241495) (lf 3691241495)) (node (lf 4228341815) (lf 8707809033486695284744) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 8707809048879858073636) (lf 14564368585) (lf 14564368585)) (lf 16846348479)) (node (node (lf 8191210140627843104910) (lf 9150485875051465343020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259986953) (lf 9002704740385986658318) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827031) (lf 134153707094086) (lf 1827031) (lf 1827031)) (lf 3195179)) (node (node (lf 59926403964941) (lf 747686058359308302) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 945837291111530516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906726091) (lf 3195235))) (node (node (node (lf 13892968591) (lf 7526974227183351070744) (lf 13892968591) (lf 13892968591)) (node (lf 3825639465) (lf 81372987424776) (lf 3825639465) (lf 3825639465)) (node (lf 134704470319253) (lf 1125984577425588250) (lf 134704470319253) (lf 134704470319253)) (lf 16577650871)) (node (node (lf 1269787) (lf 7600842271570151194654) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 1044912086343401484) (lf 516153) (lf 516153)) (node (lf 121510733439131) (lf 137450094542886) (lf 121510733439131) (lf 121510733439131)) (lf 3514795)) (node (node (lf 1315079681447624741) (lf 8043681238323460374586) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128107132035209) (lf 1125977980355821582) (lf 128107132035209) (lf 128107132035209)) (node (lf 1810593) (lf 135255500439656) (lf 1810593) (lf 1810593)) (lf 3440961)) (node (node (lf 1433647) (lf 10805739540) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 84665214124054) (lf 113813078204559) (lf 113813078204559)) (lf 139104396091597) (lf 3285391)))) (node (node (node (node (lf 40133852274697) (lf 3277179) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 90170758348836) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 344086) (lf 14027448521) (lf 14027448521)) (lf 132507057660081)) (node (node (lf 7674638256168252833928) (lf 7822347312344609701912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 138001528610971) (lf 90169080578056) (lf 138001528610971) (lf 138001528610971)) (node (lf 103367511432038939215052822) (lf 8560235090792355086362) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114248065300118170422165562)) (node (node (lf 51129237069837) (lf 7600842277067709333544) (lf 51129237069837) (lf 51129237069837)) (node (lf 178126521434181) (lf 129751768203276) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241869853) (lf 1126007667169984554) (lf 6241869853) (lf 6241869853)) (lf 3473689)) (node (node (lf 57727112241161) (lf 9298239994716249522262) (lf 57727112241161) (lf 57727112241161)) (node (lf 128657491869899) (lf 9076707889463073259534) (lf 128657491869899) (lf 128657491869899)) (node (lf 66527500509225) (lf 9002920943954426413126) (lf 66527500509225) (lf 66527500509225)) (lf 3162443))) (node (node (node (lf 42333143965709) (lf 6198808649475800924176) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025317) (lf 13288128545) (lf 134702591025317) (lf 134702591025317)) (node (lf 63228026216531) (lf 16778215446) (lf 63228026216531) (lf 63228026216531)) (lf 68727329415253)) (node (node (lf 117110136348821) (lf 6641602571436743295004) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107741) (lf 127552476479496) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 1098968476816850980) (lf 8120901719) (lf 8120901719)) (lf 139105067245805)) (node (node (lf 34636696870935) (lf 7822230229749414133804) (lf 34636696870935) (lf 34636696870935)) (node (lf 13893181639) (lf 738668406630432782) (lf 13893181639) (lf 13893181639)) (node (lf 1826911) (lf 108864805060676) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 8560118009301034123400) (lf 725157614727577612) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 112713566560397) (lf 84672327663636) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 9003074072938827055186) (lf 1925227) (lf 1925227)) (lf 3359067))) (node (node (node (lf 43433863553039) (lf 7379481334988652527632) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 630578716099051528) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 747682203357724698) (lf 64327135043605) (lf 64327135043605)) (lf 138554908508340)) (node (node (lf 1253401) (lf 9298239962830412316700) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 78074720927756) (lf 4228309023) (lf 4228309023)) (node (lf 14564270233) (lf 945847186716180518) (lf 14564270233) (lf 14564270233)) (lf 16779034814)) (node (node (lf 270365) (lf 7600869301964008489006) (lf 270365) (lf 270365)) (node (lf 114912455614661) (lf 90169483231246) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826975) (lf 127556905664586) (lf 1826975) (lf 1826975)) (lf 3326251)) (node (node (lf 130304007577765) (lf 9530515470) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523139655) (lf 108861583835156) (lf 44535523139655) (lf 44535523139655)) (lf 68727060930605) (lf 3342691))) (node (node (node (lf 9346855575561) (lf 8043492068447412797464) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 693629111150755848) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 115459056353306) (lf 134705007206597) (lf 134705007206597)) (lf 113643749955258445145505848)) (node (node (lf 6107144219) (lf 7600959365160463040542) (lf 6107144219) (lf 6107144219)) (node (lf 96718788214909369626001440) (lf 8707556834106585333772) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066955) (lf 7453376409769309945894) (lf 122610245066955) (lf 122610245066955)) (lf 3293449)) (node (node (lf 12080971941) (lf 9150566947541339553850) (lf 12080971941) (lf 12080971941)) (node (lf 8560262138234951729288) (lf 115458251046926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 999920078052524192) (lf 137454792163436) (lf 999920078052524192) (lf 999920078052524192)) (lf 3547567)) (node (node (lf 4228243499) (lf 1318934) (lf 4228243499) (lf 4228243499)) (node (lf 8191291231262545068174) (lf 1044919782924828694) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135039063399416012) (lf 3457393)))) (node (node (node (node (lf 1188989886728962057) (lf 3441021) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686313) (lf 11141390374) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 115454224187414) (lf 16174948557) (lf 16174948557)) (lf 132506990543024)) (node (node (lf 221207) (lf 9298113859841822457880) (lf 221207) (lf 221207)) (node (lf 1126004373065261210) (lf 7305658325498614562824) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415303) (lf 9003074042152501477402) (lf 135804250415303) (lf 135804250415303)) (lf 139105067032763)) (node (node (lf 85837127663781805736230924) (lf 8043681228427855724584) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13691846853) (lf 7453376395475658784780) (lf 13691846853) (lf 13691846853)) (node (lf 6241755165) (lf 1098987168514752554) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 101716168335525) (lf 725157614459142152) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 9002956941965119864846) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 9224434995226674561094) (lf 132506789404873) (lf 132506789404873)) (lf 3293515))) (node (node (node (lf 1207006484530069517) (lf 7526983229984559317008) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134702859460757) (lf 14094180434) (lf 134702859460757) (lf 134702859460757)) (node (lf 12470512453668972429395) (lf 1044946171204288534) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 13724936103172250681428)) (node (node (lf 116560313385109) (lf 7822320292945868685340) (lf 116560313385109) (lf 116560313385109)) (node (lf 16980091067) (lf 137448081276936) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 115459727441956) (lf 5973385241) (lf 5973385241)) (lf 139105067049149)) (node (node (lf 52231030431771) (lf 9150395803058917769260) (lf 52231030431771) (lf 52231030431771)) (node (lf 127008023109831) (lf 891790796242731022) (lf 127008023109831) (lf 127008023109831)) (node (lf 6376054863) (lf 129755526299716) (lf 6376054863) (lf 6376054863)) (lf 3162407)) (node (node (lf 1342130966965370923) (lf 9395511308) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 130306155323589) (lf 90169885884436) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 9224480037820018114642) (lf 7315742763) (lf 7315742763)) (lf 3375457))) (node (node (node (lf 1216014783430656015) (lf 7822320286348798918672) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 104465954168998) (lf 9224002615577585745928) (lf 104465954168998) (lf 104465954168998)) (node (lf 119311307530437) (lf 9224119719063502241818) (lf 119311307530437) (lf 119311307530437)) (lf 13798705064518622036022)) (node (node (lf 84628054252200188107194376) (lf 8043537107742221467678) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 8707502790911056789516) (lf 12819325087) (lf 12819325087)) (node (lf 52232909905995) (lf 107763280150566) (lf 52232909905995) (lf 52232909905995)) (lf 1056881)) (node (node (lf 1319069) (lf 7600959373956556062766) (lf 1319069) (lf 1319069)) (node (lf 128107132035271) (lf 7231871352502177021966) (lf 128107132035271) (lf 128107132035271)) (node (lf 1056857) (lf 137452510462026) (lf 1056857) (lf 1056857)) (lf 3506485)) (node (node (lf 130303739076749) (lf 1044923633766301710) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104534031) (lf 129752305074196) (lf 52232104534031) (lf 52232104534031)) (lf 13429788193594314407980) (lf 3309929))) (node (node (node (lf 82209907356971112272592904) (lf 7895963151853741735960) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622761) (lf 891787497707847688) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 135250265948186) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905775456441)) (node (node (lf 6107389979) (lf 8043699237328807100446) (lf 6107389979) (lf 6107389979)) (node (lf 1564833) (lf 7748371178268217606156) (lf 1564833) (lf 1564833)) (node (lf 122610245001371) (lf 13153894442) (lf 122610245001371) (lf 122610245001371)) (lf 3293453)) (node (node (lf 161631833489447) (lf 7896161336625625464904) (lf 161631833489447) (lf 161631833489447)) (node (lf 50033081294923) (lf 135249460641806) (lf 50033081294923) (lf 50033081294923)) (node (lf 1917158) (lf 8560199085085080240196) (lf 1917158) (lf 1917158)) (lf 3293509)) (node (node (lf 104465417232550) (lf 127554154201110) (lf 104465417232550) (lf 104465417232550)) (node (lf 999912930287337614) (lf 11006148630) (lf 999912930287337614) (lf 999912930287337614)) (lf 1135039063399170220) (lf 3178869))))) (node (node (node (node (node (lf 1630345) (lf 3277175) (lf 1630345) (lf 1630345)) (node (lf 3288719377) (lf 10335821850) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 11140382742) (lf 5436465169) (lf 5436465169)) (lf 1648379043382935598)) (node (node (lf 97316511015053) (lf 8043618169236979400728) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622809) (lf 84671522357256) (lf 16711622809) (lf 16711622809)) (node (lf 65426915254355) (lf 9076680874462378754074) (lf 65426915254355) (lf 65426915254355)) (lf 1121530463204868280)) (node (node (lf 119859250954395) (lf 8855419026968287068190) (lf 119859250954395) (lf 119859250954395)) (node (lf 1515681) (lf 909804095509184524) (lf 1515681) (lf 1515681)) (node (lf 138003407790235) (lf 15838576682) (lf 138003407790235) (lf 138003407790235)) (lf 3326223)) (node (node (lf 15503581351) (lf 8855365009061525962828) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188972619) (lf 8707745986390446866446) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16577781927) (lf 9224416979728653418564) (lf 16577781927) (lf 16577781927)) (lf 3260743))) (node (node (node (lf 13490135177) (lf 5756068777307456864272) (lf 13490135177) (lf 13490135177)) (node (lf 16174686353) (lf 111061479538730) (lf 16174686353) (lf 16174686353)) (node (lf 8855378520966094717072) (lf 13288128534) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 7852679251)) (node (node (lf 5704491029) (lf 7526983236581629083676) (lf 5704491029) (lf 5704491029)) (node (lf 4094124077) (lf 1044909887320309768) (lf 4094124077) (lf 4094124077)) (node (lf 999917878962176198) (lf 7231871364596804927524) (lf 999917878962176198) (lf 999917878962176198)) (lf 1135045110511911098)) (node (node (lf 121508719730843) (lf 9150566937645734903848) (lf 121508719730843) (lf 121508719730843)) (node (lf 1468220762757857351) (lf 5682263785514463297550) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853149) (lf 1098989367538040874) (lf 14832853149) (lf 14832853149)) (lf 3359007)) (node (node (lf 128104984289445) (lf 10805641224) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947084) (lf 693635708220522516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 9076843030437243453514) (lf 132506789159081) (lf 132506789159081)) (lf 3277139))) (node (node (node (lf 112160656195725) (lf 6641602564839673528336) (lf 112160656195725) (lf 112160656195725)) (node (lf 1098979476296204436) (lf 891820489163980868) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14631485651) (lf 738675004102967322) (lf 14631485651) (lf 14631485651)) (lf 139104933028021)) (node (node (lf 30238650343447) (lf 8043699236229295472668) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091053) (lf 8560199052099731406856) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 137449960325156) (lf 14564384969) (lf 14564384969)) (lf 1139548160517701820)) (node (node (lf 122606218076303) (lf 7896107278036934131756) (lf 122606218076303) (lf 122606218076303)) (node (lf 48933166964805) (lf 84671925010446) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827035) (lf 115462009143366) (lf 1827035) (lf 1827035)) (lf 3326247)) (node (node (lf 24741897609229) (lf 725160913396727822) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 7748380189865518874644) (lf 130305886822541) (lf 130305886822541)) (lf 8255266859) (lf 3514795))) (node (node (node (lf 113810124972175) (lf 9298086833846011674640) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655849) (lf 8559928836122088685576) (lf 3825655849) (lf 3825655849)) (node (lf 121510330785941) (lf 1062934181702877210) (lf 121510330785941) (lf 121510330785941)) (lf 136905775440087)) (node (node (lf 972878685320454292) (lf 6715398556030482104350) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819226783) (lf 9395421196) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608357357895706) (lf 129753513033766) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3350935)) (node (node (lf 160531650773029) (lf 7822338320538517733428) (lf 160531650773029) (lf 160531650773029)) (node (lf 128107668906181) (lf 882783596853936142) (lf 128107668906181) (lf 128107668906181)) (node (lf 1826977) (lf 137453047332946) (lf 1826977) (lf 1826977)) (lf 3350935)) (node (node (lf 1062952877965025420) (lf 738671705165406228) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912858300559) (lf 9224434967738883866644) (lf 114912858300559) (lf 114912858300559)) (lf 139104127639757) (lf 3342701)))) (node (node (node (node (lf 108862792384648) (lf 3187075) (lf 108862792384648) (lf 108862792384648)) (node (lf 3288670225) (lf 1044923634571608090) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 1044926379994693654) (lf 5436416017) (lf 5436416017)) (lf 7584194641)) (node (node (lf 7674566190327676371080) (lf 8855337958876459368472) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67623924883483) (lf 9002704737087451774984) (lf 67623924883483) (lf 67623924883483)) (node (lf 65426781003799) (lf 9002902905366661087258) (lf 65426781003799) (lf 65426781003799)) (lf 67627683373115)) (node (node (lf 33537051025429) (lf 7822194198753371848744) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734412161093) (lf 111060070252556) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029609626) (lf 909834881834975274) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522833)) (node (node (lf 26940786663461) (lf 9298239990318203011150) (lf 26940786663461) (lf 26940786663461)) (node (lf 119860593524939) (lf 8560199055398266290190) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528037642313) (lf 9224471022924181962820) (lf 66528037642313) (lf 66528037642313)) (lf 3424585))) (node (node (node (lf 900812294652559497) (lf 7895891089861657165840) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 64324987297813) (lf 134151224066090) (lf 64324987297813) (lf 64324987297813)) (node (lf 63228026200147) (lf 15838576662) (lf 63228026200147) (lf 63228026200147)) (lf 13651140118578579005522)) (node (node (lf 46732801155093) (lf 7822176177757792567324) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 108860778528776) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 909817289648717860) (lf 1777753) (lf 1777753)) (lf 114852675792889672658419804)) (node (node (lf 8117414157133615890572) (lf 7379508371979579588652) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 179226167328839) (lf 7305577264003856629774) (lf 179226167328839) (lf 179226167328839)) (node (lf 16980353229) (lf 1126015363751493674) (lf 16980353229) (lf 16980353229)) (lf 3490079)) (node (node (lf 6789194545579406164104) (lf 909815644542287880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082829) (lf 945837291111366676) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992019110232232) (lf 9076897073632771997770) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539285))) (node (node (node (lf 1171471) (lf 8043555114444149587984) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 1044946175029739594) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158293) (lf 7748371185964799000602) (lf 64327135158293) (lf 64327135158293)) (lf 138555110105268)) (node (node (lf 5838725143) (lf 8855419025868775440412) (lf 5838725143) (lf 5838725143)) (node (lf 4228341807) (lf 9002956938666584981512) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 11140415526) (lf 16711885013) (lf 16711885013)) (lf 16846151871)) (node (node (lf 999903581619609742) (lf 8043708252224643252268) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729259970569) (lf 9076491716680959082510) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967038111) (lf 135253218738246) (lf 14967038111) (lf 14967038111)) (lf 3244331)) (node (node (lf 59926403915789) (lf 88520215838734) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 1098959680723828756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846250187) (lf 3228003))) (node (node (node (lf 113811198828687) (lf 7822122132363240767512) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 7305577260705321746440) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 107762474844186) (lf 134704738771141) (lf 134704738771141)) (lf 1117028512710705334)) (node (node (lf 2080612379) (lf 8043564129339985739806) (lf 2080612379) (lf 2080612379)) (node (lf 466993) (lf 1062926485121318924) (lf 466993) (lf 466993)) (node (lf 138003542139083) (lf 7305793449980110340134) (lf 138003542139083) (lf 138003542139083)) (lf 3547567)) (node (node (lf 99517413531813) (lf 8043699252721969889338) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 107761669537806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1777873) (lf 137454523727976) (lf 1777873) (lf 1777873)) (lf 3473729)) (node (node (lf 3288719403) (lf 945844442366623764) (lf 3288719403) (lf 3288719403)) (node (lf 122609439694991) (lf 10334978070) (lf 122609439694991) (lf 122609439694991)) (lf 139104396091565) (lf 3309935)))) (node (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702697) (lf 909817295487451172) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 107756703268886) (lf 16174948559) (lf 16174948559)) (lf 132506789224625)) (node (node (lf 188437) (lf 8855364980474223640600) (lf 188437) (lf 188437)) (node (lf 104466222637210) (lf 7748371176069194350600) (lf 104466222637210) (lf 104466222637210)) (node (lf 103367511432038389123694614) (lf 8707809043382299934746) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16980599019)) (node (node (lf 85835946946058649289785356) (lf 7896026211044618059816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 178126521466949) (lf 134149814779916) (lf 178126521466949) (lf 178126521466949)) (node (lf 6241820749) (lf 909835981346619434) (lf 6241820749) (lf 6241820749)) (lf 3490073)) (node (node (lf 57727112224777) (lf 9298276037806919712880) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 9224281842053018107918) (lf 1679437) (lf 1679437)) (node (lf 1621357445551554600) (lf 9076707920249398837318) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195211))) (node (node (node (lf 42334217707533) (lf 7379400270195359711248) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025301) (lf 13288874054) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107619411) (lf 1044943972181000214) (lf 6107619411) (lf 6107619411)) (lf 68727329415221)) (node (node (lf 98966516727957) (lf 7600842270470639566876) (lf 98966516727957) (lf 98966516727957)) (node (lf 12685107381) (lf 129751499767816) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 107763145932836) (lf 5973401625) (lf 5973401625)) (lf 139105067245757)) (node (node (lf 52228882915351) (lf 7896017206044386557996) (lf 52228882915351) (lf 52228882915351)) (node (lf 127008023060679) (lf 747675606019391502) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376087639) (lf 111063828348996) (lf 6376087639) (lf 6376087639)) (lf 3227941)) (node (node (lf 8560118009301034107016) (lf 738667307118895116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306960629963) (lf 7305604288900155785236) (lf 130306960629963) (lf 130306960629963)) (node (lf 893035) (lf 9224435001823744327762) (lf 893035) (lf 893035)) (lf 3391835))) (node (node (node (lf 43433863667727) (lf 7600842263873569800208) (lf 43433863667727) (lf 43433863667727)) (node (lf 11437512784544570728470) (lf 76974940848136) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 102762089264516544363790356) (lf 91269800181786) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023543)) (node (node (lf 13745439023113) (lf 6715371534432717832222) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 7305550241306580729868) (lf 4228243487) (lf 4228243487)) (node (lf 16711884953) (lf 1044926379994726438) (lf 16711884953) (lf 16711884953)) (lf 16510599358)) (node (node (lf 270361) (lf 7896026214343152943150) (lf 270361) (lf 270361)) (node (lf 119310502125765) (lf 7305649321597894688782) (lf 119310502125765) (lf 119310502125765)) (node (lf 778333) (lf 129755928952906) (lf 778333) (lf 778333)) (lf 3391789)) (node (node (lf 130304007577741) (lf 891801246435426318) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 111060607123476) (lf 5302214727) (lf 5302214727)) (lf 62129722466349) (lf 3178857))) (node (node (node (lf 26939175854093) (lf 6420223625954293252120) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639157) (lf 747672307484508168) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 127553684439066) (lf 121510330671253) (lf 121510330671253)) (lf 136905775554793)) (node (node (lf 50031738724379) (lf 7822320294045380313118) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564861) (lf 90169349013516) (lf 1564861) (lf 1564861)) (node (lf 138003676356819) (lf 7748524314949199642662) (lf 138003676356819) (lf 138003676356819)) (lf 3326217)) (node (node (lf 12081004709) (lf 9298140900131284402234) (lf 12081004709) (lf 12081004709)) (node (lf 8560262142083443769480) (lf 127552879132686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 942187) (lf 135256305746036) (lf 942187) (lf 942187)) (lf 3178821)) (node (node (lf 3154468879) (lf 108856349040662) (lf 3154468879) (lf 3154468879)) (node (lf 936862535504150670) (lf 1062934181702746134) (lf 936862535504150670) (lf 936862535504150670)) (lf 1135039063399415980) (lf 3482023)))) (node (node (node (node (lf 10268844169) (lf 3473789) (lf 10268844169) (lf 10268844169)) (node (lf 11879686289) (lf 891803996489564198) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 127550328487958) (lf 14027432081) (lf 14027432081)) (lf 132506722107568)) (node (node (lf 679959) (lf 8855401009271242670104) (lf 679959) (lf 679959)) (node (lf 137451571470490) (lf 7748380183268449107976) (lf 137451571470490) (lf 137451571470490)) (node (lf 122609976631495) (lf 9076861018447473901594) (lf 122609976631495) (lf 122609976631495)) (lf 16846250203)) (node (node (lf 86322065875085) (lf 8855337967672552390696) (lf 86322065875085) (lf 86322065875085)) (node (lf 14228717765) (lf 8707754992490189996044) (lf 14228717765) (lf 14228717765)) (node (lf 8389369885) (lf 1107994367903711274) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 92919941079177) (lf 88519813021704) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625469003) (lf 9076743918260092289038) (lf 59929625469003) (lf 59929625469003)) (node (lf 136904835915977) (lf 8707809069770579001418) (lf 136904835915977) (lf 136904835915977)) (lf 3342667))) (node (node (node (lf 1207006484530167821) (lf 8043492064049366286352) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 134702322458773) (lf 15570575464) (lf 134702322458773) (lf 134702322458773)) (node (lf 120410953392339) (lf 1062960569982205974) (lf 120410953392339) (lf 120410953392339)) (lf 13724936103172250681396)) (node (node (lf 116560313417877) (lf 7896107269240841109532) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685058221) (lf 7453367386077380771848) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 127554355527716) (lf 8120901705) (lf 8120901705)) (lf 139104664527037)) (node (node (lf 86441664369572614550798358) (lf 9297969755648862617644) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14430101703) (lf 909805195020648462) (lf 14430101703) (lf 14430101703)) (node (lf 6376054815) (lf 134153572876356) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 1417261) (lf 10805673996) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 7305649324896429572116) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007723) (lf 9224471044914414518380) (lf 1007723) (lf 1007723)) (lf 3408225))) (node (node (node (lf 1216014783430770703) (lf 7896107262643771342864) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 135252682408119) (lf 78074452492296) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704738771155) (lf 10335109146) (lf 134704738771155) (lf 134704738771155)) (lf 1684411689229533238)) (node (node (lf 119307280490633) (lf 6641602572536254922782) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564859) (lf 9224011624975863758860) (lf 1564859) (lf 1564859)) (node (lf 67626072694859) (lf 108862791794726) (lf 67626072694859) (lf 67626072694859)) (lf 3187075)) (node (node (lf 1319065) (lf 7822320302841473335342) (lf 1319065) (lf 1319065)) (node (lf 128107668906183) (lf 7305658328797149446158) (lf 128107668906183) (lf 128107668906183)) (node (lf 106390194915959185433296928) (lf 127557442535506) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522871)) (node (node (lf 130304812884109) (lf 1062938032275816462) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302214671) (lf 134150351650836) (lf 5302214671) (lf 5302214671)) (lf 13429734148749316948012) (lf 3342697))) (node (node (node (lf 82209907429036952849072140) (lf 6641602569237720039448) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 909801896485765128) (lf 12416622745) (lf 12416622745)) (node (lf 8117540287063797563540) (lf 137449289236506) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641238745)) (node (node (lf 120409073885339) (lf 8043708244528061857822) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548473) (lf 747674506776330252) (lf 1548473) (lf 1548473)) (node (lf 138003676356763) (lf 13288128554) (lf 138003676356763) (lf 138003676356763)) (lf 3326221)) (node (node (lf 161631833538599) (lf 8855392028460266979400) (lf 161631833538599) (lf 161631833538599)) (node (lf 58829174317131) (lf 137448483930126) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577798375) (lf 8707773037675025088580) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 96768768655502) (lf 738675003700289562) (lf 96768768655502) (lf 96768768655502)) (node (lf 1712209) (lf 882795691481792534) (lf 1712209) (lf 1712209)) (lf 7584178223) (lf 3228021))))) (node (node (node (node (node (lf 1368207) (lf 3424633) (lf 1368207) (lf 1368207)) (node (lf 7583703087) (lf 891797393312587802) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 882796790993436694) (lf 5436448841) (lf 5436448841)) (lf 201217742061614)) (node (node (lf 114908697059469) (lf 7600959361861928157208) (lf 114908697059469) (lf 114908697059469)) (node (lf 1531963) (lf 7305604282303086018568) (lf 1531963) (lf 1531963)) (node (lf 65427317907539) (lf 7748524308352129875994) (lf 65427317907539) (lf 65427317907539)) (lf 2056315)) (node (node (lf 119859250970779) (lf 9150566932148176764958) (lf 119859250970779) (lf 119859250970779)) (node (lf 1450145) (lf 945832893065019404) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029675210) (lf 16375513130) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440913)) (node (node (lf 15503646887) (lf 9150512914241415659596) (lf 15503646887) (lf 15503646887)) (node (lf 120410416455883) (lf 7748524301755060109326) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503777959) (lf 9076861041537218084932) (lf 15503777959) (lf 15503777959)) (lf 3293511))) (node (node (node (lf 92919001391241) (lf 7379382255796850196496) (lf 92919001391241) (lf 92919001391241)) (node (lf 8855234388183685070992) (lf 115459526115370) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 13556596758) (lf 1728595) (lf 1728595)) (lf 8255365235)) (node (node (lf 5704687637) (lf 8043492070646436053020) (lf 5704687637) (lf 5704687637)) (node (lf 4094124061) (lf 1098953083654062088) (lf 4094124061) (lf 4094124061)) (node (lf 1108004270019068102) (lf 7305658340891777351716) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2072701)) (node (node (lf 121506572181645) (lf 6641611587432091074604) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468220762757857351) (lf 6124985643284297842702) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832804045) (lf 1107996566926999594) (lf 14832804045) (lf 14832804045)) (lf 3408159)) (node (node (lf 101716168319113) (lf 9127862280) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114897932) (lf 747678904554274836) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835670185) (lf 9224416983027188301898) (lf 136904835670185) (lf 136904835670185)) (lf 3293523))) (node (node (node (lf 112161729937549) (lf 6862963493724590800912) (lf 112161729937549) (lf 112161729937549)) (node (lf 1098981675319459988) (lf 1044942876494856260) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1744981) (lf 90170288537626) (lf 1744981) (lf 1744981)) (lf 136905641074869)) (node (node (lf 47830836387863) (lf 8855364982673246896156) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091037) (lf 8707773004689676255240) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 7305793448880598712356) (lf 16711885015) (lf 16711885015)) (lf 1139544861982818492)) (node (node (lf 122608365592731) (lf 8043681230626878980140) (lf 122608365592731) (lf 122608365592731)) (node (lf 57729259987013) (lf 7305604285601620901902) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070879) (lf 127556637229126) (lf 14967070879) (lf 14967070879)) (lf 3424553)) (node (node (lf 59926403964965) (lf 88520215674894) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629901) (lf 9224119715764967358484) (lf 130306960629901) (lf 130306960629901)) (lf 7181262891) (lf 3539297))) (node (node (node (lf 113811198713999) (lf 8855391997673941401616) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 666607513118081032) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 1098962979258712090) (lf 134704470319301) (lf 134704470319301)) (lf 136905775308983)) (node (node (lf 972878685320454280) (lf 6862972508620426952734) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564847) (lf 891789696731103244) (lf 1564847) (lf 1564847)) (node (lf 121510733439179) (lf 134151559610406) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 160532187643941) (lf 8043618185729653817398) (lf 160532187643941) (lf 160532187643941)) (node (lf 119310502109321) (lf 945833992576647182) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810649) (lf 129757942218856) (lf 1810649) (lf 1810649)) (lf 3375425)) (node (node (lf 1062952877763625100) (lf 747686058761961492) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912858267791) (lf 738675003700232214) (lf 114912858267791) (lf 114912858267791)) (lf 139104127639725) (lf 3211631)))) (node (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 1107970178647597082) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 1107976775717404694) (lf 7583965201) (lf 7583965201)) (lf 111225898279994892218925104)) (node (node (lf 7674638256168252850316) (lf 9298059816646293913624) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751533025091610) (lf 9076491713382424199176) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65427317907527) (lf 9224263834251578359834) (lf 65427317907527) (lf 65427317907527)) (lf 13946297033705831350362)) (node (node (lf 51129237069845) (lf 9297933724652820332584) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459212463857270853) (lf 115458116829196) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810525) (lf 1062957271447273514) (lf 1810525) (lf 1810525)) (lf 3408153)) (node (node (lf 22542605918217) (lf 8855401042256591503444) (lf 22542605918217) (lf 22542605918217)) (node (lf 128656686547147) (lf 8707773007988211138574) (lf 128656686547147) (lf 128656686547147)) (node (lf 66528037642281) (lf 9224480030123436720196) (lf 66528037642281) (lf 66528037642281)) (lf 3457353))) (node (node (node (lf 1155085) (lf 9297843639466133225488) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136852) (lf 137449758998570) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107603027) (lf 16375513110) (lf 6107603027) (lf 6107603027)) (lf 2007157)) (node (node (lf 46732801187861) (lf 7895963154052764991516) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 111059801817096) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 1044925280483098660) (lf 5973401685) (lf 5973401685)) (lf 114852675792889672658288700)) (node (node (lf 1302559) (lf 7527082324569524437036) (lf 1302559) (lf 1302559)) (node (lf 118211393167559) (lf 7453151216593801478158) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832738461) (lf 1099005860212703274) (lf 14832738461) (lf 14832738461)) (lf 3522847)) (node (node (lf 8560081976655523119240) (lf 945844441561317384) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 121509793849541) (lf 6051225691885624573972) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117020816129196200) (lf 9224480033421971603530) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3424599))) (node (node (node (lf 25840603766799) (lf 8855211853688846254096) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638307581975) (lf 1044950573076250706) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610181) (lf 8707601877799440515098) (lf 64327403610181) (lf 64327403610181)) (lf 1135043461982617780)) (node (node (lf 5838921751) (lf 9150566931048665137180) (lf 5838921751) (lf 5838921751)) (node (lf 4228341791) (lf 9224317867551502254088) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 882796790993469478) (lf 14564368537) (lf 14564368537)) (lf 16779231454)) (node (node (lf 1318945) (lf 8855419034664868462636) (lf 1318945) (lf 1318945)) (node (lf 99135164195684672269221896) (lf 9224065669270903930894) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1827023) (lf 137452242026566) (lf 1827023) (lf 1827023)) (lf 3260715)) (node (node (lf 90673421238059478307651596) (lf 9529729038) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 1125981278890704916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 137454793089226) (lf 3260771))) (node (node (node (lf 927837191354318991) (lf 8043483061248158040088) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825541145) (lf 7453151213295266594824) (lf 3825541145) (lf 3825541145)) (node (lf 119311307415701) (lf 108861986488346) (lf 119311307415701) (lf 119311307415701)) (lf 2039929)) (node (node (lf 32437673631771) (lf 8043600158137004769310) (lf 32437673631771) (lf 32437673631771)) (node (lf 1056825) (lf 693631311247785996) (lf 1056825) (lf 1056825)) (node (lf 121510733373595) (lf 8560172046994641551398) (lf 121510733373595) (lf 121510733373595)) (lf 3178761)) (node (node (lf 98967590600869) (lf 8043735281518988918842) (lf 98967590600869) (lf 98967590600869)) (node (lf 7969930299079227113608) (lf 108861181181966) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1777825) (lf 134156257230956) (lf 1777825) (lf 1777825)) (lf 3506497)) (node (node (lf 25841409253391) (lf 1125988427461771284) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439662223) (lf 891797393312530454) (lf 122609439662223) (lf 122609439662223)) (lf 132507057627309) (lf 3342703)))) (node (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 1044925280483049505) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 108856349114390) (lf 14027448465) (lf 14027448465)) (lf 132506990739664)) (node (node (lf 221205) (lf 7896161310237346398232) (lf 221205) (lf 221205)) (node (lf 137451705696443) (lf 747672307753074696) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748167) (lf 9003056027753991962650) (lf 119311441748167) (lf 119311441748167)) (lf 16980599003)) (node (node (lf 85837127663781805736280084) (lf 8043618178033072422952) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747322053) (lf 135249326424076) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369941) (lf 1044943972181000234) (lf 8389369941) (lf 8389369941)) (lf 3522841)) (node (node (lf 89464347826477860678565896) (lf 88520082333708) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928820162635) (lf 8560235084195285319694) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621361843598065704) (lf 8707809067571555745862) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3244363))) (node (node (node (lf 42334217805837) (lf 6346391609265000529936) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996881045) (lf 13288611910) (lf 103915996881045) (lf 103915996881045)) (node (lf 7718232147) (lf 1062958370958917654) (lf 7718232147) (lf 7718232147)) (lf 66528305913909)) (node (node (lf 116558702772373) (lf 8043618171436002656284) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685107373) (lf 134149546344456) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 108862657576996) (lf 5973385289) (lf 5973385289)) (lf 139105067180253)) (node (node (lf 34636696870927) (lf 8043591158634331406380) (lf 34636696870927) (lf 34636696870927)) (node (lf 14430052551) (lf 9529638926) (lf 14430052551) (lf 14430052551)) (node (lf 6376087631) (lf 115461874925636) (lf 6376087631) (lf 6376087631)) (lf 3309861)) (node (node (lf 1342130966160048171) (lf 747686058225090572) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 121509793849485) (lf 8559982885914686996500) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255283307) (lf 9076897078030818508882) (lf 8255283307) (lf 8255283307)) (lf 3539291))) (node (node (node (lf 1215997190170869775) (lf 8043618164838932889616) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 135802102669479) (lf 7453115184498247565320) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 7748380193164053757978) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 65428660084791)) (node (node (lf 84628054252200188107210772) (lf 7379454321087469649950) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 7453124193896525578252) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 1062940778772643878) (lf 1794139) (lf 1794139)) (lf 1056893)) (node (node (lf 270353) (lf 7896044228741662457902) (lf 270353) (lf 270353)) (node (lf 128106595147973) (lf 7453223274187839537166) (lf 128106595147973) (lf 128106595147973)) (node (lf 1056863) (lf 134153975529546) (lf 1056863) (lf 1056863)) (lf 3457325)) (node (node (lf 103915460010125) (lf 909815644944941070) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 115458653700116) (lf 43435743043599) (lf 43435743043599)) (lf 68726792233005) (lf 3211625))) (node (node (node (lf 26939175837705) (lf 6715371531134182948888) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639145) (lf 74769609441288) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206549) (lf 129752707727386) (lf 134705007206549) (lf 134705007206549)) (lf 136905775554777)) (node (node (lf 3959676955) (lf 8043681222930297585694) (lf 3959676955) (lf 3959676955)) (node (lf 1564857) (lf 7305649320498383061004) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 8560181054193896308774) (lf 122610245066907) (lf 122610245066907)) (lf 3178765)) (node (node (lf 1368103) (lf 7822347338732888768584) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 129751902421006) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 23757471850) (lf 137455329034356) (lf 23757471850) (lf 23757471850)) (lf 3195205)) (node (node (lf 3154436111) (lf 111061479538710) (lf 3154436111) (lf 3154436111)) (node (lf 999913480378728590) (lf 1098962979258581014) (lf 999913480378728590) (lf 999913480378728590)) (lf 1080994218401956012) (lf 3506545)))) (node (node (node (node (lf 11342585993) (lf 3506557) (lf 11342585993) (lf 11342585993)) (node (lf 16174686381) (lf 909818394999078950) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 134148203560982) (lf 16174948553) (lf 16174948553)) (lf 1085497268139327664)) (node (node (lf 679963) (lf 9298239960631389061144) (lf 679963) (lf 679963)) (node (lf 137451705688218) (lf 9127149576) (lf 137451705688218) (lf 137451705688218)) (node (lf 135804653068499) (lf 9076897047244492931098) (lf 135804653068499) (lf 135804653068499)) (lf 16846250171)) (node (node (lf 103914386186389) (lf 9150485872852442087464) (lf 103914386186389) (lf 103914386186389)) (node (lf 14228750533) (lf 8707773006888699510796) (lf 14228750533) (lf 14228750533)) (node (lf 14832853205) (lf 945866977925742634) (lf 14832853205) (lf 14832853205)) (lf 3473693)) (node (node (lf 128104447402149) (lf 725164211529007112) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710733) (lf 9224317870850037137422) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915945) (lf 9224317903835385970762) (lf 136904835915945) (lf 136904835915945)) (lf 3457357))) (node (node (node (lf 112711552868493) (lf 6420223621556246741008) (lf 112711552868493) (lf 112711552868493)) (node (lf 846777897163456660) (lf 15839010924) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119861130461395) (lf 1126010965704917014) (lf 119861130461395) (lf 119861130461395)) (lf 13724918087124272185396)) (node (node (lf 2080579607) (lf 8855337961075482624028) (lf 2080579607) (lf 2080579607)) (node (lf 12685058205) (lf 7453376393276635529224) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 129753378816036) (lf 5973286937) (lf 5973286937)) (lf 1139548161054703836)) (node (node (lf 86441664369572614550798350) (lf 7379535393577343860780) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1035945575865450695) (lf 945833992576483342) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 6375989279) (lf 135253084520516) (lf 6375989279) (lf 6375989279)) (lf 3227943)) (node (node (lf 26941055131685) (lf 9396297740) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 747678904822841364) (lf 130306155323533) (lf 130306155323533)) (node (lf 876619) (lf 9224480056511715786868) (lf 876619) (lf 876619)) (lf 3440993))) (node (node (node (lf 10671497359) (lf 8855337954478412857360) (lf 10671497359) (lf 10671497359)) (node (lf 135252279746726) (lf 7231763262812585050120) (lf 135252279746726) (lf 135252279746726)) (node (lf 119311307530389) (lf 891797393312661530) (lf 119311307530389) (lf 119311307530389)) (lf 16712130791)) (node (node (lf 119309428007061) (lf 6862963501421172195358) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292335) (lf 81373255860236) (lf 12819292335) (lf 12819292335)) (node (lf 50033349713947) (lf 111061815083046) (lf 50033349713947) (lf 50033349713947)) (lf 3219847)) (node (node (lf 1319057) (lf 8855337970971087274030) (lf 1319057) (lf 1319057)) (node (lf 128106595147913) (lf 7453232281387094294542) (lf 128106595147913) (lf 128106595147913)) (node (lf 1827037) (lf 129756465823826) (lf 1827037) (lf 1827037)) (lf 3359035)) (node (node (lf 846773498580074636) (lf 88520618328084) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302181903) (lf 135249863294996) (lf 5302181903) (lf 5302181903)) (lf 13429788191944845393964) (lf 3178861))) (node (node (node (lf 82209907429036952849072136) (lf 7527046284777389129752) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 1062924286098063368) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406036) (lf 7305793443383040573466) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1121531563521933496)) (node (node (lf 102265185861787) (lf 9150512888952648220702) (lf 102265185861787) (lf 102265185861787)) (node (lf 1548465) (lf 91268860657676) (lf 1548465) (lf 1548465)) (node (lf 138003407855819) (lf 13556596778) (lf 138003407855819) (lf 138003407855819)) (lf 3211535)) (node (node (lf 100617059377319) (lf 9298113886230101524552) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519692063703115) (lf 7305793436785970806798) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15638257863) (lf 9002920942854914785348) (lf 15638257863) (lf 15638257863)) (lf 3162439)) (node (node (lf 104465417232526) (lf 88521021145114) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465229) (lf 891802890870751254) (lf 5436465229) (lf 5436465229)) (lf 7583948847) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p30690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cd679a84449e770ca479ccdd50e651cc639881648f931f242bb4dd98dc60e1426b8dd908893cde2df8dfa9e6b135c6fd4dd9890637626f5cdeb07091dd63bf880d0ee93ab675683289e673aac1884f31868e3cbe22483129e5b04bc02e47058eca1c12795ce4b02f91c0e3dc87028ef71ee43bd831491ff1244196486391fe013c4314f298ce2196a793c19302f53c962808392924b16fc1c24785865a196c3c288058fd62012409c7eb1025246e492858d12353c8e1968f219baa1d2a700c3991c01388e0b487318aee388c3984f1f8b6a1f3a78ec32d0c0a386e78d87828f9b188c2de86a91c361a4c40887cc8f03203c3c04f119e221e0a78dc8030fd13c66406873102c93c5e6e287769e2b3a5c18a4f138b7a37620b5c19102d53c4640187e90c0d3c3e2e08dd29bb71d3419647cb8f96376a3e7c7cf0aed3c36707817a9e171e54784c6070fcf203c3f34f079c4a05f23e9c7d30aed3c163e585769e070e546ff47818f020ca272bc5c71cad3c060fa81b69dff07d40dd4efd868e0c426ebc5771bae0ca277dc8e910b13b3e0a980ab04de036a38bc0db06a23b3c38b4ef9843a023a77bc5bf0c0a0e0477ac79b0fd93bce2a286d481cf008c073437388460894048437186e215b41b94ef1883214842b94eef82ba0532776c421011d19263248eeb8a521b0a096c15b02593ba615986b09dcf154c17486d50da63b962be8e629dc713142a48ebf882615ca1d3c30d080e0e9a0a0c55d1d7e05023dbc153054e03d408b472f827a138c3db872e9dc317c418f4edf896a031c06b4edd82ae00cc28d811a9db708b45e94ed988d6110a384c2730982157438480d69daf132407247458e8a05ea76ac00106e93b4e1ab85a88e371c6c1894ed187660112767c7730f211c2e3e2870a9d9b0844207807c9c9314447244ecb8afa15ea764c81f0e431f143904ec7862e0f3a376c6ed0e5d3916722860e9d8b0a340dc470f82a61c3a761c4b902a609cc055870f81b61c3c08b47758eea0c5275ec1551d791c4640487108ed71dac17947ab82aa036c04087078e22202438346eb8dd61eaa3aec6ed0eb91c563e287149d83001c0fd4ebf8e4a1eea384c71110121efa374c6e90e111ede37687b68e4b208c3924e9d804a394237bce9d0f511b763c986dd0dee00f275ec0db0e1e046a400c80f10013aee0ce81729d7301c400c4eb7847a02d401181729d6b0da418d470d8dda1c32759cdd70aed37f62bb8dfd07013a8e188871b9d460592387c71b10321c3a3f9c6e90fe51e3e3fa878e9d6306ac0b84eaf86563ab61898eab9bc61dfa754c211081e183a40bc819102d37366e681b89d4f0c543be873902d13a963a9817a9d471cdc750c7b90ef53a7e2c3857a9d3b202440d4e9b8dda1c5a74cc3111d2f15dc3ba8e23901a1f226fbc39b1bed1bbe40686ee8e8b1d14711832a9d2b08b40b44e938a9e15ca748c5a30d093a3e28985351ced3a3610d816d03593a2620c8e889cef39dc08d480785be201a745c21303c93a2618b836e9d0f132c23f48f38826150c74088f30ae60e1c742c4cb063d3a0e18b852707953a0628f8521063d1da63b482f29b9715dc6e581b69cfb182c30248f3882639f42b948e991e6014c02888e891e723cc027895a9cff1c8414786eb0ec539f61aa83f29cf712cc73b4e798dda1f1a403c17f04b51b9e37388069cef157438d88190f7939d673081148eab20643aa4e7382b614bc020812a8f871bac3e1855c8f431f143d04e718b9217e2737c5a70d0939b62e485f69cd7086c15e816d03bd39a60b68e67857a0902732c5810af503860ae80e09cc717242bd4e618e420bcc375876e93cf279c1844a1994320c2272fc2311cbb066c0b94e59816a396405e4e5b850239662678e5093d327a41844e57870239566f981b89ca7057426980e69ca3057407346ff8dfe203c3ca473d8aee1cf40bc4e4f80ba1c043c14e4d9b8a1e52725c05d0e7e1c0640187008ebf208c3af4e4986f60e8a723c8190e35391617987f30fea1db2721c6d70db6176a720c4690885204640188109c7f15743d988230f7538f61ab833e9c771d243efc80d0fbd38e66f983829c6f1b743ef85d89c6b08f40ba47879c3e0ca23a6c7b90f0d1b86370874c9c6707bc0dd4e3182f2059c3a9ce070e751b9637287529c5f1d4c18886e50ef938b62e383851be606ea715cdeb065138a60be8e278dca1d12712c745065a388e37287889c43203c37f4e1d87ae387270fc7870f721d0a70ec5b91bf737ec2bb479790061e5a70dc5b50aed1ce637287389c330ecc18f4e17838e38560b48e139c0e1d223d3c7b90f4d1e963f587a49c2307c40db4e0f8aee1cf639e880f0f9538360c881669c1707dc0be4e09868e0ca2703c80d0e61381640686f69c0711a405e4e018b7237fe37183829bfb37243cb4dfb8fa237e63cd83849bef0e0c6facde5062137ce3a8879b8f721e6a371c79b0aee1b8c3e84df183e21b7c6e14def870a37b61968deb9baa1e526f4c3991bcf0e0c18a8de58f26378e40687749bc3062c0bc46df8e961b7c39e81789bbf094c0bd4ddd87320c526edc6210aed37662bb832d1baf1f2c6eac80f0f011d363a681b89ba715dc6e581ba9ba3200c3a64dcf8f9a15da6e6c5771b971d346e4c8030f99371e3a58dc5901e1cf26e1c1f10b8206ea6e0c1f102f9) (ReplayFast.packedGroup 6 0x3f462a586d49f9f13d42544fcd85821b1a13cc2790d013f2e7e483849f4b110c220831909ea3e927e4c4d708853f1e231844290330f5c40c46e18dc21cd2130c443088213141b08fa284bf098417b825e903320641944fc58aee3ee67508fb89f87110c18c84d7072a39e231dc6a70c753f066e785770f2e3a847dfc3831f7b135c7dc4fbb89060caa7dcc4431f6f111c18a4fb588ce0c727d9c35b06ba3e8c2228443093a118c2b9472f8a721cba7d8c50308853ebe233831e9f5b11a422084430632125c1a98fa29f57094c59b4b27812a2c9a5e1cc09012a2f0a7d4c4830889390e2418e429f4f0a0c3404fa5898a12a27d1c4e909ea15ca7d0c35706353e7635286c705ea1b527cdc4e91edf11842214f5588ce1102721c4d708892ff66e785770f2e3a847b7442f885e0c524fec085008527d604e8be693cb15dc1eb8dda87b30f546fe41ed882a186a0e0c1ed03823d542bb874d19ee32da0e0c00b03810e5e12e818883e71d3419541ed8382071c2bb879b1b9e1f546e881b71f2206e40f681f503e6390c1ec87c91c0e3c146ea800b02ca05a413582a3072e001c67b8485813a2cea1cbc397073a1224242848d13ea1dc24dac60b0b29200604e8c228c070a1c40644df8202056c0918572890f1c0c3a8425186d20c72126c09d1849072604f8c6e8383137c2438f9b1f3a1a1c0f88bfd013e3c142bb8dcf0fce20043cd8dd1070606dc0dd84d70382072c0e482870c061b6c32e8251049a0a3c3af8f47013227f44da880d13c92ff62468bfd0aed137e26f8f9a9f3f0d041874f9d838e3e5c7cdcca3090e071c2bb8dcf0f3637443ea81b71f220e6466d4f99862200ec5aec6fd0ef9121e5ae8f99090e137c0f88f050aee37143cd838107aa3e167c68bfe942f1b940db460d84e61dc2243c4871e0a15dc400879b09be0e041ee865d04a62cca26fc1f11b9e37440db8f050fce175430144878d0e123424181f11e0a15dc6e78dc50fce1e6c6e881b7037607040e484870afe0d5c19f8b3307a2137a243c487090a180c36d860b0c1a175450b8f8507053e660e38f979b9e37447084dcb831e05925aecca3038e372c7828dd51f2e33dc66e4a9b96ba000454d4f97891212346044dcb8012027459acb3503ea372a7cac41106350f6626d83d907090c961a0832499ef0f541964a9b99ee3d5c54d4f9387aa0c927c8c3810bfe1772599c00916653e1626c8f8502f92ff63cd8bfd073210d41c14f8f83de3e36129817c9f13027460244df8aee1e6c1c284df1f113e2e6e381b69f133c142bb8e211b8a1e6c02e817d070a0b4c12984db0e5b0a3c09e872d0ec53e1e0f7817c9f0b094412687709f073acc1954f81888e0c7a7bfc3991bf93cfe74b8f3e9efb0c7418d84c30a4e15ca7bdc5ad0b520a0c7bcc4c70d013dde70981b69bcb37941c04f758682111c18e4f739b9e07bc6e881b69ee3063c39e4f6f862a10bc1c14f6d83de06da7b5c34b06553d9e0de8f671ed3062c0b84f67872a175418d83410b293d96338863e9bdb0f5c6f683809ec30a447b04e5d846639727b1c41d01213d8614983089ebf135405d4f5d846e05d2298c531058e04b27adc09d17e50f0e1e1831e9eb301cc01d4f57838e3d427aac489091a2ffa7a9c09917753d460ca81649e9f384c0b24ee987323b7e6fa83809d9f1de43ea85de9d8719c478288010cb53a3e04e8be89cef0adc0f24e758d4e18242ec482383960e7c2ef48198702203e1a083950635203608e810490130e7c1c04807813a3032401c3d706591ffe08e80bc8ff711e418f4717897e1c5a397c1510e5d1fe60a98e768feb054c73a47eb82a63a3a384c1550e111f8613b88068f8b146476147b989763b3a073c28101cd1dce0aa8ede874f14541d347658dae3ba2339c6d90ce504660a98118822f054c08b411582a6045208dc153023501ee0ab807a8103055c040407d82ae01f2307c6db0c1d036e0aa80da81af055406b40d982aa0362357c6d70d5d1ab636b86ac8d631b5c35847238ee61c8a396c7c50e591bf63b286fc8deb1d9437a46fb8f721bea379c7b90de51e7e3fa879e8eaf1fd43ab47af90121eba3d4c8090f511e36404878c8f6b20643da476190321d823d9c8230f651f5e3f587fe8fab200c3f046f990061be23e8c80f0fad1bc640786f08f8f20343fd47c1901a1f52316c7f90c5915de3e885768abb1f1c2ae47bf8f8215723dec7bf0ab91eee3de855c8edf1eec2ae42f38ede0bca3b6c76d05e53d362de8606827b054409e413f82a204fa03fc15700fd1fa62de87e89ddf15347774ef982be3be2776c15f1dd93b5e0ae8ed69d9b055c76647b78a261eda754c6db1d513a262658e889d1b09ec7464e8388323a0a734c27b1cd1024e0af8092811b057c046408b82be022a048c15f012104a60ad8128811f057c047412b82b604aa0a6c159029905260ac81489cf3171c1c140e982ba03a2071c15d01c503960ae80e4829705640a5437382be0dca739c2c31ce51d1e40487468ee30bcc2ae8e790ee13d2e0e387308ecf0bcc147875f0ecd3d2604e8bfa9e8f1d9c1794f4585e61dcc3b84f438106011a7a0c19102f537262e185c50b6e348a3f4c5c10b6a34c21fdc3fb1af218ac6b143fb8c52189c6b243f58aee37243f4420187f6158c1fa41fd83fa0be41004f3f87320c4279ec5bf0701)) (q (ReplayFast.packedGroup 6 0x110a1bec31106fa0ca2896c45b063944ae2da87c8a25340342a18390a24f373c78d8e7ca24b15fc1ab85aca247067c2d651218ae215ac1e4911ca23f07340b2511d82be056c022511b8b7a1cf2760c15f02b20c1c17d8ec100dd44663a6911786820ca288ac75302c9444e1a49111831e3a8a887c6750c9944363548623200340042ef4e559cf2171c72a510b822e04f43928718a2130acc35751078ade15942c285870951441633a85aea2070b3417940ad9bc6381c18980ad02cd26660af815d03160044016899893570d341a389aa80cf105c03350f1869a19c418990f10b2d079e0ed817483c7078c17f81e69f330e6c7cc510184ea05ca704c3df1c113fe62df8ff88e0f09cc26080d909571c1c03f44a78956158425350ff84ee08540bf81b2a1fb154c0a650fb87660c6a87cc1d903a60c2287bc1d103ae0c2287ac3991ded19261608648a1e7172c2bd50f19d421f6a877c5810b593b86770864ea1db16142bd50eb87362c02874c4170a860fe2873c3b903b6011a86ed0dd16e9439629686c4a1b7436c871c3dd07be350a870c2e90aa6052a86fc5230d8943763058b76a1b72dbc1ea8b70842f067c13f817280cf085c033808ea1b3151435086d0a1af1344266831ca1670b9c8594ebf863e0e4418d84cb0a86147c75f4ef18a823bc286ac60b0bb9434e1cd83109bcb0e6c6f28314a1a314bc09650cf8a5604b2866c17504f605c2865c1a702e543261a68310a18f01cc00c50c5883e1872861cd47069234e2860c171217f0af40b950bd833e05c285dc41107ed42e62a786d2a16f1bd43be50b586920c42859c54f0da942c606a801aa15f13fc2224ef1898a3bc2856c3dd070942ae1d783550ae542a6170854d0299429e1ee90a5870a1bfc02e50a385b60532850c21b056e0c2284fc453062542760cf85810b5d426e23d8e3508f9426614b80fea12f0d1c2ca90958652424e3a687daa12315e42fc85f5211f106c30e508d8986422e2a48572a11313fc1c8508787320e02842c2c3025109e63338278a107131c3414e6f850639ba131c2cb04c61da2840c51d102e391c3aa86b102320a340e7466b8a960b8c33586d0a0ff16ec0db500d8762403283ec2c50be21b1283dc4d501c941e683c857b0b36187283cc5e30c3541de27f8442a0eb0f1418d50738a42149c22150718092011410e8090824f159c093829f88ca0a7605e80b704fa3942123c29d05ea0a7a122c24705fa0912837cf21065141b61ca83d1071d41ae4688908a0d30fd430350678dc205a27b4c60b0b2a3da42ee506587663ad281dc6a301fd25b681d8f04918b231447d80ef12d9418e281810091bf228447180f511bd418604a8116a0bf046482ececd20b71ba438f5059832605e282bc28d0375415624882530e89414e6e28e0a92eb189c2bb48d192ea03bc468505189c20a34716504f8fbe1e4a826c1c707323a8a825c79b0e6d41261cd8dfca08f3d3431383f4a08b04740245043868e375a820c7d50bb9383e7078e0a8eeb1dd4196503f8a020e4281ec3b3071d40ee3e889b49fff16e47ff503987ae38aa81bc3951c5540d630583d512f140ce2348440a0631f1c3e4502f82da0782816c19102f140ae0ce8170a05308b40b34e95838a3a5250bc5c7142d1f7671387dca04f16fc6ff4a17942e0e0232cc6710cb14096098805ca04716f42bb50218b8206da80fc74d06513ca63108f28a03b07dc0bc501b8c4a112421d4f4f9e9e06e280cc8170f75405e74b83129bf337e43a85015870e141a809cf050fa2165a715ce2b070140462e583b9071d1cc60e287309f173e2c0bc4f33868e3cca807ceab06513cce7998328a01b172c1c742ed82ae1efc3de86e90e2201fc17680daa017147c286500985860792803c4cb09860cfa802c3550639400e30585dd20031f546e74fff87ba07d47f74ffd868216b27f7cdcf1ba21e5c78d8fee9f5b07c47d64ffb89120cb27fcc3d507010b7e16f825c9fef2d147fac09f16e53fce40b87689fe33c6c3cb8dd107ba07d47f7cb27036d3f262238fc89fdb07bc7d64feb8b4e19427f4c4831fcf111c2204fe5863e3f8e22386409fc3111c21f4fdf8a0611127b4c1bd1ed13f761e8832c980f026c6034fbf87323efa7edc2bd04260c227ebc6710b2d3f4e22486409f5b373c7828dd11b8a37860db81bd1bc205c27d2c41b0c3d3e4626780e49f0b087c30d4ef9845205ca71fcdcf0aee1e5c3a688188e8320143a04cf596da0d2452e4ca7869a16525e1ce3f09c52d561eb83808c07135c3014b5189120caa59dc23102e52cd60d48233846605ca599c7931bc63772596c41d1df12a6e04c8bc084c3072c01d41c184c207046e785771e0a37443cb8f1b0e9a371465d8fd3166a06dc59383dd165a2d540038a9a965b2cb47c68b32966b07c40fa8b2d16aa001c6534b2d801600245a84a17942e1e72593c3810baa181254dcf85194d287637287ee84c3070432a81c71b9e15dc3e48dd10f2e1f543a68e07036e07c40fa8f91072a0e6467a8b271fa609840038b7f1f4a2cec04a8469165909866768a9b143a09842348bc2964f002c0048b5b13962cd47d68b2699eb3f5c67a8007170e3f667ea8b3e99eb33d47ebc00b00122d827eac3d511fd3f4e1ea838509ae11142418cf699eb33d41ea88ff18153f0e2218441092e3e8a130c2611f85) (ReplayFast.packedGroup 6 0x3dfa38bc1550e2d2076200914684c70a8c131481b86a642aa3fbcebf071d1fce3128fd28fe318847b247c38b723fc20e0c5b903811eae2dc88228e131b6438440f3856e03ca3d0c27722011da61d891288ecb16e4843475987fe3922133c28304cd04ee2be813a826b15f409a47558a3a4422358c5cb228106c623c831c835f06c418181ae8d470d9489646638b9a4222307c1cb20fd18362e3838081cf057407345ed8a3a1d92161c2c32289162e17490fc8aab13447374279898e09e225dc28520f512d616e90d8881314b483e43e1869a0c4a1edc2c50a521b121d2c3df03ee3c1a198c49106550bae78d873e851712f42c686728513148c36141f9842607e2133c4cd1d2105fe0ed8170829f2e241ea8b8c822715e41d4831b08260e3a087c5450da503ce351829681af159417d857d0da901f625d807d01f601f425d80f3097601f40ac815b01f2228a03ec15b00fa22dc25d8159114d01f625d80d70ba20564467886f01de044c133810f05d60a2c8b087ab098201f442b88730eca206c388814f013603620a7c4bb119e03bc0ac815f107a21bc0898267021e0bac06b85d1051601f443988570eca207c8af88f7103a1fcc16688ed059623bc007801111b643fc2c585a51d52221203ec4bb119e21bc077811304ce043c8b087ab098205640ad82cd11da0b2c477828902be20f415380d70ba215940a785710662221420783e111be17c447d80330a3605fc3fb870b0f421f0c03e83a507b601341bc83f711f905fe0af8159107a103c18382fb0c1e163c46d817f03f50f862078031039e1d643aa870b0fe20204307800f0022162c87f88da866305640af883d02b617ac2f688fb009600cc4dc426782be056425d88cf01de20f406b815b0db61b5c44289090bd617b447d804b0066265a089c15f02b212ec46780ef107a084444280d702b6082446f85e3040a23b4306857a821f056425d88cf01de21bc08784b50982240c8b187aa821f056425d88cf01de21bc087826704e623bc33187aa821f057c0ac84bb119e03bc41e82a710de035c2e8856f029e056c2b8876905e61c548af88f70812044c198877110e6146c0878519118a036c48085eb001e0c5c44283770b162332198c4bb119e03bc0ac88f7009a056425d88cf01de035c2b2857105f60f8447e83f90662398c3694113829e233c153876908123d14410876d0dd2057c0ac84bb01de20f406b85d10aca056c17d811300fa1554018803311be23142f8885722aa1ac2204c15f02b212ec46780ef107a0a9c06b85d102b6102420788c5110a17ac2f7885711be00c484041138eda1dc4374811300f9233e25d815901da23c2466c211081e3912442c15902b6233407789048f5712ec3d5897290af12ec0ac815b20d51eae0ac815b119d1dae3e487c70c811d1e0e28e228e0f17047cb46c789421112322ca1d0c0d18362b8830705f618742c081fa8ba7130430645a18b960ee41c844bb82b2056c0818a028563119c22141e9818a442a06bc15902b6040c06b8a02832f004c49f413b8cea16a209ac6750b5504ce26e8dfe822316dc886410d87ba07d450b40d7821a03ec06b410d81ae05640ad810d01e6228a086c0f901af45642b8830703d205748ac8885032e25cc26082730976056c45b815f10ae0564478814f060215ac1838211081e04ec46886c50266035c15682b1021a04444b189410f560044817891682670574442815f10ae0564478813702660b54169870712b2259c8ae800f002243fc48b40d7826a103c108877105e6043c089870b0e2a3b3409880d6826b084409a413b8422130413982b30b4204d609d8139026a0bcc3858715120d1686159851d081e084426082730ee2157409b81330e1a3b340858708832f12ec8ac815d110a065c1339168897745642b883070db607a630d8970832f45648b5864522ca0574442815b116e057c42b815911e2455c2b78305029e0c042b5830705e61da43b5870b0e2a457c40b874712d612ec48b80110f7225bc8b386c70d0a23442c585a10a3a1d940cb897102c2103c2e98081128200bc0f444bba2b245ac322916502be215c8ab91530976103c4b8516b82b223c416991698cc6259a322c15b22b222dc0ac88f1060215ac15682b312c6191446844bb82ba22140ad88b702be215c0ac88f10ade053c17987690e2a205c8af896b1cde459c4b78519097602ac3b8813501ad457e38a870b097e457a8b3c62f0c86234428e86aea2cb057c42b820d0422245c8a98970a2c7159417d86610da945860ac82cb0cc623ba322c6450d8d198e2b282fb0cc61b528afc013081a036c0858080a2b303c48ac515d8aca0bec8adc6951d961b528acc15902b6229e07b88a6a2af159417d91558d0e1b4a483cecd0216035a467c8cf01de241a439c0ef0a3a2422437c15902b6057443980ef10dd454e2b8830722a3168c30f514f8dd21db2292c525210945360e281649f070d1c7c1514b84fa02c426780e8a29307d42e08604825714940955147896214ec2ae5145808243428a1c21d012511ce267847a88db11b42398572a2830ec41c850a587ba07dc85250678aea419a89fc39108220e4a89ec5c90d661a9289dceef09920bdc07251398fa21cca89bc4150c3944d6234831ea267111c05e51318b8215da897c501088942361d9838ca0e710448398445211a))) (q (q (ReplayFast.packedGroup 6 0xc727afcf5f0ca148e61cd8382a46f0b6c14b468f89ba170c3475235852e0b6c0804ef1863e3bc4221523383ee333a918c55107f138a60f88e291fe148be11e8172a45b04747b151cb8afa472a439c6db10e5086620f8218a3c316fc8f04c9186f2324249fc5cd127d196631086589d8b171476251d78b76475a82bc5c520ad1da62e58768a457394405d5229850e041a913c11d01fd489613e8240a447017426b8287025e041a910c5051019487e2e48e9ea43b0e541c5521b883e3e1290cc22901a602ea8f5c5812359479e0d581729cfb479c8f54e718d6639c270dce7d1c360ca23a3c5c10e8d485e1a38d02a3d737546e2832923d605e28bfc5cd22fd458e2e691628cb7196c1a092158cde16ba909c5cb1a0948460b98175033643da907c675071a04ec2d7920988364822906c18b0b59482e2d792098446186a903c5cb1d95481633a864a8d2716dc34952038b96186a900c1ab02fd47fe2de8cc4a3fb1acc2f9496b891a25aa8fdc1db1c6947e68fc85c90b96356a8fccd730b9a35528fbc41723eb088404851f38a961b3a8e9c5cb23a547c65a18abaa3df1acc89e909123db0be477951df8c9a432c8ef51eb83163ff28f4c2e90da9471e2e091c6a3cf182430251e5a36e44f28f1c6b30ca547862e08d22a3bf133434151dd8b8216f46964d1fa3ba347c2e18d2ca3bb17142e38d9ea3b716f469451d98b7e16f46d551d78b8a171c6d551d5872201f41da8572992316fc2de8c90a3a70f8c1f48573076a13bc1c851d18736071472a515d8452457432851cf831605fa466c3950bed0a6617d856b06020a6446651cd8a961b4a817c229205d472e33a813b0b5e088c0f651c79e0a37148e351c98fbe176a7b4c5b51ed1471e0f88f8ca38b17341c951c38cea19428e0cb4518f6094c70550b7847a470471a50b1869a064c1f090b7216147060b981bd03163e2a6f0c1f11bc146fe270838287b719d40ba865107b619328dec3b70ae613bc1c651bb9a12189c68551b996fa188c5bc51a5a34a30c28dbc2dd0da946d629683cea36708e40ba51b18ca6192c8d7c27f210546b62e6857aa3572f843138bdea353108402251a79ac618846b051a58c4e30ca8d1cb7b0c4e2df28d0cceb0c4e33a28cfcc7b233b189c63e4de98b7237a28cdc22d0fe146663148d58a32f07dc02e5195856a090a8c9c5bd1b69464671d85dca31f16d473e43c7877e0f1a8c6c1c7036d45e62da917896672ccc3b25139838e372a3d6d13913690fbe39187ac87cf0fbc1f38572a31706544da51898a0a16828c3c2f903c146160f7902ca30716fc1ee8dfaa30316fc2bb517f8a0a0e42823c5bd208d45f63158d4ea2f7410418a4ef787ba3bda041c083008944560c881f1222939867308edca17319b417190b89bd70f5c6f58802a2f3182c17551778ac2053261ec09d187945d63a690fca2e7072c8b45171832245328b7c191222b44548165165a2ca1f22410ce9b104145b61d08efca2d7393c19451698b7606e28b3c447221145966f18efc8baf114c11686230bad458e2828392a01f0d24807502f8d4e40ba8b0c3470f121df4194906d1df9457e22e843ea2bb19bc2cb51598c4a35a23f9c6a90fe5455e3128bdca2a716d42e08d04a01f403c85a5147997a064c6515145832240a2481c195120545061a48328a25b0d340ca8ea2a25318ac5be51278c4a3302886c62516f1442e1a4909ea2030654835d10120d640a2820d0410ef144261a48eac85d71814175902ca2030d2c0ca90b0a1ff122c19645d5868e381c6f187c102ca3bf42ea8594a1fb122c19550d9898611f2297c043008e14bc09450ab872a3c521e3c3c70ae542962a1900aa11716fc3e94a658322063c5325089823a02da7dfcfbf04813d8e0218f630091421e15e81e0a10b09f42648e50a1033a5c1f0507b82b6057c0214fbf857e0af47df907aa0fb110c83c8444a0f70bfc15f82bd0122010a83cc4c3090141ae37987368d271aa4349502f82d2177c3ea87348c7b058c31e50038112011a7f8c5c10fa53fbe2b684a89fa70f248384fbf809210740214f9785ae0c221dbc3ad076d3e0e1a4832a9eff42140234f3f8b720d2479f43d98b6a0e641ec4f65872644fc8454f458abe15842404f358ad215b424045d78b6e175a794c5b50aed3afe0ae815b0169370e6e18b789d531104222851f09013a4659b8e6f81362d12724c5230d7d39160ee81d50611370e1168b2a971307c48164b878b7e2dc25a4c4831e692d0e1468dc2967f0d241894b27964e233c59f4485890a2e1a593c09d16e5265e337863e92e7147c293839092e30e641bf496f832225aa4b6c5c7070925ae129817b0e823ca248bc9170721259e1a3832a92c70d247574959813a2d0a49fc4ff0cc6245e8398392921313342204907813a2d02482c4a10881240e0b386370b2d2406223844109063e0a47ec5b91f7d175e3e787d31e2a1f5c39c86410bae05a247dc09d167910ae215831291ef122c7c148f18b720e6478a48ef813e2d22476c347202d236e5b8839916ed234604f8b44919f027459b43b7876e15ca466c50b00f9231646285c50b762e8a462cb6b0b6e2da245bc7d50ef1229e2e38fec914716e459345d382aa174a442c5b5224d21ce0ab88cc90df16fc85248578b6a400a10cc21920f120f62da896c904716e47f7481f8b72) (ReplayFast.packedGroup 6 0x1a7c34e807c90e70c14180830705f607d40fb8a1890831704780478187aa0f744ea45e99bf206da2e9c1ef22dd0db61b68307060244740ef436d81ae0c1c18081df03c20f14518433d87be0cb20c2c09f1475060e85a877707be1e0206bc36d060e0c0418781e50bd2035c0c1800700160cf44d5830b0ade15c41bb857b000e06140fc89d0867b15942b883f88307035c187856b0ae20c2c1e58301060e07942f4836d02b2056c17d8183067a0e1c03e810105290cf619e85d313f60274527809b1e4a28322e9c19314350cf64ce809d135e026c792899e83f3057c0ac89c683070c04183830f03ca077c18280d706da15ac2b8830b079617a42f885ef030615bc34285d1067a07e44fc433d860a0c1c0d9830b0ade15c41bb82fb001226ac0fd85d283f30c04183830f03ca0c1406b836d036615ac2b8830b079617a42f885ef030615bc34283770ba20bec0fc85d313560cf479289a5069a27ec04d8a0c867b0e1c19e84448ba7057c0ac815b02ba247443c88d71152248448f884112221b6c10882730a3a0acc20782d50ba621cc29c853f12360e1c48c40d7861e0c0418381e50bd2035c2bd49098b8206e20c1c30b0ade15c40c1890906de0ce42bd49b18b3e1932484c13b0eb70bec2b286d48ccb458c14a4183860e0c040ef81e5061615bc0ac815b0ad60bec0c18173047a199423e875b09fe418c888475b82b2056c18082fb13b1199611e83050602277c4d8857b0eb61104332890893bf15bc1828e630c96197c34149b18ade15940ac815b060215c42b582fb052e475407f850a83070c1418381b3030615ea1b6c56b0ae20c2c18783cb06020c1c0f2839506da00042f485650ae200144d883f91e4a3bea4ecc29701fe3bea4e2c9f30136280a489c1ef02f10db6183830103be0db411e8ebe86db0db40af815b02ba3afc05b8e69088e3e7c016436d800606f40008a2114361de46e887070aea3db44e8430f861606f41ca856f02be056c2b882fb02ba244c0ed912113e2276451f800103f227b450a84ff138a3afc05b80051d6e39a4223802d0af60d041b6857d061e1de47508dd113be28ac51781111459277e2e08577036e46840fb89d0938b0c2c890850109fe000417d830105360c1418389c513d2025c4ff49c594960c140ac8301060e0bec4e289e713de277c4f081ef051a04c447349ed8616284c86e89ed142626c486ec07d02b2056c18082fb220d28fe489815902b60c0417d8a15147e437403e8a13220f418c14a4a1380fa15bc2b28159060215c417d8a12a1bb076c18591210a023bee4f58a4b812e280a51fc3951226076c185912113e227640ad815d016e137c22383870af63b040de800d0afe288451f85bb062a45ec3bc8dd120fe07d486e4a15861627e64d889ed8ade056c2b5815d1d7e02dc11e847a93b3244c18581db224227c44ec49b193da27aa4d5c9ab13620d2452549ed93da02644fc49ed813a02544f649f18ade15940ac83010ae20bec1c485cd24c527662b282fb0af6161436a49c791d2271c42980551071271e0af81591df5244e489839506020c1c0f083b90bde2852489c30b037a0e542b8856b06f20f242f4891300160de42b285710af60fc4760910724ca276404e89f1021a271a932c4450882135c2238a278b7e379a4ecca27021a276226fc56f0aca0564180857105f601f426f8294a4c701f4509c4df0535244e2b5857106160de41e583c903b60e5448949c9869238aa489c3790aca057c0ac8571060e0bec0fd891300de00241f8491386f206f418283071392498c0d689129393284c08689c8922715942b8837907ee0c1c17d81fb060a0c0493289a1143227341ee81f7031e244a932c5c7021a266c4e58f7783e23ddc6e55263837a15942b882fb000a00040fc83f324c349844ea810d14454986182815906020c1c17d815d214228644e689f10b7e0f740fb8ded1106031c47550a1821a272c751c1f107aa285a50ac1bd0aca05642b882fb02ba289450a89f7000600140008a1f149207e44eb83f303de0f7c44180bf11d5285650a90a100163a8a888c29500f93a8e4d6830b0ade15c41b78a4906923a8c0c5819521de2932850c9ad142a0c1418381ad143e44441a0834d069229348508a48a4bf11bc23a8572a4bb0a0c86bc21b036508be86b86828347068c117802ca4b70d1c75752598736379a850c57f0b59420e0b990a102e9242634190831211425e1ef8606a0131b0486f8fc70d89205626484cf08811ed60b686528ebf130c29485728eb7192c1214757863611f2272c37b0a221eec3da84e48dd715e42f94637902a1d7c14744298852138a2fec1a302e1145610d9008845f08740b8420b857e04b20bdc191068e3ccc84b83291d5a1dfc3c48dd50a2a381c3e08e2702ce165c0bd8179055609a425c8637014e08bc3ad86eb08ae17f42188f04839f082c3ab81f1039d495e0c9834b20a93e5e13a8f96a4ab07c40bc5191a32206da929c6f31d42006c18980d324a3111c05d524f8afe15ea718c18f1c611d4e3a98178a47b25cc91e524d8bde3e12848c57b0b024242925c7e71e9949261e8900ca48f154c0a440ad8dde063c056801a9de33bc422052458ca6192c268827f0d05490e022841700c241c2920c5f70be648fe1628eea922f15e448b523d89863d9291dc51f098615042b94ef19de2)) (q (ReplayFast.packedGroup 6 0x163408c828b005e1c2406c849106a1065e256856d091e1c5c0078197129e213c36d8091012600bc3fc853d0a76238c032894c832f003c256856d02aa14d440587eb0aba00bc39180930f6e065c423480b81a61b6c4a1895101ea133405c810513c51c5e25681550e2e14d4405855d0db60bbc4a180f50e1d202e3918e9b0f6e036c136892a8e2f12b42b08155128224dc4a3894f04da1b6c38780db01d603bc3898e9b11be1ba440e814b129a0134032884d0e2b084403f448f895a055436c82731092036c38a871110161ef429a8947129e1634145848f0e2d212636c866f090612b42b0856d001e1c2401787f90fd614f429d88e3109e253403280908e13055400780931096212442785130a6a214436c87bb1c8e1c24054892d00262112384c709018e045c075814911bd21464a5801310a1213e4a38013109921264278949081e2122427c0130816213a425c9450026212a4e6c2ff0606090a4e5c27d01c1271e234899c82633e340988e4a87cf150c28f845b07ce15c43498f94938b040415c8296938716f470749bd956e08b453549b986c20c6a4dbc441214a11124d9c467133926be18d83bd107526b68eb8dc923b216e469449ab9c4a05e24d4c2b5061126960c990f0806300c492f475f80621d7a4d0c0312479267e0188f64933b00c477849178062245a4cdc031247526660188f9692cb00c4841493f806248421e3c031078d248601891d2923700c48de43e780620f9a479c031127d0ede01883b691c300c4722446d806211b2452c03121ed228601890f8912300c4839481b8062206a3fbc0310fed21fe0188fda90d700c47d9483b80623df241bc0311f8520c60188fa2905300c47b046e180623b8a349c03111e515ce0188e928ae300c42b9430980620c222b5c0310ade15ac0ae456f86a60ea418d456ba4760e4a2b2c3b1063d137e10f90c487e700fc8a1429982e205cc18d831d0bde16b42d8857d099a191c13f868083f3074c1118170830b15d46f2415f8b9243b20aec57f1c7900c614c891b00620fcc4f5415b89423f7a0acc5b70aed035e2da91e0817f3acc87f407d8762172c2f940378c461a4a01ac79b1ff100c60188565138900c60ad856b0ae200c41e58a3102be035c0214031946201f401884df00fa00c48bf8184806300c40af815b03f2012c4de403193e607e401a8037017e00c201bc39b147100d601a856e8063056c0ae886b02be057443f8031105100d60af815902b600d44528031107500d60af815902b600dc01a88308adf057c0ac815b11c222840198836861f0714370914c86030e6c73c42fb9c2a3db214cc09513e501f618082fb052e28c45218a210b8a0a644e2807d09ae056c0ae8565061e28e44de80b707360c162238de6853328c414c8a41060215bc182856b048612044f58453112227142b2830f14720e6c4de4299853227cc0ad815d012a27ac23580b691871d443f181b90bbe1a24898456582b2056c2b281009123056c0ae8965118602a444849118a020402475c7371b9522d62da8e1a830b061450148098b722022441c1f7208d21d6703902890e7063c0b3483f922220fc00988749087071c800478180e60714421475b90e638ca34fc1c51b95199e0e290668acb14042828298861f057c0ad907b061e011226fc30105f613fc03e875b05290fce0ad815d08d202da1f8c3b106350db60c9883c860f135c080429b86ae0c7214cc29902b2056c18082fb21310a662b2829883f3266434f88b50b0a0db4001815f02b60c042b8830705f624840ff81f9033e235c14d84df1cc6079430d80450b56448c3338e89088107e618382fb0aca15c44cc83f1124207fc34f8003037a15bc1ba878103f20fcc441831b072a04344d688eb14911e062b7836d0d3e000c2b8899906ea15941f8892102be056c4eb899b13b62e1c4ea899d0f020d2c0ed8e2b10b222e401989b287e70c1c17d8999124207fc34f80031342288c1f98a28933b15c4183861d0ade0dd42b283f113ae266c4ed89dd13aa0d2c81a499980161a7a490c0070d3d22d634f80071169247e0fa90469107220c4d58a44916b1a7c00582fb060e07fc17d830504ba0db434f800311ae28d445a89d091d70fcc52648d7833e16040c448b5934a0fcc51e41b78b8e06da1f9c56f0aca15c4190834b07e60dd40fc48839356291c1a589a890e7371c7c3429b85361d6c46b469f8d3e0db40de8565060a057c0ad83010ae20c1c17d83f103f63b044ce81db10e6289450c89cd13721e040fb88b510aa00cc48f487386da26740ed85650ae21a7c1f88ec1060e0bec0fd81bd11d624842e3830705f607ec0af815b0f0221cc4e589b303e222d4019885490e70c1c17d81fb02be056c0ae8873036e22d444188550e9600cc6ea8dc5136e270c0bc9117133123ae2b2857107e205640ae88ea933b15942b8869f07e23b0418382fb03f606f40af815902b60c040ae81e5008a0e5448f892111d7292450f89d707be07dc44188eb017e27da490d0a1021a275248fc30705f607ec2b2857107e24984512429b8aca0c042b582fb053524761438e54923728ec04e89f291af1594180856b05f60a5c283807c8eb705640ad830105f6418c84c429b8536143403e469f8aca0bec369869f0eb5137e2bd856502b2056c180856b060e17240f284df2076142234fc5830af6) (ReplayFast.packedGroup 6 0x24ac16388b301b200a442280650ae2096c08d8119006624bc077853305fe154c46e82cf027e1cac374871500e903be0778570823715c4057c0af01df154c46e805180a215cc49840af8e321c9449588b304b614cc03cc13d00ef154c46e406585820b14014884501b20b1c45982bb12560a8417f82f50ac212b426884c509a609c449d893510fa09cc03b804d00ca3af406d802f00661c4c49786e90e2a24e42f5861f06ca0f3a03bc06d022e1c743888773029a2372036c0eb015d019616082c509a621f4268893b04e61b642628935058e22cc13884ad0ac2054c15d892b05420bfc17a804d00ca01dc03c806d012703bc08b406d8e3a1c84723871105e61eec3b982cd0a762374493806d12610196269887d0022242c138811b0e3e1ba4766893900c716948624029858e0b1416088b302a60aec49582a105fe0bd4014887d03d2158425684d1098a09c449d89350db209cc202800f01260244017811b0e3a1c8439187110ee623740318065124e24c416682070a760bcc49c855d04060ffc485892f0b4a17ac7d2440584e61c3c077c0eb01de052446e425b81de03d446e8547126d07a617f81e90126000477641e9804203642b8853305820b14014887d058e22cc15d892b05fa0a8417f82f50122001c02f80090092096c46e8e89125203bc16780a903d104f6167813e80530bf40148e5281b30bd42af80678d761b4a013c0d9058a0b0408a802712620aec49582cf058e22cc077815305421c9c7238119022e153c09e892d04e215c42968529125e24cc0198067108909c626584d3015104f606c82c505820b1c45986ed022a1b640a982ff097a1574203840b00ea24ba06cc2c5058204540138931057624ac16782c7116603bc17f850f0ab214642898933126e150c4cd8571126a133c265887d125a031c139813d0e521c4406c800f002621140308090822b0b1416082c711660bd42b181150a26054649b814b8d2e1b4a08ac3fd058a0aec160892b058e22cc07786d902a60bf415081150e4e1c94723876f022e12cc26080a1029624d208ac3fd0ad224ac16780ef0db2054c09f81151c8e1eec25e84b3125a24d4370842112620144422411592560b3c077813d05424182013c2c505760b0449582cf058e22cc07786d902a60a8417f8027126a045413887191c8e1c9409f804d00a22114048800f02a224cc25c87c50f7621f420080291259045616082c5004e24d416388b30a320454261893284e30b041628027126a0aec49582c7116603bc17e82a1022e02841388ed7015109c616082c5004e24d40a8c54b0ebd052e76b887c80eb24e42f5861a804f0b1415d82c112560b3c16388b301de1b640a982fd05420bfc25980270e4e1c943768e470296046440e876f005e24b4202840307fe211449c892f012601d42f5852d1d8d052e17f82a105fa0b0416282c711660aec49580ef059e009c39487af09660bd428c8513126624dc08a8561099e132c43e892d018e0c8c24986550d2e1b4208ac2c505820b1c4598513126e143c070c5450ae1009e25986d902a604fc09e804d00a2031c422887d011e0244013802f001e00a4485892d0b26100419183510f161e3c72387bf022a14640508f91126503463218680815f03bc07a88dd126e151c0a5406785421c9c7238119005e1bb439282c5058202bc22380a901420bf417f806701c901d629685eb1f4a09441e740678ada135426984c9012624ec4968935004e1b64485881d04e224c47a380670406249a027c92b059e03bc0a882fd05420bfc09e813f009a039407084bb1dae15b425684d3127624d449686d901a224a40278845004e023c485802f04e2164c08c871d0e421c8c37382f3103a19cc10189310caa42cc493404f8db224ac16780ef02a20a84027840d124e1eec723811900ea1dc413887e11215220620387bb1c8e04640178033011e2112054c0a910fa02ac49940a9815e02a444048d982a21014028853f0281235614284d51ca121ee0128e5290ef149c20c857090e310741f940c9843e17bc0f290bf03c5031606480c510f6034443b40c5818a031c48a40c991b221c406488d493e719847e84715881e1c524f8c9f313e234640e68b0293e7332457b81cb195527c60e381c51639036606380d88aab194c2aa49ef893e11124f6c685035e06cc10d8e3493d72d840fa8cd293d307dc0f88b6a93cf0ad416c8308826718ac09949e38c5613746fd47d9813e31c22eec60b0b6a26d42ee87d50fb1278684280b693bf059c189822924a1277680686b10d260fc24edc45b0ae127662bc8f7a93af072c3d589d58d1606e23d6c1950f5a3d5a199c33313a3104c1ba49518c523acc5a8417d82fa371c0db494f882615c24a6c2531571252e2c88ab29293451c0c7819519c5251e53580991561251655583471559250e25484409283238c5558aad068e2aca471d0c311bf0d2c1a68d3283f70c0c17b81fa90a3071c50b484f80620c72426c3c5063d212e7a98cba90933b2408b484788923592276c4ed0721202e5ec822d1ad11fae0e28b128e2f3e2467047099a760e6c6aa453d9936071c63344e589ca07340e28c6489cb2bcc0e38aee891f14dc1ff84e4840f081c8814197895a15842b681550906065c05480ab126e24ac499892d127214d407a84cd0db615743de893b0e463a6c373878d04e6)))) (q (q (q (ReplayFast.packedGroup 6 0xb0416282bb1256009c0098075009622cc02789330a320ff42b4807700da045c38e871f0dce1ea43cf8079127201ec4988411125e00cc18683a708aa11641d185d10c5e136c35f8697126d01ee013856305820b1417a853b0a6e14fc49a893711ba1a5c4f990a90da224ec494865504d20a2a03cc2a1058e0b1416088b3002624cc28c82bb004e01d417a892b00ee01b408b871f0f3e1c743d4804b009e105420d8931125e14dc019830d126e0e9c22c86970ba218bc724407785ea0a8416382c1058a0aec4958027002601d402585631166013403b8065126101de2088415125e24e4019905d1db9012e459804f126614642b183fd02a6012c49c86db00f1012e03888b3126614641fe841f083624b4497804b061a00cc3fc8319138101d617e88b30ada014605080e50151013e49984b9095e24ec4f989348027009c16382c5058222cc0a982bb12560bf4150804f1272107c211841b125a211449780130ab612f425884bf127624d443e864304f2099c7c8892912160284165820d04ca3982009c2c7058a0b044598027009e24e420d892f0a3610544988423108a158c1fe815305420bd400980a11dba1c7c39186e900a21574032c53702a1014616382c5058222cc013804f1272106c4978423108a00cc20f892d07fa1b64178893b0102190c13380151215004e16382c5058222cc013804f1272106c497851b0846211401984151262107c496856d07fa15a415d892b05fa0a8417a801300a21e8c032879106160d3c3ac8323126e24d421e875680cb0bd415082c1058a0aec49582c71166009c1fe804f1272108c422841b125e00cc28d82fd0ada107c496801300a21054498856902a63cd423e864312761b642ae881d0a6e24d421e893680a31c8c386811900f60134036404f804e15b41fe82c7058a0b044598153057624ac17e86db009e24dc2898065083a10642088845125a24c429b8051126a207425883230e461ef43db878d0142004c1a783510616163479a86431275004e007801301d221f2028c2c50582013c49b802700ca10444988537083224b415d892b058e22cc07a85130db615b42b183fd0ad2054c17a80750f6e028403b893b097a1dbc3d986d30d0e1ad402884e280ef0bd44f94075858a0b040278937004e019420889310a6e106449682c71166144c36d83fd02a60bd472387bb097a27cc49d4065858a0aec160892b058e22cc027893701ea144c01383fd05420bd449780650a6a14dc29c89351262237420b8413108a24b401982110232417c38f804d0dd23bbc040801310f9019616282c1125e0aec49582c71166013c49b80f50a261b6c013856d07fa054c17e82a100ca24ec08a88dd00ea024c422803300ee046473d893481270bd416082c5057624ac16388b3004e158c36d804f126e03d40a98421082e24b449884bd22aa123a03bc6db02a600cc08c905f1c8e01343dd913b098221f203ac51302a602843db8e470f7612f4260892d1d3a21f2032c2c505820aec49582c71166013c49b85130db6009c2b683fd0ad2054c17e82f50c8627cc342893500ca02843db8e470f7612c44968361088a11ea032c56d0ad2111423f4051884e11fa027c697004e0bd42b186d280531a647654027858a0b0416388b3004e144c49b82f50a8a052a013c2f5004e013c16282c1005224b403289390816009c16388b305760a8417f82f500a2131c26a893510fa052c0cb4051858a0b0403a8933095a01dc014892d00ca24e4205802700a20b1c459815305ea24ec2c680930ede1ecc05789350da60b1c16282c111660aec49586870d2e24dc07a8428815f0b1c16282c11166132405480b917b1024e16282c1004e0b1c15d82f50da61a5c49b853911ba04140a44075804e0bd40a5807480f31574391809280ef009c17a915b0da501d616282c1005224b403289390816009c16388b305760a8417f82f50ebe24d4267819710f9019601382ff05ea1b4c35c861a80a30b0416282f50db61b6449c893b00a201942cc86790da2019e34a857a80cb0bfc30e405185ea013e0338570804f0b141608029125a0b1c45982bb12560a8417f855f0ac2096c013892f00a2013c36d89390aa615cc2a28931126e040c1bd8a0b24060e2a028c5610abe0b1416082fd096e12f425884bf126624ec49a887d0c860344342849f1ca23ad423d404f880e096c29981531102157402686ed00f1009e16082c5057624ac16388b304b614cc014892d02a60bfc01388450aa62374027805100ca1574205807480cb0b0416282bb12560b1c459825b0ac2157c49682ff0db61b6449c893b0bd615cc2a2854b0c3e24c408189350b320c8c19f8a0880a30b1416084b10a9624d2027c2a105fe1c8c3768119027a00bc026808e804f0b0416282bb12560b1c459825b005224b40a982fd081a0194013887d097e01dc2b085330abe0b3c028813f0e561c94374876f05e201fa013c2a1058e0b1416088b3057624ac12d8029125a02bc08b80a105fa0194206853305fe154c46e804f01b21cac01386e912761c5403f8939041a17ac8a8890a81b315842af8050815f15842af80ae80cb158400780131ca221f2014c2c7058a0b0445982bb12560bf415080d900522114032857104b6046c08b8119014200bc019892f01de003c07480a9062e3d1435e83ce81df0a8416082c50576) (ReplayFast.packedGroup 6 0x14842a08570852b44f436689a8815f1724057857a81fb47b430e40af8b921acc2fa864b0b3202bc352865f096902be359864b0b9217d42cc80af0cbe0a12057c0af0d66192c2e485f50b3239c420d80fd05f2187207ed1e3056a1acc32585c90bea166413f89a101fa0a52057d1e30d66192c15a827f015e08fa4e0c53b08021b5c02540af9ce21acc32585c90bea106c05781709343197c341856123c9266632f857a81fb03f405b44b5896a47ba25cc5170971265e1ef891e92770f7c7894939a40a39d409d49378b06128419f46ed8dda24d627b8570926716d486a493186d209448f381ab016200b2497c25904ae0c22496c9e1088104c60fb81309257173427f838a92530ec474283f091670ec480687691165249e2da85bd17c913361f483e30ae21334205491588364932482c5bd1dfe07d4925874a91bb16d4895860b1c6d22ce18f831b082600c2440c1f50a7d21f60de8eb0908b1b94420483b82fe007c873481d812e2fa240dc23d01791fe6404839f00e61e4c70282608feb133401347f1868e26d236fc1ef0dbe3db23f0c4fb21191f160d5836905311efe08e80428f7b14041c683e907c6110c22282bb098614ac2b847b7a4aa371c1d147b38afe0d5c2d484cd05351d16248825307491bbe20c824f89a20dba069c6ef1c0e378c00d80d313bd092e0c9834b091643f43a2877f049e092c3778e070f8200647a881670b2a082476682ab229d0bce1f483e300620bcc40d831e89bf1acc18d8e7109be17ca3d7c6b30be91ea658787a3813a2b923cfcadf0f23025c578478f95be0254572478d83ea210450e918e8f1738146f1803d062a04248994781838e06da3b9c19510151dbe2b0856720291d8604d8c748eb3131c254428589aa0a14341475794ea027454e472b831e0644552472983e21e02393cbd717ba11245e84725960a2c7c0e38af88bcb14b42f286c4894b158c2b684a48e471a6432547218b9a0e2a09ec13d0f291c7e1d485708e3b0d1c84f44938b9a40f487d8e190826124a0d6c6750af204ec2d7822303591c6627985630abe3c941c687158b960f3a389c76908da0f948064711847a38d4917925d0ca11c3e33682dd23991c3608e80b48def0c0c7bc857913b2088c2d746ed888a110c374c49d0dcf11842b846d18c4240c43f84525808a149402346bd863a10641e6466985ba19a47e846bb85ee0bf414b46959e520f7c6ed467384a63c32335c3d51bdd09c613889668c870f941c74385883620ea1bec34906fa0c9c1c2848309ae3f84189461f8a0203622f5c54d214516965ae83148b4713dc4f7458d8b86278a2aec19f245d056631181588ab7138470045598a821432170c39902190b5e16b82e101fd0b964f382e501fd155e2c2819b04ae0622108c5b9042114fe1ef88b48a6b06940b8453384ba0bd4121451b8a1e36e43138db68a1f18ac3148dbe8a17027460a4509813a02645d244ed813e025c04d8bac89c72fbc04a8bb489b716fc78584c58b7e42b2260c5bf214d12fe31390228547128475442638546098c3b0828e897b0c741e544b98d5e1bdc22b44b3856a2662258c543082215c2255c4d10d010f9e1ab857f09420cfc14d83e70889124e2e6846d062e13e41c8448f878a3ad222cc6210aed11561d081cb0bbd10a61eb83288817110c22084e7093215c2203c50107660ea41d7846908b615c415c84058a9a44ba15cc10702020ae486843378a02245c2028317066e10fa202c3a9075e0c7422d8571093a0fa419f43ff90820f7c83743fd874242d21fbc6210ce2404a1d3c1c5036d0e8e0f8902087030f742df839b07010dee14081b286a30d2c103434f87360cbe1ea8f32861b0d2c79d8f50860b0c2411b811f1cb10bce18d831d082200c2178c3a11e290bbe27f8e4085db3a940b342c7888a110426b84471bd10aee08090a302090a8608e880d0012428c080427984f215da145c3d71bb109e63a68ea104e70cac138c4831fce0c4a134c44109ae0c12133c2ff0606090212dc5b907324592108c399207108361ea83991e65081e1ea901f230107a62da9192832f458c8bf83d1072a3cca0a9c39522fd05463a68ea1065241b4188414b83ea374a072c6f11baa0d2c07283288293111c4cb413f810e011209ecdd519ed046e2348904823311a47d84115872a4112077c34701de3bf207ac46b1f6103be755832a81d3132405b40e580a6006206dc11d2485036622289a1088503461cf811081730ba492340af8446168c30e40a98b9a13b2049c42100420242040c4c5065e274203dce8b04260bd40ff40798a860fda03bc4c50ae101d63158c7c80db15d46f640658c4a2ada031c2ed05de0bc4028c4ab01b5013e23584408097054c28e90190bd900ce1118062804f0d9418e4013858a0b0416382fd1166009c2b6801300a20b14160802700662114210892d002624cc20e892f061a108c49c86db082e0bd415082bb12560b1c459804f0a32158c1fe856902a6012c2ae87bd0e461ea408b87b708aa03ac49b84270a12142c34c838e80970b1416080270066211420b89310ac60bd403240338026009c16082c5058e22cc15d892b05420bd403a804b0aae01dc49684190826107c4978931127200cc76e853b0a6e084438f8935126e1ba434b89f31d9a19ac49d804d125209a403682cb0fe901de17a82a1058e)) (q (ReplayFast.packedGroup 6 0x33ec1468c6c8cbb094c7c687410cb91dce3b989bc919702645ed48c99c5e183a463cc29013631ca460c1930b2922fe54f8a5d03de2a6245ecab11177027453c48b9980a026c62a48b18a6a0c22457cd03153e416466648ad8332066c18448ab8332066c49f871384720c2223fc3b112521ac418f8e810e2611fa36dd1c3205e481236cc3bd008d1b5e36d86d70db2265235ac6b50c9922a62448802913f16fc834489d8c42146a2f6c3991bea17b244dc09d15c122660c88f0c912f16ec0e38f4e912b1f04703834d032a240c87848938c4e170c3e9488f89e6139c4ed8440911b06440f7873c9117170439e48898d1e3ce47b540c38186006a3b6c0b3219d0b46572809b15e10aae04e8ae684db120c85742098c4617143e44019869a065439e87d31e0a1bd439c8e270fa2006400d8dcb1e4e1654104826d0556073c168876c85db094c17648878b7237741cc8ece90ff111443bc57d021d21b62dd8f0490d30f7c791859890cf3d54158885f8906135c6f5485d8a0a041a42dc3491e5d1c563be88fc8993132425a467b8a4e3a0c18b87150725155e20e84b4807f00fc59642199746366c1eb8daa834315e40d0867b0b5642f42ab8219213921661ee81f51c59214e0e58682909311e405d45f58d7217d241fd13f07220ed42b8483992e6132c41ac3ed0ae120ce22e8499087d20c61468904905f064c92a46c180261b02243c48700b512362468664905b18943158d7690570ecc8bf478d838e1e32413c3dd0f1920960fb8884904337442cc4817a296272c1188e5306391ee62d792090b510e1e1c381f524651dbe49680bc85c7139c2b8410f8cea19b4171810e8ecf07dc77b46d58cea15f409a85af083e0dba356c46906391a3e0ca816685cb0be417246838b764642335c4711ebd19963108ec284df18bc13746498b7e19aa299c2750a65136e1ee84da85070a0c4f641338b8604ca30ec8df128909ae135817481730acc05c45fb8b76463222ac5bb08a917b62dc89708bd318ac347459f8b02448a2cec76f0961143e312850e8b33170477f44b18a4212c22c8c4cb10ed15ce2a991e88a7717046f0451d8cea192c16091c289b3152c3364033a0ea0f140ed817f03ce00cc736826a897b21147f8426b82e20c7c18d8649006617ea115c309114a14d2101c1c70e6e1d440b28169037241fc135820304560b343b344bb8732071c6f38ddd09b21de43be8dd10faa1ce40dc907f0bbe05940b482cd04060aa4357826b1fe51296252899a895f108404644ad839a372a24dc09b1859113690585a8881b026c59b4403838a07345b4412985fe04a2074c4c301d10fce0e38706870f2d6c0f88b6485ab02744f542958b7e17a2142c49b0ae109be393844d08a634da131cd4b1db632da11fc4710021083e359864c83bf071c1cc8ea282af06440a04155831e05060e287b682173ce40b240c7971e2e141cd8ada818b0b2c13140b98eaa147442440b787760c6a057cd01013e3172031c8310889014e27e8570802302bc00891e3057a1acc325827f043e0c242e4857b0b3218742b680518d961a0a00bc34907fd004635991e30b92192c13f8011240a15ec2c085f3134219f403180550d4a3bcc17c80af057a005c43f8051078e3b9c2ce924f00a602dc25d823d03bd02de037802d001902ae2a591b6811f152c8f240638d66004490280630ac61a848f240638d66192c2e485f3002219f490289a10ae2151435985c90be6192c008867d240a26848f1827f015e15c42bd859d052a1b340ea84bd0d6617242f9864b002219f490289a1002e478c05782bd0cc9014620e821d07e600fc02840558a8a1a92029c5c90097167c2bd4017882215ca008c6b30b9217cc8f180af057a192c13f85d10c5e1a1c40b8683050a46bc922856d0ac212b443f823f016e0ee485791631ce601540088e6b005a20948f486d500de0be417181df018a08f400b883f166e07d45d48ae302162faa00bca7314a6042c53340119ce6062c0168011011e055400b80b900960504031853b08021ab4029886880c7231c063898c80a7055429d86ad11a6258428c80ab00a6018a0a0c8cb1326031e3dc88210bd9012e43388c91322263c4c5840d0dae012a05cc0171295023e0c5802d070e1034047886d1132226c44b88930db6012e29d804a811f10340ab808f113e22742578894811f00542c88ac9013e2a2a008ce7300220e1c444888f111622344438157104d015610e83f300a30004047401182aa39cc41580b9002225f442d897b12ee25fc4ae88f50db6147402840118a3202ac008885f1302260c4bc895f11f21b5c028c2d5018e2362008c6db0022214c42c883908060b5402a885d02aa14ec06381408023083c137801111d2103c028482b906a22fc45c88bd118222ec413c40f095f14ec2574825915622a441988ad115e22c429d840102ae1ab21c3c82d104a20ac41389c1105d08fe3598817248a478c325828504fe1a0c2e485f313521a941c380b7a3c602bc15e86b30c9609fc18e83cb03b6010405b823e93531acc32591e304fe205c3418561236d13b6276809b13512746569800715fd26a62848c7289db13b45f649998d960c22257c4af0d59205e359864b0b922662356c6d70a2e1ab21e5c5670ada0f2a3ddc21f0c391ab63dd88170d5926862af852123c921fe173887e896b) (ReplayFast.packedGroup 6 0x62c90a401b801e063c4c086ad08d20d0463e88930dea1ce400d921902cd2756379801a8c8b31cc233857b04a216cc542919d0c891e1e6378c5d07aa1e1c92a498198fa2a140c78c7911261ce48148bb28bc3170c2bb879b13aa39e21aac57b06ae17843088355067e0c623d9d1251da61ecc7d3455988ce3d5415889810ab128464e38a388ce731ec5088c4718e22c143148e630ce52eb683a8af0960b28446238c71160a398c50786728a7b325c29e911518cd2c165088c4703be31c47318c771366324c0c88b04942331ec0ef8c47141a28446394b0598c207c492a8dc70f0128466388a11160a283c6388e630b7e119c1288c77175a071c7bb8a84975b119c62f8ba988862e962208ba389ae120c3244b059cc616fc7828dd5160a070462f8fd517d52c166458c6515070f545c24a11938e398c0028a110c4220dc2338979977202545fb483792f220da508c5bf142207045828b1d15052b265648f5493ab071c4ea90008c8b063c39e81f118b9077e0ef8c7a8377170c0f883d5170a06ec34686071dea25b20ddc3d503e2170c32281ba970b07c444f4b6987322d525b0c191168e3c3244ccb47113231d25adc22924a5077e0ef8b5b18a92d76310862719412d6e5a3919d0af616cc7828dc51b8231725a3c25317d92cb61cd8fc0950f2d1c0008a869643122467b4a1194223192216cb071f19077e21681df18a92c7e7478c5683bf31b46388c471cc6077a589c5b918ed077e62e8c6f03be31da478c009168919ce63a8c7717da06442dc867289772d140008a84885b31c421684bb162632144788c9e840716e410148f1889218944788e6319392c4e25d842d18e231b47318b13089231e2589c5bf0c521f246f18ddd18ed12ee63d842d18e212ec6364a11a38e2fd225dce6318ee12ec507c62118f112ee2df912b0aee378c3cd88fd18e510b63438c710c5e15ec73185b316262c7c5078a1118a231a462c8c85193a071c25d83990e0e38442168e38963f18a462e81c118ed2c4e638800516252c760c78f0c962731b47318c7718aa311c6398c5d150a063c92a8b079c4e1c52582cc5304a62faa581c23d1c6a11e47704afba2ea3ca257cc7d30f92405c39c87c1088e45740b344d98fa6405c39c844704f7059c11491c2805708f40d8802b109109de08886a9072a3f920d6c23d08f2470c38840678afa19d476581ad0b5e0bdc13b827b09b2443c03386d295ef12241a58f6b21263f5a579c3df03ee26aa577c2fd1cb12b9e2c2857b138e067c0d08173218226cc121469d8a8a1a748054ae39d2e442a570c87f0d3a3b2a36ac003033e26cc36a4ac98942127424b8467130225e42b84a9d87c23c5c82c46318c62165a54ac23121952a2e1a688c094cf33dc1ea8f10949f07dc29f4a4189062902526c4e91f8d292e1a3821094930d040fa88c8903f0f7440f4a4783ee446a134c5b9073209a2522c5b90f9d0d8e1b38362948716ec7b94a41888e496a51fc4831ea927d64fa8c4c947b02545d74a3b87aa07c44fb4a39975e02545f34a35872244fc8da401380264392518c43d21b1053e0a783df07ba3642517c3d71c5901de2a08076945b02645ef4a2b87aa41224e2c9c5020d28a617c82ff052d289615a82969447357c510c09d1859287e62e8a1d8136304a50dcc7b013630c23f5c1c70fd528662458c12942f31c450ac09b184d284e6398a0d813a2fb2505c4dd09c231ca501cc5d012e2f224ffc09717c127ee63e89f9813630ca4fbc34b0f0e41624bfcd051ae60a3463b454f8a9e479240ac1c50dbd038e40a80e28b1f163c4bf49f38bf6384c7ab49ed8b9617e24f5ca9d1592064454a440b881613cc22149e7883e0fc2144c5cb00fa1ac414485f693c7108418d48358b964902162c3e510690a26162828893c30fc430c47bd8a021ef41c646ed89ce3dba374c46105c615c44b88444867f118437480630dda26dc19f435588b60d5418c49df931e110418d835313b211124edc52713b5268632889a10c95230630588c093b3116c17149cb8c1607c442942c188121b14160817493832e7c3548b9a935333f4637828d1a9d268616086c4933f27344cdc2bd03c92656233843e899b160c26690b88feb1fd44a7499382ea43348ca4991843e16c2373c4c30dcd263e24e84970e3e263c1a9831a931f127424b871f0dd20c7a4c6c98d16420714665498d839623d457d498b843639da370c6e121f51ef61f587bc93073b64291864a930346c429182b092ff369c6d086a91b450f0e1e1857092fb0bdc0ff43c388c20f0a4bdc1c70dbd230682c87dd118125e61a9831c894702ac7ce428589460a124a7c57f06ae11321b1c3630ae124ae38f84611256253c18d492186ae3ed238fc3af0e3d12d61da85cb12420e3a1dac5cb076a0eac25a899e92ef15fc7314973894202aa4b8c5410a920e2a4a5c3bb129525861a0907487df0fbc08b495f872a04ca4aec4670021252e1b1831a928b114c3b5493f888e267209ec13d1ff11c563ce871484d3128413486c68e5b3ca4167c3df203d0a962e381ef02fa3e1c3ad8f2b054a1d0c167879b12da14e4396492d8a02245a1acc3590361241655d85b71569240e04e8bf891f3026c61448c98742232247ac1cd038e2c1a474c5b70b7634b246fd04106212366354845485c713cc17148d3876a0eac2b847419a82))) (q (q (ReplayFast.packedGroup 6 0x23c44c0862f18da113c50748f18b8e22344788c6e8c7f2e94641401998ea006462e85c71201006600c84018b0631ba00ccc7518ba006462a858718dd0bae57c8c8c803300644c085c70af207c4200844f0c7e06f425d83dd05d618243d78c768c7f003c0f8882f153a1cec2238e07002218fa00cc1910b8e22343e485770e62381c6f1879b1c1a23f45348a09140e00645434a698b8e2234478468f938e29a44ce8819088e1a3c0008b2523362d2a534c9c7151a2a3c534822d127e1b425d2c9c7176e02545f948ed873e39e2451c3470aee23b43a684470882120c7c9453d8b8e14f2031c5710a96018a379c01b114615f463d857d0afe31bc6388b130b7e1bca544c3d515112e8e0fb8f4c9147006c451857d18f52d367aa8ba30561283e63c895d18ed228e638801b0afe31bc4518b4c815b0d248a080ad0efd228e50788a316bb3b645d1804e969b31c400d857f18de2d262df853c89c731fc4e384e296632c8463d4b138c6a31ca582c1f10912299a36dc6290db5195e32b8a668e5f0e6c0e28ea285a70b4c3974a89830a111c5d44a73838a1c1a502c34901c528061a5918a80eb01d463946f39e0a37541ea8cf711fe12245f840c38de61d341a5819501863daa4c1c47903620c7c1a09036803728346398a890035208e1ea8822898f12a4263864a9303283c63d46db8aee1d3459046358c5231ea00dca0d18e6006c63643778c46281200dc6350db6006c6388c9106ee31d4480c34707aa038a34bc69719310df648088ec86ef0ddc637401b8db618d400d898118f219d4451846b1db2013c4c1849f0a19006e00d8c711402324463e837d168a28161eb8b4912750df662e804d07aa1f2478291311bc612ec6ea879b06f91b6e31a8c6d00361b6c500815f18ea31c463b83991e660f546384a01801631ba36dcc4718e2398c3438c7718ba1b6c5028a01040631e2508c3d519ee25d6721896c921f170c78287e703ea242e1ee86068fdb0f544b646978aee1d34647834711da10a422387ed0882120c7b5468f80022d32318c1950e6e1f6c318868e8c6b31b431a8697003631ec6388c9118fa31bc4ba874d0006001c48584911f062a12485ca7316621c8e1eb91408d2f311c6368c711cc6006c62e8c770732071c0868007168918d6005801a8b1b0f542c6453d87aa376200dc01b18a913962348ba51c81038e1948ead0f06111c3cb8fca8037283400d407788da192a00dcc7309ca01dc071801b0a7a18d434b8c4718de003c6388c91160a31e463b89810f92381c4498e410976135c70e469798e232446238c7518de31e454289811e0a1f246ea8e071ed6224c24190328c6b13940718c710c6a398c6378b131146003c2348e410882135c2418deb097518d627280771cc631c46238c7518de06445428a1118ed14f64d980e289eb20cc33b872289cb31cc00d84e509d3128436384410a8a402a272cc4718e2398c58980e30036398c03b8ac90942001463a8191035e31c4363811b0882135c27a84e9048a116c2b8800906a61a5c49b83d12176105c292853d03c613946fd890f0c6a242a582c94b133a118422d8571152315144f74a11869625e2227c5bf089d25e61ea9095136901de50680768c7f31dc89c8a848bcb1b948b445af9d961fec23c851d0bca4812291c62b0c4a3282191c3d5017d05263128ffe80ef038c00d807718e5019e002835700cd01de31f832318e2271c648807712f226043e48e070f8e2ecc11690290316063c542836904a205242d7407788ce3ed490283611eaa110c29180768fdb2d3c0008a908c7f2844626432398e2398c19187ed0c7e2a264e388a3976621e604a8bec8c7f2c4c6308c950c7e321a3f6cb13000a0f9c5448c61192a063c0e381f11f150c8e7318b13189a311462783e703e2312c3b283d50e961e5479e8e11072a228c18d91190fd9038e50680e284d313742bb8ea10f4e3cbc6fd83232035038e1348c6c81ab03540718878936f31e44c0c62318f91a761a480ac82170644085426984d2006c623869d130231c44db8a39947214dc6374a398322317c085c34707aa0ca40bd810a936f326463181bb191126061bb8c728d3b006c134869d18e2317463781bb18f91a769278c7309421b1c34e8440821f128408786c686ef12842228441136e402c49b90070ac600141bb495f88620c4a134ca0d04d1221e3128c788db7071c36d476583e20f540ef453787aa07c40bd916e889f071c200cb891b8e3842134c26918e5080e1cc82031d421e6c6ee83110eca39e42278451080214dc5e142699cc6311c134888718ed22661ea900e910f31c4636839918ba071c7518c6e84d3006c4438c6d04d231c2339c1c703de19cc2fd48879cc631da37ac5af083e186a36dc3990b721b6c22388871d4e1a9c114910e8ce7384c6e546459d9611ac76c8699240918fe0f883d50f021d2c0efc7e71cf9006e62a8c7b0ce6077c6388c4700361bd4648863f0c523c146e28f5b0322377c5f6463f98e2240c31f8a85168e191237acc711206142423c895f063d18fe4af8eb48037311c33981df003618fc37a8c70912731d463c914517651bd66488b5d113119165ae8c7d0b862c7231fcc730ce6077c6238559003719146398c71003618fc1b48a848c7f31f42e1919d0f9e1f5c44987390d5a2604128844718f22ecc11690290c7e) (ReplayFast.packedGroup 6 0x1d2c3ca80fb1c651b8e0fb83d71e111b5e2dc8b688d2715f488246679aa6461467f463987be07dc0ef461783de1d0c3a88b128a9f188444a40fb81f625b2285c625162912e60fb85bf1ee112de0bb818f13d50fae2c18e6287d3188440f43e59c9a4072157c3810b7e1b8a155c5c7038a3dca035c8f300d5092e04d8bfa82830d9487d406b828201ac65d4141828201ac125916322fe14144488d01055e34dc35883b3131a1edc0c782aa855f14148b1917f11220fac6a2839507a2403c155c0011561092e4798a8d00d631ca0a0c8f302822a340358b7304960aac8bf83b31a6d0aae2e686931901092e68081ef0d0e31cc8bf9189072a357c2dd81c70bf61d443a48ea11c0e1f7c18a831102d2177c05384b7055e18e425c414180d605048bf850522c6224468083d1185223c45b98b0f03de092c6a28ba51ac612441298f06849700140aa8ab082832a340358729028231cc5a28af109fe0714521844482832d1457884e30b9a31bc9278c7480d73d24035877b22fe0ecc8b183d1231217340a0824b055633ec6118d3b03e245e458f8d391d9634fa155d17f072a458c1e8900f000222ea125d17f07660e548b183d1231205dc125850b18460e1c69d90ff1e4217ea125caf9119e027461685bb038e3dcc21b84310ee9089e6a48aad038e228a0a0c06b0ef6458c282824d07d20a845d640df83960e8a035cf4902ee050402682ab0ef6458c8bf850507da0f941ca83b1075e078c38f854f0f462eb40188001004e01ac0348061035e185c0808107044e0424143882901be02ec11482351f9a09fc36b8667049527c62dd87d284972c444dd8ae504962952333c1c50cce00f404e86fb1e5230b23d1c54f0ef645fc155814122c60fb438f83b103c60f941e8850502ee2eb40188001004e01ac0348061035e1cac30b8107044e20a406f80bb0452059c3998dd521fe304a2a7c77b22fe0aac0a083b1001227c42a7917f22c60fb438f83e500122eb40188027151d153e0a0800919f90aae0a087a322c645fc28283d1055600042a7850b16120554555454f872a403c5d78a55072a403c79981c515661c1c2a78064975f0e548078a9e975b026444dc09d17550aae3d1814122c60fac15581410f4600048b183eb113607144518aac9137458c1f5889a951f027488a8c348a9f17342a7857a9137027460b47a3951a226c0a08a8d0f461ca463681c50b9a00045478a8497531ce48b047a382822a340048c6e8e532a3462e41418f4602740a08af9166e138c6158ba5038a1ca46184ba58b9a3b2a394c489147905060a081770ef6458c8bf84110762078c12681fd000a023404e8b3715ca304c3948a7882831dec400917f072a173457c824d013a2cdc002814095f30274609477b951a28320a0c1ef028229542e0818f02f21cf43a184310ef5050627181c502821c1c0c7862915f22aca5b0c58323592d2e1a481508ad7189444543938ad60a6a054c5cd01520e3c1c984f9076d02a61f682c5076e02a2598c61107f11d4e0c787531b952c963128d3c825341c40948090963f18a48e34b13a05a17ec6b34af99d962ae2547c3491b96054439b4a8d91e6283a412c3df10492a1e04b8b2a94d3026c6114a43890628f61ef8f23074528e60e38a42946b026c53c4a0f813e23e2504c447088515ae179856a940f07bc2fd49f5832226062dd897a92e716d43e9488b83e2222a23fc8b308fd25c60f88f0e927f18a46a64901832220e62dd8f4a8227044c349d0fb076640f43498390822743ec70c903d022620e2478cd5d161e2dcc2718d009147063c3db48958b8207c47b844a3a15e128c24e849711a5224e04b809b1755221e24b915e8a9f173489f83930afa153c51a83cf0d4a157c8db4787893e3d1421f463589fe111422184c30b9a0ec44b8892a8ab3357c558818f12f5128e83b90af09fe1734363849d094614a44b986a48a13026c61244e3838a174a200c3d51e6d006e27182eb003631cc20086290d2d10062718c710de60bac2008c730ab20f541908575110e31d451c8c6d13061422200c4e300361e1c20086348f0f0bac00d8c870b06138c1758b128d2f31542c28c7a8b0f11e400844e398e246043a684e30b0e0bac00d8c7318aa31bc2c28b308b0f006c2c382eb163e138e2ac8c7109c6422c7138b8918b91a3e1cd8f14864716fc191455993ea0bae00d82eb0b0a315400c8559136e006c175858318de31c462384e3021623c22acc01b05d6161462a801b18e2138c1758559003232442c187c91c0e28e463689c70de626cc449455985d60064638801b1922160c2718c4b17ce1e1c62489c714790bae63d8c7100361bcc00c84e3188e260417589011922467c7828dd51b9e1e5c3e487c718da156444a868f138e24fc34b489586a231ba175c9011922467c1754697976a323411686d085d71f244518697140e0d340ca889505d5281e543890f18bd260600c8c7b233a31ec62384e3003231c46488b608f0f0f54821463f88d60042271c6f318e90066379801b18e2311c00c863f09c61e1c4c0858518a9260600c863f140e23c44c04a0798ba171c2bb879b0e9a1f243e3835118da23c434747878642064462e8c6d0f0e113c0a08341175a31da478c9b318d9138e638801b0de6311c00c84e318e2006c62386f3003218fc62e88f11203161c62a48f18802)) (q (ReplayFast.packedGroup 6 0x20dc32b806700d623e44858ab11a0235442f6c18f0bd9242e0048d4491f322ec0c7886b11f217b457c48f980ce232e04e889f80123092435c06b16d1214604e8a7c906f200469b4083823a020a40fc3d503e23c1a405caf91a011f2e27e814502011e065d6874597ae025461444359e0a37ec6ea843506591b8e293847c8d4b2c4c35246db9796025460d46a5987202545f14559837a1efa1cec55900d6006c1ce85b9938e224a2acc55900d629a400d4559873a16e4035801b0ab2026c32b866793d60d2453c46578002019a30bcb0d1d2a355a2fdc74d1d422a347c145ed87aa1f2c92a45eb8692063c71881790452494c3a145b980ce00242dc439d873a01ac47c801a8b7301ac284801a815702ac352455980d6285400d44d9800229ba1fac001153d0e7603582d3813e006a150c6291a1105f60008aae822b29943988a50818b04742818fdf20c617ac4064021a0ea0f14010804480cf04545b1806b00ce031408a8b7116ee113c5ba411580ce0314035883700360b4c1ce811507ea174c4fa87eb1abe05f42818fdf1a92127461682a1012a2f6a216cbc9012a304a08ac19107ea07bc2e385d30c2e27d439e81bd0fd61e6c04c843917b6045473c43f59a0a07dc1ee9178873b35544fa8cfe85a7019c062806b106e006c6a982d31aba3ec468184471ace07bc30b8bb91d42377469c846708d2202a0b3c09917b10316033806b106e006c0b38b75119e2dcc7d884471fbe140c5b18b870906064488a81f1037e03142508b6f21b626aa062c48313a6273c3438b7b011e2de431086650da203144b842ab8ffe1c341e2847282cf059c033806b106e006c155839d074b07dc816873f1e3616fc485439d9aba340c0f78fdf0906140c1ee839d02b6351c61583a519ee032c727439d9ad6023c6b48621238e30aa155c16705a606442df81f70e7a40b4155874285a7019c152c09d1855059e033806b106e006c5b88d530cce33fc0b3874309c635443a68b0d0a063f7c24182a51a86259c19589611a690a9624e8c270542089e04a8bd482cf354c0c8866719fe1d0c39d85d309c63a8470381bd161a02640b38bd5045241143ff8395078a111c18a8d3483830e642178e0082fb0f5c3438d5f1a0a3f7c0f785c70906200c6f58ded1e0e1e0c288870100ba032c1694067854a2edc03588370036019c19090db02fa2d8c5bb81f1038e21443a983950732297475a8b6c82fb1a1c0fb81c1044e0fd450381c710a21d2c0be8295073a3754710880300ba033c16943f59abe3f7c2418baf1005089e2df8d051a023f7c19f8483031e37b454f839507323ad467d41c1838215f40fb85bf03be1e547828439098907062df889f0bf62c146b84067854a2edc0338b6f16c62ddc0f881c70f021d247038dcb0293001452e4067976e16fc152806b106e006c0fb8067029207040ad842d1a0107066a490db19fa2144113839507323ad4699414983ee16fc0a481c107ea0a8c216c0050ab10fd61fa8a07038e1d243728e071b960014558871515550d7e2bf85ad10d60d7c55843f59abe35c461691c7012a18845ed80f51add07066808d051a120a8c67d842d182505266a48cfd1a9a2e94612406780d605240e080670c120fd46828767072a0e647d08cfa80cf019c1faca21140e28e43a882ab887216e2033c0671a0e189425c8005153d019e68283dd0b7e05dc09d813500ce0d040c58cfb0bda10e426c41c183ee352486d8cfd038e3ffc21c8294829307dc2df82ab0dc6195c30483f5000a07046b881491ae9070631481c11ee22ad232bc6e30afe195c3d986da8dc71d1430483f50db60d5c0d886e314590fd60fb85bf1a120f74302862907e91d162df86570db60d5c89281b103161b8c4bd8d708dc7070446546db8db635c469f82e1838e0b8236dc1c11441195e6828d090c521e8c40f818b224a33ea155cd4919fa07046a642a5976e01ac41b801b054a16fc4bb8b6f1dca2dec1558b730a063f7c241808f19ee195c5bc42ab8b7e1b6c5bd42a58b920aac5f28ecb0549195e3a68458854b16fc0fb86e3054a358c7ef848314cd0a960fb85bf07ae1a1c3a282a50cae2a0a371cd011a12140c7ef808f0dc6341a5f2cee5113e02742e386db1861227e2df86db1a110aae2e482ab1dca493c0fb83dd1a8a35342818fdf011e352c310889e855717247658be50132172492782aa978718248a442ab8b8e07bc49f8bc317a6374c15584d7050e20345854be58b92493c67e4bc3a1b624fc79b4bb99c2e1e025dbc06b106e006c5db85031fbe120c67f8b7103de2ee46a18b7121b62ebc1964bb992ee1b1c6aa8c271ab22e965d28f8e976f01ac5dacb691aa117ee0f78a390bf610dc7914baf8f063c6c1ef85c10c0d2e966e38a0696d302746134b1381322f52547c3dd1e792a362418fe7167d290e1a489eb87aa16fc07148919fd2259a41bc89108191f2e70f91408dc716fc37187ca8b731e6c26242c78b720b1a19fd01d15e61d0c241879b088a135c26242a38afe0f9c1ab883708ce116c3d9833f08363e8203cc4a10d8e0a8c220856d00f2401a478c6211a790b1e1cc8ded09060b1a448c06b142a224450e48a3812e2f4a448c3dd01f51e8e0fb85bf0e791dee3c18dd110811dd631486251ae91ca63128d4a838318a40e040fb83de03ec710805d01ee03e471640fb8b8e) (ReplayFast.packedGroup 6 0x43c1d28b3716da2dd459584a10882001422390b114b90e96250804f0a6e0e9451b45378a6e30aa3fac38516f62df45a985c30d1e2cdc3f7c62716090e1634785bf070a0f740fb87ef0e0a389c44141d583aa024a25cc68f000a12e45a98a5d16c646e444a44b98fea00143478b1317f630cc6178a790c4612e2589c6c709ae1a3c437c4c510de1e54065905295c30d7449b47f58d1e1fd44e7868f0b7e2b845bd8b53160b094c58e814895c31a3c3e987051c4e0f740fb88839c16032c02e47f5966e0e166198c3107ba220a0f6c3850f661fd40f6815c954335b43118d6894f7341c3118d0a94df33043118cc494d31f4c7868e2703223e1c65441ed882a07b2339ccc3157235c43398d088fdf0f743f78606904f071c413463b888e18ea260c1f509810a7e14f8c5a94cf316404d8c0e94a3026c617449b893631da51dc3dd165528de5dd809517f528ce5ed8095185928c64498bb2941b308c04d8c6c93db026c63d49e1985e02545ee49d794a22f424d1cd3f0c4e3502347c00b13461a3c674815b11711a3e4d184ad180a026c62a8fb101ea04640628447199a339c66d8aff0b8e188434749a39346128436384d7095a013c5ac8ceb19ce188c8c149d5938e12b2478c8f11a7d274e5968ad2939f273c31186211af1273e6ba86271aed26ae6b986231add20764d5881d174d26ae04a809b1761269e11e8b3508d619ac91549a396b233a4675854f199925be34087b892d703d466043558afe0d52495c45b12551ba622d86e88fbb170c3ee41218ace0482137c30b04dd12de0b084b6821f15f4087496395c2111236ac00b0da91fd62b687f4929f0ec441a428987620a2233dc4190cf50b9617b82e4923f1a1c8dd44f588ba13d23d9c57f0f6506b601581ac8a5b43144f042c18a5a0b0241fc5cb107d21e604b8878923b027c50648c38a3e28c2015c02b245d22761d889ec8f5f195444e476d8b921eba252c43d09490cde19b87bc857f0afc3b640c182c2030245ac5c313ad21ee2db88c289bf172426f438587ce15fc4d987b3093a0d5c1c28fa083db15fc3d9894f03da0c0c340435d86b60d7421f47dda37e0e547d0452b980602545df429f81363042090c121053d10fe2b884eb087e14ac15d472789d63f1a270c5c709c237ea38dc00b1945195e59b8095165518b661885ed812a2f7a2cacc33012a2f822a7c3dd123d12b660280951781080e2b18fd28247157c09184eb0575073e1a388b481ab064c4b540d3a4aa1f744da40c3846a21ea060c91d0182153c393806b0d0e12b406a82030b2a06442f6834b24ae18b4069835101861cdc3a187db0c623d5c0e740d39366355c83580d317a918b651d8d348bdb035448e854f00ce01ac2f580d30002025453545eb80022aaa2cac0d50cad14de04a8bd88407035448e80c10a9e01ac4b18191040633ec4d98d0720d6034c5e4420387ea019a06ac4ad123a0304190854f0e4e080c033806b0d0e05dc185896f0bda06441a39055000206bc1b8853701aa41341a880c30c621cdc3a187db039f18b40b2902d0b2a070c0e740d581aa07c42f540d581aa2f5229bc537155d17b644f85ed1aa512b648e80c10a9e019c035871b095a268c8b8873701360254061801b00022aac08c8a6a93471c6c32bc91d0a9e080c0358d39012a034c5ec44ad8e362474060854f12c6064467d8657153e030c39b84ad1a0a257468389c720522f2238dc91d018225bc0e289a322e23ce438d49a392de0714060820300ce01ac6a9839b2226227a4b7c0c100d6258c0858cfe92c7080c681491d84061c9c6ae806b1aa203040338d01000228ec558490b872a247239dc00115410306033800912de242c4d1854f00ce01ac6a1895f134e030469980d38232258a060c5c703220d3482680d31a921cec3e4863f1e82352c06089d50c61269e04a8bd292df33f448589a30a9e01ac04a8bc912c63f7c0ad80f5090634244b78d0692171c9c48580669347080c03380091a8d258e04d801a9123025c5e8471b83220d1c448871a84e33a84138495f80022ab24a6c09717b1227e0008ab28e4f02742a7c54f00ce1c9c44f8c13000228ec53c48f98eee257c782489f840630aa393c06b184d15ae0008a7a8a9f227c033444b83221cc20efc57d03bd04d6349921b026909be393826f089635821cec24d1a89080e03580670ad60e747ef8fb1088e258c000811901ea273c004848301d6153c47c89ab084e1a1c55589a713462adc1018ab50b92207c3338ecb129923e647c8cfa8a9f109c3438cfd1a662ab46a58a33146e080c6a48ee50a9e35324e7c009090634d44e78aae92c70e742b5850300ce01ac216896305460004158806b073a29a47ef848300ce274c53389ab1505299e53589ab831e07c41ea89aa93a7274c5334a6997aa2abc6ab822d03e238c24b1c067073a15ac7d884471fbe120c0008a6914de29447ef84831f62111c53789631507025453c4a6f97a2258c5354a6980ce299c00489d294cf00245e94a51812a308a50acbd313a7025461249cf92c6350a4bdc227184d23e64b18a9e8ad7019c47c800100d61e04004856b1a0235446a28ab10b8e063c0f883d511161d4c4c191a7038e15f47318d5e92c3489c435c05f0f7d15ae47c878115f221ac0338001001222ec0c7824d0b8e258404e856b185d25861ea898291f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66075801900ce2d1209bc62116f103ae2068019826e03ac00c831700160cdc09c8c7b18aa12e45f64139826e0064075898f215e0cdc63e41378b7203aa087c10f208e360c4428d86821f36144428d8881d7056c176800b03fa056c0878427064203ac123814b0caa12848708c05182630cc0fb85c116860a344ab88e70eb61d2c09c81371b8a125480e87b104ca1d7412a414b821e052a176c06717d9052e0ad8c131862052c619415b821e0064033815b0caa002c04d8c6d18aa07dc1ad42a385ee1b4a0adc06713da002c033825f03fa056c04d8c5504a607dc2c582a312a9056e08791f280cf006489780190f7a14040338497093a12d41db82bb08860afc1d2410f91e6006203cc5b505e1006600c807916e103d67ef8503011d01e600c8c27003201e44e3822680f301e400c8c2680f300640ad80f507c215fc67f8d5b013631c425c8d590942043c3638441249e355c03c84eb09ee117c2e7862306ba15c44458611241903d600c8c27003203d400c8d5907c2056c4bb801904a6382c39f8dd119fe07dc6aa80950c1e026c5ea8b0d018a31c20adc01907c20bb469a8d591aa607dc2508441088e001454e8aae81eb056c07a43358c4e356a176c019184e0f84033801919fe07dc12985c11c520f8c85b822683db17048ed40f5813631c2033c06707d207b4033801916ae03d41f3800506ae26cc5c98a630d5a2e4459e8b2f045a002c5af818f05d903d600c81ed00160cd45ca806701ea2e4c3138b57171a2d7c0c885bd0fa6389c6ef8b3c83db019c1f480191972019c1f481ed0182019c00c80f5084a0d540608daf1b4a2b240c88dad0c46291a212c1ed0032309c25c80c11ab50fa62b7898f111e11121aac9b306a907b638d806703da0f8419b800b14ce0c5e4c789df215e0ebc2b784cd126e0c5c20541ed80ce19541f0898f13be0e541d983b1215e002c1f4892103d90fa632a91a119c62bfc67281cd10ad0f8e3108d5687c300640058cde876b0a342cc4385880a05320a5c5c1051a189c0a5433b8c2e2f52033c00b0676019c1c28b7d16a62d6459b83b516f61b1c2808e6e876b16f43f7438580160cec03383e107c60ed461181f70b7a0fa41c2862718620d6c28086c6870b0e145f643e987d2188c3138c3109421104617846b11250fa62de8dcf1ba22d0c50e43b589720fa425c81f70b7a026c1ad85010f7a1b1c0028385139e221c22283b50ce50d6e63d858309421b1c220800509ce111c54284cd153a24dc8038c7506b60b8a1f4cd3f01361b1c2808c6c87c70f8466d8c050b7a026c62a85010d8e46841c243e199d6350461981f7013631f43de83950a021b1c6bc8f8d1f721d0a1c2c5010f7a0e547e24381895616aa1afc1f51e1d0cee00c8cb90016019c00c8d3519be356c5b885bd03ee0cec6ac84b9184d0cee00c8cdf1ab612842208005088e2abc0c78a9d0e7a354c311810f1aad019e033833b09fe01ac2e69077215e1b1c24e80ab0ebe0f8c39084a308d612b219dc5cd1d3d019e00580191972019c66f433596be019c5ab411b84423d8a07ac4e90b0612847aa83e70d8e110427b845b087e0d4c49b86d321720bdc34240cb88d61c4200cc0cb166e032c07a84a10d1e00645b182af1d421e6c20680950d8e11045a28b2b000a135c27b8447023629744b68b6d07c20f445708b74855f1d0c3a8853a81eb1a3c06582af066a25dc5bd8b7504a616fc2068095168a2cac7ef80f5090619945bc4335855e1a3c06585bf081a02545bd8b451656094c08c80f516c625ac6e042af8d1e05dc12f80cb16fa2dec313825303fa2d8c0f8865d0b160a8e06688e4819714dc2df82af0196271c31640cb855e1a3c1c282a30b92398c69f8c3114360cd431680cb018a388458b879507010abe347838505460064157895d067630bc310851486771724731825306690abe34783850546172400c833b18460abc31f86b3175621e428180ab1fbd0abe6178621055e1e8c8e78ae486771a3c129838505461724731833587ba07dc4378e0b09ae1d0c39f8445088602ac381879b1e36127419d83350ebe016c547860500e20e543048424854716fc1518c3105460d7c4e385ec86bf0e14347862d1ae234fc50d80c503ee1c5458b86e50c1e3422151c3850d1e0a8c4d983e9084e30b461183dd03ee1c541cc87051c4e3b7c3b3805b203a1824305801503160d7c61543e9870a1a3c04d809507d228ec5068b07238128ee7d880f5088e275c51d8b3287d3126c07a8bda85471a3c1c2837914d20fa41518c2d185e30ac1ee8b0487d329a41f44b1382e6435c0ba43e9985e30b41f48c2294d31a3c1c28379012a29a415189c717b62f745ec8a3b160b07dc310888494d307dc7c6896b9b8a389c78286211ade1c5469e47f59b16188c6c74385870a14de34781f70d8e135c26d4515914e304a098c3a50179032e0658130874b05cc28a817480331a3c1d280c116a61a3c1d280c100322fec1bc815b0a6d04c61ee919680331a3c1d280c10fea2fec0608379198632d41ee809502622eec08c80188feb1a3c1d287f501822fea3fac68f074a03041bc8cc304a61fd465e85bf14d2026c51b862112d60062441c09b188d1fd60608cc312ee32a465f8b071f1d14de04d80188973094c25c43558f660d540f644b98c4e270a1d2c68f09721fd4250804f1eaa) (ReplayFast.packedGroup 6 0x645934bab9aa6355469a8aaf0c16065465348c7923a231a5d4c50522c604042a882ba974f271c21649379a0e24dc6854ba5812a275c5218a6a9747199c611453d969a02542ca8bdd0c4614f25c9c6230e8d2bb60e281c715d92e1e2808727106627bc16283b707192d7e58b862116292d5e471832896a72ad45218d3a967b353c3138d4c9667273c59986271572290c5a68d3e96672d3455d8a431a81221e6a68bd3161618843a346a386923f7c4438fb087871a8c1e14335866a3562597c019165b020465b4b239d2e4322092c4f110520492107c235041d2c1e04f8f5a8c631d343184b05813a30da57dc5bf1a192bde0e385de88db172400886b300aa11b257ac933209e3fe2570c5bf1ac615dc3a68fd5185120261ea880890b316fc42c8437886e10e43244ac9838a2c8a44ec01108e211dc32a882589f220923b9c1650ee605a23ddc89d0f7601f254ecba91ea12a4e2e08cfa95170f143fd45e5838e17944f84a6f9ba245a2481c09f120529a61468f4e947f17046e64a3b8b7a17046854a0d828a141a4fbc297056a2bba3a3c22d0e8d1b6e5d686da8f5f310c1a88a808cb718ac68543318922196c198451b8f5e146c3118dba87030e042d648c3918621da4f6c09d1865277e2de85c1184126be6b286231ac11eb66ae8d371abe45b4587467986961eb21b2c56d0cf20d94226498f868e0d245624977812a2f5a4b5c8a10bed255e5de809517fd25567a68ef50c1924de311840084e70d1c13942e388d20b8c7014929868e16fc80b8fc90801248628085a09237054425f46e7933a116c373844509ee0f0c47bc3bd13711b9e24f86e7135d1b4e1a486d291cf11241784883891224ea42cc3d508691c662be86388a53159c2b08506851340343b4828913ce0fe203bc67700ed091e07a824681030204654424b869209e2040c52911ce092c2e0875d01022d4c65a8bfb146e220c7ef80c509062bd41cd8dec8a53092c294824b0eba020465a80030e3103e607c80f710b1239e125875d0102000465a871994862a4a294ccc50376328a047c5c9088a110c04780ab0a5241e2125ccb90eba1c6412548e58f720e32125c24b0a022d4c1ef81f5088a120c434832d050e1e0c08387011e59221618a86b7865a0e5435b47198496000444245498a02110c22284c30952152438c48858eba14044428a9311a70d24447c4450886221e24184471d5d22160408cb490df27bc1db42b9a2fe141415c486d86de11320a9c153062120868b5878301ee208242bd16322fe214e1e88395201d20c61a4872c903f3acc8a046e786c21b9a192c4830649129625284a90a9a0402040c0810eba139451b4081810232e2347cdd10f2e1332331c49104a6207a18cc5811cc50b8e844827d1f7d05063808e210f061e5440c408182821a3c1d882e30cc6000c04042e39166212a040c9b307624034358828913ce0b8c4ec831906ca02042204825858a4712356c6ad0d460d841718e408d1f05046548cbf146e1a3c57a83b321f638643fd834108d232ec8938afb17f51a3e0e588250d1e449c4e38cba8d1f17043e986e510821a3a412c1b106820ffc347c00716a50fb610486a923910506651814107da0ec44d987fb10950fb64128ca9028207c40358cbf07da1fec2d781b1138e0ecc661834119762bd45a88f210c1d0fb65dd88310fde1a3a0a0cca307da22cc654882500d629bc0a08cbe87db32a4412806b14de2eec0a08cbf07da20c604b8c4687db0ec42e58bbb207e1a3a0a0c06b198a07c42e0886d1baa1f4c3728b430c1e311c57a814121f60d041b0872d06522d4c1e883ec904b0c841bc86648fdf140415847e1876641940a090fb0f46036c1b083ed92360fb43f0468f81321a3a387c6750e1d0c5e3138491062d1ef61ef88308f630f7c5d147a38766047476889e320e11dd61e8908c8ecf0d2c39646658cca32e23adc19315ed19963ad86648ebb3d2465d475b99461c6e03591fe8e2b0b8c22f840a8e0b38cc6e389128ccb199465c46c78696375a332cca300d6199465b8cbd198a18ac65481f10d8e32d447b8bfa8d8f01ac662862b0d8e0d2c46089f7249232fa37fc3470da705442bb46c7952600045a989dd104a32fa332ccb90496328c65d892d196e32f43328b53195214043638cb503e21b4c0008a928da7282454e46c780d6000415886b1152629bc65f836d86960db2332ccbd0cca32d41a38a4f0af6172c65f46b787a20e32203c501088611142618461080e1812347c095180119961ef8cbd03ee27dc549806b0cca32fc339c5cb0762252c374831e8ccb07dc1ef860b104a3c7451f8a6e8497092c623465d8b1215ea32ac5cb058a234c1c74333a01a24a419983f08c8737445a1461787be07dc4fb4605858a0e322f6c643081514de09780568a2b18247fe44e9877a00c2266c4c507ba07d49118598896b1bfc02d44ab8b8e3eb2251c39b17f912861cd849d838a0432098c23d0261125e0e281b8892b32c40608d30887f2a3c3cd82ae884b16fc6fe43e98c16214a1f3c1ef20ad0f863ba91a686bb07c45454019801200621adc2a30d090d56311888a866f189c6c64125824a041218bc1f10cb90bb60e5870684ab339c57f8bc11d2a328a123cfdf0a063ec42e490790d6e02aa0adc143020d052e1a687ac827316fc0f640eb8c42341a033c621156d)) (q (ReplayFast.packedGroup 6 0x1fec54584af07622c345578d5121c608046ac8073091247cc4304167928e1a9419083b10b961da480683d107f2279c2fb81bd1cca0c340b38d5c81330c842c382b880ef0a2401c8487064202643a281b10ff616bc20c83750ace1584335807704761b12441cab10c562aea3a2c947175a07a66af80151a0102661fd809903620d040f483df1bad07a60f4809d185a16dc619409981320f7c1fd85770e9a1d147fd8a2c813307a404c892689270fec5588abb11062ae2243c28901ca00e41909153090e0ae40d887fb0682106429e83291baa3c1424991eb22c60dd42b083f88a7b0f448b190e2892746646a844878d0e161487691ad23f22abc1b9c01519fd0ae635284930a0a458c2e682b88513121c4e38039090e0a241b9895b14f61654311853d185d256e14480391692121a444c09518551b862ca862313c10dce144848701ca00e47ef811909061b842e4815f063216fc40189e51bda1dfc21683951c0e1dcc0de81c50bee2d7c1b980468dc33f7c241811910061e0c21687c314651b1e3e18d6e8b732a0c535428981ca121c01c83210dc216e41448d571ab6188c67f832121c624ec89881f50e0601740668c268b73039424380390dc216e4370886907be1b1a434c9ab002a29ea363c6e122a61b1c48d8ba710d200546164869a2a6222476585cf0a0221a4222491b9a0600546b348898aee1d3404a88ff138e2f7a2dcc0e500720c8455b8aaf1576271c1b88289048a26f40f18a55156a07342dc46e191e63f7c08c8d57155e33fc2418bd5045a22246a98319002a3552243c4870dc2246c6b285c3135e38fc01c46e18072121c370815f07c22b84370815f07c200e44888486927b16fc21a46e192362ac46af86e11a01246e01c8487123310dc488c5bf09170f5c21a448781ca00e4190848709160a245da48e5838a2c32245cbbb1769121e243803911ca244400a8d5f1ae626ac245491192223402245c93b091630b2488c487105a00e46858a191275239655b8ab1156a189434a848b14f1121e072803911ca244424380151aaa47ac6b34487869624648b1917f07a20ecc243491192220d2c67f91eb1a0524466838d011222341248ccd571aa23554488c6250e59239655b8ab1155e2ad43128973153e1b944ad884090bf013c42f8ed88a3b19d4325851d20110c9e1a4874d1d422a3419348b78b762bda449c67521e60cb41948483068221dc85c88e4844308843df486989060f7c6ed91308e2b3acc25046c18b96187a34bc50114122cfa2dcc6c10d5224f2072c03902ee287c0728b45150a006c50988f318fa00544cb8c770d2e43ca06cc71501b103e61fe88b708a9039620680e5143e00e4507809b0b7229e404b83df01ee120c027844122ce2f42072c40d01ca00e407c8919141d20861eb83491dd113066ab8d5110b634d207cc0e5143e00e4507809701ee120c220844508d2135c5ea80f909811b8600a803881cb103401c8a1f141e039451a86e101ee120c85788690b9639940fa83df0642238c4108b5690d334ec4d5891081ef07d41ef8869065a03dc72747eb966217da370c039143e005451a40e58072283c50f86e101ca277424d46ad876244d2243c7eb0619039604d80e518561ab444940e5832a3d5c4f980e50e6500560e3884107fe121c3a480151e311b8655b895b0dc2246c1778dd1157617143118dce92b7071c4ee8ab492371b8476282ef1575121e1ef81f5090e210248cc09b1746309a488c34907be12847568dd5088e3c1483b8a3a910f16cc125483d9ad6246c6b648278c4627ea370c09714d504a60948f7f20e112861ef9140822715e408942e396963ca20dac34b032a20f201cc1b5007232da0dac0190eba00e6001800b036a221c4ad80390942350c67e8b6f1a9e438c0fa905118de04741718d330dc20e548229071037a158c41384d7057512860018c25013631bc16dc11d0a02041408080ed85b627da01cc00b19fa2c2c0e2895b110e2dbc01c8d43104e128448c4039801633f458581c516de21043a886fb0e9638840fa8887007201cc02bc003155900e601c8057021204bc076891118dd256e0058a14927f422491287fe9233135c7208d32910f002c1ce48279a86438c0fa8294818711e40d887ff01864222370ca8f0f26378c7db876e8c6b11ac3b742e3823a26cc171450988ce3862202c101080a0aea1b8c501225e3dbc370908c85c348b4158c1e1210e2bba133c30304ce396210ac005117507264f68d64836b06d45db8cb6836b2ec40058b6f039234cc0da82151a860c641708d48842b09345f441b580162ec45b781c90562438c10081f50006351c55683710c3a065448c895b042a25f40da42b1801618d45f442638a1231ba0e4c00b16de2ec40e4882704c60c646a442639a86071c1268d45138e438c0fa82951772135c1588262904f47ac0e4c00b1762351c0e48d430b8e18d46a288271a9225746a589c702be098c4438d4d0da20f147c04827801607246a18d471762209c5b74635801609320e4c00b17622dbc49f8d490c6a0ec46a2917f039124fe49f8be991e63512451c8a318dd24fe0e385cd21da24fc25e4be7800a2ac25e5c3a117952f9604e8c2e97c734ec0e3884081eb057c07a4bcb83ea0fa25dec7ff099e1c325ddc3b122fd0ae615c913f24612ede00c875c976333f400c880a975f) (ReplayFast.packedGroup 6 0x9343d78c19187620bc53e47af8f5e30741a88a768f5f13746e787971e0a1bc44718e79023a0e546158a79008a064c1a58eb88c832df40008d4f013a1ebc61f422b845635941718d010c8222466a8889110262912320c22b1aca0b8c0d48d510bd32dcc6b080010d52291410487d70fbe1eac587811d1cb208a440b85e90c8108ae11589ec8bd3111c844422b8bd224741158b6911c70274099839f15c908ae00081a9023a396411b822b0286489c080828709ae1f345f245e98ba226b447d862b1b9e20445bc86a90bd122be449800916e5224e00488ce912334046b08d5118e60a345058036835b1d1c0d6880a86f738d4917878d04360dea43dc17703ee22ba434c3af06360c7c23a8362875f0ebc1d4884f86c6213a430c3a51cb109de78f8a470fae062c0b98171045206f413b48598c723c12287ceb51d6200fc49841ad8b7607bc0d690b70a1e3fb22d3c479036248bc3fd823d0b4e0b0432741ad82ee06b417188498b763fb2142c29b08ea15bc1798284908f05c40d2922c8b8705d40b981bd03161b7a2bfc1a90afe0d5c14d8fa1036211bc4b742698b8609a241ec62511cd049617e812486cb15f41b248318b7e28aa413c0191ac91fe600c8d008cb717248fe43e387c6356228dc65b1a01143e287851a8f7702044ab478d847a21220d4c1a916751dee003801484ef188c13b47658b7e1d923b4c1cb10f509a631582688e8f2cbc3ae42038abe080a170c3dd1709075683a83c5023a01140ea904480ef0474133807705c10a16142815c87830f0423a831e896b12d44b647258c1e38ec22a42f18b6e0bc2296c5650762253c7d0852d00fa0bfc775471587ae37ea217d01b09ae487421746e987520ebc013c031004e15c234bc9ef05751246713827283e71164248834b03e51a3e310828a8c6326cc2e583b1063e20d44f386e88b7b188c71f454b8e9a3f620cac34b032a25e2260c09d167112be2a3814c8943027c379407d80fa279c3dd40e3868e038a139c77d0f1209ca243c3d70ff100e617a812c802b00e40408003002910565438b4487b32f842e28bc88723253463a438f8e021a3a1bbc5c115f50dce7048d02864f22446364137826e2dea186cb150c462c6215cc9b7104e2942144c879146108ee857854b125507a668085c71aa1059e2df85c119fd054e3ec8d5081cb370c0b44099838a1c92049c8f5131a34aa03bc3c520ea2a2c08e82670126011200ac09906f200e400a8a5d0642436c2df807701ca28145b640e581ca01dc04c80150072054c5a691b91691054e08c8656813300545b880e50072005452e80770a02026467a8b6d0d2e1ddc6ea8fbb0889026647987ef138e0dc45bc91b916562b4c3a38b6280ef0054593406d9a0211246834015807201b41eb801500ee039404c815302ce060e2df8a0482cf0f5c0c181671a8216fc1bb8d3c83070c8407a83191a7a2d2469c88e30c622d5a0a9c03901ca01dc00a806d0132054c2df834907ae4504756881f0f0610c43808dd10f2e1334680415387ae07a204cc321155616fc42c8ab113d629e430e8ba515662d7418c8ab706ee2aea036c0e500da005403b8039064202640a983490d82438c2508ead0f06111c78d8fb103da33fc0fa860682a71b0469a40bf8922308a04cc0e50d822aba036c01500ee039401c88bd013220dc1a4806d017e054c2c290f30e8a1c520a9c3fb0e2901b603682e30e29026601c85b315260d2404c80bf03da2d2c876873702a60e540c1415386920c841c7839109f60fe420984150bee06f454e8165031643bc41e40bf8642004429e84471d5902661a4806d07be16f475688471aed01b61a483210a7a45043bf8de302a6130200ac03901ca01dc05f85bf013200545a9806d1042059e5ae89d680db2aac525839907b22acc03684831fbe111443b8b32802b02642df816716a6208400a8cfa82cf2aac55b8ab507320f64036862309063f7c55d40998b7e0f5c0b3823b0132357a11dc3d7104207a604c8d36817f01dc01c80e5064202fc0f4823b05720c341448d3521c60cd41a483271d5a1f6c223851d17550a26280844509060cf43bf87831bc6374434b8288861b12bc15ccaaf156a14041ef8445153e120c0e3877b065908ee11d88f3061907a605f807700720dcc24382b909260f7c0f447459aa218ac6ad41e9869245046ea81e90aea23e2249cd410c5634da15cc3df0572121e1908aaf156a124c4418f290e5a0f7c2c2874d0c3a224c559437380ee039401c823b0072121c1b98d54890f0c8429e91eb22fe238c5ab891b072a1dfc0ca8f330f8226d469d423b864214f45578ab523d62acc3c68a9e817f01dc0728039047602fc2438869095d1a566ab86231ab512be1ef82b8890f2adc5578ab5157614043118fa90d2902fe05f82e3905a26ba05fc487017e34dc4188d5e817f0f7c24382e30aee02fc3a6914118450b8e2d989ad0b7a35041718d72890f2ac4482888307be02fc53c423b847623cc557830d8d4634d211dc3210a7a08ec0f482b90c4a35bc00a8d068573454c2bb8dcf0e9a37448a0828997c633ea11dcaab156e2ac45578ab5089218948bf85b5215501de01c807705122d3401c807707ae0a242df89191852260c4bb41679562026621b893c80ef0a244d98077013216148798bb4813300e4072828900ee026419081670362))) (q (q (ReplayFast.packedGroup 6 0xb8c2d783fa822b071c4f8873902c9024e04e8b4115da3dca009c0131a022be4009c74700ee26b40498013144604546ae8191130205aa0dcca3902d700045b94115837206c43fd8341072a04548be87452072000489441158ff60e540d8834108f2071c3e488431c0e1f043538115032205ac2cb82290cde193a0dcc2e31202045651c800116e9004e04980770e8e04540dc847903621fec20c837509a2357c0e3864b0ca208a400941b985c606e46d88acb1b2e0d446ce41b985c612dc41c4115812601dc08a847903621fec20c83750ace13444d04115812601dc3a382e303722c1408a8d54837326b43e48e07038e05966e588ba822b0a1404e8a7f06a23102049c093101502665b18e3f19fd024e04980991abd024e049836903620b8c75a8395135a1d1c3e487df0132034600083548133024c0008747135a024c1b481b105c601dc183809881271d1c03b89ad012616bc0d883410ff60e5408a8d5f0e8e01dc4d680930b5e06c41a087fb072a034408a83fb03720e7a08ac3fb0fa61b943e48e07038e372c08a8acf0bc22b0a08ac3fb0f92381c0e38dcb155a254455c40d187f603446a48d5f1e0a375410c8b511b5103461fd87c91c0e071c51c8dcb14b9024e4d680770e8e0b8c08a835901261f247038dcb01a22b2a08ac11505c605940dc8d5e82cb0b8c3e48e07038e05946e58ab0822b0b8c0f181151a9230f42bb879b1e0a375440c890681333ad41ca83f3135a1f4c10c86e5171e02647b640d194b22b3456780d115850d664d68359050a0e7e04e8a7f0f92381c5768dca86b320b40e389f10e72372c42889f10dca027454085e1073e294a183ceb5072a1f243ef830706aa36746da8db31b2e16f45cc43559472270445b43079d6a0e541838c3d043315dc3cd88cf043237f2183c7c90fbe28e445b830717221aa45ca43078aee1e6c4678dff0bca180c2f441e3822a36745cc8e3f1b2d06e60b28c3d035f15dc3cd87d30dca12840aec11d02ba0a1c0dc81bd208a1efc1ca805f060e39e20b2c1c70fa61b948b482870942057640692271d02283208ac7c91c0e071c51c8dcb03e229844118a6280ef1d1c0ae8077022a146c00481af000a1cac0b241af801200143d180ae822b01dc3f4800902ba1d1c0d781e306b2045404984b70dbe2dca08ac11502ee220c2189129129226020f1c2e30e8e057403b87e9035e00240028114835f0ecc3fd81ae82cb1fa43e4873d1c0e078c88f81650806291c69841e383ee2b420d7c009000a1e8c0d784b7079a36d41aa8db2835f078c0d787ae83c7027c29141af9472234203bc15d0e8e26b400281af0a3601dc39587c91c0e2c0488f8d0480ef06bc3fc80770ff6030c1ca890302661f6203bc0090ff2001403b82d2835f00140ae87470c1a06bc4138093096e357c0b287370e6a1e6c6e887d51aa22c3c45a88ec835f18340ae8747035e078c218c62b1ae5078e0028474835f18340f1817702ba00140d78747038e11d4171888308f22524218890c88eb26b423a460d935a05743a3860d1abe071c00284b7104e1bcc0618a6900351bce0028009079918363a386f30186183431589028c1b00144d687c91c0e18343ee46f3935a05743a382e30de6002437b47dd92fe25c237bcd67111a241a379c9ad0f92381c002860d838e28e46e5800914b911d60048115822a11d4532873115b511d67b9888d159104563e48e07038e28e46e58114879b12dc4c088391736188c5cf42858c4a18ac6de415d86ae06c41e6856f05e60e4c142815d0f661bdc90143cd86ae06c400280090e8e0f3403b86f308ea027c3fc447588ea24746af44758de600140e3891d104e3b143a887490f36381c3ee8dcb15850f3614d847506ae06c47d083cd083623143d9459b8a5a18342e583b107e20c7c41a859b0af518363068d0115f2183629682e3073a0c8c6a884dd855e0f543a6879b0c1a203c194432396d20c8c157879b09b90c8e1918c328dd338fc5b145a79fda2dc22bfcfed16dd15561dd89b889bb13743f6452d88f238d40d8922f0ff608f458184090aa90d86374831b063e0d84018417982f215fc1d887fb0a5915fe0bb80090b4e1fa417181ad1a0905e60bc8177000a0dec00482e30272202c2bf88e39fda2dca2bfc09d03933fb459b417986ae0a6c7d081c90afe0a641dd818b034a00c409c880b1f420e54004817911272dcc21f8d5082f33e841ca829b0352224c0f785c302f208dc05987430e7e0c243cd8dd1013e38cc14388cf18e2051c07f48cf89ba39e22bfc57f118b173c765464398e6190c6e748919e0a3fb46e28a5d105e2dd23d7c09f18ed06b67f68b7681bf06b43ae80df0f5e000444848af968631ba448c1770ba2169c17181c90b6e3c146e288911a022ac44178d5c912316dc7828dc515f2027453c882f18551f866a3882f15591ebe2e888c502ee169c171822b9f5a2d8a06fc1770ba2169c11582e30f5e23a46b28d010fa61b943f080df161d1f863f08b4318e51ebe0bb85d10b4e0b8c4f685b70fa61b9404e8c130f5e037c57247af8fc22d0c5f647ab82ea05cc1d2898b0209169e01585a706f517a604f8b4e845708ac6b282e3112217444d6822b05c6373c3ea8d011aca35846a886a90bd21eac1188b0f0c8305cc140870c845708ac45785d1135a0b8c32088cf123a000404e8f051b8a) (ReplayFast.packedGroup 6 0x1b1c3e1828483ab0234057801302ee054c0dc83e11d9617340ae8fa100120e540b2843f013106e63948d44815f02bc00980d781821d1a06ac0c1196d02be057801301ae035400482f3000a07548a9829a81af004c05785cd02ee0e4c1b0855f043206e206ac08d073902be057808d00120e72057c1770026054c17f8005015e035c1f5829903d20c1c2e38d07153e340c68480d518250c1e6ac8d57184e354c06a8aae8533202c7f68b7916f62dcc59b8b751f56123206bc0af05fe001406b829885373c146e2889110f62d8a14cc891101502be00982ff02ee054c0d4829b1f420d5c1ca832307d6155414c87b30062069448a8175046e02cc1848bb5060e027c05784fd028e0402057c0af087e2d12191c2ff1f420e540d78307013a28846098fff166d0c1e4498d00835f06bc5b842ff811a33f46a188a716dd0b86237900483ab15bc2e68565076200c427c838a811b004c060808103aa05dc0a9815d002607540bb815307c202340f884dd0132173423f87f70d923b2c1d7817900ca0d2c46082d39ade0a163128d5e83ab004c0608081011a004c0ea81ad118d094e1498829114214d210cc5611049075604681d50432357c23f8d5109ba340210cc9731a02078e3728e270a7507560ea808d08fe2be404e84dd184d075657c8a23013a0bb45724049909a0f140ed81e7016601220d6c11d0f9604cc00081a380620342099c3bd027d02361908013018205dc3a38153011a05940dc81790266185c0324133802603043a3808d02ee054c1f085750346057204ccd570c4a3542046c013026602340ea882b22a602640d68b26811b02345698b6303c622cc1768b7683c7004c060874716c613745b8408d802603043a3808d1166454c7f6880a811b04cc0bb801301821d1c0a981e3011a08641eb88a71a0634046848d07091219c43c2825318250866046813302ee004c060874702a6078c1908d531ab2355c6a8875b0ce212245578a950cfe129c12f8c2704a625a2046c01301821d1c09981e30a1e02341eb88a71a022c0454f8d0900e622a43c1870103ee016a046c01301821d1c287817706422abc5868cff00e607bc0d78555011a07f429e820110a906be06b81ae83c7004c19081e3002603043a38167040e229c37442078b4e33fa0d7cfed19fd054e0a981ae83c745fc1d486c907f2458a0dcc50f001906be23c802b0e2106b600980c10e8e212401991530359044e08991ac82a711e40d8922f047a3faa099c1530aea004c0608747026600ac1f0815d02ca068e00980c10e8e0abc3a68a950b860f7c11b832906820c7405881a3133105e68ac8d5c8267054c099801301821d1c0bb837b02f2019430b8165a21a2dca032c0651561054e00981530b9a04cc190817702ca21a4364865c82cb004c09980c10e8e3fdc0bc81650b8222420b2c617153d054e0a9816482f32c1c6ae41538b7e054a0b5c5c11a4105960a98e3f1fed057668086251a0d04ce00980c10e8e143c190811582ee003206fc8a11161034684488170ffd033e2b1856d1285020e6a786231a95004e4e3801280ef387c80e40278aaa009a009c0130ba20f0403b852d02f2166c10c880b010601dc00985d102f20e7429682e30645020e68f8077002617440bc839d0a5a0b8c2cd8d5d1852238c2bb87d30e9a389c0008ab11ed6033c7934077810601dc680408395f201de03b801308fe277203bc747002601dc68f80d10266020c545815d0012359408a8744810704cc171816520ea0f141a0816b0c86020c06f416b904e367c1038d98826704cc6ae8191161e20545b9416585c60576587844b1ab904ce54582e316e622346ae40d180ee0344004813282af15f43b241339aa2359408ac1bb1a89037e44a8ab081a301dc6a8816505c22dca03bc747002601dc06f8139026603443158b1902ae35b2068c0d1022a00242c6824c826741d442683c5151611bc099809f18e204748d4816a82670b8c2bb87d30f361b940ae891c822b171c58c844b1ad9037e03b87470026037c3fd8a8b072a04e408a91290c56356c24e8b18822b06e409940df80ee1d1c00982e30272078c0ea82d281a3354c2258b0c80ef004c3a38077027203440b28115119601da068c165091e034404e889514f903460b281ae80ef1d1c009813902ca01dc068811501bd034600280d084330ec41f8831f106a01f486282ff0d85078e3e98e27171206e45398ad88267078c2258ad702662b720f1cb8d02662e820dcc88d1ee602740e28aea82d7002476a4115813a045475a83951b9e1e5c5398ff915d1045644a8a7314ae163452d40df94e62c6c1708ad481a33e841ca87c90fa6381c71380d10266027453e869f15d103460688a7314b503460c7925480ef075425040138026058406f8a228027202c03b8013012710c46af40138e8e004c03b87e90fa6389c5c48d6680ef004c03b8747038e024c08a81b905c635740d880d10ff504563a380770026024c0e381e305c618ac0d887fb1ada03461a0839503221772049c1c7012612dc41c82e31aba06c43fd8341072a1772049c11522fa18ac44186791ad9004e0b5801320ca03440b287471abe1fa4000809282d703440b287471442225456540d182ca1d1c2dd87c90fbe05ac1b48eb503620e5406881e3947202740008b3682d7071c0b289f10e72372c08a8ab082cb)) (q (ReplayFast.packedGroup 6 0xc8c05d839f006a04e42bb8ea10f360fcc5b1815315a50fce2bb879b114e43ac5aa432384321b0419143859e0a375447f8d091fda2dea191c0350432019c00081c905f20bd400981e502ea140400c8549088602cc34b41c98a020e144e240e78392304a065c15d047a3b6406581e721bd02ee235823d245e19ac07380ba819711ac11e865280cf019c046c0351475019e00981770432032c0338d3d006a3504311832280cf05dc10c80cb003200d40338d4b1a9e33f43118fac80cf05dc10c80cb006a019c046869514860e8a046c06707e6023455743f384960862033c1770432032c01a806702ba0f9415c83f28807188c61743f38fa615dc37283af153e2aec5a18a8487cb14040c24067843205dc065803507ca273c53d830d03e20fcc033920713550fce0e583a1139e07c43db806711921a0c0c5857d0a290f9601a821902ee032c1f285cb0fa61b4c0f18a9e87cb15dc6e787d5075e2a7c55b8abb156a236452a408d87ca023454f43e587aa207a1c9c5b305ff3c94429903e8197269c065412b9c6a3b6417f839303b204aa1e6d1b90495019e550806707450ebe4438b4a83ab00d40c284d71c02171c01a8fed03aa076c5bb41af806a1a540d743a596de188c7f643a3956e188c55d439f806a04e434a8206872708f41d282fe86f70064006433f9a8234ec3e68d3c8543107c2d54219806a0864171857506f6146a10cc219006a34046b285c51f59088e2e28fec843735dc5bc83e718f1086657c8035043217144f642199f5a2be20efc5c707361b7491c41d5830a411426b8f028367062c4454185823a48d4406415d846e075c0ba40a997ca3582036c3a11395019e24890588097019c55c4035806a23cc0bb806d006a012c00c8013015234cc67e8d4b1a8618846a6815d1616061400080c521b62dbc07d8c6e830b00640bb8aad055e3a843cd88fd1a9217240ed817f1d9643340d98d4704462334864415d855e03ae750879b02a502a60bb806d006a012c05483e3038203ac68440a9802600d40bb806d009602a40ae81c103aa355c0c28b0c83ab07c401a81c1003207545578001018a436c5b88c71055e1c0c8128c2683ab00d40e086a3142d06160f881c10d0e078c3be82731aa63b2c8fc83a10e4a18cc18a415d8aea33fc1ea815d1602061454f800116c607dc19f818b02fe34141428a4b0f2a077c681418599fe15d4502415d830a28740abc447015f3ec462e40a99a6a070467d404b88d648bc11e804b0e22008c05d403580da055c2ba82a102ae08f49178e35006a01b42ba8b61015e33f42e1866b01522dba057c03502ae48bc71a823d00da15d41bd85cd1d96062c0098cfb1a0601dc3358b63015302a444e80ae82af00d42e6806d00260f841ac815d02ae3b2c0bc834702a20aba0abc3e116c206e2057c21b0b9a15ec0f2865f0d6901860ea901100c2439a01ac0af00da15d41508035015e055c03683a3245e062c2ba821907d600241bd8d0516c60e641f28a8e843315d41bd8cfc82af02bc036857506f633fa057c03500da004c1f081b906b20fac0ae8099055e1e6c10c843f098a0e6421c8d5e806b01b401a81571c6a48bc0ed818b015e0ebc1cf922f031615d41bd8d050726340a1cfcd5319fe0e7c6aa43af80da0e8e2ba801306f633ea1cfc34701a502be0ab806d0aea02bc150c37b0541055e036801302ba0d640ab809902f20d1c15783d5203d055e009806d06b2057404c83e102ae0abc1ea874b0e9a0e8c8a081bd1d6201921c9c34712f10e2e2858b0e806b01b401a8e35245e06f40c587b719fe10dc680437b83e242da01ac06d0026057401a835885430a84680403581320f5415780350e9a1e6c1cd832d12da10cc5874361873600d601a82ae86b32c9469b4357803233f20a4c5c119f901b603688f302910d562bf8cfc86471f4c3728f051b8a14ec67d4307969234d217fc46b10350a667d88a411fbd0a0e44f8b7482a70e6c7de8300829305242e0815283830abc3a6879b1421054e7d6814980da006467e806d169233fa025c46b1db238d4917823d0f6a194434c804a80db01b40468d0080db01b41418af9001207042e081531fda05220a9c3eb02ee054c04f85771fda3a845a28b7916f611244d2831516ea0e5414c917f07362dc20e0c00922a615dc7508fed16ee07045b88b6116f6471c59b406d80da12ac57c42f3861220a414dc143244d0a665a28ad303b63ac4423428596c61b5c682406d85060a642e4806d050a2be45b480010b820a6a142c5c905e600047658af9050a309458f8d4c850b170414242f399fe059c7d6406d85060bcc036824d0b823c142bb8fed1baa3a845ba8967068e10aa036cb6319fe340c67e834700da48bc0c5807680db01b4756809f07a2458c62e42f385320a0c57c8bb505e62dbc2e08fec85e70bcc2e48ecb0b823c142bb8fed1baa3a843d38b7b16f212247ee842e85e748bc11e86b31362398a14dc7d3050a389c3f0429995f2454c7d642858aee02745a58a788507004c40041538b92493c0a941e9914a05c20ead01121ce43a42d0407780ee38220a9d22f047a1acc008864d08e2477c14140afa45e069411e81a90cea1ad44cc408d8b823eb2009c9c7002603043a380af011a004c0bb815307c206e40ea8b61000a0fac0ae817901320194417873f03d20866004816483d3) (ReplayFast.packedGroup 6 0x5c20d2cb35114a07a40ba81a50e2507061eb87890f3a25d440141a7914246cc21f4193834e08ca0acc3a913b60d9a094cbe71a89020e01a80830446020c0948035179104a6041805b006a33f40ac806122a608ac041805b00c23414683803514f6342c79486a90e9a3a84094819319f609dc0e04193928a1c740c942778106342c53d805b00c23414683803519f606cc13b8b628253020c02d80611a0a3ca43a68d07006a2a7c1b68ae31a0633ec0e086ed06e206cc47b83b302510566041805b006a0564115c8f30db505660418d0700b600d453d8a3b0db6342c580815919f6114c1788f1524260e5404b903f18b9064e11491e71a05056601a81930509044e0008b2a810700d43c0805b006a020c5ee85c103c61f4c479862317c1020e02d88f300b6020c04b85cb14763eb430f89b68107044c01a8bdb0b76020c0ac8bd30032142c004841e82b300d402d815917c223cc1154159806a2f742dd862302b208ae44d8bd682b300d47f68b2b17a2086c0008a6a8107044c01a808306462f4a041c03500b6020c11d87808107044c01a8bdd17b6016c5f081590e9a08ac04181c0845700d42dd8bdd17c2188c7f68b2b000204e20e0c3b321f61fdc1a083890eea0ca20d9c4031c31044e01a878100b623cc00c81130fd207046a48d4b1a9e1aa43118945045206cc0b941c18fd2016c0e08113061600d41158fed012e086c15184bb0a020004091c12320f90a8e55b8abb156a222c229818b1df211fa115c30b006a025c4db850102ce1114221834920f20e8c0008122838300d43c081390226016c8a98fad11e600d44e7830d13560fcc0f883a107d22a82089c21900b600d40e080830226308c115888b238e062c69f817321821e1c12188f3054508ae26b850109fe1d0419f411391e6081a041c05b003200d40898e1922a643ec1a0840304560b3c041422b9fda08aa167d1b9059e0aba201c45b06e21bb41d982c5211a27640438524838300d44eb840300b712840e084b6808f171c6e787971e0a38841eb8b5500b60e5403880468a17455c5eb41c18382086227ccb6d0e821c1226ec01f0085070601a801903822852268cabb03762ab2262c097136d12de01a897a896b00d431644ab83762c62250c0350859018641d806121ce05fc808800923ed12761d8807d063e48fc135438987123a0418d8e87063d03e60e583fd01f21de43448a6e89233a04283448f9a4a34a423f8d22891b025460f44318c5e10c223fc6230d5216dc3b54475868e27aa225ca89169110fe18488a10bf910e6241833c8867171414686231b9910c631087f4885f0cac196814f068e3dac52f83dd157910ae18488a50bf9107e7f68b2a8833481c1e543f39d62479c1e5899e86cf0c7c18e83670e3d0da63e281ab1d62479c1b48251133e266c3238990879706ac09a8eb083270e943f7820a81a7064c1a580d282730e1409c423b847641da09cc3cb027200d41f989d7080700d43c083a50512082e37685010f56267c105899302090fce01a842d02720ebc01a897b006a137450a43e5812e31b21e5c3cb136608621ecc57302050f2e09c83af806a275a1d2c5cb07621fda1cfc03514290e4e58c862b161d0e1600c821886e70f2c3714139827200d450a832380321e02111c0190db504e61918219006a04e411183730d461e7a1b9cb0106c32c640dd8b0c84470d2456f81670f2104e61a481390aea086401a8223111e135c6fb897a84470d2401a888f0a020a220b3c501111d04e60b38a5502ce04e410c822311e62abc2e38a2a86ab0d545354223953e059e09c821911e6059c1254139844604e452a8a9f15762abc1cd81f107aa255209cc2230272092c10c422384460c8a1aac09715090c8e01a85b88447088c10c803506460e4c2e283d9012e31f2191c21b04310a567f6841484472c0454f8219006a088c1c98a02850b025c62e4223811a2f2490980970c3e317210dc3af0aed086601a8780811b3a5c1fe40679a26188c6884035806a086405d8013011a019c103cd410c4634f2033c013011a019c0008b6d006a35041118cfa835f0eb480140cb96322b4c1f38af0811b019c10c8019006a023400080cb02ba086c0d791b90d2a020c0eaca7b03de0f5c0ea80fb136d07560c284d7096a0a540388558835f00d410c8067043604e4000801906aa00d4033808d043604e400087d31e0a37540d7817f0356081c1b088a7242e10a20d7c0350432019c046821b027215dc3cd81d5019600040d782851fda2d145be855b16ed0756046806703aa05fc0ed801f0f7d075601a821900ce023410d81390aee1e6c0ae80cb000206bc0ea8284843700d410c8067011a032c000801900c21fa410d8d4f19fa0e946a5421b84320234033803502ba0f940658001043626dc53d91b903de0f7c1578703204a100c619421b806a0864033808d003201843f4800101ce086c1c287d307be0d8210dc0350432019c046801900c21fa43e9815d07ca00041b08fed0646086c68543618dca389c29d8b6286473c146ea8fed06e5086e3e986e51d6215f40de8859168a3b145b1412b8436341a046c08d0002019a046c219064604ac01a82b90646023450f8fed1d210c8e10c8019006a0fcc05d808307e6019c0008323006a0e7c53d836106190fce01a83230272019c10c800100320d5403382190002)))) (q (q (q (ReplayFast.packedGroup 6 0xd40bb8245008e2f546ab8ae3045a2abc00090db040207f40f88952808f1e0401c81d500da070c0f1865703de3dcc0de804683c700e4000824b00da030426841c38f92381c19d81e3037f3c146e28dcf1ba215dc3cd87030e9a07bc7b983d70e2a10a45aa8e331f0e244c1d381c3037e01742888539068a0d0c1658265137e26ec3b841e38f92381c2bb86fb03c6028c01d41e3818212aa0eac03900da030434a81e304320e8c15c80c105c6273c397830d023a000434b91b909ae13dc0f781d5145e0bd4143814d244d08660608a4305c503ee1eb80fa83c701b406086e083930474000863480e304746e78dd10aee1c0c0f78f731c6606f41438043244e01c429b41238a02048a0d2c05f010e24d4080418d831e0d245ad887280771f247038dcf1ba215dc3cd86fb038a1cc4824839b007600f491c84971b9605a40c683d300fe03c428982ad20b6045a051c1c5073600f4051816880db00d40404039806a05dc01c8747034a2db4699838700da072469d81e3106e072469d80c11ee6374c0e2874112422c220f1c5cb006a1d1c06084931346481c30f8d39032213e20e4c0c11472260450389a303221d2c38c8d3880db069401a8747018201b20d2c1a5002628520d2c03503c600e43a381a5039228e44ee80131465078e01a87470392069400980c103c626cc35283d7037610d46b241e3807207240d280350e8e058c0f7801302ee09140fe820121b6254a0b1c1ef1ee6058c39e41a58392004c0d28781006a1d1c0608631006a1d1c4d980c11356273c50389f50e961c6455041a58026078c3c04193834a064a0f1c1c9002600e40f181ef006a1d1c0608177048a1a541eb81bb03fa08045f08d77045a254a0f1c86712f5072601c815b8026195a01cc03902b620da0d2c4370e89064e0dd8d6482b7004c3c0405b8afa1c3a01cc03900b626cc6998035196a03046a08d3f062e308a09cc65509ce20fa02dc039006a016c69f88f1196a1f4c71385eb031e377c611405b8072004c02d800101a606cc009803500d604e2069c0351659016e000803901a603044e7889500b504e64e785b9031e1cc43c740d3806a004c51b40cd8fea10c419b405b8026016c540856b037629f202dc09514e213643318a6c8073016c01c80cd006a01ac65a89d71db2013c00084f309ce140424c8aab0e8219540c788971a75016e0008039019a00d4035805b040e225455540cd880e004c1444039806a00e40608cb50107030401a80130f7500e601c806d9a6a34cc0dd8d4080b70204663403993660004009803500b600e41e2831f20ea132c3dd801305121b9c1ba80870db206f438391151541016e000803500261eec3c78a7302aa0e8a01cc0130b9e3b2c00080350f7600e44d58695089e2a8201cc7d30e7228544bd8773038e359c1a88ab4806b0e1406680350db601b402d80cd19fa2d8c0fb83df0072342482388f31a1500e6041805b0072034c030817707960032073c061000214240d282f9026a23cc1ed822302da04e2066c5c10432016c479815b00da03346a68d4f16de189c7f640cd819a12d48e380e6819b07c48d183df055e1d34381833d00ba03348d2406d8432056c036830b010600e4069805b006a0a240308001034a24b42808193088611140ba845d0c8e12a42b1886c83271c9c28081430202110c161845d0c09056e041803901a6016c03081770796003401a808300b600e403080d3034a01b418583cb1d96173417c83db044604d40b6821902733b2c2e686750afa0bd409c852f010e11341b785670d8a072209cc50102b5044e11591aa81a7034c0028219006a04e45ec813901a6016c01c80830a12018401a8bdb17a62f441a38a4f022504e644480350f0204e4041805b007214241d78097073e016c01c8061068e059c5a28a4f18ed04e600080d3870a00d409c8bd90272016c01c8061006a2f6c5e48bd301a629aa09cc38502710566280883310dd04e601a878100b6020c01c85090272016c01c8061006a02542168c2d14f20d74615413980b600e40308d3b155634cc67d80d31a7100e61c2803502b22f4c3c08035010600e409c819300b6172c0f184ff034d078e30f8bb317922f843de811282b300e4041815900b604e40c981a709fe08620d3c2dd2279056601a81590f01064e0c981a682b3016c0f1830b02b21524142805b03c60c2c09c81590a9200d404a80970002467c4ef829483c700d43c0815900b6020c4d9854907c9056610c805b0072172c30f806d240e00d404b88a3072209cc0f18c5c80db00d43c08083006a26cc4eb4039870a00d43c08159006a00e4185806d00b61524518406d82b2020c09c83cb00d909de5ed8adf17a62f641d083470c1616d446f406d807200d45e48bdb15be01b45ec4159827200d401c805b01062f441b481590f0100e61c2803884672ae43138aba839319dc22e864a807300d43c0805b11e600e4041805b027210640e48549050a025c63b8af1233e0bb20e4c03506d204e201cc05b11e6020c02d813902b20ebc01c8cfd1a062c046828347074245b43bb87790fa21f547b4403980b6020c09c8159075e00d404b8001039200e42a441c9968a0e4463b8bcb15e100e6000850103921c9c01c86968457025c8cf415983263ebc233823b02b20b04279864b132a127c11742238afa12cc3874135826a) (ReplayFast.packedGroup 6 0x11c0ea8781009a027459b8071123901366e78dd11aca2dcc1f3807118e5011e3e48e070aee00043c0818d117900ee01c806d004a011c01d804d043601d406c828880eb15dc3a685010886111422384830d6e3c52026cdcf1ba203040e18a73019500ee023803900da00946e78dd100760304026821b00ea024c00091f10975024e5c3800114f2471c55c4075807201b402380250245011e01c806d004a0304023807501260a2c6ad81bf12f5024e5a48b7080eb01d47b9828b11c901d64e98b70808f00e403680250182092c00084d1155d009601c806d0182011c01283fb014e01d407880a3037a071c04985cb20220ee42d092070a8617dc1fc8613226d028e0608f6d0ba6028a050c2a51ab901d6060807501820fec05081bd038e024c80883b9240e0f448228f4302f62f6405688828143030405040a780da030401281930e890096023803b00da030401c80a7004a039474880e9037a03e40728177051211ac20581af001903a67b6874b1baa03a207cd19f01364692074c2890872013a072c0c10a02078c3608443111e11142238341068e0d2424180e501d2281c51940e98e961d446ea8ea11109039628086c123460a0c0ac91cb07190096053803b006a0094175809b01ca103442f8c2681cb025c20a80fb17a90096023803b00da030401281bd01f2013c76c811d208a1efc0748556804b029c02380e5007600e4036811508d6013c76c811d0ffe42242a080e90452008c01284a905f605a4349873904e62dd208ac0c101f316540dd897a81cb0454053c047007600e403680a7018203e40008127009e3b642a089fb0c4e286c24c81390936071c0a980e4824f03041aa818f02a649546f881c70e8625fc2e58b4a81f32e1c2808001111e0d2411940a78182029c0278ed90392150400081270a19029e06080010b2a029c0dd8226814f199c613404780da03040238393038a029c07884e31eda028e3a580a30e320fea078d12916e501d65078074814f03041c981c5014307c400087531105011e01c806d0076011c050804f1db2140427980f105a2071476c8501009e120c07c809b014d03e60e28a3d168903c6060800105a207140788153157503c60e280010c4e03c463d8ab91d8a17ec3a840f18932039409c80f909350286144806d007200ec02380a10f1e071406085010d82110c222848301e227bc15d80a70a620afc04a910f04ed03c651e91a2814f28f459b40a1814e01b40608be10c4e2f7c01c803b014207140238a310d8214040b38bdb08860d041d08277088e04ec304917a81cb29e404d8a84814f01b401c803b008e21e418587270a021524447883313de0d041a382c50ae20e3420d813b1111028656f80c11632189c58b80470f221b043938501125a059c4198341068e0b149078b10808f18bc05380470142013c76c848309ae05f407281c501e228f45b8417d814e011c76c84d7014218bc07281c501e2000455781538bf623aa078c1c5084e37dc0ef91d124b20d1428c82a701e204ae1f78456808f011c05340e581820d82053c0c10e8a1cbc1c940a39aba18ac6b640478146030402385b9031e1a743c7830f0f2625ec2ca868d0601028e0608bd503762f82023c78f008e1cdc750879b012a054c6134047838a03048a6917102d2062c11480470736028c05385a4808f0cd46a9869312c6443c8e1836b093e1d7a01dc03900da030401d80470aee1f24703812b01ca06340be80d9164e01c446340d99e0a37146e78dd1018205dc0f181fd1d223dcc51c8e331f0e06f44fd849b051a2d1c0d785cb01b231ea0fec8bf1576415c54241e3823a1404202417d800229e404e809b15620b6c54240e58f0201b401c8047007605f407281c7037a04ac51985cb20220ee42d086ff0a8640fc3f5839082fb15dc750817d04de2cfc000894682fb04ac060817d043600041aa417d8a02000410d85a115762adc53585d7156904ae0be812b038607563d481c51ee62c9a095cdcf1ba2030409580cb038a3dcc5be84331689070e4968a731e0a2b4c4468639162105f63e48e070aee3a84091800102aa07146e588bc82ab2c54587885b14a9048e000821b14e62952072c7c91c0e3dcc0724047807600e403680c1139e0b8c023812302aa0ae4280811d0d2d055606081550571048e06082e3061605f40e181230989070e0608155098905f65f0862317b90556171816700020d241d1404780da03044e7803b00720c340e28155008e46e42718f6d05f62a843a482290afa1e2c1d090f31355011e0608001008e0e8a0aac06d018205f40aa89b682fb27fc311809717b9055603680c105c6273c01d80390616140449681670c3e110c2228341068e172c79a8aa10cc21132023c0c102aa0c3201dc03900da03040ea85770f92381c023803b02fa356c0df8b710002063455741bf9b9e37441f3807118e105f6023803900da075401d87c91c0e15dc060818d02fa06fc0e1800103c6122c07d8c7283c73fd425d41c381821f247038577031a06fc038800116e62df41348b78837f2ac455d8269156d05f603680c1006a06fc17580fb02f906fe01c806d008e075401d80c100e205f60be81bb16f905f601c806d008e07543e48e070aee0634060800109a100ee3e48e0700762c340e28f731b9605f45b8403b814203040df803b0955011e01c806d03aa)) (q (ReplayFast.packedGroup 6 0x47401187bf208a0b6c20e810109921102176cdd112123332011c023023a1dba011cfb10ffe0af40c284f709ae06f48448019023a000c000801d0046037402283c705d60be40f08035245e337c01cc045072a2d640ef879d0dca00e4086893685d70a5c07f42dd8ffe11cc38642db823a1efc160805f1ec6394417c917685a3336423f8cd68587334c66c8cd70586333a167c3c904390b2e0a680010539087608e8045043a4112164c5670a3e14848448045003a0a72161c7f30d521ff43ea81be858300743df42b9927e04743ff82f5056a03fa029ce8100a50abe27b8145020d03960728e5081ef03dc1ef84831fce4422035c00116b100960358024807701ac01d404d80d60132046c06b01190ab60358b22843701ac10d42a580d6425a151c06b1079038e03580e2852b01ac347428b80d638fa142c06b13c90a0e035828a84f301ac410427780d64202139c06b092d09be03583ec84d301ac13c426580d6128a0a0c06b028109360358df6849701ac58e424580d6410a11cc06b247108ce0358938845701ac1fb422780d645ea111c06b1bd508660359164842b01ac80041fd80d61f4a0f9c06b0f9d07c603587c883df01ac6e741ed80d6388a0efc06b07050756035837e839301ac2ec41c380d6176a0dfc06b0bbd06ee0358690835f01ac303419380d618020c6c61f103905f6035881e82f7172c1d8903f0d5a2072082c06b049503fe08284af01fd02d611880b482d70f7c1ee8cf280e32a6c03841638b16041a0adc56d0d0242720acc06b03e5054e593815316f2048c00a415380062c9c09e815313ba2dc4272865682a7297409e8b2716da01ac027862f079905260358576827b2ebc5b7413b8336172445688a10be904de86087a10611036672f88a101b205c2096c06b1d31028e0358f0480fb12140af807d16e62564051806b091218a43e78f050f923abc3d28dd51bc60d2421d8b21062a0cb426b839507a21c840018a628147111c224812c80fb04dc5c18b9d063201ac0518b790c422e5c33887cf0fae04ec5c583b100fa18ec18f413b80d62de42a58458814700542e480a30d660be40d38e6500fa424426b84df01e22e2c09d8b66826f04dc4ac413b837a242a09bc3190982005409b8b79014603c42c3829309d904de2448629026e122409d834107e20c6c5c68395027904ee09d8b8d177623ba09dc06b0c5212247598f92826f01ac3e788050cb104b60088b78825304743ff870d099e11ec2af84ef05750346068804f00322dbc52e8b6d1e7e048609191b881a33a44094812101a2195a090c3790ba2195c89a846902421af2094c01502b62d62068c46901a1049e5a48b7e824702ec32b41198a0226cc4e386b106e2082a07dc15d0309013e00c8b6f11e62dc45a488f301f600645b8804f21b601ac502800314b9013e0278137169a2db2027c0fb02be23cc0018a5d009e2db44e38656809f01ac5b888db009d0456035860b03960e848bd40fb81ae2d6207cc06b06f9035e01a80d680d716fc03580190b82202a035c06b0b82287a065c155161101ae07d81ed01f62ed48a9811501f603e403583191fbe3ec40b5848301960ddc223834b1d5d045607d80f922a601ac00785b3022a07b418c8fdf02be140c7d880f51f36046426180ab09521dec35c85630a9a00cc096837502060c6c2f88992822b03ec6a88b6901f7454c1d2814901f6027408a8cfb1a6e17144798d40822b01ac2d982ff10ae477207dc06b1846215c4ef40f981f203ec08a8c04823f0064670411581f2454c25681151166336a08ac0f900d616cc04d809d18aa338417f801919b903ee66f80f981f200d438d85bf006a32e207cc0c1147503c626f83bb08d903a635c81d9046e047c16440e584fa0a040b940a79cba22ac0f4406b8b7e029c01a8a3b00d603042e08cac814f029c00185c1153d036645688a11eb9032e2e08d14815b026c60440a78b823332051ce5d114205c40ba8239115901b6060806c8127171c012407180e22f1203ace0d03224572038c0951815013e1ea89c8809b1b447ba83f6808f11ac322851c807321046684025807201343e98739008e0094027809d042a21cc0b18b36809f0024012404d808e18ac01c80c113d9011e01c8047004a006419088950251011e01c80c1004a00641fd858300122dcc0238d5121e6357c4c0818f17cd011e0128019007200245b981ef018235941908129031e1c1434684da807300d45db8025807200941264039804a351402780470182353c01c87d30e721b940268b0b115e14042d08d491472071c5b78dcb12bd013e0128d43004a011c06080390aee1f4c381879b0dca013c5b78e33099a26a2027c025008e00e444a895e809b011c01c8a72807703ac2bb4039804a00e401d80c122fa351201cc025008e03046a786231a9600e40388d4280730094023804d16de03046a786271a9a188c6a581ef007200946128a15013611ac0278ed918de126424f84d709d615c403a8b0b21121ffc114908505f602242ac4075860237cc1d3404d804a011c0608d4f0c46352c0268071984a285404d8ed90a0231ba026c025008e03046a786231a96350c0268b0b184a285404d81c918dd013601c8025008e03046a786231a96071450a8ed90002135c55683012096372a023c025007700d465b4025807201b406080250076) (ReplayFast.packedGroup 6 0x135c079869b0a0a337c01b8395008a087421185f303c100de72a8ccc805b008c2838184803f04740168001244e27dc143800d0ef6007c11481bd009203040b482ed0e6900b6000811d005a022402f402d828a008c006877b0002007c7468229001206f408e802d006e00fc1658571088e04cc043847b008a191c1ca83bf1d12106c2d88b2d01823a9c01c8cde807f00b401b800d0ef6000400f8e8d057a08a408e856d007e238411f827f127e11bc265804300bf017c0224049804600343ae4043800200240de83950bde16c40068023034a06e40bc835900ca44b4040403f801a0474062908701860b3a016c1450046003400f82bd000204740c2850700be01a4022901108120edc062847121121354325401f8002003408e87ff0e1a2ef400f84771cb2235418182fd03c2083c14b922701da051432a401f80020034011811d018a077400f80890555007e3ff811d008a021c00f803100be1f2c14b9226803f047402287ff00462ef423d851f00be0402006c11d001a007c0808143024e007c406811d001a04040a1800113ee0a440d68023208a27f471a8089061208c416e401f805a003400080350046047426b801f0ac213f42a39227050e00fc8228e35072a001c66f8ce70252012466681e31cf100fe00f8547244e0a1c27e84d7001a000401a811d037a076c0eb829705ee001c72c823d19ce333448481d50e9d007e0068001023a007c2b3851f0539007e0219045001a00fc042801f005a008c2838571177a08c4414829b1149010e006803f010a00b400080230a4221c4283815d219a0bca01fc01f005a0034000811d008601140ed852103460f2200fc00d0002008c08e85690ada04cc043804508220a7400f847b0e1a396c917402d801a047401f84fb005a0eb409f402d805a00fe006811d020203ec01bc06922c500b6006800700c200d4011811d09ae14142778571177a08f41718ce7006e00b40224037801a001c01a8bbd047a339c282802305c6135c030859d003e00b602f9227050e07bc4088036803f0474021800d046222940a182e500dd0036011811d01ca02d400f8043008a076c0eb81850a4200fc1e4800d09f63adc1db82dd01ba05b40169088807f14842b183ad0a0d003608e801f008a039402181db016a075c0c28521079200fc27d800d05d60bdc16b8e5902da0b940c485850d9d00fe08e801f008a02d402181d700460e540ed81bd01ca00d400582eb05ee3964114823d05c6339c16184bd16b1007e05a80e50046047408d841d007e38d407d852105ba08dc0e8801f000a05aa0e8c11b016a03ec290803f083a039401185290792426c0bf9089058247d2094c08921360a7200fc11b007e38d420e80b501ca008c08e8129046e007c001816b85d60be4048401f823600fc00f800c8237087408d80910ac615b4101411b816a41140ed81bd006a008c08e80031d6e0074844870d088e08a41718ce716b212f416840b5823a046c05a80448237047408d855f0a420aea08dc39503da074408d811d1d6e00d40018b59180a0014072802305ba08c4414880d244e488426b812f19be077c3ca816b1c420b5402e40b583da074408d811d003a02d4414858b244d07b608d87bf003f007c0b8411b81ca04740f682210ace15b483882bb0a0a0f240ed817f02361efa110c1ed04070394011811d053a0aec28f847b047a48bc38682811cb107b60728023023a157c2b084fd0202154414e916308f647ec10140e582ba07b413381a30ac213f4406829301ca1c3411888a5061208840f441a3823a068c1de89e30089099e0ae8a9508560a4c40684f109fa0d8c18e84e9063507b60ae818503da1e8c27d886883db05740c280230a8a12420f1c79903ab204c01bcce5006e33aa0d2c1fd0e7205a43ae414f8abe147c15d40ed80462034913851f141902262b38527053900b601f85910059008e08e802311e614040f1880d02020004076403999de33c457a8cec80470474011846508be00e40d28045011205141e3814300860004235811d018a049e45282310c81031613382b081130474011846508be00e40d280450002489c8318101096201bc16c89f68073008c235845f08ca047406281d500721d1c09381bd029e011400e80890e1a15c411484f713de273c0f6414f824e00e4062802308be053c0628277056e48da13bc11d101a03fc27b82f505f20f1c0f0414f88be0474913810109ee0f1c0a741278046117c2328019023a0bec2b884f713de1294222403983aa047401c84dd02e100e6093803519be0754062802308d6117c2328019023a06f407d84d709ee15c4044803883ab049c1bd414f856e461c14b4127802a000c09380d903b60be4916412780060054062802308d6117c2328469088e006408e82030d7e0aec2b884d705f606f40e881d705d60bc417b82d70c32396434282291cd20b940c48585139e0bfc0ea81271e6e0c045628d91221235ea093c019029e0c04186827707ba049a186c30d07ba297a186c019073203e4560430180320c0413b80f9157d07560a48ea103de1e5c100830f061a26244c381d5130a163c49142ff83de1e5c1ca82ff061f077c55184bd14c50bfe0a48ea103de1e5c17f830d829e43240ef8301891e12f45c042ff83aa0c546be8d8108fe35fa17dc7bf083a4112178c5cf1cc9008e3ff908904fa))) (q (q (ReplayFast.packedGroup 6 0x337466d829919c5014601b80c100a1014e01b805319ba00d406a405380da00dc0028ce119b6338c0298cdf069e2bfc00e8a9a80a700140cb8cda80a300d43328093195100de01b916322fe0eac3bd800b00fa014472f8007105248c442e4051806e23cc3c04037800a1dec01b805501ea014c028806080ab487c001815f00aa0f8400380830e9a052202ac15f00aa1dea041c15f0ef600dc0428005085e120c7ef83e103e2378c1f0808301510216002805e80ab01547ef40838196020c0f88de3014637540428d3904ca354a042c3210c3a3cc45a88d3e810734dc6a88d5d0736086202fcd471a962c2c6a68d331a861874310805e80ab129c02a8fb101b2117c36684a880fb074c026c19902e100de00e81db02fe079c01b90bd219a0664026824305ea423c09d404d82fe06640ed90bd009901c600285c90c7e3b2c123406f8b02067c2cf86ef0b5501a62cf824f0b55014672f80d90b920044359823d08e23994028864c80c31dec2e48e65002203d40ed800506e6196c72e88a1034e13c436580fd0ada11f202fc39b02590176003817303fe0bdc1214059833e235c299817280ab00140af824680a700447388e3506e50136847876c806f00743bd8e710b92079c2fc90cd0d72090a006cfb11fbe130c2818005001a076c0f38037219a27342408125048500de2e4857b0cd244f2002c04d000a004c060803710950136002877b006e3384002877b1f1100de002877b0032271c04184ac800b00dc0028fb108b63f7c28189c7136600642e4815f0632001c01980ab0a620f644c985f10636000c1ba8563057500de0028009938e00d42564005806a2eec0268cdf00d2161c6738071001200dc002806100aa0d4402940558c4a3382029c0350ead00de1e0894b109d00160268035000a3372004c06900122a5401b81750bfa08dc3668308806f1b34450400989fa15842b1800500e201a400e804d17760dd418d831d072a00240a287cb020e0afc143829302ea25940de9143006a337c0fd806f07a200da004c005009a00d4034858719ce2eec66f8b5919ba33843128910800b013401a80690b0e00745dd8cdf000a0fac0048aff00a604bc5ac83e1153201cc0f7870107ba0162029c07d00d200d40268bbb0b0e0fac0048cdf0b92014c1488055061207e44b5839516b20f840f78797151d015601a804d00d200245ac801d0b0e0fac57f83e1000a43340de805506360e5454c8f590df207ba02ac3391cc5014e01a804d00d200245ac83c100ba0b842b8858707d60f84002807119ce00740298b3b219a062c02f85c9063617c402a405380d201741708053020601f401a804d00122d642c383eb07c200140388ce7003a2c4c45082bf02e20c740c5805f8682017c54c407d80d20f0402e82e10d9a15c2038c0690352094c07480df0782009c0a384fd020d01a6026803500e101864038cf880bf017c86386f10145017e58b822b16210136019815f177617247328e9f00be0bdc17c8293045e03c41f0800700fa080402680030116028c14587e707ba15cc0d781f510c6346c68b86711a390136003806102be1724732805f052603c41f08e9f177601f40fe86e501461f9c42081f5037a05d40b8822903160a946ca8d93009a3642030cbbb19fd017e06c878080bb0d4c05b40498906135c1114045842e16aa021c9c7003228544e3803500862754003842d009e05041ea89c703ea0704144805d0dca140c09792290b31010e4e3823b12f500e687689ce8063025c62a40218ef62f0200fc02519b9007600f87bf05f6008400e80310e1a011416092271452024401c82f7008500e6018801f0e1a0b0408e8045004227dc9134031803e0074822805f05f61484070401d8042007c82280230ace15845de805f0a520ecc018801d244e0124844847100720532024c01d244e007c0248bbc803b00c4010801f177a1efc00686bb056a289412082f908e248b400e90888063008400f8bbd00be0034018896121121aec15a84710481017e010880d056a0612018c4d5177a02c4011800d003e159c01090450a520ee44b082b5134224fa010c01f004200c435089608063007c17d802109fa003402f803101860ae202fc01f208a0e54006877b0042141406b8cdf09ae077c3c98de305f6148427e8571079208fc15c8447062a336a010c11d0202011400f802100be007c17d85530061011600f82fb208a1efc3ff870d177a149c1608571028a02441818e5080430474080801f0042011402fd089009309f416d4045901a0a4c148811d0202007c17d90450f7e003429380450612090411284710eda15c41e4855122c5011600f90450a4e008c11a917708f5008608e810110d6007e00f82f50042203414981848043151401040438002394201fccdf005b009467f4021823a0b24010801f05ea00b414982e9244d00e617b82f5001a008c12082dc8043003400f82f505f2078417b811d0b420ee480884ef09f6011406d8417003a15c4844870d08e2399a00fc11d003e03fc15b82971752008201bce571999008608e801f001a1dec0de80ff050e0adc14b80d700420e5466f803709ae0aec2a98100804300e400f8023001a047407f82b7052e011410e907103c20c2400e802121121c340a7823508f6158435082ba8073007c006877b023a03fc15b829701ae0a1c0de85630576) (ReplayFast.packedGroup 6 0x2aec07a8ab9132e02b201cc077069209a403b877b001a290c01c80bb011500e601c85cb0d29022e006897b01ea43cc496811280ef01dc013877b00be0034103913103e607f43a688050dca022c07e8249011e03d4183408f8b021dec0cf8d3f0662308a045c027001a081c69c808b004e03d40018d3506a22aaa045c0271a72003410381f3100a34f469f80bf0cb101de02c8081004e01d605d89d680bf017c02c802719f600640698ccd001a46ec07a800319fe290c54f405f80ea33fc2e5805f07a23c9450f405f80b200640698ccd004e017c67d4075804e33ec02c801901a633341ea805f82fa000c54f4059804e003402c80251a1633ec02f8a7b014601d45b1810507e901d63f387b080bf0164012805f1a0600346858075068201dc5b181f707be411c684887f0d26120c0c58af280ef0164012802719f601d41a483f480eb0164012805f1a06009c67d800d04d246ec447887f240e135c241802d04460f545b180c307e9017e02c8025004e33ec0068191068e042c03b8cff16c6172c8b080f902a21ce453d888f0fb603cc22e807480b3009c0b0877b00b2336c02f81fd0dca0034675801b011601ae66f86c118aa0ed4035408b82c21dec00d828300d5017e02f81610ef600348d08023240e024466f405f804e05843bd805919b60034671834700be46840458aff038a0ffc5ac808f0ea23a840758efd0626337c1ca84470b9617b2047c1c5001a009c66d8ceb04e63b143468c55049a1b0466f408b82c21dec0708c55003a12b202fc02702c21dec67180f919b501660b0877b1999009e02c89d5004a017c01386731366003453d802d051600ce0008b62804f009c02c80331366003400f802300c605ec0458b58804f016401989b3001a017c0118063153205ec66f835119c60164029803313663334006802302c207f404d86e5012a12b462a80930782009c1398287055d018e00980251a162f2454f8d07031e018202fc01f00b300cc0b0877a8067017c003805f00c61dec0478059133a118422d89b30b0a2b9c548857107760c6c1a089c7001a09ac0ec81d3125e0404241832b0f0637442bd85e7037a104c210803301ea00640a990db0b2a16e4216878f12f6242403982230d162192047c00300bd0166047805900be1dec01989b3033e160485e88d702e6074c02a82310191016602f877b006626cc3d082df011e067c2c090bd00b203261c080c9226902b60038152811f26cc006805f00c61dec24e8011139e001c145815280c7017c00c80631a861ab450a4063936600646a5800d1a9e188c67e890f000e04f202fc9d50032034a025c5631fdd003600689c7000a0a22008c019016100360068003002200d400288b8801b23cc006401b9532041400f400d811e006c00685c9002200640318e6500be012c1f18105155d017e6a68d471a96017c30e91cf0455012e521804b12522aca047c00d0b92004487688f300c700d466f8a991486007a00dc0050c7e0a22006c005001a18fc193400d803617240068e6502be00646118d3d1a7e34cc69c81591555006e001800d801a00463bd80050022018c0608c070035018e008877b0032034c65240118e8e03043bd8063215e337c08f8005003600446738019015a03040028a670c420a5404740638ef60304241806301bf23cc66f406381821dec002801b023e00446738063003202b4142808f81be2d62031c62114cd00460088a4d08ba018c047812519bd023e31f84ff011d049600884470d66398c31f80190b12023c30884d70dd60e54513411f800a047c00dc8f30035047e77280c10ef6006404d88f319be302423a8c0c804729ec012802319d504762808d2882370184594406f922a01ba083c15d1cbe22b40f44103833e160400c80ab016e191c33e84431f9e110202ec05d02e205cc860899b1d160be41cb410186b619b207ec8d7217a07ac0de902081f726cc57380ab217903d62c290f281e713cc09c40f199be23cc67540c7848a086412d83d702a6031a036c01300d903b666e8a9904f23392074c19f0daa1474265869281cb02ec50a401f8032007c67e40e18136014a06fc1050136000453a40dd9186147206dc047142903560c883470baa1fc43bf82710fb5032e00c8b6e818b0f5c3c4879d1006390c49240618c460182061c18f228244243bf84471c0e09ea05bd09d243616aa05acabf14c62b145638abd131e14fa058cc27155e354c6ac8d5702b2350a055c045033e16041c0921b02b63e12054c56d0d01011602282172436427204bc3d50849024e57f801d004102465ae84ac81170a0c66f4045833616040224089938e06ca043c0d713d102162c3852c810700d466f407d804a0952024c46908820124221407198220a7c04a801d178d01b64d98bcc80a30144667406190ea07c202ec30305fa07948664053980a009460940519366339a01dcc290032309201bcdd103dd008e3118ce6801b00d466d4005806e172473280511f12008c0288037000a172402988f31d9601c418c800d19be33a46738cdb199a2bfc310803a80a701440298ce080ab430402e4053863200da011c0370ef6014c02880050b92338466d88f31d9601c41238cdf19d2339c011862110622bfa029c051023e3372028c0c1006a00dc2e48081249e32da01bc051003200dc06b871680a300dc002805300a2)) (q (ReplayFast.packedGroup 6 0x2efc81487330e723754062833d04da337a024c2ef0092337a01fc623127601842419033177d00e60c8803f0c46291c01c801316c900fe06b8b6b010e015c1ef91788073188c523811a803718bc006801b1a1e333c0608067036a1cea00dc001003607c43118039002603045e78c2122022aa201cc00d19ae2a5c0ca80f0803718bc70387c10036188c01c8191002603048148bce8073003466b8a01152d006e006801b19ae06d454b401b8182018a007c01b001e30ac04a8bd9003a1d8200dc0391622003e007804b0072006c01f802515fd00fe0378afc8037003c01c8b01001e0d1c02580391102001c569400f807e003c025806b00be016402f88f3004a2d64000801b23422e1c45c406f806a0354040406b801e012c035877b017610b2035c06b01020354666406b806a333202cc77b000e048a01fc3470096016401f800719fe08445b1403f841a00fa02cc059007e08340254059801e1dec0038123068e2204025400f868e012c0078059006a339c0038b79042201ac02f8d2480d70d1c479800300de086c4408a7a80bf0f7c03c405981021dec02f8ce6801f012c0078081041a1dec02f805919bd017e06081910baa008c0f8400f8096017c1a3806b001e01fc10880d080ff012c02f834700fe23cc07c91b90c4614fc0fa8d0a80ff012c00c90db19fe2dc403cc1f5039d01ae025820d009601ac02f830b001a0064001806f1546298c0fa80b480df23cc1d180f880d7017c01a834716b20844041805991e60164038405f800e00d410680f100b3188c07c404b801a359c0068d0500960164006800716ee07d470487831e360a9202cc03500b1012e006877b0096339201cc05f004e00e40068d6718ee01ac280800311a62ad2035c30b0e120cbc6aa405f804e00346728027009700340128d04804f00a40e58027074200e4088805f00960c5411387790df237443ea8261007a183c8b98455040a103c15982cd051e1d8c385884100fe17fc807404b83960e84319845108a61c9422a87e30fca1bec372803d22e60a9c025405f8052072c1d08027022200e44f88a3f00f2085437e86e508a2114c355803d0c1e012e08b82cd1cfd00be0128c548053009c3178039005e135c01483a1204e37a40ab8a7a805300bc01c8028805f110c1d08447062a1de43cb8809004e0e8422383150c5e3a8467f88f314f63ca2013c05f1a0e0e840138447062a1de43cb880900d6009c23583a1088e0c54750805f00720c2c017843d009613fc28088c318d612fc634404b98e201bc28184bf10ee349a017c06b004e0e8422383150eee375402f802f061633fc222848308c611740068019067a2d8c162838d122e19ec3dc83cf0cea012a035c05f242e0e840138447062a1de43cb880900be00e4447802998ba140467f402780be0e8401c80270886110426b8483049a00a4077806a80530e84013831100be3a843bc8797011e110c26b824d00723174221800d1f6201bc280851d097e349a013c05f07420d241a3808b0d4e009c6978aa7012206fc0de81cd1d6232ca013c08b0d4e0d1c1a4834100be0e842218027037e06f40e6802906f202945528caf006a40ac66a40a5801a029434c85ce80530e843538027039218240df81cd037a1104221803900d608cc01480a59cca020401a8eb1152d00a601c806b0a8200642bc87590b51009e22184d7007200343f187d50f3608e4035802700521472013c0270885022e1a3805f0072022c3f187d50f36024422184d7047201ac9028027804e07ba048c7e30f36023e01c80908117017c01c808f0f36022c048cc670886135c28082391a49022e1a38341074200e400c84430882135c2a08239011601aa013c02718d231c431384ff18d5009e7d88501004d023e1a3805f00723ca422184410906023c04880af2375024626b92050c9201aa047c4410906110c26b8c670a021924692408b8466131a037c503023901ae690850118c5017e1d080390396017c035803d0df61f8c22a85170ea2183c8b982cd05521da431b86ae80d7017c1d08039084e01ac22a87e30fca3a84372831122e60d14153806e80d701ac05280b880d70acc1d0806b06220d14037c0a50a3204aa035c3a11d421da202fc1cb074200e418a87791d421be46e887d5007a183c8b98455059a1da415986370ea901660068ce48073016401c89f880b3026c22588f3184d015e01a800d092900e650e800d051a026c616805322e61d4475083fd000629e2018c581033e399485e85e30701009e69486271a4d0036018801f0ef600c400c8cfd0062006402b800702a600c400c8059001a353c02f8d430b9600c400c8059001a2cf401c8d4f004e34cc007805f1a8640fc1ca82ad1a8e01bc85e405f8a9e353202cc00d003200c46a780f51a860164003890f02a501660188019001a353c31180e51a9500e6018801904c500c601880590032034c01c802719b60034675805f03fa006c3728b4900d500c602c801901a600e4651802719b60034675862319ce02ec0188a990116020c1ea844b15fe48040718ce28117172c0c64031804e016400c80d30072336c0068ca319d6188c67380bb1782290c66f85cb0c3e00c203bc723018e2aca01cc0030ef6003401c8077074602ec2dc4077801a00e455d805f03de01dc55783d509c22a14003838f02a501de02f800d0072) (q (ReplayFast.packedGroup 6 0xa405540218012009c02788f30041009e00d8009002a003447980268047003c00d8009002a00342be91ad0046009e0038ce519be275466d8399113200ca011c00f003602040048ecb0afa46b4008800d009e00840cf88d7217a068403d82e703d1008600d8081003e0054007800d0032337c0fa81c113aa1b9466d81b710fa03b2004c01f002a003c00d8009000633ac010808103563ac40de800116b2265c1ff83df108233a41a0874b0afa16b43f38bc28043006c00780150012000c675800d19ca007c0e3800116b2265c4208ce91ba207bc25680470045002600d800f002a003401080090b9e009c66f8ce51d9627548d08f3f19b5009e732800e80430054008800f001a2a643bd88d7217a001c03d8a79013616e400e8a848013008400d821b0042005400489b319b601d43bd4009803e0054007800919b61dec0f790bd1ba2001c0de884116d90026007800d001203ec3bd40098dda007c00a801b001a33946758ce70d523c7c0f888131c0e0024674899703762d641468089005e271c105807c8013003c00f800d15220d944e380090ae223dc03e4021801e00340108027040e273c3768a9106ca1c7c4dc8570804f0054007800d1366336c4d180e90ef5008600d830b0692223c0108015001e003467591a10c46339c02380dc8043007c00d800f0ef642f400381bd07fe048200fc015001e006c0068d05199a000c3bd8a9f000e03ec5b18c1319f609e41a48cff0136059c62e401582ee009400a801f004200740708c5c8043003c00d8025002a33ec00c80d3001a341401d802d0182342c5e485d71a0e008454f821b11a6037448f4021801e009400a8cfb0032034c01d802d0182342c0bb801100022d8c02984b90136342462e805b0a02058a00ac019001e034c00680251a0a03040104011801e006c00680150102009c00880250182341467d80219a1626cc0098d0714f6018c5e486a903e2094411687c71fc50046013801b002a02040088ccd19b626cc673803915fe010c0788b93138e0082021c01b002200e457f802719b626cc00a8ccd001a33944048793138e381c03e4039804e00440078cdb11ee0f0c12f85a3138e0a22019c0011531009e00d8033002200346728027002a3334029809b005e02540494033803600540408249004a0304685803914f6092c4e18033153d00ee00d8025001a34141cc82c707aa2d8c80783f48073003c012800d0022097c023842c802b00d4008800f0036003400c8ccd19ca00540d58a990072002466d8027020a0d245218aff111e337c479850100e2315431180f719ce2d6405d80e68073004412f40158022003c0068015026a097a00ac01102e609d48608243003600d40068ce5138e336c0138aff003a22e2008c00f001a1dec0cf80150022095c12c8ae703d200e400d800302ee003400389d1009e2db45bb91b9011a297201cc01b0ef6003c006801500222b9c12b819f04b207a400f90bd037a0ffc1a0859f026e18547c240158ef6003c0068e65002a1b5427a80e8802b003c3bd8015217a003c3bd819f001a011412e817305f2266a00ac9b3001e1dec0cf8581001a006405382f9217a05cc05b80150c3600e2014c9b300361d2c3728dd503820ca469a8349155d007e00d800d1a0a33ec0148b008037006c01d8357003e003c00680190ef6067c85e8007037a05cc08180cb167a12f201dc01f001e003400c84270076010c3bd819f11ae42f4003821300f6015404d801d18dd010e00c800d01b5006e1ab800f003e006400d825704b2010c699800d003235243bd819f03d22c2c85e8137000e087c0658a490b3d010e573877a8037007c007800d002226cc00f800f001a1dec00c801b00723e1485e4039833e000c2c080688037003c00f877b007200340088015003500e60cf85810542427200dc01f001e1dec0cf8172802b006432380ce80231dec0cf8581015601340b7827507020044054861a80231bd41c0400f8032003c67e800d001e00646a4800f003e006400780111a8e182c4d980191a961dec0218d4f0c460824354826f0f823d9c46e4011801e003400c8011003600e46a48d331a8e012465b80150296257a024c019001a35243058007019607d402488f31a86436c87a4049800e032c00c8d4f142a007405d89a91a96188c1af40398022003c00680191a9234cc5858d4703960e8408a8933088e1f8c3f2844301d61b946a1917311e614044d4401b801e007a008c357001f00e4008804b00920044027801b0072003c006801900ad004601c80490036003c00889c700b1004601c8049002a006c007800d0022161402c857b00a2173a02cc00d00322db402bcd3b1a722204001861c802300e402480150036003c00680111366268c02b81228023012400d800f00b200444e783d52262100404b874d09ae0e5422283250635016600680cd16da015e0fa83df021d004601c8049002a000c008805182320a22025c0430ef5012600380398072003c01fc9d519b500e6012801b8036020401c803f1366010c53d403f801a34140f78f1b1a06182c01f83df032500fe00d8081006a33340038b628073003c67d401b9a06003c0b0877b0036014467d89b3091a01b200dc00d003600e46678b5919ae182c01f804919d6188c35481f10e5a1f7c3e385930c7a070a024c0490a5500fe01f8ceb0092) (ReplayFast.packedGroup 5 0x40128028800300543bd8161000a1d1c003803500062a6c0004007800e0006000803500063382003c00d000700b4001877b0ff611e471a823d001e010405e4003805a002c001800700260024008801b004100260148001003a005c3bd800b0006001c00c8013001207f4145809d0dca354407e83331aba1d9c6af401d8052000400b877b0016000c0038019002600246148c2f0c4a07f414586e5184e03f41998c2b0ece30b200bc00314f20004001809d15610046000816507c20b8c2c2815f002d0026003800b0006004c3bd80090b0242f40de80110052006400e8027003d007625e802880330004593400980022c9c01480010012096400882570b0a004c3bd8781118e0364010830510c206640b881bd002e07bc51f86f9050e03fc08480b3063e0e5401e87a8802f00040148065003e005c243838a80130024008c01900590026000801307c200241458781118e02c400e89dd0302061c0084021820e1dea00fc00105c646b404c40198ef615740114005805e1d1c01980050059005e00082d2800b000c0008029002e036472f8019000a007c0cf922f05c600c412c803701f9007e0008017003200740038153000a007c1c982e307f602844418e350b0a43cc039834d037a3e643a2401f802e006400e800702a6007c917823d0316052401580a31baa05240058013128201dc9298aae803f005c0f88de30292006400e802b0016007c010402b8b96002c009894102a1006e00083e10d960b8a00bc017003600ac917823d1cba0674430401f8002004c4a090d302a9005e00b800b0025005e0008017047a397475d8861003a231a00bc007002e007c0f88de30002231c00e87ac803f00040b2801f00060004171806504f2026442b88c6803f00046af401780520004001819f217a48bc0058007037a004c00f8065002e059200fc0010016004c00180391852000404d801f1562357c00e808d161d00e60cf922f013e007c00e802b813a00aa019c001106d00be3a3802f0e8e00d47c4402f800200d4670402d80021e02015cae5185a0a8c61740298002202a011c023001d009e086880f07fd008e3c687fb036200ac26983bd06e900860008bb4803f0004509401b803a006600088c6802b3e240008ce0802700041ce401180ba1dea007c479010a04c2006c0131f1100265bc8b3714ba2dec0ac8b7480030054004800f02c21dec06f800f003e005400d800d02c21dec67281c700222d64000801b002a003c0b0877b07aa2a640c1803e80232114062400f8012007c008800f0036003400c80810046009c0278021000647ac85e80fd21b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30690 : (runProg 6 (evenMask 217) (s30690,get4 s30690 0) p30690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h55 h66 h67 h75 h85 h89 h114 h119 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s30690 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3852,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z6305 u25 25) u89 89),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2035 48),(R Z7313 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R u55 (R Z2808 u51 51) 55) u63 63)⟩,⟨⟨Z379,Z4959,Z379,Z379⟩,⟨(R u96 Z1456 96),(R Z6778 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2188,Z7446,Z2188,Z2188⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5293,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1650 96),(R (R (R Z6971 u25 25) u85 85) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2339,(R (R (R Z7636 u25 25) u85 85) u89 89),Z2339,Z2339⟩,Z3385⟩,⟨⟨(R u67 Z970 67),Z5775,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7129,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2605 113),Z7747,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3879,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u96 Z1244 96),(R (R (R Z6450 u25 25) u85 85) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),(R (R Z7342 u75 75) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u49 Z2895 49)⟩,⟨⟨Z459,Z5058,Z459,Z459⟩,⟨Z1519,(R Z6819 u85 85),Z1519,Z1519⟩,⟨Z2229,Z7487,Z2229,Z2229⟩,(R u127 Z3147 127)⟩,⟨⟨Z704,Z5380,Z704,Z704⟩,⟨Z1765,Z7017,Z1765,Z1765⟩,⟨(R u112 Z2376 112),(R Z7661 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3456⟩,⟨⟨Z1024,(R Z5982 u85 85),Z1024,Z1024⟩,⟨Z1943,Z7162,Z1943,Z1943⟩,⟨Z2671,Z7803,Z2671,Z2671⟩,Z3677⟩⟩,⟨⟨⟨Z293,Z4789,Z293,Z293⟩,⟨(R Z1355 u89 89),(R (R Z6522 u25 25) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7383 u75 75),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R Z2971 u50 50)⟩,⟨⟨(R u9 Z515 9),Z5155,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1558 96),Z6851,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),(R (R Z7519 u25 25) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3206 u128 128)⟩,⟨⟨Z749,Z5459,Z749,Z749⟩,⟨Z1818,(R Z7063 u75 75),Z1818,Z1818⟩,⟨(R u112 Z2428 112),(R (R Z7696 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3503⟩,⟨⟨Z1099,Z6063,Z1099,Z1099⟩,⟨Z1967,(R (R Z7216 u25 25) u89 89),Z1967,Z1967⟩,(R u55 (R u49 Z2694 49) 55),Z3761⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4877,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R (R Z1412 u75 75) u89 89),Z6739,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2167,(R Z7427 u85 85),Z2167,Z2167⟩,(R u127 Z3031 127)⟩,⟨⟨(R Z612 u75 75),Z5213,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1604 96),(R Z6917 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2315,(R (R Z7581 u25 25) u89 89),Z2315,Z2315⟩,Z3322⟩,⟨⟨Z883,Z5582,Z883,Z883⟩,⟨Z1856,Z7100,Z1856,Z1856⟩,⟨(R u112 Z2473 112),(R (R Z7715 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3591⟩,⟨⟨(R Z1143 u85 85),Z6174,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u55 Z1997 55),(R (R Z7247 u25 25) u89 89),(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z2763,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3861,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1215 32),Z6315,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),(R Z7323 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2840⟩,⟨⟨Z392,Z5014,Z392,Z392⟩,⟨Z1480,Z6786,Z1480,Z1480⟩,⟨Z2203,Z7455,Z2203,Z2203⟩,Z3112⟩,⟨⟨Z671,Z5305,Z671,Z671⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6982 u25 25) u89 89),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2343,(R (R (R Z7641 u25 25) u85 85) u89 89),Z2343,Z2343⟩,Z3395⟩,⟨⟨(R Z984 u81 81),Z5794,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1905,Z7139,Z1905,Z1905⟩,⟨(R Z2626 u119 119),Z7762,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3651⟩⟩,⟨⟨⟨Z185,Z4742,Z185,Z185⟩,⟨Z1307,(R Z6470 u85 85),Z1307,Z1307⟩,⟨Z2084,(R (R (R Z7346 u25 25) u75 75) u89 89),Z2084,Z2084⟩,(R u49 Z2907 49)⟩,⟨⟨Z471,Z5078,Z471,Z471⟩,⟨(R u32 Z1523 32),(R Z6828 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2240 u75 75),(R (R (R Z7501 u25 25) u85 85) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3163⟩,⟨⟨Z720,Z5431,Z720,Z720⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7041 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2386 112),(R Z7666 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3463⟩,⟨⟨Z1030,Z5990,Z1030,Z1030⟩,⟨Z1951,(R (R Z7176 u75 75) u85 85),Z1951,Z1951⟩,⟨(R Z2675 u114 114),Z7810,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4803,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1360,Z6570,Z1360,Z1360⟩,⟨Z2144,Z7401,Z2144,Z2144⟩,Z2991⟩,⟨⟨Z522,Z5174,Z522,Z522⟩,⟨Z1570,Z6863,Z1570,Z1570⟩,⟨(R u112 Z2275 112),Z7534,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z773 u75 75),Z5469,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1822,Z7076,Z1822,Z1822⟩,⟨(R u112 Z2432 112),(R (R Z7700 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3517⟩,⟨⟨Z1104,Z6114,Z1104,Z1104⟩,⟨Z1971,(R (R (R Z7227 u25 25) u85 85) u89 89),Z1971,Z1971⟩,(R u113 Z2712 113),Z3765⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4899,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1420 32),Z6749,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2171,(R Z7432 u85 85),Z2171,Z2171⟩,(R u127 Z3042 127)⟩,⟨⟨Z617,Z5225,Z617,Z617⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6924 u75 75),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨Z2327,(R (R Z7586 u25 25) u89 89),Z2327,Z2327⟩,Z3335⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5695,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1860,(R Z7113 u85 85),Z1860,Z1860⟩,⟨(R u112 Z2478 112),(R (R Z7720 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3615⟩,⟨⟨Z1147,(R Z6186 u85 85),Z1147,Z1147⟩,⟨Z2014,(R Z7294 u75 75),Z2014,Z2014⟩,Z2770,Z3821⟩⟩⟩,⟨⟨⟨⟨Z158,Z3869,Z158,Z158⟩,⟨(R u32 Z1221 32),Z6343,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),(R Z7331 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2878⟩,⟨⟨Z404,Z5022,Z404,Z404⟩,⟨Z1502,Z6792,Z1502,Z1502⟩,⟨Z2209,Z7467,Z2209,Z2209⟩,(R Z3127 u63 63)⟩,⟨⟨Z679,Z5330,Z679,Z679⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6986 u25 25) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2350 48),(R Z7649 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3434⟩,⟨⟨Z993,Z5848,Z993,Z993⟩,⟨(R (R Z1922 u69 69) u97 97),Z7149,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2647,Z7770,Z2647,Z2647⟩,Z3660⟩⟩,⟨⟨⟨Z261,Z4751,Z261,Z261⟩,⟨Z1347,(R (R Z6494 u25 25) u89 89),Z1347,Z1347⟩,⟨(R u9 Z2093 9),(R (R (R Z7351 u25 25) u75 75) u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z2950⟩,⟨⟨Z501,Z5086,Z501,Z501⟩,⟨(R u32 Z1533 32),(R (R Z6832 u25 25) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),(R Z7507 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3182⟩,⟨⟨Z735,Z5435,Z735,Z735⟩,⟨Z1797,(R Z7053 u75 75),Z1797,Z1797⟩,⟨(R u112 Z2390 112),(R Z7681 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3488⟩,⟨⟨Z1039,Z6006,Z1039,Z1039⟩,⟨Z1956,Z7189,Z1956,Z1956⟩,⟨(R Z2680 u114 114),Z7818,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3724⟩⟩,⟨⟨⟨Z309,Z4810,Z309,Z309⟩,⟨Z1378,Z6713,Z1378,Z1378⟩,⟨Z2153,Z7409,Z2153,Z2153⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨Z531,Z5185,Z531,Z531⟩,⟨(R u32 Z1577 32),(R Z6889 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2285 112),(R Z7569 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5503,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1843,Z7082,Z1843,Z1843⟩,⟨(R u112 Z2436 112),(R (R Z7705 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3524⟩,⟨⟨Z1133,(R (R Z6126 u25 25) u89 89),Z1133,Z1133⟩,⟨Z1977,(R (R Z7238 u25 25) u89 89),Z1977,Z1977⟩,Z2734,Z3773⟩⟩,⟨⟨⟨Z353,Z4921,Z353,Z353⟩,⟨(R u32 Z1431 32),Z6762,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2178,(R (R Z7436 u25 25) u89 89),Z2178,Z2178⟩,Z3054⟩,⟨⟨(R u9 Z624 9),Z5263,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1640 32),(R (R Z6935 u25 25) u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2331,Z7592,Z2331,Z2331⟩,Z3352⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5743,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1867,(R (R Z7120 u25 25) u89 89),Z1867,Z1867⟩,⟨(R u112 Z2485 112),(R (R Z7725 u25 25) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3619⟩,⟨⟨(R u55 Z1161 55),(R (R Z6246 u75 75) u85 85),(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R Z2024 u119 119),(R Z7300 u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2780,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3875,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),(R Z6402 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),(R (R Z7335 u75 75) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z2888 u119 119) u128 128)⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5038,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R Z1515 u89 89),(R (R Z6807 u25 25) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2218,Z7478,Z2218,Z2218⟩,Z3139⟩,⟨⟨Z695,Z5374,Z695,Z695⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6991 u25 25) u89 89),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2361 48),(R Z7655 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3451⟩,⟨⟨Z1016,Z5954,Z1016,Z1016⟩,⟨Z1930,Z7153,Z1930,Z1930⟩,⟨Z2659,Z7781,Z2659,Z2659⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4774,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1351,(R (R Z6502 u25 25) u89 89),Z1351,Z1351⟩,⟨(R u9 Z2102 9),(R Z7370 u75 75),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z2965⟩,⟨⟨(R Z508 u73 73),Z5149,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1548 96),(R (R Z6837 u25 25) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),(R (R Z7514 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3193⟩,⟨⟨Z739,Z5439,Z739,Z739⟩,⟨(R u67 Z1801 67),(R Z7058 u75 75),(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u48 Z2405 48),(R (R Z7691 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3496⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6054 u85 85),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1960,Z7199,Z1960,Z1960⟩,⟨(R u49 Z2687 49),Z7831,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4860,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1404,Z6724,Z1404,Z1404⟩,⟨Z2162,Z7421,Z2162,Z2162⟩,(R (R Z3020 u51 51) u63 63)⟩,⟨⟨Z590,Z5202,Z590,Z590⟩,⟨(R u96 Z1600 96),Z6895,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2300,(R Z7577 u85 85),Z2300,Z2300⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5537,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1848,(R (R Z7096 u25 25) u89 89),Z1848,Z1848⟩,⟨(R u48 Z2461 48),(R (R Z7710 u25 25) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3533⟩,⟨⟨Z1139,Z6142,Z1139,Z1139⟩,⟨(R u55 Z1991 55),(R (R Z7242 u25 25) u89 89),(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R Z2755 u50 50),Z3795⟩⟩,⟨⟨⟨Z366,Z4942,Z366,Z366⟩,⟨(R u96 Z1446 96),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2182,(R (R Z7441 u25 25) u89 89),Z2182,Z2182⟩,Z3086⟩,⟨⟨(R u9 Z631 9),Z5273,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1645 96),Z6951,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2335,Z7612,Z2335,Z2335⟩,Z3375⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5764,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1871,(R (R Z7125 u25 25) u89 89),Z1871,Z1871⟩,⟨(R u113 Z2511 113),(R (R Z7732 u25 25) u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩,⟨⟨(R Z1195 u85 85),(R Z6266 u75 75),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2028 u119 119),(R Z7306 u75 75),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z2785 u114 114),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3854,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1206 32),(R (R Z6306 u25 25) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),(R (R Z7320 u75 75) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R u55 (R Z2809 u51 51) 55) u63 63)⟩,⟨⟨Z380,Z4971,Z380,Z380⟩,⟨(R u96 Z1457 96),(R Z6781 u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z7447,Z2189,Z2189⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z667 u73 73),Z5298,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1652 96),(R Z6973 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2340,(R (R (R Z7637 u25 25) u85 85) u89 89),Z2340,Z2340⟩,Z3388⟩,⟨⟨(R u67 Z972 67),Z5784,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7130,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2615 113),Z7757,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3881,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u96 Z1245 96),(R Z6458 u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),(R (R (R Z7343 u25 25) u75 75) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u49 Z2898 49)⟩,⟨⟨(R u9 Z465 9),Z5062,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1520 32),(R Z6821 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2232,(R (R Z7490 u25 25) u89 89),Z2232,Z2232⟩,Z3151⟩,⟨⟨Z706,Z5382,Z706,Z706⟩,⟨Z1770,Z7022,Z1770,Z1770⟩,⟨(R u112 Z2377 112),(R Z7662 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3458⟩,⟨⟨Z1027,(R (R Z5985 u25 25) u89 89),Z1027,Z1027⟩,⟨Z1946,Z7166,Z1946,Z1946⟩,⟨Z2672,Z7805,Z2672,Z2672⟩,Z3679⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4799,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1356 u89 89),(R (R Z6530 u25 25) u89 89),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7387 u75 75),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z2984⟩,⟨⟨(R u9 Z516 9),Z5158,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1559 96),Z6856,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),(R (R Z7520 u25 25) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3207 u128 128)⟩,⟨⟨Z764,Z5460,Z764,Z764⟩,⟨Z1819,(R Z7066 u75 75),Z1819,Z1819⟩,⟨(R u112 Z2429 112),(R (R Z7697 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3505⟩,⟨⟨Z1100,Z6066,Z1100,Z1100⟩,⟨Z1968,Z7218,Z1968,Z1968⟩,(R u49 Z2698 49),Z3762⟩⟩,⟨⟨⟨Z334,Z4880,Z334,Z334⟩,⟨(R u32 Z1414 32),Z6740,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2168,(R Z7428 u85 85),Z2168,Z2168⟩,(R u127 Z3032 127)⟩,⟨⟨(R Z613 u75 75),Z5217,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z6920 u75 75) u85 85),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2318,(R (R Z7582 u25 25) u89 89),Z2318,Z2318⟩,Z3326⟩,⟨⟨Z894,Z5603,Z894,Z894⟩,⟨Z1857,(R (R (R Z7107 u25 25) u85 85) u89 89),Z1857,Z1857⟩,⟨(R u112 Z2474 112),(R (R Z7716 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3595⟩,⟨⟨(R Z1144 u85 85),Z6175,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2004,Z7265,Z2004,Z2004⟩,Z2764,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3863,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1216 32),Z6319,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),(R Z7325 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u55 Z2841 55)⟩,⟨⟨Z400,Z5015,Z400,Z400⟩,⟨Z1482,Z6787,Z1482,Z1482⟩,⟨Z2204,Z7456,Z2204,Z2204⟩,Z3115⟩,⟨⟨Z676,Z5314,Z676,Z676⟩,⟨Z1712,(R (R Z6983 u25 25) u89 89),Z1712,Z1712⟩,⟨Z2344,(R (R (R Z7642 u25 25) u85 85) u89 89),Z2344,Z2344⟩,Z3397⟩,⟨⟨Z989,Z5819,Z989,Z989⟩,⟨(R Z1918 u97 97),Z7145,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2628,Z7766,Z2628,Z2628⟩,Z3653⟩⟩,⟨⟨⟨Z187,Z4743,Z187,Z187⟩,⟨Z1325,(R Z6474 u85 85),Z1325,Z1325⟩,⟨(R u9 Z2087 9),(R (R (R Z7347 u25 25) u75 75) u89 89),(R u9 Z2087 9),(R u9 Z2087 9)⟩,(R u49 Z2910 49)⟩,⟨⟨Z472,Z5080,Z472,Z472⟩,⟨(R u32 Z1530 32),(R (R Z6829 u25 25) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2241 u75 75),(R Z7503 u85 85),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3176⟩,⟨⟨Z721,Z5432,Z721,Z721⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7042 u25 25) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2387 112),(R Z7668 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3464⟩,⟨⟨Z1031,Z5994,Z1031,Z1031⟩,⟨Z1953,(R (R (R Z7177 u25 25) u75 75) u89 89),Z1953,Z1953⟩,⟨(R Z2676 u114 114),Z7811,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3713⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4807,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1368,Z6578,Z1368,Z1368⟩,⟨Z2145,Z7402,Z2145,Z2145⟩,(R (R Z2993 u114 114) u121 121)⟩,⟨⟨(R u9 Z524 9),Z5179,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1573 32),Z6864,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),Z7547,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u127 Z3250 127)⟩,⟨⟨Z774,Z5470,Z774,Z774⟩,⟨Z1828,Z7079,Z1828,Z1828⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R Z7702 u25 25) u89 89),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3519⟩,⟨⟨Z1105,Z6118,Z1105,Z1105⟩,⟨Z1972,(R Z7231 u85 85),Z1972,Z1972⟩,(R u113 Z2713 113),Z3767⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4912,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u32 Z1424 32),(R (R Z6753 u25 25) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2172,(R Z7433 u85 85),Z2172,Z2172⟩,(R u127 Z3044 127)⟩,⟨⟨Z618,Z5227,Z618,Z618⟩,⟨(R u32 Z1628 32),(R Z6926 u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2328,(R (R Z7587 u25 25) u89 89),Z2328,Z2328⟩,Z3337⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5712,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1863,(R Z7117 u85 85),Z1863,Z1863⟩,⟨(R u112 Z2480 112),(R (R Z7721 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3616⟩,⟨⟨Z1148,(R (R Z6190 u25 25) u89 89),Z1148,Z1148⟩,⟨Z2016,(R (R Z7295 u75 75) u85 85),Z2016,Z2016⟩,Z2774,Z3823⟩⟩⟩,⟨⟨⟨⟨Z159,Z3870,Z159,Z159⟩,⟨(R u96 Z1229 96),(R Z6354 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2882⟩,⟨⟨Z405,Z5029,Z405,Z405⟩,⟨Z1508,(R (R Z6795 u25 25) u89 89),Z1508,Z1508⟩,⟨Z2214,Z7468,Z2214,Z2214⟩,Z3130⟩,⟨⟨Z680,Z5332,Z680,Z680⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6987 u25 25) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2352 48),(R Z7651 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3436⟩,⟨⟨Z999,Z5858,Z999,Z999⟩,⟨(R (R Z1923 u69 69) u97 97),Z7150,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2648,Z7773,Z2648,Z2648⟩,Z3661⟩⟩,⟨⟨⟨Z262,Z4752,Z262,Z262⟩,⟨Z1348,(R (R Z6497 u25 25) u89 89),Z1348,Z1348⟩,⟨Z2095,(R (R (R Z7352 u25 25) u75 75) u89 89),Z2095,Z2095⟩,Z2952⟩,⟨⟨Z504,Z5089,Z504,Z504⟩,⟨(R u32 Z1535 32),(R (R Z6833 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),(R Z7509 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3189⟩,⟨⟨Z736,Z5436,Z736,Z736⟩,⟨(R u67 Z1798 67),(R Z7054 u75 75),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨Z2401,(R (R Z7688 u25 25) u89 89),Z2401,Z2401⟩,Z3489⟩,⟨⟨Z1040,Z6030,Z1040,Z1040⟩,⟨Z1957,(R (R Z7191 u25 25) u89 89),Z1957,Z1957⟩,⟨Z2681,Z7824,Z2681,Z2681⟩,Z3733⟩⟩,⟨⟨⟨Z310,Z4816,Z310,Z310⟩,⟨Z1380,(R Z6715 u75 75),Z1380,Z1380⟩,⟨Z2156,(R Z7411 u85 85),Z2156,Z2156⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z565,Z5188,Z565,Z565⟩,⟨(R u32 Z1578 32),(R (R Z6890 u25 25) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2286 112),(R Z7571 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R (R u127 (R Z3261 u119 119) 127) u128 128)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5513,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1845,(R (R Z7084 u25 25) u89 89),Z1845,Z1845⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z7706 u25 25) u89 89),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3525⟩,⟨⟨Z1134,(R (R Z6127 u25 25) u89 89),Z1134,Z1134⟩,⟨Z1978,(R (R Z7239 u25 25) u89 89),Z1978,Z1978⟩,Z2749,Z3774⟩⟩,⟨⟨⟨Z354,Z4932,Z354,Z354⟩,⟨(R u32 Z1432 32),(R Z6764 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2179,(R (R Z7437 u25 25) u89 89),Z2179,Z2179⟩,Z3077⟩,⟨⟨(R u9 Z625 9),Z5269,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1642 32),Z6941,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2332,Z7597,Z2332,Z2332⟩,Z3357⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5744,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1868,(R (R Z7121 u25 25) u89 89),Z1868,Z1868⟩,⟨(R (R u112 Z2487 112) u128 128),(R (R Z7726 u25 25) u89 89),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3620⟩,⟨⟨(R u55 Z1163 55),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z2025,(R Z7301 u75 75),Z2025,Z2025⟩,(R Z2781 u114 114),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3876,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),(R (R Z6406 u25 25) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),(R (R Z7336 u75 75) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z2890 u119 119) u128 128)⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5040,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R Z1516 u85 85),Z6809,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2223,Z7480,Z2223,Z2223⟩,Z3141⟩,⟨⟨Z697,Z5377,Z697,Z697⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7001,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2363 48),(R Z7657 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3452⟩,⟨⟨Z1017,Z5958,Z1017,Z1017⟩,⟨Z1931,Z7155,Z1931,Z1931⟩,⟨Z2660,Z7790,Z2660,Z2660⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4775,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1352,(R (R Z6506 u25 25) u89 89),Z1352,Z1352⟩,⟨(R Z2104 u33 33),(R Z7371 u75 75),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z2967 u50 50)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5150,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1549 96),(R (R Z6838 u25 25) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),(R (R Z7515 u25 25) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3194⟩,⟨⟨Z740,Z5440,Z740,Z740⟩,⟨Z1808,(R Z7059 u75 75),Z1808,Z1808⟩,⟨(R u48 Z2406 48),(R (R Z7692 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3498⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6057 u25 25) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1962,(R (R Z7204 u25 25) u89 89),Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z7832,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4861,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1407 u75 75) u89 89),Z6730,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2164,Z7422,Z2164,Z2164⟩,(R Z3023 u51 51)⟩,⟨⟨Z591,Z5203,Z591,Z591⟩,⟨(R u96 Z1601 96),Z6896,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2306,(R (R Z7578 u25 25) u89 89),Z2306,Z2306⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5543,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1850,Z7097,Z1850,Z1850⟩,⟨(R u48 Z2466 48),(R (R Z7711 u25 25) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3569⟩,⟨⟨Z1140,Z6146,Z1140,Z1140⟩,⟨Z1992,(R (R Z7243 u25 25) u89 89),Z1992,Z1992⟩,(R Z2756 u50 50),Z3799⟩⟩,⟨⟨⟨Z375,Z4946,Z375,Z375⟩,⟨(R u96 Z1450 96),(R Z6770 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2183,(R (R Z7442 u25 25) u89 89),Z2183,Z2183⟩,Z3087⟩,⟨⟨(R u9 Z637 9),Z5280,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1646 96),Z6952,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2336,(R (R (R Z7633 u25 25) u85 85) u89 89),Z2336,Z2336⟩,Z3378⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5768,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1873,(R (R Z7126 u25 25) u89 89),Z1873,Z1873⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z7742,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,Z3639⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z6270 u75 75),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2029 u119 119),(R (R (R Z7309 u25 25) u75 75) u89 89),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R Z2786 u114 114),Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3855,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1209 32),(R (R Z6307 u25 25) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),(R (R (R Z7321 u25 25) u75 75) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u55 (R Z2810 u51 51) 55)⟩,⟨⟨Z382,Z5007,Z382,Z382⟩,⟨(R u96 Z1458 96),(R (R Z6782 u25 25) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2192,Z7451,Z2192,Z2192⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5303,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),(R Z6974 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2341,(R (R (R Z7638 u25 25) u85 85) u89 89),Z2341,Z2341⟩,Z3390⟩,⟨⟨(R u67 Z981 67),Z5792,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7132,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2616 113),Z7758,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4733,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u96 Z1247 96),(R Z6462 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2079,(R (R (R Z7344 u25 25) u75 75) u89 89),Z2079,Z2079⟩,(R u49 Z2901 49)⟩,⟨⟨(R u9 Z466 9),Z5064,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1521 32),(R Z6823 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2237 u75 75),Z7491,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R Z3156 u121 121)⟩,⟨⟨Z707,Z5409,Z707,Z707⟩,⟨(R (R Z1786 u33 33) u51 51),Z7038,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2378 112),(R Z7664 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3460⟩,⟨⟨Z1028,(R (R Z5986 u25 25) u89 89),Z1028,Z1028⟩,⟨Z1948,(R Z7173 u75 75),Z1948,Z1948⟩,⟨Z2673,Z7806,Z2673,Z2673⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4800,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1357 u89 89),Z6534,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7399 u85 85),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z2985⟩,⟨⟨Z518,Z5160,Z518,Z518⟩,⟨(R u96 Z1560 96),Z6857,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),(R (R Z7521 u25 25) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3208 u128 128)⟩,⟨⟨Z765,Z5467,Z765,Z765⟩,⟨Z1820,(R (R Z7071 u25 25) u89 89),Z1820,Z1820⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7698 u25 25) u89 89),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3506⟩,⟨⟨Z1101,Z6102,Z1101,Z1101⟩,⟨Z1969,Z7220,Z1969,Z1969⟩,(R u49 Z2699 49),Z3763⟩⟩,⟨⟨⟨Z335,Z4881,Z335,Z335⟩,⟨(R u32 Z1418 32),Z6742,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2169,(R Z7429 u85 85),Z2169,Z2169⟩,Z3033⟩,⟨⟨(R Z614 u75 75),Z5223,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1606 96),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2319,(R (R Z7583 u25 25) u89 89),Z2319,Z2319⟩,Z3328⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5618,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1858,(R Z7108 u85 85),Z1858,Z1858⟩,⟨(R u112 Z2476 112),(R (R Z7717 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3613⟩,⟨⟨(R Z1145 u85 85),Z6177,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2007,Z7286,Z2007,Z2007⟩,Z2768,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),Z3866,(R (R u67 Z139 67) u75 75),(R (R u67 Z139 67) u75 75)⟩,⟨(R u32 Z1218 32),Z6326,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),(R Z7326 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u55 Z2843 55)⟩,⟨⟨Z401,Z5017,Z401,Z401⟩,⟨Z1486,Z6790,Z1486,Z1486⟩,⟨Z2205,Z7458,Z2205,Z2205⟩,Z3124⟩,⟨⟨Z677,Z5320,Z677,Z677⟩,⟨Z1723,(R (R Z6984 u25 25) u89 89),Z1723,Z1723⟩,⟨Z2345,(R Z7644 u85 85),Z2345,Z2345⟩,Z3399⟩,⟨⟨Z990,Z5833,Z990,Z990⟩,⟨(R (R Z1919 u69 69) u97 97),Z7146,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2645,Z7767,Z2645,Z2645⟩,Z3654⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4745,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1327,(R Z6482 u85 85),Z1327,Z1327⟩,⟨Z2089,(R (R (R Z7348 u25 25) u75 75) u89 89),Z2089,Z2089⟩,(R Z2916 u25 25)⟩,⟨⟨Z475,Z5081,Z475,Z475⟩,⟨(R u32 Z1531 32),(R (R Z6830 u25 25) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,(R Z7504 u85 85),Z2242,Z2242⟩,Z3179⟩,⟨⟨Z723,Z5433,Z723,Z723⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7044,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2388 112),(R Z7672 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3465⟩,⟨⟨Z1036,Z5998,Z1036,Z1036⟩,⟨Z1954,(R Z7181 u75 75),Z1954,Z1954⟩,⟨(R Z2677 u114 114),Z7815,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3715⟩⟩,⟨⟨⟨Z300,Z4808,Z300,Z300⟩,⟨Z1369,Z6606,Z1369,Z1369⟩,⟨Z2146,Z7404,Z2146,Z2146⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨(R u9 Z525 9),Z5183,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1574 32),Z6866,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z7567 u25 25) u85 85) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z775 u75 75),Z5483,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1834,Z7080,Z1834,Z1834⟩,⟨(R u112 Z2434 112),(R (R Z7703 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3521⟩,⟨⟨Z1114,(R Z6122 u85 85),Z1114,Z1114⟩,⟨Z1974,(R Z7235 u85 85),Z1974,Z1974⟩,(R u113 Z2724 113),Z3769⟩⟩,⟨⟨⟨Z346,Z4914,Z346,Z346⟩,⟨(R u32 Z1425 32),Z6755,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,(R (R Z7434 u25 25) u89 89),Z2176,Z2176⟩,(R Z3049 u121 121)⟩,⟨⟨(R u9 Z619 9),Z5230,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1636 32),(R Z6927 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2329,Z7588,Z2329,Z2329⟩,Z3339⟩,⟨⟨Z920,Z5720,Z920,Z920⟩,⟨Z1865,(R (R Z7118 u25 25) u89 89),Z1865,Z1865⟩,⟨(R u112 Z2481 112),(R (R Z7722 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3617⟩,⟨⟨(R u55 Z1152 55),Z6206,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z2018,(R (R (R Z7296 u25 25) u75 75) u89 89),Z2018,Z2018⟩,Z2775,Z3824⟩⟩⟩,⟨⟨⟨⟨Z160,Z3873,Z160,Z160⟩,⟨(R u96 Z1232 96),Z6370,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R (R Z7333 u75 75) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2885⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5032,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6799,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2215,Z7469,Z2215,Z2215⟩,(R u127 Z3133 127)⟩,⟨⟨Z692,Z5357,Z692,Z692⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6989 u25 25) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2359 48),(R Z7652 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3437⟩,⟨⟨Z1005,Z5869,Z1005,Z1005⟩,⟨Z1924,Z7151,Z1924,Z1924⟩,⟨(R (R Z2651 u50 50) u51 51),Z7774,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3663⟩⟩,⟨⟨⟨Z263,Z4758,Z263,Z263⟩,⟨Z1349,(R (R Z6498 u25 25) u89 89),Z1349,Z1349⟩,⟨(R u9 Z2096 9),(R Z7364 u75 75),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z2953⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5107,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1546 96),(R (R Z6834 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),(R (R Z7512 u25 25) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3191⟩,⟨⟨Z737,Z5437,Z737,Z737⟩,⟨Z1799,(R Z7055 u75 75),Z1799,Z1799⟩,⟨(R u48 Z2402 48),(R (R Z7689 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3491⟩,⟨⟨Z1041,Z6045,Z1041,Z1041⟩,⟨Z1958,Z7193,Z1958,Z1958⟩,⟨(R u55 (R u49 Z2682 49) 55),Z7826,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3735⟩⟩,⟨⟨⟨Z320,Z4818,Z320,Z320⟩,⟨(R Z1383 u25 25),(R (R Z6720 u25 25) u89 89),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2158,(R (R Z7412 u25 25) u89 89),Z2158,Z2158⟩,Z2999⟩,⟨⟨Z567,Z5196,Z567,Z567⟩,⟨(R u32 Z1580 32),Z6892,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2287 112),(R Z7572 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R (R u127 (R Z3262 u119 119) 127) u128 128)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5526,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1846,Z7086,Z1846,Z1846⟩,⟨(R u48 Z2456 48),(R (R Z7707 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3528⟩,⟨⟨Z1137,Z6134,Z1137,Z1137⟩,⟨(R u55 Z1989 55),(R (R Z7240 u25 25) u89 89),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z2750,Z3793⟩⟩,⟨⟨⟨Z356,Z4938,Z356,Z356⟩,⟨(R u96 Z1440 96),(R Z6766 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2180,(R (R Z7438 u25 25) u89 89),Z2180,Z2180⟩,Z3080⟩,⟨⟨Z628,Z5270,Z628,Z628⟩,⟨(R u96 Z1643 96),(R (R Z6948 u25 25) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2333,Z7598,Z2333,Z2333⟩,Z3359⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5745,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1869,(R (R Z7122 u25 25) u89 89),Z1869,Z1869⟩,⟨(R u49 Z2499 49),(R (R Z7730 u25 25) u89 89),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3632⟩,⟨⟨(R u55 Z1164 55),(R Z6257 u75 75),(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R Z2026 u119 119),(R Z7302 u75 75),(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R Z2782 u114 114),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3877,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u96 Z1241 96),Z6414,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),(R (R Z7337 u75 75) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z2891 u119 119) u128 128)⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5043,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6811,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2226,Z7481,Z2226,Z2226⟩,(R u127 Z3145 127)⟩,⟨⟨Z702,Z5378,Z702,Z702⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z7004,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2364 48),(R Z7658 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3454⟩,⟨⟨Z1018,(R Z5966 u75 75),Z1018,Z1018⟩,⟨Z1932,Z7156,Z1932,Z1932⟩,⟨Z2662,Z7798,Z2662,Z2662⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4779,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1353,(R (R Z6510 u25 25) u89 89),Z1353,Z1353⟩,⟨Z2110,(R Z7372 u75 75),Z2110,Z2110⟩,(R Z2968 u50 50)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5151,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1556 96),Z6840,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),(R (R Z7516 u25 25) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3202⟩,⟨⟨Z747,Z5441,Z747,Z747⟩,⟨(R u67 Z1809 67),(R Z7060 u75 75),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2408 48),(R (R Z7694 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3500⟩,⟨⟨Z1095,(R (R Z6058 u25 25) u89 89),Z1095,Z1095⟩,⟨Z1963,Z7206,Z1963,Z1963⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7847,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4862,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R Z6737 u25 25) u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2165,(R (R (R Z7423 u25 25) u85 85) u89 89),Z2165,Z2165⟩,(R (R Z3025 u51 51) u63 63)⟩,⟨⟨Z606,Z5209,Z606,Z606⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6900,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2312,(R (R Z7579 u25 25) u89 89),Z2312,Z2312⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5544,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1852,Z7098,Z1852,Z1852⟩,⟨(R u48 Z2471 48),(R (R Z7712 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3579⟩,⟨⟨Z1141,Z6150,Z1141,Z1141⟩,⟨(R u55 Z1993 55),(R (R Z7245 u25 25) u89 89),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R Z2757 u50 50),Z3800⟩⟩,⟨⟨⟨Z377,Z4953,Z377,Z377⟩,⟨(R u96 Z1451 96),(R Z6771 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2184,(R (R Z7443 u25 25) u89 89),Z2184,Z2184⟩,Z3092⟩,⟨⟨Z654,Z5287,Z654,Z654⟩,⟨(R u96 Z1648 96),(R Z6959 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2337,(R (R (R Z7634 u25 25) u85 85) u89 89),Z2337,Z2337⟩,Z3380⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5770,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1874,(R (R Z7127 u25 25) u89 89),Z1874,Z1874⟩,⟨(R u113 Z2603 113),Z7743,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3641⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z6293,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2030,(R Z7310 u75 75),Z2030,Z2030⟩,(R u55 Z2791 55),Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3860,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1210 32),Z6313,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),(R Z7322 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R u55 (R Z2813 u51 51) 55) u63 63)⟩,⟨⟨Z383,Z5013,Z383,Z383⟩,⟨Z1466,Z6784,Z1466,Z1466⟩,⟨Z2201,Z7454,Z2201,Z2201⟩,Z3105⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5304,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1655 96),(R Z6975 u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2342,(R (R (R Z7640 u25 25) u85 85) u89 89),Z2342,Z2342⟩,Z3394⟩,⟨⟨(R u67 Z982 67),Z5793,(R u67 Z982 67),(R u67 Z982 67)⟩,⟨Z1899,Z7138,Z1899,Z1899⟩,⟨(R u113 Z2617 113),Z7761,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3649⟩⟩,⟨⟨⟨Z184,Z4741,Z184,Z184⟩,⟨Z1250,(R Z6466 u85 85),Z1250,Z1250⟩,⟨Z2083,(R (R (R Z7345 u25 25) u75 75) u89 89),Z2083,Z2083⟩,(R u49 Z2904 49)⟩,⟨⟨(R u9 Z469 9),Z5068,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1522 32),(R Z6826 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2239 u75 75),Z7492,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3158⟩,⟨⟨Z715,Z5418,Z715,Z715⟩,⟨(R (R Z1787 u3 3) u33 33),Z7040,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2385 112),(R Z7665 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3462⟩,⟨⟨Z1029,(R (R Z5987 u25 25) u89 89),Z1029,Z1029⟩,⟨Z1950,(R Z7175 u75 75),Z1950,Z1950⟩,⟨Z2674,Z7807,Z2674,Z2674⟩,Z3704⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4802,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1358 u89 89),Z6546,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2136,(R (R Z7400 u25 25) u89 89),Z2136,Z2136⟩,Z2988⟩,⟨⟨Z519,Z5168,Z519,Z519⟩,⟨(R u96 Z1561 96),Z6858,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),Z7522,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3210 u128 128)⟩,⟨⟨Z766,Z5468,Z766,Z766⟩,⟨Z1821,Z7073,Z1821,Z1821⟩,⟨(R u112 Z2431 112),(R (R Z7699 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3510⟩,⟨⟨Z1102,(R Z6106 u75 75),Z1102,Z1102⟩,⟨Z1970,Z7226,Z1970,Z1970⟩,(R u49 Z2700 49),Z3764⟩⟩,⟨⟨⟨Z336,Z4885,Z336,Z336⟩,⟨(R u32 Z1419 32),(R Z6748 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,(R Z7431 u85 85),Z2170,Z2170⟩,Z3035⟩,⟨⟨(R Z616 u75 75),Z5224,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6923 u75 75),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2326,(R (R Z7585 u25 25) u89 89),Z2326,Z2326⟩,Z3333⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5658,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1859,(R Z7111 u85 85),Z1859,Z1859⟩,⟨(R u112 Z2477 112),(R (R Z7718 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3614⟩,⟨⟨(R Z1146 u85 85),Z6182,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2010,(R Z7293 u75 75),Z2010,Z2010⟩,Z2769,Z3820⟩⟩⟩,⟨⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u32 Z1219 32),Z6341,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R Z7330 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2866⟩,⟨⟨Z403,Z5019,Z403,Z403⟩,⟨(R Z1489 u25 25),Z6791,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2206,Z7460,Z2206,Z2206⟩,(R Z3126 u63 63)⟩,⟨⟨Z678,Z5325,Z678,Z678⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6985 u25 25) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2348,(R Z7647 u85 85),Z2348,Z2348⟩,Z3433⟩,⟨⟨Z992,Z5839,Z992,Z992⟩,⟨(R (R Z1920 u69 69) u97 97),Z7147,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2646,Z7768,Z2646,Z2646⟩,Z3656⟩⟩,⟨⟨⟨Z247,Z4749,Z247,Z247⟩,⟨(R Z1330 u25 25),(R Z6490 u85 85),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u9 Z2090 9),(R (R (R Z7350 u25 25) u75 75) u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z2946⟩,⟨⟨Z478,Z5082,Z478,Z478⟩,⟨(R u32 Z1532 32),(R (R Z6831 u25 25) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),(R Z7506 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3181⟩,⟨⟨Z724,Z5434,Z724,Z724⟩,⟨Z1796,Z7045,Z1796,Z1796⟩,⟨(R u112 Z2389 112),(R Z7675 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3467⟩,⟨⟨Z1038,Z6002,Z1038,Z1038⟩,⟨Z1955,Z7188,Z1955,Z1955⟩,⟨(R Z2678 u114 114),Z7817,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3719⟩⟩,⟨⟨⟨Z308,Z4809,Z308,Z308⟩,⟨Z1377,Z6630,Z1377,Z1377⟩,⟨Z2150,Z7406,Z2150,Z2150⟩,(R Z2995 u121 121)⟩,⟨⟨(R u9 Z528 9),Z5184,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1575 32),Z6868,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),(R Z7568 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R (R u127 (R Z3258 u119 119) 127) u128 128)⟩,⟨⟨Z777,Z5499,Z777,Z777⟩,⟨Z1840,Z7081,Z1840,Z1840⟩,⟨(R u127 (R u112 Z2435 112) 127),(R (R Z7704 u25 25) u89 89),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3522⟩,⟨⟨Z1119,(R (R Z6125 u25 25) u89 89),Z1119,Z1119⟩,⟨Z1976,(R Z7237 u85 85),Z1976,Z1976⟩,(R (R Z2731 u85 85) u119 119),Z3771⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4916,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1430 32),Z6756,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2177,(R (R Z7435 u25 25) u89 89),Z2177,Z2177⟩,Z3052⟩,⟨⟨Z621,Z5253,Z621,Z621⟩,⟨(R u32 Z1638 32),(R Z6934 u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2330,Z7591,Z2330,Z2330⟩,Z3351⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5733,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1866,(R (R Z7119 u25 25) u89 89),Z1866,Z1866⟩,⟨(R u112 Z2483 112),(R (R Z7724 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3618⟩,⟨⟨Z1160,Z6230,Z1160,Z1160⟩,⟨Z2021,(R Z7298 u75 75),Z2021,Z2021⟩,Z2776,Z3825⟩⟩⟩,⟨⟨⟨⟨Z161,Z3874,Z161,Z161⟩,⟨(R u96 Z1235 96),Z6377,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),(R (R Z7334 u75 75) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z2887 u119 119) u128 128)⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5036,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6806 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2217,Z7476,Z2217,Z2217⟩,(R u127 Z3134 127)⟩,⟨⟨Z694,Z5368,Z694,Z694⟩,⟨Z1749,(R (R Z6990 u25 25) u89 89),Z1749,Z1749⟩,⟨(R u48 Z2360 48),(R Z7654 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3439⟩,⟨⟨Z1015,Z5879,Z1015,Z1015⟩,⟨Z1927,Z7152,Z1927,Z1927⟩,⟨(R (R Z2652 u50 50) u51 51),Z7777,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3665⟩⟩,⟨⟨⟨Z267,Z4769,Z267,Z267⟩,⟨Z1350,(R (R Z6499 u25 25) u89 89),Z1350,Z1350⟩,⟨(R u9 Z2099 9),(R Z7365 u75 75),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z2962⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5143,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1547 96),(R (R Z6836 u25 25) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2253 48),(R (R Z7513 u25 25) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3192⟩,⟨⟨Z738,Z5438,Z738,Z738⟩,⟨(R u67 Z1800 67),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2403 48),(R (R Z7690 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3495⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6050,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1959,Z7196,Z1959,Z1959⟩,⟨(R u49 Z2686 49),Z7830,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4854,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1395,Z6723,Z1395,Z1395⟩,⟨Z2159,Z7416,Z2159,Z2159⟩,Z3015⟩,⟨⟨Z588,Z5198,Z588,Z588⟩,⟨(R u96 Z1599 96),Z6893,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,(R Z7573 u85 85),Z2295,Z2295⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5536,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1847,Z7087,Z1847,Z1847⟩,⟨(R u48 Z2459 48),(R (R Z7709 u25 25) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3531⟩,⟨⟨Z1138,Z6138,Z1138,Z1138⟩,⟨Z1990,(R (R Z7241 u25 25) u89 89),Z1990,Z1990⟩,Z2754,Z3794⟩⟩,⟨⟨⟨Z365,Z4940,Z365,Z365⟩,⟨(R u96 Z1444 96),(R (R Z6767 u75 75) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2181,(R (R Z7439 u25 25) u89 89),Z2181,Z2181⟩,Z3081⟩,⟨⟨(R u9 Z630 9),Z5272,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1644 96),Z6950,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,Z7599,Z2334,Z2334⟩,Z3372⟩,⟨⟨Z936,Z5761,Z936,Z936⟩,⟨Z1870,(R (R Z7123 u25 25) u89 89),Z1870,Z1870⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z7731 u25 25) u89 89),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3633⟩,⟨⟨(R u55 Z1167 55),(R Z6262 u75 75),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2027 u119 119),(R Z7304 u75 75),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z2783 u114 114),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3878,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u96 Z1242 96),Z6418,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R (R Z7340 u75 75) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5052,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z6818 u25 25) u85 85) u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2227,Z7486,Z2227,Z2227⟩,(R u127 Z3146 127)⟩,⟨⟨Z703,Z5379,Z703,Z703⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z7011,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2375 112),(R Z7660 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3455⟩,⟨⟨Z1019,Z5970,Z1019,Z1019⟩,⟨Z1934,Z7157,Z1934,Z1934⟩,⟨Z2663,Z7802,Z2663,Z2663⟩,Z3675⟩⟩,⟨⟨⟨Z289,Z4785,Z289,Z289⟩,⟨(R Z1354 u89 89),(R (R Z6514 u25 25) u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7376 u75 75),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R Z2970 u50 50)⟩,⟨⟨(R u9 Z513 9),Z5153,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1557 96),Z6848,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),(R (R Z7517 u25 25) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3205 u128 128)⟩,⟨⟨Z748,Z5454,Z748,Z748⟩,⟨(R Z1812 u97 97),(R Z7061 u75 75),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2410 48),(R (R Z7695 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3501⟩,⟨⟨Z1096,(R (R Z6059 u25 25) u89 89),Z1096,Z1096⟩,⟨Z1966,(R Z7215 u85 85),Z1966,Z1966⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7852,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3760⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4864,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R (R Z1410 u75 75) u89 89),Z6738,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2166,(R Z7425 u85 85),Z2166,Z2166⟩,(R u127 Z3030 127)⟩,⟨⟨Z607,Z5211,Z607,Z607⟩,⟨(R u96 Z1603 96),(R (R Z6906 u25 25) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2313,(R (R Z7580 u25 25) u89 89),Z2313,Z2313⟩,Z3320⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5547,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1854,Z7099,Z1854,Z1854⟩,⟨(R u112 Z2472 112),(R (R Z7713 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3589⟩,⟨⟨(R Z1142 u85 85),(R Z6170 u75 75),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u55 Z1996 55),(R (R Z7246 u25 25) u89 89),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R Z2759 u50 50),Z3810⟩⟩,⟨⟨⟨Z378,Z4957,Z378,Z378⟩,⟨(R u96 Z1452 96),(R Z6774 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2185,Z7444,Z2185,Z2185⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5289,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),(R (R Z6960 u25 25) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2338,(R (R (R Z7635 u25 25) u85 85) u89 89),Z2338,Z2338⟩,Z3384⟩,⟨⟨Z967,Z5772,Z967,Z967⟩,⟨(R Z1892 u33 33),Z7128,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2604 113),Z7745,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3642⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z6302 u85 85),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2032 48),(R Z7311 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u55 Z2797 55),Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30690 ok30690)
