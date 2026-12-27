import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s36713 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3375457) (lf 286731) (lf 286731)) (node (lf 1324087980348203042) (lf 7379517368183718068248) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1044953874766045382) (lf 9298113888429124780108) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 925801) (lf 9003056017858387312648) (lf 925801) (lf 925801))) (node (node (lf 1171471) (lf 783705503086960656) (lf 1171471) (lf 1171471)) (node (lf 11879702671) (lf 9150566931048665137180) (lf 11879702671) (lf 11879702671)) (node (lf 6241820755) (lf 17248124940) (lf 6241820755) (lf 6241820755)) (node (lf 66528440393833) (lf 91268994875406) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100615582834835) (lf 1144008871808172067) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825541145) (lf 9150422822457658785832) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 1157559254720086038) (lf 16846135515) (lf 16846135515)) (node (lf 2105593) (lf 137449020801046) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736230924) (lf 5756068777307456864272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325175) (lf 9372026952319524274228) (lf 17114325175) (lf 17114325175)) (node (lf 1777873) (lf 1157540566243360838) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 8560235114981610897478) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188989886728962057) (lf 3309929) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 57727112224777) (lf 6346391615862070296604) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 9372026969911710318676) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 6124994649384040972300) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124972175) (lf 783709901133471768) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703057) (lf 8043564129339985739806) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 1157509776159227918) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302006923448) (lf 891795194289242132) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 31337759301641) (lf 1144013269854748707) (lf 31337759301641) (lf 31337759301641)) (node (lf 1414197357364871227) (lf 9298239969427482083368) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 6241755165) (lf 1157560354500165658) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 135250265948186) (lf 3482023) (lf 3482023))) (node (node (lf 86440483642843358226989070) (lf 7822203192758487072784) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548465) (lf 9298122883533751631926) (lf 1548465) (lf 1548465)) (node (lf 15638257863) (lf 1157560359734657128) (lf 15638257863) (lf 15638257863)) (lf 3326247))) (node (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 101716168319113) (lf 8043537106642709839900) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416017) (lf 10805583892) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618382004) (lf 115458116829196) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 82209907429036952849072136) (lf 954848888546943004) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93091568025198314593222676) (lf 8043681222930297585694) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164759) (lf 1157562552718147598) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135045111048782010) (lf 1098968476816801812) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 32437539397643) (lf 1080973869248479267) (lf 32437539397643) (lf 32437539397643)) (node (lf 8389107765) (lf 7600878309163263246382) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 1157562554194542628) (lf 6376087583) (lf 6376087583)) (node (lf 3244303) (lf 134151425392676) (lf 3244303) (lf 3244303))) (node (node (lf 270365) (lf 7896134284241535614992) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 8043735281518988918842) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 8559928836122088685576) (lf 136904835915945) (lf 136904835915945)) (lf 3408193))) (node (node (node (lf 9887797121271134789642) (lf 3277179) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3288702989) (lf 7822257242551085383708) (lf 3288702989) (lf 3288702989)) (node (lf 185823505580115) (lf 945844441561317384) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672215) (lf 1098956382188765198) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29139004497941) (lf 1144001175226703902) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 9372080983420424912926) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 134151224066068) (lf 14564384981) (lf 14564384981)) (node (lf 8523833463) (lf 1044950569250865172) (lf 8523833463) (lf 8523833463))) (node (node (lf 120409073901723) (lf 1117009263874179107) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 8855401021365870575662) (lf 4228341815) (lf 4228341815)) (node (lf 778329) (lf 1157560355305472038) (lf 778329) (lf 778329)) (node (lf 3293463) (lf 9224317884044176670758) (lf 3293463) (lf 3293463))) (node (node (lf 95119098552453) (lf 7379409281792660979736) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436416071) (lf 9150512912042392404040) (lf 5436416071) (lf 5436416071)) (node (lf 8389533741) (lf 90169080578056) (lf 8389533741) (lf 8389533741)) (lf 3293511)))) (node (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 7379535382582227583000) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443769480) (lf 9372062994310682837068) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140753663295664) (lf 6124958620587021942796) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 25840603766799) (lf 900799095143424016) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226767) (lf 9372062967922403770396) (lf 12819226767) (lf 12819226767)) (node (lf 6241820693) (lf 1044923633632083980) (lf 6241820693) (lf 6241820693)) (node (lf 136905775554793) (lf 127552879132686) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118209782161559) (lf 963865983540641827) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 8855337967672552390696) (lf 12416639145) (lf 12416639145)) (node (lf 16846151899) (lf 1157562553255018518) (lf 16846151899) (lf 16846151899)) (node (lf 3195139) (lf 7305649328194964455450) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939724) (lf 5829873768000938803216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516157) (lf 9297996782744185028662) (lf 516157) (lf 516157)) (node (lf 1712289) (lf 1157559257941311558) (lf 1712289) (lf 1712289)) (lf 3490079))) (node (node (node (lf 92919001325701) (lf 3244397) (lf 92919001325701) (lf 92919001325701)) (node (lf 89464347826477860678565896) (lf 7379409283991684235292) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027448519) (lf 9371927891819419615318) (lf 14027448519) (lf 14027448519)) (node (lf 139104664576213) (lf 9076473701182937939980) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113260302041231) (lf 918817891967852568) (lf 113260302041231) (lf 113260302041231)) (node (lf 11879702673) (lf 7379508364282998194206) (lf 11879702673) (lf 11879702673)) (node (lf 65426780905495) (lf 10805690382) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979451) (lf 1125982378402168852) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 101715094462601) (lf 963870381587218467) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845873339) (lf 7822230229749414133804) (lf 16845873339) (lf 16845873339)) (node (lf 16980353243) (lf 11006148641) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 9002902905366661087258) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550765582) (lf 7379517363785671557136) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 9150666024534118629430) (lf 1515681) (lf 1515681)) (node (lf 15503777959) (lf 1157560360539963508) (lf 15503777959) (lf 15503777959)) (lf 3391789))) (node (node (node (lf 1155085) (lf 3309943) (lf 1155085) (lf 1155085)) (node (lf 6789194545579406164104) (lf 7379481341585722294300) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948559) (lf 1157502079175065608) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 137448349712396) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015049) (lf 1134992876326117404) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675520925860) (lf 9150512888952648220702) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8191327264458147414166) (lf 141297579147284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615709) (lf 1044926379994693652) (lf 8389615709) (lf 8389615709))) (node (node (lf 50031738740763) (lf 927853678659469347) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 9297996778346138517550) (lf 12685107381) (lf 12685107381)) (node (lf 8523604047) (lf 17248337958) (lf 8523604047) (lf 8523604047)) (node (lf 3408145) (lf 9002902910864219226148) (lf 3408145) (lf 3408145))) (node (node (lf 1319069) (lf 9298239956233342550032) (lf 1319069) (lf 1319069)) (node (lf 179226167279687) (lf 8855419042361449857082) (lf 179226167279687) (lf 179226167279687)) (node (lf 128108474212521) (lf 9126969352) (lf 128108474212521) (lf 128108474212521)) (lf 3522881))) (node (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686285) (lf 9150422815860589019164) (lf 11879686285) (lf 11879686285)) (node (lf 120410819158163) (lf 1098966828892192776) (lf 120410819158163) (lf 120410819158163)) (node (lf 135805995245751) (lf 7748308128972945932302) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1243039678521868309) (lf 954855485616750627) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 135801968320663) (lf 8855220874082240544808) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 1157509776696098838) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118619870) (lf 90170020102166) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 981886983952629915) (lf 1117010363385823267) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309039) (lf 9372026949020989390894) (lf 4228309039) (lf 4228309039)) (node (lf 1056857) (lf 17248600134) (lf 1056857) (lf 1056857)) (node (lf 3473689) (lf 135253218738246) (lf 3473689) (lf 3473689))) (node (node (lf 125905424130181) (lf 6715371531134182948888) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874311) (lf 9150539933640156676168) (lf 57729796874311) (lf 57729796874311)) (node (lf 200119438671916) (lf 91268592222216) (lf 200119438671916) (lf 200119438671916)) (lf 3359055)))) (node (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 126456052383911) (lf 7822320290746845429784) (lf 126456052383911) (lf 126456052383911)) (node (lf 1687756) (lf 9298122896727891165262) (lf 1687756) (lf 1687756)) (node (lf 16443662547) (lf 8559928838321111941132) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789794827) (lf 963849490866135056) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288719405) (lf 7895963155152276619294) (lf 3288719405) (lf 3288719405)) (node (lf 134705007206611) (lf 1107974028415385612) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775456441) (lf 7748524301755060109326) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118209782210711) (lf 1135002771930857507) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 8855364989270316662824) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855771) (lf 17248239642) (lf 138003407855771) (lf 138003407855771)) (node (lf 3260675) (lf 91269800181786) (lf 3260675) (lf 3260675))) (node (node (lf 34636696870935) (lf 7379409277394614468624) (lf 34636696870935) (lf 34636696870935)) (node (lf 499769) (lf 9150485880549023481910) (lf 499769) (lf 499769)) (node (lf 1990885) (lf 1044950573076250706) (lf 1990885) (lf 1990885)) (lf 3227941))) (node (node (node (lf 110511187435657) (lf 3211631) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402149) (lf 8855148809891132719132) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972559) (lf 9372081014206750490710) (lf 14966972559) (lf 14966972559)) (node (lf 136905641205973) (lf 7748326142271943819276) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9346855575561) (lf 1143997876691820568) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686381) (lf 8043600158137004769310) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415303) (lf 1157540562485264398) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702428837122097210) (lf 891797393312530452) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 972865490711134344) (lf 1144014369366392867) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1126004373065261210) (lf 9371864818334892130348) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832803997) (lf 891802896977936420) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 9076843004048964386842) (lf 3326217) (lf 3326217))) (node (node (lf 122606218043535) (lf 7527172381168909221904) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105505) (lf 8043681238323460374586) (lf 2105505) (lf 2105505)) (node (lf 66528037642281) (lf 76974940848136) (lf 66528037642281) (lf 66528037642281)) (lf 3424565))) (node (node (node (lf 42333143932939) (lf 3449251) (lf 42333143932939) (lf 42333143932939)) (node (lf 8560118009301034123400) (lf 6863008536317934354460) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432081) (lf 725162012505718792) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 9002956940865608237068) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6493974569610265067656) (lf 819741997224189982) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1098981675520925860) (lf 8855419026968287068190) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901719) (lf 141298384551956) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 15570108436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10404369013426501148682) (lf 1144026463994478627) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685058221) (lf 9371864819434403758126) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 945847192018108454) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 115459861659686) (lf 3522833) (lf 3522833))) (node (node (lf 319523) (lf 6715317487938654404632) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 9150666026733141884986) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 1098953083653881864) (lf 136904835670185) (lf 136904835670185)) (lf 3227973))) (node (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580074636) (lf 7822320292945868685340) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 133605361344659) (lf 725157614727577612) (lf 133605361344659) (lf 133605361344659)) (node (lf 135805189939383) (lf 7748326143371455447054) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650343447) (lf 810742494416699427) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107986675685179542) (lf 7896026211044618059816) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564270233) (lf 1157516373765963798) (lf 14564270233) (lf 14564270233)) (node (lf 1153061708849987774) (lf 91269531746326) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 15944730714125) (lf 1135026961187029027) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 9371765743541136310324) (lf 8523341871) (lf 8523341871)) (node (lf 1827033) (lf 17248878696) (lf 1827033) (lf 1827033)) (node (lf 3195163) (lf 135254024044626) (lf 3195163) (lf 3195163))) (node (node (lf 1026915284316102788) (lf 7379472332187444281368) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 99135754527527676485877768) (lf 9371909869724328706120) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523751471) (lf 127552476479496) (lf 8523751471) (lf 8523751471)) (lf 3277139)))) (node (node (node (node (lf 40134926082057) (lf 3342691) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 9371864807339775852568) (lf 57727112241189) (lf 57727112241189)) (node (lf 630797) (lf 9372062995410194464846) (lf 630797) (lf 630797)) (node (lf 1126035163149394130) (lf 945832893064839180) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 9961593097067841052682) (lf 1134986279256350736) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3288702993) (lf 9371720695450234617886) (lf 3288702993) (lf 3288702993)) (node (lf 134154915848402) (lf 141296773791758) (lf 134154915848402) (lf 134154915848402)) (node (lf 136904835801273) (lf 9002956941965119864846) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 963870386419859607) (lf 963869282075574307) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622809) (lf 8855401018067335692328) (lf 16711622809) (lf 16711622809)) (node (lf 8389369947) (lf 1157552657918656538) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 108861986488346) (lf 3326211) (lf 3326211))) (node (node (lf 52231030431771) (lf 8855148803294062952464) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564849) (lf 8855364996966898057270) (lf 1564849) (lf 1564849)) (node (lf 15638241445) (lf 1157560358258262098) (lf 15638241445) (lf 15638241445)) (lf 3162407))) (node (node (node (lf 900803498022609028) (lf 3309935) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 128105521160359) (lf 6715371533333206204444) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465169) (lf 9298276037806919712880) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 7748371178268217606156) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 26939175837705) (lf 819740897712562204) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325524299813) (lf 9297996769550045495326) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804653068499) (lf 1157559254183215118) (lf 135804653068499) (lf 135804653068499)) (node (lf 138005018534075) (lf 1125984577425457172) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1269787) (lf 1080966172666970147) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 9372080991117006307372) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 1157552658589745188) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 7748380198661611896868) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843104910) (lf 9150485859658302554128) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521466952) (lf 9371864826031473524794) (lf 178126521466952) (lf 178126521466952)) (node (lf 1621361844068098088) (lf 5682236760618164142088) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359035))) (node (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 1425580) (lf 8855256896282189807644) (lf 1425580) (lf 1425580)) (node (lf 1728595) (lf 10805641224) (lf 1728595) (lf 1728595)) (node (lf 1684415537855774774) (lf 9529622542) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10403111059) (lf 963857187447529502) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 9150666011339979096094) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 108862456250388) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606975676) (lf 945864778902454292) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120407060603027) (lf 1117005965339246627) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091053) (lf 9298086850338686091310) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 1157552658723962918) (lf 14967038111) (lf 14967038111)) (node (lf 3326229) (lf 137450094542886) (lf 3326229) (lf 3326229))) (node (node (lf 1315075283132653602) (lf 8043483061248158040088) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 126457663258823) (lf 9372080998813587701818) (lf 126457663258823) (lf 126457663258823)) (node (lf 9150634525732254580904) (lf 6125012661583527231496) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162439))) (node (node (node (lf 918820095555379332) (lf 702640709056036880) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3154436111) (lf 8043735265026314502172) (lf 3154436111) (lf 3154436111)) (node (lf 1089990970819895442) (lf 1157507577001721868) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9150697582724241866934) (lf 7305649321597894688782) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1252047977422454807) (lf 963864884028997667) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825655833) (lf 7379535391378320605224) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694811) (lf 1157540563022135318) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056889) (lf 115458787917846) (lf 1056889) (lf 1056889))) (node (node (lf 51129237069837) (lf 1144046255204073507) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 9371864822732938641460) (lf 12819325087) (lf 12819325087)) (node (lf 1810649) (lf 17248993398) (lf 1810649) (lf 1810649)) (node (lf 3375389) (lf 137454523727976) (lf 3375389) (lf 3375389))) (node (node (lf 30239724216359) (lf 7379508360984463310872) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125705) (lf 9372026963314640552008) (lf 119310502125705) (lf 119310502125705)) (node (lf 201219084517422) (lf 7748524298456525225992) (lf 201219084517422) (lf 201219084517422)) (lf 3359063))))) (node (node (node (node (node (lf 17314365450) (lf 3408225) (lf 17314365450) (lf 17314365450)) (node (lf 100617059377319) (lf 7896026202248525037592) (lf 100617059377319) (lf 100617059377319)) (node (lf 972891882211819656) (lf 9371900864724097204300) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 925745) (lf 639588114242846732) (lf 925745) (lf 925745))) (node (node (lf 17043571204107) (lf 810727101253836816) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318524477583) (lf 9298140883638609985564) (lf 97318524477583) (lf 97318524477583)) (node (lf 7852433491) (lf 891801246301208588) (lf 7852433491) (lf 7852433491)) (node (lf 113643749955258445950812216) (lf 7748380186566983991310) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118207768879251) (lf 810743593928343587) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639529) (lf 7600959370658021179432) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 1107974029086474262) (lf 14832853147) (lf 14832853147)) (node (lf 2105585) (lf 9003056025554968707094) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186381) (lf 5829855753602429288464) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819226783) (lf 9372080995515052818484) (lf 12819226783) (lf 12819226783)) (node (lf 2105561) (lf 1044943976006484038) (lf 2105561) (lf 2105561)) (node (lf 3359007) (lf 9002956972751445442630) (lf 3359007) (lf 3359007)))) (node (node (node (lf 84122371432581) (lf 3342697) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128457) (lf 6641539521041959993372) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465223) (lf 9298276022413756923988) (lf 5436465223) (lf 5436465223)) (node (lf 68727329169461) (lf 82472767504396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198713999) (lf 810731499300347928) (lf 113811198713999) (lf 113811198713999)) (node (lf 91882494582086001678942224) (lf 8855220868584682405918) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65426781003847) (lf 738678859104550926) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854496202495295672) (lf 945838390622994452) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84628054252200188107210772) (lf 918834384642424867) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11585104751533025091610) (lf 9372026945722454507560) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369885) (lf 1125988427864424474) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 137449289236506) (lf 3514795) (lf 3514795))) (node (node (lf 86441664234464075638292494) (lf 8855220860888101011472) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548449) (lf 9371909859828724056118) (lf 1548449) (lf 1548449)) (node (lf 15638257831) (lf 1126027460996972648) (lf 15638257831) (lf 15638257831)) (lf 3424553))) (node (node (node (lf 1812045835) (lf 3309941) (lf 1812045835) (lf 1812045835)) (node (lf 128105521160357) (lf 6862963500321660567580) (lf 128105521160357) (lf 128105521160357)) (node (lf 7583965201) (lf 88520753422358) (lf 7583965201) (lf 7583965201)) (node (lf 9150688575524852891828) (lf 127552744914956) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 82209907429036952849055752) (lf 963856087935901724) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 8043699237328807100446) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 88520752545812) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052310303523002) (lf 11140382740) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 50029725442059) (lf 1117002666804314147) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094009373) (lf 7896026214343152943150) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 11140382753) (lf 6376054863) (lf 6376054863)) (node (lf 3260687) (lf 135250937036836) (lf 3260687) (lf 3260687))) (node (node (lf 270361) (lf 8855364976076177129488) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 8043744288718243676218) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608430249) (lf 675614712372822024) (lf 128108608430249) (lf 128108608430249)) (lf 3440961))) (node (node (node (lf 86321394720901) (lf 3309947) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020201997) (lf 7896044218846057807900) (lf 3020201997) (lf 3020201997)) (node (lf 185823505596499) (lf 1157540562082611208) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672183) (lf 1107963581577723918) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46731190542357) (lf 774711497837576227) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 7600842277067709333544) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 141303619682324) (lf 14564384969) (lf 14564384969)) (node (lf 8523833407) (lf 1099005860212703252) (lf 8523833407) (lf 8523833407))) (node (node (lf 120409073868947) (lf 1135023662652096547) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341807) (lf 9150548926545760272430) (lf 4228341807) (lf 4228341807)) (node (lf 761945) (lf 1125991177113255974) (lf 761945) (lf 761945)) (node (lf 3326231) (lf 115462009143366) (lf 3326231) (lf 3326231))) (node (node (lf 125905692598437) (lf 8043492068447412797464) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 9298086864632337252424) (lf 5973286983) (lf 5973286983)) (node (lf 7583932461) (lf 7748371176069194350600) (lf 7583932461) (lf 7583932461)) (lf 3342663)))) (node (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 100067236446375) (lf 8043618169236979400728) (lf 100067236446375) (lf 100067236446375)) (node (lf 1044953874766045320) (lf 9372081008709192351820) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1153054011328954544) (lf 78074720927756) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 43432789811215) (lf 918813493921341456) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015105872015) (lf 9372080982320913285148) (lf 105015105872015) (lf 105015105872015)) (node (lf 7852433429) (lf 1157552656979132428) (lf 7852433429) (lf 7852433429)) (node (lf 136905775554777) (lf 134149948997646) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 100615985488019) (lf 981880382318559267) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639129) (lf 9298059825442386935848) (lf 12416639129) (lf 12416639129)) (node (lf 14967070875) (lf 738678859909857306) (lf 14967070875) (lf 14967070875)) (node (lf 3219847) (lf 7748371185964799000602) (lf 3219847) (lf 3219847))) (node (node (lf 990895282853224588) (lf 6862891436130552741904) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 516153) (lf 9371783759039157452854) (lf 516153) (lf 516153)) (node (lf 9445732885817342951584) (lf 1157560357452955718) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522847))) (node (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121824421) (lf 7822131141761518780444) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448463) (lf 9150666042126304673878) (lf 14027448463) (lf 14027448463)) (node (lf 139104933028069) (lf 6051225687487578062860) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 113261375783055) (lf 954846689523687448) (lf 113261375783055) (lf 113261375783055)) (node (lf 16174686383) (lf 7896017198347805163550) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 17248141326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727731871803) (lf 738675003700232212) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119307280507017) (lf 1080963973643681827) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325083) (lf 9371765739143089799212) (lf 12819325083) (lf 12819325083)) (node (lf 14832853149) (lf 11007172644) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 9224263834251578359834) (lf 3211529) (lf 3211529))) (node (node (lf 87421577519247) (lf 7896026197850478526480) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105529) (lf 9372026953419035902006) (lf 2105529) (lf 2105529)) (node (lf 1108013067185733798) (lf 1126035157578367094) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3440943))) (node (node (node (lf 15944059559947) (lf 3375481) (lf 15944059559947) (lf 15944059559947)) (node (lf 8560118009301034123428) (lf 8043591149838238384156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027448465) (lf 725157614459142152) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511255) (lf 7748524300655548481548) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697059465) (lf 1144000075715076124) (lf 114908697059465) (lf 114908697059465)) (node (lf 134153036562613) (lf 9371873817837565493278) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076798002144061571222) (lf 90170758299668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615677) (lf 1098969576328445972) (lf 8389615677) (lf 8389615677))) (node (node (lf 10404224882845128286218) (lf 963882476215304227) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685107373) (lf 9371783754641110941742) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 891803996489564198) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 8560235096289913225252) (lf 3440913) (lf 3440913))) (node (node (lf 1319065) (lf 9372026932528314974224) (lf 1319065) (lf 1319065)) (node (lf 179226167328839) (lf 9150566947541339553850) (lf 179226167328839) (lf 179226167328839)) (node (lf 136905372803273) (lf 891787497707831304) (lf 136905372803273) (lf 136905372803273)) (lf 3547567))) (node (node (node (lf 112710479126669) (lf 3506557) (lf 112710479126669) (lf 112710479126669)) (node (lf 12684992677) (lf 9297996768450533867548) (lf 12684992677) (lf 12684992677)) (node (lf 133605361377491) (lf 1157559253780561928) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310323415) (lf 6051225688587089690638) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1243039680132481045) (lf 963862685005709347) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 855785096552431766) (lf 9371729708147047514152) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16711885013) (lf 738678859641421846) (lf 16711885013) (lf 16711885013)) (node (lf 1153061709118619838) (lf 7748371183765775745046) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 981886983818403986) (lf 1135024762163740707) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228309023) (lf 9372062977818008420398) (lf 4228309023) (lf 4228309023)) (node (lf 729121) (lf 14094180434) (lf 729121) (lf 729121)) (node (lf 3490073) (lf 137452242026566) (lf 3490073) (lf 3490073))) (node (node (lf 99517413499013) (lf 7379454317788934766616) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 9298113886230101524552) (lf 57729259986953) (lf 57729259986953)) (node (lf 200118633070636) (lf 7748380183268449107976) (lf 200118633070636) (lf 200118633070636)) (lf 3162451)))) (node (node (node (node (lf 22541666230281) (lf 3228003) (lf 22541666230281) (lf 22541666230281)) (node (lf 126456052433063) (lf 7896107267041817853976) (lf 126456052433063) (lf 126456052433063)) (node (lf 1786060) (lf 9371909873022863589454) (lf 1786060) (lf 1786060)) (node (lf 16846348531) (lf 747674506507747340) (lf 16846348531) (lf 16846348531))) (node (node (lf 43433863536651) (lf 981863889644052496) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288719377) (lf 8043537107742221467678) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269854716114) (lf 1125988426924900364) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641238745) (lf 8560181040999756775438) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 819742003801809042) (lf 1144009971319816227) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16711622837) (lf 9150512894450206359592) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 891801247240732698) (lf 16846119067) (lf 16846119067)) (node (lf 3285391) (lf 7305658335394219212826) (lf 3285391) (lf 3285391))) (node (node (lf 52228882915351) (lf 7600770206279531741200) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 9371846809433940754486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990887) (lf 1157552661676752978) (lf 1990887) (lf 1990887)) (lf 3260709))) (node (node (node (lf 110512261177481) (lf 3244399) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121824393) (lf 9150296715071022415900) (lf 97318121824393) (lf 97318121824393)) (node (lf 122609439662223) (lf 9298239996915272777818) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641074869) (lf 8559982881516640485388) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 26939175854093) (lf 711654505380560924) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686377) (lf 9371765731446508404766) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 1044923633766301710) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702429936633724986) (lf 1044919782924828692) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 972878685320454294) (lf 927843783054671907) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548349) (lf 7896134299634698403884) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 945846092506480676) (lf 16980353229) (lf 16980353229)) (node (lf 3358987) (lf 9224416956638909235226) (lf 3358987) (lf 3358987))) (node (node (lf 7010483411371519295630) (lf 7822320286348798918672) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445588753034933305504) (lf 8855337977568157040698) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 62129453998121) (lf 7748263089678137262088) (lf 62129453998121) (lf 62129453998121)) (lf 3359031))) (node (node (node (lf 42334217674763) (lf 3473785) (lf 42334217674763) (lf 42334217674763)) (node (lf 8560118009301034107016) (lf 7379517370382741323804) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16174948553) (lf 1157507576733286408) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537923154006) (lf 9003056020057410568204) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7674638256168252850316) (lf 900806791724818462) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1499191) (lf 9150566932148176764958) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 1318932) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245789) (lf 16375513108) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87421711769747) (lf 963883575726948387) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685058205) (lf 7896134300734210031662) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 945847189870624806) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 127554489745446) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 6862891440528599253016) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 9298239979323086733370) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063176) (lf 1107960283042840584) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260741))) (node (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 1089990970954121427) (lf 88520081440780) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9372063017957968363734) (lf 8559982882616152113166) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 47830836387863) (lf 819749693805658147) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 8855256902879259574312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711884953) (lf 10805755926) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 7748380190965030502422) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025429) (lf 1144034160575987747) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341855) (lf 8043618184630142189620) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 16375881844) (lf 1827025) (lf 1827025)) (node (lf 3244315) (lf 137453047332946) (lf 3244315) (lf 3244315))) (node (node (lf 1026919682362613892) (lf 7379481339386699038744) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128107132035271) (lf 8855419050058031251528) (lf 128107132035271) (lf 128107132035271)) (node (lf 7583948847) (lf 134149546344456) (lf 7583948847) (lf 7583948847)) (lf 3293523)))) (node (node (node (node (lf 1188972293469110281) (lf 3178857) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 57727649128487) (lf 9298113859841822457880) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027432077) (lf 9372081009808703979598) (lf 14027432077) (lf 14027432077)) (node (lf 2007157) (lf 1044912086343385100) (lf 2007157) (lf 2007157))) (node (node (lf 9961593105863934074890) (lf 1143993478645309456) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7583703085) (lf 7379481342685233922078) (lf 7583703085) (lf 7583703085)) (node (lf 134155184283858) (lf 725162012908371982) (lf 134155184283858) (lf 134155184283858)) (node (lf 9445854497302812360920) (lf 693636807732150292) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 963870386419851410) (lf 1080962874132037667) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9150418326558640242840) (lf 9150548923247225389096) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241869853) (lf 1098966830100152346) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 115459056353306) (lf 3350935) (lf 3350935))) (node (node (lf 34636696838159) (lf 7379454313390888255504) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564833) (lf 9150512902146787754038) (lf 1564833) (lf 1564833)) (node (lf 16443547813) (lf 1126015366369067090) (lf 16443547813) (lf 16443547813)) (lf 3211559))) (node (node (node (lf 900812294115631236) (lf 3342703) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 128104447402121) (lf 6862945485923151052828) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965261) (lf 9372063014101892137072) (lf 7583965261) (lf 7583965261)) (node (lf 134705544077493) (lf 91268860657676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 82208726765350394861289480) (lf 900805692213190684) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 64324987297813) (lf 9371783745845017919518) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976631447) (lf 1107974028549603342) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144052860663513306) (lf 747687700647411732) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 17044376608779) (lf 1135009369000722467) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107771) (lf 7379508373079091216430) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 1098968479837356068) (lf 6376087639) (lf 6376087639)) (node (lf 3326221) (lf 108862657576996) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627843072142) (lf 9298059812248247402512) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 21743894600) (lf 7896134307331279798330) (lf 21743894600) (lf 21743894600)) (node (lf 1621357445551554600) (lf 78074452492296) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391803))) (node (node (node (lf 9887652997286160605194) (lf 3195259) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1523884) (lf 9371765730346996776988) (lf 1523884) (lf 1523884)) (node (lf 50033618231379) (lf 17248092168) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672243) (lf 891790796242714638) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14161207443) (lf 1080950779503992862) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544570728486) (lf 9298239963929923944478) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901705) (lf 141301337702420) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606779068) (lf 1044943972181000212) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 120409073885339) (lf 1135020364117164067) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091037) (lf 9371873826633658515502) (lf 16980091037) (lf 16980091037)) (node (lf 17114587343) (lf 1098969579348983846) (lf 17114587343) (lf 17114587343)) (node (lf 3211543) (lf 7748524314949199642662) (lf 3211543) (lf 3211543))) (node (node (lf 1315079681179164706) (lf 6198817661073102192664) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 126458200129735) (lf 8855355999663247949896) (lf 126458200129735) (lf 126458200129735)) (node (lf 9150666052579047833768) (lf 84671522357256) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211591))) (node (node (node (lf 918828891648401540) (lf 711647908310794256) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228243471) (lf 8855401011470265925660) (lf 4228243471) (lf 4228243471)) (node (lf 1089990970954113170) (lf 725164211797442572) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9372063017957162926262) (lf 7748371179367729233934) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1252047979033067543) (lf 981879282806915107) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639543) (lf 7600896320263237877800) (lf 8120639543) (lf 8120639543)) (node (lf 12765696389844770185242) (lf 1044923634303172630) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 1056881) (lf 127553416003606) (lf 1056881) (lf 1056881))) (node (node (lf 85837127537679366701088780) (lf 1135043453861691427) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325179) (lf 8855364995867386429492) (lf 17114325179) (lf 17114325179)) (node (lf 1810641) (lf 16778535034) (lf 1810641) (lf 1810641)) (node (lf 3391773) (lf 135256305746036) (lf 3391773) (lf 3391773))) (node (node (lf 10846928735012546469922) (lf 7822230218754297856024) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 128106595147913) (lf 9372062992111659581512) (lf 128106595147913) (lf 128106595147913)) (node (lf 201218144714798) (lf 8560181037701221892104) (lf 201218144714798) (lf 201218144714798)) (lf 3359067))))) (node (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 9150404799263056248856) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044949476249747592) (lf 9371927886321861476428) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140753663492304) (lf 5682236762817187397644) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 25839664226315) (lf 819734300642795536) (lf 25839664226315) (lf 25839664226315)) (node (lf 12819226791) (lf 9371927859933582409756) (lf 12819226791) (lf 12819226791)) (node (lf 5704933397) (lf 945844441829752844) (lf 5704933397) (lf 5704933397)) (node (lf 113643749955258445145505848) (lf 108861181181966) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100615985504407) (lf 819750793317302307) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639513) (lf 7822320299542938452008) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 1157560354231730198) (lf 14967070931) (lf 14967070931)) (node (lf 3162371) (lf 6125057707475405668378) (lf 3162371) (lf 3162371))) (node (node (lf 846764701413228684) (lf 7379382255796850196496) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325167) (lf 7896044233139708969014) (lf 17114325167) (lf 17114325167)) (node (lf 1777825) (lf 1157552660871446598) (lf 1777825) (lf 1777825)) (node (lf 3408159) (lf 9003056058540317540434) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92918464454789) (lf 3178861) (lf 92918464454789) (lf 92918464454789)) (node (lf 89462576903014139050622984) (lf 6715326497336932417564) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5302181903) (lf 9372081013107238862932) (lf 5302181903) (lf 5302181903)) (node (lf 1675405039931916340) (lf 7748308127873434304524) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113811198828687) (lf 837753097467224088) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702701) (lf 9371729702649489375262) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 747686058359308302) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 1044917583901540372) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 927841584031383587) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1414197357230645274) (lf 9372062974519473537064) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 14832853205) (lf 1157562553523453978) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 7748524308352129875994) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798358) (lf 9371729694952907980816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 9298140897932261146678) (lf 2105533) (lf 2105533)) (node (lf 16577781959) (lf 1157562558757945448) (lf 16577781959) (lf 16577781959)) (lf 3457321))) (node (node (node (lf 1812062219) (lf 3252619) (lf 1812062219) (lf 1812062219)) (node (lf 128104447385737) (lf 8043555121041219354652) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448525) (lf 141300532297761) (lf 14027448525) (lf 14027448525)) (node (lf 9298262528114529304756) (lf 134149814779916) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 79724190736521) (lf 981870486713819164) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 7896134291938117009438) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 141297310679060) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 891803990382395412) (lf 2072701) (lf 2072701))) (node (node (lf 50031738724379) (lf 1135017065582231587) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107757) (lf 9150404811357684154414) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 11141390374) (lf 8523604055) (lf 8523604055)) (node (lf 3293455) (lf 137449960325156) (lf 3293455) (lf 3293455))) (node (node (lf 270353) (lf 9150512881256066826256) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 9298122885732774887482) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 132506789388489) (lf 738665108095533064) (lf 132506789388489) (lf 132506789388489)) (lf 3473729))) (node (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068316686594672459788) (lf 8043618171436002656284) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410953392339) (lf 1044923633363648520) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 82472901722126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801155093) (lf 837761893560287267) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 7822203205952626606120) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 141303753916436) (lf 16711885015) (lf 16711885015)) (node (lf 8523800671) (lf 6125012669280108625942) (lf 8523800671) (lf 8523800671))) (node (node (lf 837756402579759250) (lf 1144030862041055267) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341791) (lf 9371909855430677545006) (lf 4228341791) (lf 4228341791)) (node (lf 761937) (lf 1157562554328760358) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 127556637229126) (lf 3408153) (lf 3408153))) (node (node (lf 99517145063557) (lf 9371657641756916432920) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047028807) (lf 9371873840927309676616) (lf 7047028807) (lf 7047028807)) (node (lf 8389238829) (lf 8560027915313891016712) (lf 8389238829) (lf 8389238829)) (lf 3490121)))) (node (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531660455) (lf 7527172385566955733016) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14698537165) (lf 8855401038958056620110) (lf 14698537165) (lf 14698537165)) (node (lf 16577896691) (lf 7305550241306580729868) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863553039) (lf 927820693310300176) (lf 43433863553039) (lf 43433863553039)) (node (lf 855780697969049742) (lf 6715371534432717832222) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102762974726248130400632852) (lf 1098966829160628236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554745) (lf 135249460641806) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118208171532435) (lf 1080959575597105187) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622839) (lf 9371846801737359360040) (lf 16711622839) (lf 16711622839)) (node (lf 16846119123) (lf 747686059164614682) (lf 16846119123) (lf 16846119123)) (node (lf 3227907) (lf 8560027925209495666714) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 7379400270195359711248) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 7896107283534492270646) (lf 516145) (lf 516145)) (node (lf 2900002) (lf 1126008769299300422) (lf 2900002) (lf 2900002)) (lf 3178789))) (node (node (node (lf 110512261111941) (lf 3342701) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335525) (lf 7895918118056491204636) (lf 101716168335525) (lf 101716168335525)) (node (lf 14966972615) (lf 9372026971011221946454) (lf 14966972615) (lf 14966972615)) (node (lf 139104933028053) (lf 6125012663782550487052) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113261375897743) (lf 1080947480969109528) (lf 113261375897743) (lf 113261375897743)) (node (lf 11879686313) (lf 8043591150937750011934) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 891801246435426318) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 747682203089190932) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 119309428007049) (lf 1116992771199516707) (lf 119309428007049) (lf 119309428007049)) (node (lf 16845889723) (lf 8043618180232095678508) (lf 16845889723) (lf 16845889723)) (node (lf 14832804045) (lf 11006910500) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 8560235090792355086362) (lf 3260681) (lf 3260681))) (node (node (lf 105014032031895) (lf 9371765723749927010320) (lf 105014032031895) (lf 105014032031895)) (node (lf 1450145) (lf 9372062982216054931510) (lf 1450145) (lf 1450145)) (node (lf 1908841) (lf 1157562559697469558) (lf 1908841) (lf 1908841)) (lf 3178801))) (node (node (node (lf 42332338626571) (lf 3408249) (lf 42332338626571) (lf 42332338626571)) (node (lf 8560081976655523119240) (lf 9297969746852769595420) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027432137) (lf 88519813005320) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511223) (lf 9002902897670079692812) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97316510998665) (lf 783713199668355102) (lf 97316510998665) (lf 97316510998665)) (node (lf 134152768102564) (lf 8043735266125826129950) (lf 134152768102564) (lf 134152768102564)) (node (lf 9076798002144061472918) (lf 141298250317844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566557) (lf 13288128532) (lf 8389566557) (lf 8389566557))) (node (node (lf 10404368998033204142090) (lf 1080976068271767587) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685107357) (lf 7600959373956556062766) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 1157533967026012198) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 9002956954059747770404) (lf 3457297) (lf 3457297))) (node (node (lf 1319057) (lf 9372080975723843518480) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 9298140900131284402234) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803241) (lf 945830694041583624) (lf 136905372803241) (lf 136905372803241)) (lf 3178821))) (node (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185293) (lf 9371783744745506291740) (lf 11611185293) (lf 11611185293)) (node (lf 120410953375891) (lf 1107974028146950152) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204310323383) (lf 6125012664882062114830) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1243039680132513813) (lf 1080956277062172707) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1107989974287311014) (lf 7379508369780556333096) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368537) (lf 1157515274254319638) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099733975230) (lf 8560027923010472411158) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 981886983952621714) (lf 1144031961552699427) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523341879) (lf 9372080992216517935150) (lf 8523341879) (lf 8523341879)) (node (lf 106390194915959185433296928) (lf 17248698450) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522841) (lf 127557442535506) (lf 3522841) (lf 3522841))) (node (node (lf 810742502202318980) (lf 7822176175558769311768) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973286921) (lf 8855401035659521736776) (lf 5973286921) (lf 5973286921)) (node (lf 200119438377004) (lf 108860778528776) (lf 200119438377004) (lf 200119438377004)) (lf 3195219)))) (node (node (node (node (lf 40133852274697) (lf 3260771) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 8855337958876459368472) (lf 1384489) (lf 1384489)) (node (lf 1786062) (lf 9150666037728258162766) (lf 1786062) (lf 1786062)) (node (lf 16577880275) (lf 9395404812) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863667727) (lf 1080943082922598416) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 6862963501421172195358) (lf 7583703087) (lf 7583703087)) (node (lf 120960776315090) (lf 1157562552583929868) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905641238713) (lf 9224263827654508593166) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 963857191877664914) (lf 819754091852234787) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416524441) (lf 9298086847040151207976) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 945844442769276954) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 7748380193164053757978) (lf 3293443) (lf 3293443))) (node (node (lf 34636696870927) (lf 7895918111459421437968) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564861) (lf 9371864823832450269238) (lf 1564861) (lf 1564861)) (node (lf 16242229476) (lf 1098993768604794962) (lf 16242229476) (lf 16242229476)) (lf 3309861))) (node (node (node (lf 110512261243017) (lf 3260783) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 9297870667660967264284) (lf 128104984289447) (lf 128104984289447)) (node (lf 999913480378695822) (lf 9372026973210245202010) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104664461525) (lf 6125057699778824273932) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361898509) (lf 774704900767768604) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686353) (lf 8043618172535514284062) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 1157552657113350158) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067032763) (lf 1098962979258581012) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7969822190145161576584) (lf 963872580610506787) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124085) (lf 9298113870836938735660) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 1157540563961659428) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 91270471270436) (lf 3178765) (lf 3178765))) (node (node (lf 8191075032088930599054) (lf 7896107262643771342864) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5704884297) (lf 9150485882748046737466) (lf 5704884297) (lf 5704884297)) (node (lf 66527500509225) (lf 9002641686692668473352) (lf 66527500509225) (lf 66527500509225)) (lf 3424567))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550791341) (lf 7896026204447548293148) (lf 12550791341) (lf 12550791341)) (node (lf 14027399313) (lf 725164211529007112) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537923153974) (lf 693632409685622798) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7674638256168252850312) (lf 918821190502735902) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424767508519) (lf 9298140884738121613342) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385289) (lf 1056788) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245757) (lf 16509747220) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 120407194837147) (lf 981897974504865827) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091061) (lf 8855364992568851546158) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 1157540564095877158) (lf 14967038159) (lf 14967038159)) (node (lf 3277077) (lf 134151559610406) (lf 3277077) (lf 3277077))) (node (node (lf 29140078370853) (lf 7379400274593406222360) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575865450695) (lf 9372026955618059157562) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052579048063144) (lf 1125974681820758024) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293509))) (node (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 8043699236229295472668) (lf 3288719399) (lf 3288719399)) (node (lf 981902380739747986) (lf 141296639574028) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372063017957968363702) (lf 6125057700878335901710) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47832447000599) (lf 918828887084204067) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220062870) (lf 9150404808059149271080) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 17248206870) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 8560036930209727168534) (lf 1056895) (lf 1056895))) (node (node (lf 51129237069845) (lf 1117024657037197347) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325111) (lf 7822320306140008218676) (lf 12819325111) (lf 12819325111)) (node (lf 2105567) (lf 17248977012) (lf 2105567) (lf 2105567)) (node (lf 3277083) (lf 134155988795496) (lf 3277083) (lf 3277083))) (node (node (lf 1026919682631049348) (lf 7822203197156533583896) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614601) (lf 9150666034429723279432) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523472943) (lf 135249057988616) (lf 8523472943) (lf 8523472943)) (lf 3342675)))) (node (node (node (node (lf 1188989885655154697) (lf 3211625) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 57727112241161) (lf 9372026936926361485336) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738445) (lf 9150666041026793046100) (lf 14832738445) (lf 14832738445)) (node (lf 68727597867093) (lf 1098955282677137420) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9961593105864873598986) (lf 756688302966595608) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288670225) (lf 7600842271570151194654) (lf 3288670225) (lf 3288670225)) (node (lf 134155184308437) (lf 1157507577135939598) (lf 134155184308437) (lf 134155184308437)) (node (lf 9445854497302812360888) (lf 738672804676943892) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253401) (lf 1116991671687872547) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9371909852132142661672) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 1157559254988521498) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 127553684439066) (lf 3416479) (lf 3416479))) (node (node (lf 52228882882575) (lf 7822176171160722800656) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105535) (lf 9371900852629469298742) (lf 2105535) (lf 2105535)) (node (lf 134155989721252) (lf 1157562557281550418) (lf 134155989721252) (lf 134155989721252)) (lf 3227943))) (node (node (node (lf 900812294652502148) (lf 3482023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318121808009) (lf 7379454319987958022172) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436448785) (lf 9372081028500401651824) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040563618513108) (lf 7748380185467472363532) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82209907356971112272592904) (lf 918820090991108124) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11363464596172608667668) (lf 7600959365160463040542) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 135804116164807) (lf 1157560353694859278) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663513274) (lf 11006148628) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 32437673631771) (lf 1144016568389681187) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 7600869301964008489006) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 1157559255659610148) (lf 6376087631) (lf 6376087631)) (node (lf 3162383) (lf 115459727441956) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 9371846788543219826704) (lf 1318945) (lf 1318945)) (node (lf 21743960136) (lf 8043708259921224646714) (lf 21743960136) (lf 21743960136)) (node (lf 1621361843598065704) (lf 7305550239107557474312) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3350935))) (node (node (node (lf 9887797112474236461066) (lf 3219847) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1523886) (lf 7379535384781250838556) (lf 1523886) (lf 1523886)) (node (lf 1522266157846528083) (lf 891801246032773128) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775538391) (lf 945833992576466958) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161240211) (lf 1116979577059827742) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968597014) (lf 9372026940224896368670) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 5973286937) (lf 127554154201108) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609204125884) (lf 1098987168514752532) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 102815008776339) (lf 1144027563506122787) (lf 102815008776339) (lf 102815008776339)) (node (lf 9298010295745849426076) (lf 9150539919346505515054) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14966972575) (lf 1157559255793827878) (lf 14966972575) (lf 14966972575)) (node (lf 3227927) (lf 8560235097389424853030) (lf 3227927) (lf 3227927))) (node (node (lf 1315079681447600162) (lf 6641539518842936737816) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 126458200178887) (lf 9371864833728054919240) (lf 126458200178887) (lf 126458200178887)) (node (lf 9150666052578913616040) (lf 7305604282303086018568) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227975))) (node (node (node (lf 918828892453732493) (lf 756683904920084496) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11142112670088899641358) (lf 9150548916650155622428) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1744981) (lf 747686058225090572) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 8560027918612425900046) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1252047979033116695) (lf 1080958476085461027) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825639449) (lf 8043618178033072422952) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 1157552657650221078) (lf 14832853203) (lf 14832853203)) (node (lf 2105599) (lf 134150485868566) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736280084) (lf 1144050653250650147) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 8855392017465150701620) (lf 12819292335) (lf 12819292335)) (node (lf 2105565) (lf 17249026170) (lf 2105565) (lf 2105565)) (node (lf 3440925) (lf 137455329034356) (lf 3440925) (lf 3440925))) (node (node (lf 1324083581899038754) (lf 7896017195049270280216) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128107132035209) (lf 9372081006510169096264) (lf 128107132035209) (lf 128107132035209)) (node (lf 201219084238894) (lf 8560235080896750436360) (lf 201219084238894) (lf 201219084238894)) (lf 3539291))))) (node (node (node (node (node (lf 1196164) (lf 3473761) (lf 1196164) (lf 1196164)) (node (lf 127005875314855) (lf 9371765728147973521432) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874296258696) (lf 9372026965513663807564) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 140753663492272) (lf 6051171644292049518604) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 43431850270731) (lf 837748699420712976) (lf 43431850270731) (lf 43431850270731)) (node (lf 11745419407) (lf 9372026939125384740892) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158293) (lf 1157540562351046668) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955257345633878072) (lf 115458251046926) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118208171548823) (lf 927837185984806947) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 7896107275837910876200) (lf 12416639157) (lf 12416639157)) (node (lf 138003676356819) (lf 1125988427595989014) (lf 138003676356819) (lf 138003676356819)) (node (lf 3187075) (lf 90170288537626) (lf 3187075) (lf 3187075))) (node (node (lf 990895282853224602) (lf 9371630615761105649680) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325151) (lf 8043618185729653817398) (lf 17114325151) (lf 17114325151)) (node (lf 2105553) (lf 1098987171535028294) (lf 2105553) (lf 2105553)) (node (lf 3440927) (lf 9076843034835289964626) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110510650499205) (lf 3195245) (lf 110510650499205) (lf 110510650499205)) (node (lf 89464347826477860678582280) (lf 6862900449926877265948) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12322848423588720590862) (lf 9298140915524447191126) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1675407238955171892) (lf 8559964867118130970636) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 95668115996815) (lf 900803493189935128) (lf 95668115996815) (lf 95668115996815)) (node (lf 11879702697) (lf 6715425577628246376478) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003799) (lf 1157516373229092878) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 1107967979624251412) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107194376) (lf 954863182198259747) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107355) (lf 9372080988917983051816) (lf 12685107355) (lf 12685107355)) (node (lf 14832853197) (lf 747687708901818404) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 8560181047596826542106) (lf 3383707) (lf 3383707))) (node (node (lf 86441664369572614550798350) (lf 7379508356586416799760) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 9371927874227233570870) (lf 1515697) (lf 1515697)) (node (lf 16577781927) (lf 1108019659557224564) (lf 16577781927) (lf 16577781927)) (lf 3506473))) (node (node (node (lf 1197971795471335435) (lf 3277175) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 128105521160329) (lf 6862972507520915324956) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027448521) (lf 725156514947497992) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040562678857908) (lf 135249326424076) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 97316511015053) (lf 1080949679992365084) (lf 97316511015053) (lf 97316511015053)) (node (lf 103366442524836) (lf 8855364983772758523934) (lf 103366442524836) (lf 103366442524836)) (node (lf 9076798002144061571270) (lf 88521021014036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615733) (lf 945847186716147732) (lf 8389615733) (lf 8389615733))) (node (node (lf 32437673615371) (lf 1144024264971190307) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107741) (lf 8043618181331607306286) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 11141128230) (lf 6376054815) (lf 6376054815)) (node (lf 3375377) (lf 7748524313849688014884) (lf 3375377) (lf 3375377))) (node (node (lf 1319071) (lf 9371873810140984098832) (lf 1319071) (lf 1319071)) (node (lf 179225630408775) (lf 9371909862027747311674) (lf 179225630408775) (lf 179225630408775)) (node (lf 136904835899593) (lf 747672307484491784) (lf 136904835899593) (lf 136904835899593)) (lf 3506497))) (node (node (node (lf 112709673787525) (lf 3391869) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686309) (lf 8855274910680699322396) (lf 11879686309) (lf 11879686309)) (node (lf 118211795902611) (lf 1157552656710696968) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204310421719) (lf 7305586271203111387150) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46732801187861) (lf 927833887449874467) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 7895990182247599030312) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 725164212468531222) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634616894) (lf 84672461881366) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 981871590655615122) (lf 1080981565829988387) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341883) (lf 9150666020136072118318) (lf 8523341883) (lf 8523341883)) (node (lf 729169) (lf 13288874054) (lf 729169) (lf 729169)) (node (lf 3424537) (lf 134153707094086) (lf 3424537) (lf 3424537))) (node (node (lf 125906229469349) (lf 6420223625954293252120) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528713) (lf 7896161336625625464904) (lf 4899528713) (lf 4899528713)) (node (lf 200119438671948) (lf 9002749773083725561864) (lf 200119438671948) (lf 200119438671948)) (lf 3539273)))) (node (node (node (node (lf 90169349832837) (lf 3162467) (lf 90169349832837) (lf 90169349832837)) (node (lf 126455515512999) (lf 7600959361861928157208) (lf 126455515512999) (lf 126455515512999)) (node (lf 14631420108) (lf 9150548944137946316878) (lf 14631420108) (lf 14631420108)) (node (lf 16846332147) (lf 7748272099076415275020) (lf 16846332147) (lf 16846332147))) (node (node (lf 25840603750411) (lf 954842291477176336) (lf 25840603750411) (lf 25840603750411)) (node (lf 1450033) (lf 7379454321087469649950) (lf 1450033) (lf 1450033)) (node (lf 134704738771155) (lf 1157559254048997388) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775456473) (lf 137448483930126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118209782145171) (lf 1116988373152940067) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622761) (lf 9371864816135868874792) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 10805788698) (lf 14698569883) (lf 14698569883)) (node (lf 3252619) (lf 9002749782979330211866) (lf 3252619) (lf 3252619))) (node (node (lf 17044242358287) (lf 8043483056850111528976) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056831) (lf 8855337975369133785142) (lf 1056831) (lf 1056831)) (node (lf 1892581) (lf 1157562556476244038) (lf 1892581) (lf 1892581)) (lf 3195173))) (node (node (node (lf 92919001391241) (lf 3162479) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 8043492070646436053020) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165199) (lf 9372062999808240975958) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028021) (lf 84671790792716) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 1116976278524944408) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 7379517371482252951582) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415315) (lf 945844441963970574) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936701104218) (lf 10334978068) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 828750302635278472) (lf 1135007169977434147) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845856923) (lf 7822320301741961707564) (lf 16845856923) (lf 16845856923)) (node (lf 16980353237) (lf 17248321572) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 9003056027753991962650) (lf 3293449) (lf 3293449))) (node (node (lf 105014031999119) (lf 8043618164838932889616) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105521) (lf 9372080996614564446262) (lf 2105521) (lf 2105521)) (node (lf 66528037642313) (lf 6124949611188743929864) (lf 66528037642313) (lf 66528037642313)) (lf 3391797))) (node (node (node (lf 24740957888523) (lf 3424633) (lf 24740957888523) (lf 24740957888523)) (node (lf 8560118005452542083208) (lf 9371756723147742019612) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16174948557) (lf 141296371138568) (lf 16174948557) (lf 16174948557)) (node (lf 66528440148023) (lf 8560235083095773691916) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697043081) (lf 810734797835231262) (lf 114908697043081) (lf 114908697043081)) (node (lf 134153036538020) (lf 8043744273325080887326) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973401673) (lf 91270269943828) (lf 5973401673) (lf 5973401673)) (node (lf 8389566525) (lf 14093533204) (lf 8389566525) (lf 8389566525))) (node (node (lf 10404369013426366930954) (lf 1135019264605519907) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091067) (lf 8855337970971087274030) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 945847186716147745) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 108862791794726) (lf 3490065) (lf 3490065))) (node (node (lf 303139) (lf 5829873772398985314328) (lf 303139) (lf 303139)) (node (lf 127007486189767) (lf 9371927876426256826426) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789159081) (lf 1044909887320129544) (lf 132506789159081) (lf 132506789159081)) (lf 3195205))) (node (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992653) (lf 7527172387765978988572) (lf 12684992653) (lf 12684992653)) (node (lf 133605092909203) (lf 1125988426656464904) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204310192311) (lf 84671925010446) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 1116985074618007587) (lf 1237015) (lf 1237015)) (node (lf 1107989974287310998) (lf 7379517376979811090472) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711885001) (lf 747686058896179222) (lf 16711885001) (lf 16711885001)) (node (lf 1153061709118423230) (lf 9002749780780306956310) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1286173) (lf 1080983764853276707) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 7896026217641687826484) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 15570575464) (lf 1827037) (lf 1827037)) (node (lf 3162395) (lf 134154512400466) (lf 3162395) (lf 3162395))) (node (node (lf 1026919682631073957) (lf 7895963151853741735960) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7047028745) (lf 9150548940839411433544) (lf 7047028745) (lf 7047028745)) (node (lf 8523751503) (lf 115457848393736) (lf 8523751503) (lf 8523751503)) (lf 3227987)))) (node (node (node (node (lf 40134926016521) (lf 3309923) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 9371846792941266337816) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 9298239990318203011150) (lf 1679437) (lf 1679437)) (node (lf 16846315731) (lf 891789696731086860) (lf 16846315731) (lf 16846315731))) (node (node (lf 9961448981879765196810) (lf 1116971880478433296) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3288703017) (lf 8043555122140730982430) (lf 3288703017) (lf 3288703017)) (node (lf 1098999269854716114) (lf 88520215658510) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641107641) (lf 8560235084195285319694) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 963870386017198226) (lf 900818886352863267) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16711622825) (lf 9371873823335123632168) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 1044923634571608090) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 9002758790178584969242) (lf 3318163) (lf 3318163))) (node (node (lf 52228882915343) (lf 8043492064049366286352) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564857) (lf 7896134305132256542774) (lf 1564857) (lf 1564857)) (node (lf 16443580645) (lf 1157559258746617938) (lf 16443580645) (lf 16443580645)) (lf 3326245))) (node (node (node (lf 756688309946753156) (lf 3285391) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101716168335497) (lf 9371657643955939688476) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465225) (lf 9372081016405773746266) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461493) (lf 90169349013516) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26939175854089) (lf 810733698323603484) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 9150422816960100646942) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1098966829294845966) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578660539) (lf 1107970178647539732) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 972878685320454280) (lf 981886979388424227) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124077) (lf 9372026947921477763116) (lf 4094124077) (lf 4094124077)) (node (lf 16980353181) (lf 1044925284308811812) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 7305658340891777351716) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104918) (lf 8043681215233716191248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178126521466952) (lf 8043699252721969889338) (lf 178126521466952) (lf 178126521466952)) (node (lf 1621361844068098120) (lf 639585915219591176) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3506487))) (node (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (node (lf 12483674284) (lf 8043600157037493141532) (lf 12483674284) (lf 12483674284)) (node (lf 16174948497) (lf 738678858701897736) (lf 16174948497) (lf 16174948497)) (node (lf 1684412239320891446) (lf 738668406630416398) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7674638256168252833928) (lf 927828389891694622) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424767508503) (lf 9371927861033094037534) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120901717) (lf 2105364) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606975708) (lf 16778215444) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 102814874558611) (lf 1080977167783411747) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992669) (lf 9150512897748741242926) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 1044926383820439590) (lf 17114587351) (lf 17114587351)) (node (lf 3293461) (lf 135251071254566) (lf 3293461) (lf 3293461))) (node (node (lf 10773132750418941878306) (lf 7895909108658213191704) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 117661570236615) (lf 9372062984415078187066) (lf 117661570236615) (lf 117661570236615)) (node (lf 8855486620552901755048) (lf 82472499068936) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342661))) (node (node (node (lf 774704907479523460) (lf 684626310546522128) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228243495) (lf 9371864809538799108124) (lf 4228243495) (lf 4228243495)) (node (lf 1089988771796639890) (lf 725162012774154252) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9372063017957968232630) (lf 90169483231246) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47832447049751) (lf 927836086473162787) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 9371765736944066543656) (lf 3825655861) (lf 3825655861)) (node (lf 67626341195859) (lf 1157533965952270358) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056893) (lf 108861718052886) (lf 1056893) (lf 1056893))) (node (node (lf 33537051025421) (lf 1135039055815114787) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 7822338320538517733428) (lf 12819325103) (lf 12819325103)) (node (lf 1826977) (lf 16510099574) (lf 1826977) (lf 1826977)) (node (lf 3293467) (lf 135255500439656) (lf 3293467) (lf 3293467))) (node (node (lf 1368103) (lf 6715425574329711493144) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 9298239987019668127816) (lf 128107668906183) (lf 128107668906183)) (node (lf 201219084517454) (lf 137448081276936) (lf 201219084517454) (lf 201219084517454)) (lf 3391829)))) (node (node (node (node (lf 1188989886728896521) (lf 3228009) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 26940786647049) (lf 9372080980121890029592) (lf 26940786647049) (lf 26940786647049)) (node (lf 120960239378572) (lf 9298239993616737894484) (lf 120960239378572) (lf 120960239378572)) (node (lf 68727597867061) (lf 1125976880844013580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938927759) (lf 774702701744513048) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703081) (lf 7822203200455068467230) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 725164211931660302) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 10066509844) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 13745439023113) (lf 1135006070465789987) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371881811994) (lf 8855419032465845207080) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 6241820701) (lf 1107974029354909722) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 134150754304026) (lf 3449251) (lf 3449251))) (node (node (lf 52231030431767) (lf 7379481334988652527632) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548473) (lf 8855401025763917086774) (lf 1548473) (lf 1548473)) (node (lf 16577798375) (lf 1157559260223012968) (lf 16577798375) (lf 16577798375)) (lf 3309863))) (node (node (node (lf 900812294652559497) (lf 3178869) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 128104984289445) (lf 7822176177757792567324) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965257) (lf 9372081032898448162936) (lf 7583965257) (lf 7583965257)) (node (lf 9298276040563618513076) (lf 108861046964236) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 82209907429036952849072140) (lf 927827290380066844) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11363716799950966136868) (lf 7896107270340352737310) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 118211661586583) (lf 1125988427059118094) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144052860663316666) (lf 1044925280483049492) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50029859676187) (lf 954873077803057187) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 7822230230848925761582) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 1157560355171254308) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 127554355527716) (lf 3211535) (lf 3211535))) (node (node (lf 270367) (lf 9371864802941729341456) (lf 270367) (lf 270367)) (node (lf 21743960140) (lf 9150512904345811009594) (lf 21743960140) (lf 21743960140)) (node (lf 132506789404873) (lf 7748272096877392019464) (lf 132506789404873) (lf 132506789404873)) (lf 3375425))) (node (node (node (lf 9887797121270329483274) (lf 3244411) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1417261) (lf 7527109337371195686940) (lf 1417261) (lf 1417261)) (node (lf 185823237144659) (lf 1157533965012746248) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672231) (lf 1044913185855012878) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 115459056910483) (lf 1134993975837745182) (lf 115459056910483) (lf 115459056910483)) (node (lf 93696104730989123407757334) (lf 9372062969021915398174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 141302814277652) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 1107994367903711252) (lf 2089087) (lf 2089087))) (node (node (lf 120407194820755) (lf 1080980466318344227) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 9298113871936450363438) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 1107976778603741222) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 9002956955159259398182) (lf 3277079) (lf 3277079))) (node (node (lf 99517413531813) (lf 6862900447727854010392) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 8855365006862502707272) (lf 1646665) (lf 1646665)) (node (lf 8389533773) (lf 8559982879317617229832) (lf 8389533773) (lf 8389533773)) (lf 3260743))) (node (node (node (lf 918828892453707908) (lf 774698303698001936) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702695) (lf 8855419025868775440412) (lf 11879702695) (lf 11879702695)) (node (lf 5973385299) (lf 10805673996) (lf 5973385299) (lf 5973385299)) (node (lf 2039929) (lf 9002749776382260445198) (lf 2039929) (lf 2039929))) (node (node (lf 87421443301523) (lf 1135001672419213347) (lf 87421443301523) (lf 87421443301523)) (node (lf 8120639541) (lf 8855274917277769089064) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139091) (lf 1098966829831716886) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 135249997512726) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280076) (lf 1144052852273938467) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 9298113875234985246772) (lf 12819292319) (lf 12819292319)) (node (lf 1810593) (lf 945864784204152902) (lf 1810593) (lf 1810593)) (node (lf 3473693) (lf 137455463252086) (lf 3473693) (lf 3473693))) (node (node (lf 1324087979945549858) (lf 9297969744653746339864) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 128107668906121) (lf 9150539935839179931724) (lf 128107668906121) (lf 128107668906121)) (node (lf 1974385) (lf 9002956938666584981512) (lf 1974385) (lf 1974385)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p36713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc2ba83b1073a148c1a3856d02fe0e4c0cf8139036e2aca5d1c6fd0e022eb43818bab0dfe2ebc2c385830afa17842ef8b2b172a42a4853841f009201b403a89ad14b607141508523068e42543a4871d0ef605fc0c09099092a134426f8ba3140e119c808909ca1531bf43808bad0b060ec41d583052146423a853c6fd0e022eb45ce84d70dfe2ebc30e87031756177c5ca85e116561bcc1d783a50d0e213c38f874b214e319c3fb8c6b135a165c15086470c7a42542c9827103be1752853c6fd0e022eb45ce84d70dfe2ebc30e86f30d0e213c38f874b0e062eac2ef8b950bc22cac2c3857d213e107c84ac04900da26b40e29094a14b3e9c3ec50a386060c1457b8035140d428630d849ca13f0a7c1508af7006626b284ec58307620eac09b509b8bbe2e5284cc1390dfa1c045d6870317561bfc5d786f30b0e160c2be83b1074a12740c3861b14b61a1c0b8884f0bc2177c38f8b2b172a1d2c20f806d135a425e15090958886030a849c84d212321a4433508f826e281a3fbc58707620ebc03680d6891b187426b851d0d0e12343fb884c83af34e43cb81d6a00f1e543eac7ff0fa91e5e3cb9007077d423630f8d748edb1c943b6508b890a338a844c07520f5421e0ef82c6a10b00b40034ce599ca1a0466f5083a03e2132840c3bb20ff16343e6907d90b2203a83dc57d07620e940c55079874a0e741db8330a0ef086459150758b0e160c004840a8e53216439450739f8a0802800c0050afa0ec41d2816700c6062a3d0c7a120020f22822c4bf07b921be06e80068ff30aec0ee44ab89a2151c37c864b06e60e4c3df87270f061fe443781a5095613e4373451b8a3614ec8225071855a077c124506f89a21be417d83690c9e0e4c34290470f8541b62268402a08b41140c04ba78aea10d25c5c64f0c96296c5c58145174d41ae1ce8575037141a60ab8006a0cf07240c350658ada1b9c81e8800a0c70d4c0e48159030d41760e4852b20b941860e4834d06ea0eca82fc60f0b2941762a7858aa0b713a424b460b8e06114c30550598aea15dc1d950578c260bba82ac7030c1533366668ccb0765414e3e08392a0a318042fd504f8492094c2d18212a09b183433a46778cee164c33d504b8e4a2032824c20305d5411e38f884ea08b15b43bd88691005410e1c982650f82410643487a8a07f072429a807503111fde43487f690131c8c404856ca07b21c443747718ee21d6e42e875aa07721a43d7503989de1a823b9c8450ee540de2bc840aa06b116406f50338ba21a8a818c1cb026a160c1d947b190a21ec2817c6130b2940b60ef8351059140ae2d18594825f072c0974cd1889a102a667cccf19a20eca814c5330db9409e0e381cb13b53e463b18f910b1904d60e581348367071c1bc81b2a0430d1c8105025908a1d02811c8710f71408637b8523072606043e0901f90d21dea80ec7ef2037211442f501984da01da80bc59b0b291fa643887e8904b216441247078e0e20942f350159f8a07f23afc8370ebd404e2be857507620e740af851501b606da5a8c7030dfe1bf45b68b690bbe2d42808c5870afa001c580c009083d2bfe2c383b1075e01b40694af98e061c045808af90b5e2bfa807c6151f7d40363ff87e08e371e84231871b0fe9402e7da879897d31c042c1857d0c3612742458be8a0131c343b94ff98e061c047fc50078e361f5a802c71b0f41400e3d083cb20031c6c3f1470b8e161f6c1e54fff831e054404e87710e7f217439f4ffd801607c27fdc1d10e061c042e985d507be08541e381fd0fc21ffc3cf47118e22000a5d4c7030e0216cc2da8ba89ff316cc2da8c2a9fef036c0034ff589463fce1e584631fbb1f6c42e87ec876f074437f86fd1fba1aec2c9860f0c26185c6ba8d791ada120c1db858c9fe3010c7f7c3bf1fdb1f3438387058e0a000a1dbc80f102a1c1c38987cd0fe2117c24f84a3082635a420b83b707be0f6a7f5c48719ad3f8e2f08b2a9fbb13d42868fe31fb93f9638d87969fc716440e88d6d1fca165c2cd8d711a5e086438086ff0b1a203c40a87070e261e343f881db08c20adc23e86409fbb3f7428684f503a216543078fe29fd3120c7ea4fe79f4e1faa7eec50d09ea3f747f2c1d11fc735b46ba8cd71fc3121c7ea4f9f80863e7a7efc3ab074a0b2a7eec50d1fb93e860018fa103b93f762c785930dfe1c0431e8fdb8b0615f424a475390b21d4a7ecc21503e1053e0218171029d2e662fa85f117313f0e0e88fc28fe71ffc3f94fd785962e0a7e9cfd30b193f562c684611fa720547e8c8370fe13f3e3ed8fcd8e163f2e408858c9f931c0c38086fd175a2ea42f78b9a9f8f17bc5cb4fc58b1a1e6c42e88109f8709e41004fc1843207fa7dfc7010dfa0eac1ce86730cea13041754fbd81ca338a7ddc5830afa12727dcc17101d93ede40a858c9f6b21643c64fb38e021bfc1d583a51f630b1c31f473590b21cd2386c8450e193ebe06280aa9f5b19445b54fab8c9e30627d4c70d00053e9e42c87cc9f4b1c0437e84bd0ce53e6e7cd879a9f47163440b87158e2e1c540014fa18f1a21643824f9f82e201827cec3cb0fb63e6e38587098e12000a7ccc58d07963e5e4088f9590ba1f6a7c9c70f16b3204c2c64b3d8e021bfc59e8b570c3e2d627c8c71b10313e3e42288129f1b21743cd4f8b83a208027c4c3cd0801) (ReplayFast.packedGroup 6 0x314c006859904da07c410a81fd0f3a1c3c41985f8817b020437e87010e0630ec8648a1d060a137c0e1804912f2004400480c5024a272c01b80390ece08541ef871f03fa1d2c3cf80bd0e2e10e43f083c6a1bf1bf43818b6921b6437604086fd0e021c0c61d90c9143a0c1426f81c300920044062812513961d9c149871f0e9602ea86dcc5304da0962629cc5319e21c0c37e83af075609246768217164543662c185870805435e07882eb033d43560e181270186434e3b388510e9543462c38583075e0eac12884091811433e61680f5033d432686190c9219b1c0c37e87011876040c08090cb985a067c33b864f1af143268628006a18f21c43d950c58b060ec41d58009026d430e1d883ab0b0604ca860c049083d42fe1828683024e42f642a90bb90161daa85cc3e718d542de1b58392a16b0d1c0c0509f85fe1a1a586c7030dfa2c342d7909e961b1c0c37e8b0d17f142ce3b3885110091c86390874ca16321c43c150af824e3f8c0c050ad8e061bfc37e8ae10bbe2b72855c1cf1a5d428638086fd2141317e2c185750996317c6bc50a98e021bf42d28674a14f166c31f50a38e021bf41d5839d05d60bb430685a5214313143395099875e0e9403c827098bf1c0c38086fd2131191e32383ef18bd3ec638186ff0dfa2ff42ef8bf8980b1c0c37f86fd180a3ec461e509f8b6a2c8a84ec59b03e5426e2c3858308161c0437f86fd1812177c61f8bfd143e301e59385af180d2c362d88b0ca1333ef42ef8c3b0c9e30b27dec7010dfe1bf461f864f18613ec62f18b38980b1c0c37e8c0498bf0f9c6c24c098e061c042ee86fd187628745918bf90b6a301e00c8c66980b177c2f28b3696a31c0c38085870b060ebc1d582490806168c2e943258b263ec213dc32516a2165c13d8c03874a0eac5eec2c716612ee61d583a5073a0bbc10180d917470cc412e4b798c3e3ef25a8c6fd0dfe302c13d870118120eac1d282c9211a2de2587c3ab074a0b1a4dfc3bf200e076a40ac7030e02168c11d85d48fe31c943a847b9875e09ec37e86ff18161c0c60383a504e21fc2192c7010dfa30243818c07064a2c3c2d88d70864b09ec38086fd18121c0c6038815075e0eac129832517ba16bc6b84325874a0ebc13d827100121bf4003804900221bfc6058703180e15f41d88033137e01e40e282a10886030c3a387270f72061c09c906902b22ee4602833b0d560c9213dc6fd0dfe302c3818c070fe209b413d4b318e021bfc2c1857d0c7e1904308849494ef00345d1427b8dfa1c0c603860104f5205637e8703180e1bfc3f88c0a8e27161c1d883af0066035a13dc713102a1bf43808c090dfe302c2c1857d04f6187424e8c029433352436383b71af909ee6b887030e021bf46048b0f060617743d781d304f520566b887af0dfa074c3808c090e06186c3898b0f0bba0c0c13dc6fd0dfe302c1d2857d0762062c53b83470382160c1d58815137e09ec0088c5e84f71c0c37e8c0708860a7c37983af073a08a43d1871f0e961f0c0608393010209ec1468b50902b1c0c37e8c07053e1c0460486f30b0e0ec41d780d7002200c41148a190f4a137c39088530d0d1c4e37e871316f21bfc6058703180e077c3f8c5e116611ebe2cc87030e02168c11885d48e271c0437e86ff056e35c42cc89510e060eac1ce87af0c7e164c30686110baa08c4176819f0b1a0adc37f87010c821bf460488150e261fc423e8d79213235b23d7c6fd0dfe302c3808c0905fe0d0430f81d30de60afc3d7871d109a1a1c26b8fbb18054266327845ea12b41fc1df480f901e1632847c4d10d0d317e0098c5e9fc71dec434876498bf04dc50c4bad87560e941684b9d875e0e9400381eb172b00241384b938e061c042ea80350ba52dc638187011b3e34f412285dd8bba163c2ed464798be0f9463346418c8e16443204a4f81ca038c5274b2b801a001a57bc09f16d9296e1d783ab049609444d6c00b000d1f160e982d08e93161c2be841e833f067c7dd87c483af09140f8419f8dfa1c0c5d586ff175e3f8c0eb85970e021bfc381819f0ba6164c31f85dd07560e9484341d78c361f1423e86fd0e062eac3808bad033e2e4c2d784db12621bfc5d785870afa17842ef8b2b172a107c024806d00ea26b452d874906060bfc57b8b7103be075a3e2c6fd173a15f42c386fd0dfe2ebc3818bab033e2e4c2ef8b95083e01243808bad0b5e0eac1d285e1165601b403a89ad14b61f1418182ff15ee421c5b8419f8dfa1c0c5d586ff175e067c84d4ba384da01ea559c0d9000d201e3088594833f067c00886fd0e062eac37f8baf0b0e160c2be85e121522cac3fb89ad083e102c02480750b5a296c3e28b9d100e42843a44807833e004437e8701175a160c1d883ab09be423a3a4c6ff0dfa2ebc1a385230e062eac22182a1038a1c045d686f307621d223e2c6ff0dfa2ebc1a385230e062eac22182a1038a1c045d686f30762187426b87498d0e2134427871d0e3e1dec3a5880502fe02fc2b68139032e02048358ab2833f161c2c18ba30b5a102c37e870317561bfc5d7909b0dfa1c0c5d58701175a2e8c2d88af7006626b401a8a072146427c2c3857d083e1bf43818bab08861c045d684df03861bfc5d7804901861d243a5874d0e3a1c7c390877b0ece1f144038125033e296c03a8fe2833f03bc37f86fd175e)) (q (ReplayFast.packedGroup 6 0x2f450e858307620eac09b81330436001c080c103020230b4327819e843700ac0148b0c817b0bfc0e084df01c2048a05dc6ff0dfa1c0c61e8701187601248648a1d0386137c18280bb1702086c1f4821b04ea1bf438180bd15ba432450e81c30afa0ec41d28187027241a43b3800717aa21940ac83650e4e30d43c1854103491d9e37f86fd0e0630f43808c3b01762e0430f834104ea1bcc834800717aa056461a85190d561b4210dc6ff0dfa1c0c61e8701187602ec5c0861f04ea02f456e90c9143a0c1426f80490de60eac1ce80ef01e2067c17786490d06213438e877b0f522a1c3b3800701ba086a3d4c1c30a46038485a47678afa0ec41d281868e3f3394671470f907a1e9205dc0bb04ea0eac1d28fdf058e166c13681f08523070c85740bb81760eac1d282c705961ebc11781df0c360a421a2c7010dfa4132148c6ff0dfa1c0c61e8b37068a09d405e8add01761c0461d90c9143a0c1426f81c30de6161c2c183ab073a102c5fc86470b520f641ed870f04062da41b7829107261f0c38f884f0d061924177810f000d1c3e37f86fd0e0630f41a280bd15ba02ec3808c3b2192287418284df03861bcc0cf821301e20dac38789cb053200541c981250f861c8e42887668e1f161c1d883af0146035213ac6fd0e06432450e83af07560e94006800904ea1c3c129859717b909d637f86fd0e0630f43808c3b0b0615f41d583a504e91c3e00490c90e061c042c38583181241d420185a10b2e175205ed0c90e061bf437f8c3d0e0230ec1d783ab074a0e7405e870f05de042c003800d00120b1c5c0861f1aea2cc42cb907504a63022387c0bb0dfa1c0c8648a1d0dfe30f43808c3b0b0e160c1d583a50b4e1c3c003800d00120b1c5c0861f043618547d2840317f230243238b510b2e42e46c4421b8e021bfc2c1857d04361c5e24a86408e1f1bf4381839d0aea0ec405e80bb05d206dc09c86490e0230ec8648a1d060a137c0e180490dfe30f4379815301ba2a1c10d8523068e186c0bf90830d0502f605d86fd0e06432450e8701017a169c33a860d0c2a086e37f86fd0e0630f43808c3b0b0615f41d583a50596125c10d40bd817a067a1f4ca870a46038485a8fe3024502f605e8cd685bf1f0c1c940bd8e061bf405e8007074a0eac00682c71702432450e80e1150e01bc0388277980a09ea05ec6fd0e021c0c61d85830aea0ec41ce80bd0c9e30b408684cb01ba06da05ec6fd0e06432450e85830aea02f406c80dd1a0a132c38740bd8aea0ec41ce80bd036d054e2be83b1074a054c0c340bd81de02ec0fb86fd0e021c0c61d90c9143a0c1426f86ff187a1bcc2be83b1074a0e7405e81870c362a1c3418523068e212c42687270e3a1ecc43382df0da20d84352822386622f5205dc7030dfa1c0461d82770176001c1118add0216043486542238dfe1bf43818c3d074a02ec13b800701b215f41d88187150e0d1c8648a1d017a186c077870118760c1426f81c30de60ebc1d5839d07d21c743b287c1109a04943438683002216b4324825105da2c8c0cf8223216d0fa637f86fd0e0630f41d280bb04ee001c06c857d0762061c54383470a46432450e80bd0c36036c0e180490de615d43bd886702fe1b4409f86a50a2a30d205ec6ff0dfa1c0c61e87011876160c2be83b107560e9406d80d90596125c0c38b811842293c30f8ce2817709dc37e8703219228741d583a50176001c05e83e905961c0c38086ff0dfa160c2ba83ab073a166c38b82eb0c7a067c07a8c2d08ce132485484ca87d31c0c38086ff0dfa2e041f4859b0e2e18fa1f4c6ff0dfa1c0c61e8701211a30ea05ec6fd0e061bfc61e870118762c3c5c0861f1aea432405d86fd0e06287405e8277000e2c3c1f4870118761bfc2c1857d07620ebc1d583a5073a190438b863f0b1e165c1258495006e11a406e84671f7e031435d8187066230b41758ca1171632f21f4c6ff0dfa1c0c61e870118762e0430f8a1d0b0e160c1d783ab04922c8c60483e90e2e18fc2cb840a8e2f1c0c37e85830aea0eac1ce860d0c220bcc26590ce8e1f03d461643e99aba34f410b8c6a84ef1bf438190c9143a1bfc61e87011876161c2c1857d075e0eac1d2800d001209246049075080616842ea859704eb1274168821b98422de45c040bd81761bf438190c9143a15d41d883ab073a02040dd90d715b902ee1d7839d04360a3405e86fd0e021c0c61d90c9143a0c1426f81c300920ebc1d5808104ea004400480c5024a272c01b80390ece0fec38f824b0e9609b405d8299166d09d605e8cf118a60034136800704b641e421781630829086e67886fd0e021c0c61d90c9143a0c140e180490dfe30f43798b6904f209dc13a8c9d21ba314c0e9826d166e0d1482140bd8dfa1c043818c3b2192287418284df03861bfc61e86f307560e943878011024a1dac3918855017a16b4343861b0c3e0b2c5c040bd8dfa1c043818c3b2192287418284df03861c3c00881250ece1c7c40287650e3a1ea43bd8575073a0ec405e81bb15ba327467b8cf1075e0eac67e821b049641dc676421b8dfa1c043818c3b2192287426f81c300921bfc61e86f303a609b459b834504ca0a6410d8c0513962c8c13d803300d62fe454383e90a4605fc0cb856c8e1f0e7405e83af051a436a05eccf119ee432438186fd12f2437c13980bd21a2) (q (ReplayFast.packedGroup 6 0x1c94618476583860c1426f8123217a1a1a393c80b0f01086e2c3858301730f741eb85a1081502de38187010f1502d61f4821b0b0e15f405a87272146067c05c877b000e1d9405b478b8b4217523bdc1eb16611d9606c80dd18bd1c9e10d80b507d216a43d7874904f61d9400380d901ba1c9c3b3c60d0b291d962c183b10756002c0f0813721351c9e05986ff0dfa160c2ba83b107560e74265813305de177c0cf8fbd1862287c392c0f51a09086e1d2839d04360cc43a4860f076e02cc13b83690b5216843008d5886d30fa42ca421b8afa0e941d881890dfe1bf41b4821b0e4e02ec692872515162a143558a6c817702ec5428a6d029228da393c3b1034641aa392c3690436097412d80b30dfa0ec41d783a5073a09c40d1906b051a1ebc38e80bb81762aec09f8bce8e3b180468c43e9875e0e942cd827086d31bfc37e860f0d79086e2be85750a2a184412d825d0436161c20f4275991634640b88cde84370ebc1ce80b50822166c21785950b520a320d1c42f082905f6392878a8177051409e8ad68173183485440b5875e0e9413840b38e061bf42be83b1074a02ec059818b150d02ce05980ef0dfe1bf43818c3d068e148c3808c3b0b060ec41d580b90272068c00880b51842086c26b81c1060a038c0938fe302f9068e38186fd034602d461041a38dfa1c043818c3b075e0e741d283ab016603bc8188a1d060a137c2c383b10176035c4e586ff187a070437985830c3a038c0d1871d0eca21340938687002a16b42058bf8816b1bf438180b9016a30d42878fda816b13d405a841284470bec1b4839282030eac1ce82eb0b4e0bba05cc0b301de1c0c37f86fd0aea0ec41d5839d036e2b7405c8c35027e09d450e80f1033e040469290570d75040637f86fd0e0630f41d2839d0d4a1aac11140b9816603bc37e87030b060ec41d5821b0dfa1c0c05c81011842038c6644275816603bc861421b82662872080c6fd0e060e742ba80b301de0ec40db8add0dfe30f43808c3b0de6160c2be84df060a03cc61684650996145432486a50202186c2494101868e148c36890930d0502e637e8703073a15d405980ef076206dc56e819103821bfc61e870118761bcc2c183ab0202308430e84d7026602e450e801101e2038c85f819f0c920bba080c6fd0e060e742ba80ef076206dc56e85830afa0eac0998a1d01e630b405ec465092902e637e87010e0630ec1d883ab016603bc2c18133143a0c142c383af0176035c4e586ff187a0d1c0e086f30346040438e8c75189e1f0405c8392816702cc05ac0bb0e9102ce05980bb075e0e9413d8271180902ce05d85870afa107c05a800b01661c742c1857d017a086c003849501b60374662817119d1086e059871d016a02f400580bb0b0615f463c81a19fee125205ec27b00161bfc37e8703187a308405e877b0a46070420c90b4817b1c0c37e80e3143a001c1d883ab0b06433409940b58e061bf4059871d034630842c3877b0b0602f40d080b50815068637e870307620eac2c18137143a03845c08587075e02ec06b89cb17f230240d081df00aa2cda05ec6fd0e06161c1d783b10176035c4e586ff187a148c0e0857d0179068e37e87030b0e0ebc1d880bb01ae272c3bd86ff187a148c0e0857d020202f605e90b482031c0c37e858307620eac071810083431bf43818587075e0ec405d80d71396160c1d58c49002a040609b8a1c816b1ebc37e87030b0e0ebc1d880bb01ae272c2c1857d080602d405ec057016f107c3dc40b58b0615f41d883ab18f204dc24a849d01b612fc851811681671bf438181c101761c0461d86f30b0e160c2be83b1075e1d9442680b3143a137c18281250246004407180d71842272c00a8bf90816127430d85ad0d0d02ce2c183b1075604cc42680bb0dfa1c043818c3b0de6161c1d883af016e30b426880b31396035c0d1802f00622c8c2ee83031916337c3428171016902ce37e87010e0630ec05b8c2d01660c0c05e8b2281671bf438180b3170202dc61686fd0e061bcc4268701187613442c183b107560e9409b81010016086c168861b0d0d04061d586fd0e021c0c61d84d10de60e9400381010596186c34140bd87620eac2c181370dfa1c043818c3b09a2200c37f8c3d0a460704379803500522fe4220856d0a8e2b7407f8006816f1bf438187c10dfe30f41a381c10e0230ec37981070206042456e819f05f60dac1c986fd0e061e140e080bb0e0230ec2c3858307620ebc1d58137016e02f44e5802f01a6068c2ee808119be322c0b881a0817b1c0c37e829d164600a400340b78e061bf4018803513960a7459140b38f821e143b286ff0dfa1c0c61e8347038202ec3808c3b0de6161c1d883af05fe02f450e82750ac2134426d8c2d17f2430c083810915ba067c1b583930352020406989cb016e1c0c37e858307560e3414e80b3164606a401a8add020e04d205bc6fd0e061c0461d827509b62fe42688c2d0ac21d9405e8a1d05fe1f043c286ff187a0d1c0e080bb0de631e4083810915ba067c1b5839303520a7405b8b23006a31220d1c02f00622c3205ac8030f0a1bfc37e8703187a148c0e080bb0e0230ec379858707620ebc327819f020a2b742a3856d0346020405a80d31395040637e87010e06040461d42758dfa1c043818c3b05fe1bfc61e861f0de6213434186870eca) (ReplayFast.packedGroup 6 0x2ff2018c7130f4a10ec37e86ff006227340e2801100d2202c3a780c300921bfc37e85870afa272a034c6fd0dfe1c4c19287a500221c0461f87a7033a07dc11d8b270606089a018c7130f4a004403186ff0dfa1c0461f83b10b0e0ebc0698033006201245938a1f0606070c26f82770aca30942b38b3900d22a2c0718291024e0cfc3b58b8310162eb43d381d30451159e37e86ff1816178c059456580c63eea13bc6ff0dfa1c0461f84df0092018c2c1857d00da01ac59c8a8b068609dc148c0e30a3e0a4221dc01100c61bfc37e8701187e02cc1d885870b0615f41d785670aca110c21d89cd1816034c019803100da01ac0248b27143e2ce4545830306860a443f0c0e304ed1ece66f82d105762e0a3d2c0b30dfe1bf414f82a1164e00cc4e647138e260c9665a8d850dfe1bf42c38575084a0c923b2c0630dfe1bf42c1857d091609da389c7010e06177411d819d8b0e15d41d7839d0339119e03186ff0dfa1c0461f85830afa0eac1d282d1093a2e0c3108c24864b10d460d4277893a30920cec435051a1bfc37e8c1b033a02ca111c80b0e9d06861508443017d06762f98b6c816f06ec0ce8ae080c7018c2d682770c361bfc37e8701187e1c0c37983b10b0615f42ba83ab074a0e7405b8011102a119c19283fb0eca062c54581c10342287c18284df0d0e213c42a885110161d2c3b5812501de088c38985d50b3e133417987e08447070400880b30dfe1bf41d783a5139a00dc1508443048a088a0d0c6ff0afa0ec403180b708ce09dc3808583075606823b2c063016e119c13b86ff0dfa1c041d885830afa0eac3b28a1f034304cc5c98593034218f23b2c049016e004403185ad0c361bfc37e8701187e02cc37981c3060a137c343884f10a21d2c3b2909713991d9637f86fd0e0230fc26f8305016e00440e1861b00c616b4379868710aa202c3b5812501de0c941fd82770e060ec42c18575073a031401981bb0baa2b842cf80f3099a30c2192c3a50756018c05b87030e02177412282770dfe0c942e94467816e004403185ad04ee186c37f86fd0e0230fc05987030de60ec42be83a5000a0024598818b151607042338bfd0bba10fc26d8029004a287c4e6830505421a1c42788510e96030c02a8b9d1671119e37f86fd074a15f41d8800903162a2c0e0800b0022018c2d6861b0e0230fc05986f3075e00ac0138a1f139a0c1426f82a108861a1c42788510e96088e061805504e22ce205bc0630b5a09dc30d86ff0dfa1c0461f86f30762161c2c183ab074a04dc50f8223016e03bc3b28b31080602d41a2800d058d0d1637e86ff143e0ec42c1857d074a2acc0c38a8b01c6068461240b780c609dc3d280b70b42119c13b8b3100c6160c2ba83ab074a0e74163823105d60d1440384ca88cf018c3d285a10dfa1bfc1d883ab0b0604dc50f870108cd1e9686c82228e4b1c0437e859f0ce5119e233860d0ce5119e37f86fd07560e7450e42238dfe1bf43808c3f0c360ec41d58583026e287c18280630b5a1bcc26f868710aa202c3b5884f10a21f0c13b87030aea0ebc1ce8bfd0bba174c2c9859f0b42168c31f824920e2079459c82ed175e30146058223099a1c92111c6ff0dfa2ebc059829b0e0230fc50f84df060a070c37983b10b0e160c2ba83af01de049400a89cd01ae035403580071516036c1a184c704462bdc08c40638dfe1bf43808c3f01660ec42c1857d07560e94233818703161e9409b8a1f0f662ff42d78cdf18ce005408f89cd19fa018c55947b38b061e942c3840a8f4b0e942be83b108ce062c0c382770dfe1bf438085830012001c06e815301b22b843d9860d092a18f23c0c5870b061002233c6fd0dfe119c5c18701187e02cc1d885870b060ebc1d587a5026e102c50f8bfd0b5e337c3c08c670032047c5938cfd04a6036c0f280068f4b1bf437f846717061c0461f80b30b0e160c3d285af0b622ff45938401005a00cc05a83ab074a421c03b47a58dfe1bf43808c3f10ca137c18280111516070430d86f3076215d41ce8cdf0f021a1c0718855184a202c3b5812501de1e94004800701ba11a40db8d19186e04fc57047a58f4a1bfc37e8a8b0f02119c5c183ab074a09d406e8a5b045e0b1a3d2c6ff0dfa1c0461f861b10ca0c1426f86f30d0e214c41e87a50022119c5c180b307560e94593829f0452074c16349cb8832107c60548678012001a432c0110dfe1bf454581c10c361c0461f80b30de60ec42c385830756287c0998865080200c401a80b5139a2c9c02482a1088616c418180c30f021d3c25f880b18622154847486587620eac2c186fd0dfe287c099846717061c0461f80b317fa16bc3c080db173a30148088c0a8f031bfc37e85830afa12544328c2488cf09dc15b8b3084ef1bfc37e87010762160c1d5839d0b1e16442cd859710ce09dc4e58781000e036c23381330ce6287c50ec2ef0fc10fa612f807e84ef0fa413b49cb8dfe1bf43808c3f01660ebc1d59075218a00245fe8a1f04a6301a3c0c3a50756166c37f87010f01219e2cd86ff0e02160c2be83ab074a12543c0486599be12146c9484d8c223eca3f0c725175d1f0630685970f73167c2ca45c38b8616523d9c6ff0dfa1c0461f85830aea0eac1ce84cb05de30c40cf864f01ee34123c5c4bf02291e061638640816b02d413bc74904ed1c9637f86fd1f7a)))) (q (q (ReplayFast.packedGroup 6 0x1f743708845106617f259bcd7d0dc200c420a85930b1e1c0437f84650c7a28646ba4b3180863e8a593c39d07560bb40cf8b259af21b846be4b23873a0eac17685830aea0e9412e833101ba2c864e584cd15b92c460b080ac961f2bd45888d8a95eb2c3c57a4b1f8be23052418c7030dfa20c45a94b1d8202132433b4b1b8e021bf40598c2f0b5e2fc258ccb970c9a303a589c7030e0230ac3268b9e962336042538cf69517219454585f115e52c3e25184a919f12bce3818af2943f287c6a44b0d90ca35c2581c8650e061c043d286a915f22f442da8bb28f4b1c0c38086ff0f492bde38186ff03f217c459086a7163d2bd66cc84a51a092bce58c8ff917d9219638086fd01662c3443285b317f52ba6359901d08c52a2e381870115152b9e5b38ae90b6a2d3a570c50f20012b762c98ac78a1e11ea4e5c1ab1396029a551c0d90356046a54ec7010dfa02cc61785b116392a2e5b18ae70b622d82543c4a3150b3f4c2314a6d8046035a50ec7030e0228745d48b8f0b622e42527cd2f0016316a50fcd7905b233d250ec7030e022bcc57a85af15dd27367e281fe907b20f442749cb800e0ec42c183ab0226008c09b483d907a17c45888c150b6a2f7a4d1cb11162616bc58148658e021bf45868b2490a71b842fe45658e021bf42b2484f8e061c045ab8b550b5e2d3241ec7010dfa2c3460c4831982617c460645658aca20c4326864b168520c637e87010aca067c3278b64903306ac05647e790ba20c23f2d00304011f862d78b1a8f67309c3548c288f4f20642c647a598722c842da8bf68f071bfc0cf8b870d4e2e223b5c6ad0d5600c23b2c5ef1346022c55147518bea17cc059474f83a240523a6c7030dfa2b2c56385f115391d1e2c68f97078d1d065a68be50be22f7a392c18f0e1b0274001870d0e811c7e0e080e30602049a314c6290c6a1652389c3570315188615780d28acf15443784565968a3eb45b144db82da11ec2ac81ba880f115c15a80d4880b10142c0840686b70d6c36d44d7889a149c2c5448988aa034a233c6ff062618bc34f418b8392062a22dc6130f7110fe2718555088e162a21dc1c500ae14840c043f185763b321a2c0032012052a192c30509be15b4859812282a7139c0994063819208f401d40318dfa1bfc21d83450062020437f86fd01660ec42be83a500c600440628007139a0fc40e282a1088603045458747030e41a40a9815910e204e45ec8ae1186e1e0c1b28541034d018e03183ab074a1bf437f85830afa12746128701187e0c9437e86ff07620eac2c18137143e018c2be849d184a0d141d28c6b19c6038c08f8a8b1a022acc0c34345801200341a2443ba0f62a2c1f8c0630dfe1bf42c1857d07560e9424e8c2507e2039c7eb43f18dfe1bf403185830afa12746128701187e0eac1d2832519c50a463d081fe833b0a1c12e40698b4a0672018c06900620a441f883fb068b018c37f86fd0762160c2be83ab074a0b4409b8467093a2e0c50f834519c50fc6148806900c61bfc37e8701187e02cc2c1857d075e0eac1d282d107e22e0c2d88b2704a600d466b849d143e0d160728c2485230a441a243f180c6367c69c86ff0dfa0eac1d287b2868b02cc37f86fd17fa10fc3808c3f09b600c41e085af07e21f94405885500d2018c37983ab074a0b44233909f17050a4637f86fd17fa0ec42c383af0022035414889cc84ef185439240b7860608a2034c1d30062018c37f86fd0e0230fc05983b10b0e0ebc03489cd01aa02dc5fe85af08762dc205bc0630dfe1bf43808c3f01660fec019843b164e16c46cf40698062018c37f86fd0e0230fc05983b10b0615f41d28069001602dc0c58a8b04ee0fec24e843b184a367c6718c8f01ce16c402a8b83164e077c59c42778dfe1bf41d2857d076201a400580b703162a2c05980af0e0230fc2c183ab17fa00e401d85af026609145598274816f004405984430542071401883c10dfe1bf43808c3f0092030c3a8874d0f9620f440687e70ed202dc5fe85af09b60fc205bc0110062018c37f86fd0e0230fc05986f30762160c2be8575073a0fec24e8c2509ae09dc21d8cb91b3e16c42448b270ada00d450f8345060a02dc092443b8dfe1bf43808c3f00c6160c2be849d184a0eac1d2832484ef338c38f84830b4a067466d406980c61bfc37e8701187e160c2be83ab074a09dc006806919c6127461283258c423f5a0cec6151f4901a637f86fd05222ff41d883ab0b0604dc50f80630afa01a40ce42918dfa1bfc1d883ab0b0604dc50f8063002a31ac3b28c4e84ef1bf437f83b10756160c09b8a1f00c615f41d2818b04ee06763f08a8a8063018c37f86fd0762161c2c1857d075e0eac1d2803101aa27340ce81370316287c545827701c23f5a13bcc75189e02c464c419d8dfe1bf40ce8a8b0b0e0ebc1d8803101aa273437e86ff07620eac2c18137143e018c2c3857d080612745fe8c25002a038c627419d8dfe1bf40ce800700e201bc2b38b38833b1bfc37e819d17fa161c1d783b1006203544e6800500c61bfc37e83b10b0615f42ba83ab074a04dc0c38a1f156603740ac8015092e132461b8c63184a116c618419d80624362034c0630dfe1bf41d885830afa0eac1d28137030e287c00380dd20b60b2c61280e5170500c637f86fd0e0230fc05985870b0600c42d685af0802) (ReplayFast.packedGroup 6 0x2c3c06c87810fca082408d816108291f9600385a30e061c0412c8b97040e219457387510be21d043f289a2972f0ebc1d5820b022e078401482529723160c2ba884d0b4e131c2d18b91040a2e4e3c081011ae12e461d2839d0662160c2ba884d0b4e131c2c380a1010210d412c88310822105457f816117172bcc4cac08d012a2652426cb6d10992d8e83c8d48909b2d8c0508081073a0ebc146825d109a167c1d2833101b21e0452d8b8b171f2b9c6b84b8b96c6167c52d8781014209e4040839d075e0a342ba8587086a1c0c3808d59161a1d0443289a316cb17c43f249a38e061c044d14b63814202041ce83af051a15d41d582ed0b06131c5a98a7b04f22d862b28d7896a702041ce83af051a15d42c384350b06131c6b4842510612c5628986ba95f72c0c38086ff162a1aa457d85b1177d086e6c7821b1b5929ee53d8d6096671c0c37f8c0d182217845994b219b0a36842518d92961b10946a64af38e061bf45a98ae196c217bc5b24a8b8762160c1d5800b026e045253dcd4d09463552080c70102022c323f0c6e10d8e00c2323c6c71b11086e2518d9c82031c045798ff90fc1028665586fd0b261bfc08086bb0a1a086c2d38d790436168c2d482870f02169c2c18575098e02841038d691ae235b42518a8a814315d408086fd0b261bfc35e832f0436169c2d48583098e0284003828704b2168c1d883af07560e7410581e104a600a45708117036d028608086fd0b261bfc35d850d04360a1c12c86fd0b261bfc08086bd065e169c2d485a30b0615d41d5839d098e028417782070216191c1368d791ae20e941d8857d030e1c0c6b48d1119ae35b464081710946180453d464784360a1c2d385a90b46161c2c18ae10812191c6bc8d710b0615d426387030e022194545864b0c022fd2050c21b0b4e35e410d8287041616a42d386fd0b261bfc08086bb04b215d42c184c70b461c0c38083b10b0e0ebc2b28751014208bc136840901ae02ac206864716423ec42f88b130c962fd2590c70304f617c45ed40a1843616a42d386fd0b261bfc08086bd065e0a1c2ba8583098e00142d183b10b0e0ebc1d5839d04a62b840db80ff080200e405088310e8235a425183e51b252b8610d828704b20ebc1d287f7814e031413841018436169c1d583a5073a1fdc143810104ba001c1988b6316420bbc0d58ae1014d2c862d385a90b0615d45904b63874a0e7410d87f7050e09741988101000e169c2d485830aea0eac2638b6305de06ac5b8c11514da029a5b1c21b0fee0a1c12c8101000e168c1d283af0756082c5a7c1e1172a094a3fbc21b0b4e168c5a7410184360ebc1d2839d050e096412e833102c603640ae8101014e082c209806d0fee08bc1384b4f998232d465e8af58dc22bd2586caf317de16c458349bf80e6107a3c6c1dd0b1a41f43c64671839e26fa10dcb6d0ce216842c98b711956296c0038b0d16c611dc10d842f07ad2c961ce83ab05da2c9210dc58f0b0615f41e78b4f04352d8e2d2839d07560bb42d083d1097e2c9650f8b62961b168452d85a50afa15d421784150a2a2c942d2839d07560bb42d08b0d033e0f445518a1e9713180465a4b838dc2067c4328d5905b233f25b8c6710b4a0eac1ce82ed1956068c809842f01522dc406d846d143e067c7e48d790c963f1c5894b718822161c2be85750a2a058c12d806d083d1e0e3c1876b16e12e060cf8b798dc235e25b8c6ff033e1e0c3548ba48ce319c45b6c3b71a912c5658a85b317c52da61e585fb163a1f72409c6c70b1a1ac480d881296cf01941384b45a0063e2a3a0c7030dfa1d023d9c6ff0dfa1ecc3b58bc70d4e2f1258ec84510652bde6928c95008635940e88dad0e060eac1ce82f31a1212a416c8f9d1433067c2f78b9e93973e343e7485f87be08542ee47e58b6a30523d9c6ff0dfa1ecc5e147a58d663e4c42f467199561f946b487a5109a1c0437e8af701b206ac00386710cee04541698a6d1432029a338c0d9000e06ac2cf849f0ce2272c0898273166e059c27a8a6d0152108458e8d591aaa180423185fb0fce1fb2536d0c50762161c1d78a6c966f431483d4af78f4a1c0437e857d0aea145457b82d30cee127c6a48af9163b07447cc4af98842105257bc3a5073a0cc412e8a1984e62cda426c7010dfa160c2ba8b1c8f4b167c38086fd15f2037452d8781168a19dc6be8b631a9203743c08a5b0b26163c38187010dfe35c44328af716ce2b9c12a86010f4a1a9c50c8d750c7a213423281f10016191c5f94ae78e061c043008ae696cf18045814af78a1e2bda5b1ca1d1ae12d1606e867115b92be638086fd074a0e74198825d04e62be433b82d3166f2d0c6a44af98b3e0e741d283310e061bfc6be8d711646180459b8bd315f21a9c2368bc8966f1c0c37f876b0d5230cc2368a5b0f021e92591caf51ae12be63808a5b0f022be458185b30b622ed257ac60101651f9665587030b0615d41d5839d05da35a459184c7166e2a8c50f8af5033e2e7c6bc89290dc217bc2f887e51ac92cde2c18575098e35a46bc85750afa145437e8d7d1a2235b437084a309f230a2591cb2304e635a41ce83ab05da164c2c783b10b0615f459b8d79168a287c06d8117000e11dc09b8b4f80162d36426849c968b067c3708d65168707448394b37893e2c8c1398d79166e10841e58d7d1673)) (q (ReplayFast.packedGroup 6 0x1afa014c0a11ff6166401480dd0a1e1e34209402981423fec2cc89a3073a0eac17687030e02160c2ba84c7138a03640038117005200ac2ed4a1d87ca0f1a4e3c4a31ad9271650f8b0f1689270e0508ffb0b22028438086fd0cea19cc169849f1689270683c87010dfa19443278d1115122f5c09e8ade8e8b1ffc3a249a381421c0c38085870b060ebc1d582490806176a3c6c3af0756040480882488e9b073c3c6421b89520f2a080c0a10e061c042c385830bb6404420140a182021d341d585a904360ebc2d082510496002c00380dd073a0284040828d16c60972437cb3702251d363a6821b040a168c08083af07560e9412c825d15c203745a780068ecb037456e474d8202028404085870aea0ebc1ce8435051a09743a68b0d15d641e23a6c0a101020e741d7828d04ba09642ba8587086a086c08085930b1e160c2be874d10de03744d1876502c211e400381e11699268e2cf8d788ecb02841ce83ab0b3e0bb404083af051a086c38187010dfa0ec42c38ae31346091406a876493470e741d5859f05da028404083af051a2b8c10d87030e021bf412489a30ecb20f43b2864d1731268e10d8025000d21be1ce80a101020ebc1468ae104b91d360508081073a0ebc146825d04b215d42c38435043604042c9858f0e021bfc1d883ab0496268c13681df03c2034c31f874d10de41e23a6c081073a0ebc14687031ab235743a68601167a02244e149a384360284040810314b520f65658089138d1d96564808913891c9602287248b671c0437e85b31f56067a2d9c64b0ca22e6a1e8c3b10b0e0ebc06a800901a5086e10d85a31ae2086c2d485750b0e028404084350b4e16cc6c5842507a20f3a2d9c21b0b5215d42c380a1010210d42d98865079e270421286e11b1d16ce10d83d18b52168c3c0421b814202041d7839d051a086a1e7c70313460f3c2da85b117bd0f3e3818701182a16cc5f0421b8202028404087030e021bf41d8825907a228742d085a51ac2368413c8ae7079e20f42088aeb15fe41ac3b2821a943b0f4405080810b0e15d450e8af31ac2167c21a8b0d107a35622b2c49f05a619da1e8ca1d1606168458b856516260f441db8ae71ab12c5e32483ab073a0bb2589c5a1020215941e884bf15ce2e0c6d24b03943a192405080810b0e15d41d5839d15e610d458682ed15c52bce12e8101014202042c3857520f210d4575c50f08292b8e5a087010dfa2d6c3268b56943b28746a44ae1874a0e744e08330958b161c2be8aa584da107a54ec0db0235287613c80a0938304042c989a58dfe1bf44cac50d0d75218628683308caf0f2c32b87df108f20dc42341dd839e0772426c83710c120f6381870115c62d5c2d88b548e831c0437e8b5b0c962d5a10dc0b316d616c457541018142020410d85a9073a0ebc14685a10b0e15f41d582590e820404125826d0fcb107c2084101843616a45b6821b0b4a0e742d483ab05da1d040508081075e0a34080849f0b422d8438086fd0ea209e46ac8d611aca1b840598c190b622c5a3a0c0a10102086c2d4839d075e0a3412e82590b420ec42c383ab079e1f94125825104da078400380d300721d045b147e58142020410d85a9073a0ebc1468101093e16942d083ab107a09e457387e51b4120f61d5839d1ab23584432865105da2872081c3b10aea0e740dc80d9037504060508081043616a41ce83af051a16942d083b10b0e160c2ba83ab04b20974080883d0496094413681e101a6001c426810308422e2a426c3b10aea0e740ae81b8907b04040508081043616a41ce83af051a168441e83d10ea22e3a41ec1010142020410d85a9073a0ebc14687030dfa1d4457041018142020410d85a9073a0ebc14682590b4a16841d885870b0615d41d5810104960944005826d000e034c41e883102070f442658103007120f60508081075e0ec42c385a9073a0a3412c85a10756092c13680d304a2002c003825d0b4a0f3c1e9803905da1d0483c8d611ab22c6c3008b128e830ec42c183ab01b204ca080c0a10102086c2d4839d075e0a342d285a10dfa040441883d10e8235646d0827916b61b841db8da48e831d043818701132a2192080c0a1010216a41ce83af051a16942d083ab079e0f4c0808d591b4209e43f2c2ed0ac9086e2c18575109a169c26385870142020421a85a30b26163c38086ff0dfa0ec41d583a504361af4197906b0fca2c84587883d0412081412a811b000a07c430082c70c7e26942128d68934b0eac1d282c70e061c0437f8c15182e42345bd483d8aea1bf42c986ff04361af419783b1014202048358587086a1044381825915fe20f43a88765134a022c552483d8aea161c0508081109a10d437e85930dfe086c35e832f0b4e160c26383b120d61f9458785a316420eac41e8207023204dc01a874107ca35a241ec5750b0e028404084350b461c0c3808781107926564d18b65109d1f962ba85870142020421a84110b4e168c3f28209040a09545998b91153a10942f78b131b151f96050808104b22bcc57f8995158a02244e0421b8aea161c0508081109a10d42d385a30fca09741028b931642086c3c08afb960621942f78afa972721343f2825d040a160c2ba85a7098e168c5c94b91884a361258ccb1918251f962c18575109a169c26385870142020421a85a3074a0e741988b911642) (q (ReplayFast.packedGroup 6 0x364003841f00e6431412d816102291e062ba8587086a160c2638b0f15be293c573402987a208041d783a5073a0a346558b53084a097453d833104f200a21e8c5830aea131c56e8d7d073a0eac17685830aea131c2be83a5138e2a8c28a83310826097412d87b3207e29ec20a87830f662a8c05289c11af10da62c38583210a100a100cd6904020f4437e86150dfe26541b443cf850e02b21b4cd710aea161c10083d10c2a02848078369086a1c0437e8675074a0e7457583310f0209741018afb14fa0f3a1b4c0a10b2a160c2be83af07560e941ce8287033a0964107833103c603741298007004a00240538369093a058423c47db8d8e18044bb420187a2080405087010dfa160c2ba87db0c261fde33a867309920ba46a447db8fee1f6c24f85750b0e10d420a84f51ada2b8465547db87a2213c37e87010cee0ba42ba85870fee10d420a84f50fb636746848cc1094a2b823edc3d10e021bf433b82e9149e1f6a3fbc3d10142160c2ba83a5073a213c1438a1904ba0ba419884c9102210843fb4811962210523fbcd7d0fb71bfc37e8d6d19ea12947f983cb0fb62174408858d12d61a9c4b643d18dfe1bf43fb83d11063185c4ca43d187a235f23fbc7f7082a13d441e88311b42364c65a84251fe920c641e8a4f0fee213c2ba8583098e35e42c38583080220c253ec425198120f63fb84150b0615d426383d10402028453e884f107a2b2c35c859494fb2b746b247f79ae2160c2ba84c70b0e10d44278add050e09743fb86b90826183c0508a19065e09641d5839d05de35b46bc84a315c6001c0398a7c95c7042c053806d14f91fde05085750b0e10d44278a19050e09742c184c715ba0cbc12c820f075e0eac2ca81e304a635e46b885830aea131c05087f7000e4214004836914fa128c1f28cdb1b2e1a045f447f787560e7417783af074a042c3fb4a7d874a0ec42be81870e0235d46888cd719021a040b88a7c95bb0a1c12e83a5073a2b74198484f84023522418c5b30e061c041e78ae9040620c4427864b163d2b2e05083af07560e741438a19015a02ac12c820f05de042c0f18007004a094a2d9c5b30e021bf458c43d18b0e15d41d783a5073a1a941e88acb15c60cc412e825b050e10d420a841115fe2bcc5628a6c95e702841d88583075e0eac1ce800501b611c417781330b2a08440f187810072094a574c7010dfa02cc60c85af17c920f605083ab073a0a1c50c80ad107a042c1774ae78dfe1bf46088bbb0d52304a571c0a10b0e15d41d783ab073a03745758435050e286456e8259041e001c177811103c221961298025014d20f605083b10b0e0ebc14380ab04ae083c00380650e83009406b43d18b0e15d45658ae316420f4412e8287086a1e046bc86e1094621946588203084a16ca1e8cacb15c62c3c59085830aea131c3528587074a0e741988add01b210d4003841507a21e040b0811b1af21bf437084a310ca32c41018425107a1d02571cacb0b0615d4263858715be1ecc12e84f5050e10d457186fd0166304c2128b8895bf160c2ba84c70d4a161c1d2839d063a0cc456e8435082a13d456f8ae38dc2366465e8ae1884a3fca56fc6fd182610945748cb095bb02841d5839d050e286410782ef177206ac5b88006959708046b086e116452066143881894db09c452dc073000d286614382128f370cbc12e4201840235a2191c28d04b10806100859101421c0437e8a190f3641e419180dd0a1e296a50cc6750ce6127c16981d114da28641e54a6d83a23f3a3d2c6e10f49296e1008591082a104c23c847b0842105c23e849f07961f643e6c8590f9a0efa50cc75120e5271e1ce83ab05da287c5c04323a0f20c8c5654201840235a24e2c27320a1080610080a10b2a184c0fb900f0cf615f42ba83af073a286412e828d138e105428a80d9035627124e3c25d04e6074421089c694330804050859503ee403c33d907901b2286420a8161138a1594527c425195515960e8858d102221742b28279195528660fb82010142403c33d90790b2a108450c49c5800e02a453689c4943303640e885870aea10d40d58007138a29b40538273138f3f342b249c5822619a408a486f8d8e367a100c201138a03740fb85870aea0eac1ce82ed15d6143c21a8a5b0f022c940d5800710de059a4e2d0790f37080412e82731ae207dc0e8858d0e9e204410c821d10ba1e6c7c58a1f01b6293c003432383ee0e741d582ed0b0615d426383af04e60a3455189c48403160c2ba84c703ee074437f83af07560e7450c82ed138e04e412e8273051a02045518a1f161e067c1008b8517421e7c1b386a906761ffc19187610f7621a43c289c51b16311467b86e5034e03f24e2c1f7143e0e741d582ed0b0615d42638b0f0e0627124e3c5830aea131c1db8d691afa15d42be83b70a2a1ecc4e38d789433160c2ba84c703ee1c0c1d783ab073a0bb483c8d69159609cc1468aa3143e2c3c4e2ca1913892b2e0fb90790b0615d42638d69073a0eac1768acb082a05840b18add0ea22d8256ec1f71ad2160c2ba84c715960e741d582ed1062046c5874acb83ee0e741d582ed0b0615d426387030b0e10845d38aa3143e2c3c4e2819f0be22e7a564c6130d7519ee05087010dfa160c2ba83ab073a0bac264867a8acb1c0437e87db0f360f2c2b28f8a951316643c649a3865e) (ReplayFast.packedGroup 6 0xf22571c6010b752b863078adf8b2e165256ec2d901f92b2e39d87d69513085c0ec4a8785b23e2a53ecfd108c529ee3c48392949f3f3c1e44a1f89ea118a4e3c7bb20a5270e1f78ddc938308bc0f64815902a16324cacfdd08bd25ae24183be90e30c241774869858608b484e485d88a2035242cc485077d214611081d8909f0b4c1094845841e210610a81d8907f127c21083dc907b0854107483786b21b72419c42107b120c630786d30d8120a62428810903b02c47d4873700bd206e139820e902f0adc12f81f4902b1fcc22f481188be20367f383be9017183c80b48058cb2118c36f84f50d85136e06e84da8a37070428d44ab837e12aa192c1c30649123637b848c90070704810471f89b21c7a3bdc59b0ef51ffe18490488f7b1c0481946878df21a1a342c6f90d0905fe0e0817e82f707040bd418183820602373c6f50dcd1a0e37c868283b3073c0ec41db839e076a061c1c5018502fe0e280be824f070c09341238386048a092c1c302491b4637b86d08f13202c3c440038f7a000a3b1c7bd0ec51d663de87588e771ef439d47318f7a1cc23bbc7ff0eed1d863ff87608eaf1ffc3ab47398ffe1ce2397c7ff0e5d1ed642887b48f7721a43dd404790e2011a3fdc8710ff5200641b88408eeb20dc3ba4755906e1d523fcc84510511cde42287368fef217440e472b90ba1caa151c85905451f1e42c883e8f5b216440d458d902e16322b6c80d0ad91cce402856c8e33200c2b64713900215b21c9c7c707250a8e3d682a2808f1ccc02340038e32000a0d2c1bf0349069e0df81a68183071406041ff83a207fa0fdc1d103f507f60e881fc835306fc0d4406f80de1c4a2b3c6fd0acd1f2e380903886b71bfc1ad4621839a1882244c1cd0911054e0e5815280c7002c03141a1838a06823e4c1cf0ff11f0e05090a08f7f0c3c83847b3801a40623d1c6ff20511e36187902c81af073406b40d1839a034206ac1cd01a9034e0e680d2830b07240c24189839206220ddc1c7037506de0e381b68c131c0c30446078e06181a302c7030c0904de0e581368263072c0984133839604ca36ec6ff0db91a8e38086a28de31bf437846a18e021a8234fc7010d3d1a76380869c8d371c0434d41b5838e06d20dcc1c703711bbe37e86ee8ddb1bf437646eb8dfa1baa374c6fd0dd11b6e37f86da8db31bfc36c46d78dfe1b5a203c1cd080d1e0e29590628f030d5c81f475187be16da113c2270e830e4c3e1867b90a21e8a323c3930ada412c3e445b38f7e0e4a1e8c3930f961f221b4c1ab015109de062807a84030314054410183a23f02014c58d1f1e20ca013c02902021bf401386150dfe2652080c0270052185410082770b0e15f42ba83a5073a1f040808369086a2bac20884150662107c2368a5b04b50da62c1857d074a0e740ce833101ba143c1e8419f84f2061e2128724820300a401380a1201d009e01486ff0dfa20c41008187004e363c6c586e10062067c1b440278aea161c0138435030e00a410083ab074a0e745758411066209742d982ef0406036c08045b38402061c01485750b0e009c21a8411075e1ebc1d2839d15d60cc412d827106d2165c0398415000e11b46be8d790dc216cc01884250d8e32e21b4c7af01421c0c380867a804f061c014820101420eac1ce8a1905de036c00380a114320a1c56e8111004d061e0c38d68833f165c32341878052161c2ba83af074a0e740c38435051a2bac5d14187805208041d2839d030e2bac20884150662096c0cf8101000e07843c6419f873a0eac17680db08da404c0548a1f00da067c6bc86e115ed061e1ce83ab05da00a410080a1075e0e941b4850f081a0cc412e825b014602940c380070ea2044c08d90c508d61d042ca4751943e2c9a0c3c0a1076215f41d783a5000a11c40c3859500f21d062cc827086d300a410080a10e061c042c1857508261d0426680db02022a241b447418052104c10080a10e061c042c183a5073a1d0419880dd1512174c2ea908520d91d061ce83ab05da00a412e80a5153a0e741d582ed143e1e0c6be456584e609721e8c49d08f100a605087010dfa160c2ba802907a2184c1db87f687a335a410083d10f5e42ac2c385750aca10d420a84f50e8210946588a8719791d062ba85870aca10d420a84f51af23fd46b64565805208041e885830aea131c050857d050e0674107823b0aca1ae42ca85970b9235e42498d6d0946316c6ba848307ce2f9a2b2c23b0f5e1bfc37e85650d75176e7ca878e87a32db4014cd690402028438187010dfa161c2be857500520f442ed8435082a14543a082e901b219d4108859106d30da42e9474184021ebc05087030e021bf42c18575099219cc2c8867b8baa20545a845db84021ebc05087010dfa160c2ba82871432083c174823b099219cc2b2c59116a10f4601482010b0e15f42ba83af073a0f4421a828d0822105412e851502c6040410a8565084a1d443a78ca68acb15946a443d1805219ec10083d108421e0406c81ab000e1d04013c0a10e061c041d88587075e0964053806501ae009401385da8f0300a433d83d1084208041d2839d066209743a0c273138635221e8c2010762161c2be8575075e104420a851501b206ac00381010152019c3a040298b0e160c2be8575098e0f4421a80290822105428a87b30f0235f23d9c5870afa))))) (q (q (q (ReplayFast.packedGroup 6 0x25dc5ac46758dfe19d447f8b588fdf164405086fd0e0219cc24f84630fde3f443fc87510bd91ffe038859101421bf438087170ce6127c0158417082613d420880270f860f3423187ef1fa21fe480d87510d6217a418e867504b51d463638d750b3642ac7db46758b22028437e87010cea1c0c2c1857d073a18042f88d710b2e17742498d750ffe1e342418b3e8e2f01c40158751082e104c35287510ee22f7c37080a109ea1c5c6d486c7108a166469f81cf0b1a2f9c01348458e061bfc6d086010bd225dc58847178e021bfc2c1857d0b3634fc3a682b70e2d1dc605985df00611d4638187010ea21b8401886c70ed6165c2cc8d3d039e203c7da8fa703b2217c1dd476b8166180438086ff0ed6166c69c81cf101e3ed47d381dd077e0adc23e86408ea336643b88da90b3634fc0e787508ee31b1c2f6882b0faa25aa3b5c0b3006218044374751901e2ebc4128da10bda165c3638da880e31bf437f859100e21aec6be407180e213d401580270ed6166c85587508ed7009c38185830afa35b46ba8751215616642498d71090618044af47518142203c2c687ad0fe61d446b68be71ae91d4605085971af235b46b884630c02127c05983db0c961d42038cd7d0e02028437e85910cea19cc24f84f500561bfc2c185750d7a01c418e876b099215d41ce81b705a60eac1758cf5108a34443b88caa908b10bc1e74771831e01140a8877101f91dae2c887c3004d1c360e88fc51f8501c62c886ff0dfa2c52034c4a7150900ae53684210056269438187010aea0e740138069085e06ec61a80710e1a34246d68d25008a063c3b5884511b62b64326864b1f2203f2422c5f10c0202746d287450b3230223b5c9a5004e01a4536842f186a00ac3868d0900e234940c78575073a06ec37e80b3006242b42f0827b153210343c08ac501751c365368027085e01c44d28069186a00ac2ba839d03761bf438686e1016600c42ef86c7186e09ec6808d1d081a063c56b876b158a2aea386ca6d004e10bc03889a500d230d40158575073a06ec21087030dfe34146908045031e21146d486c70062237c56d85f10e1930e63a2809c908b2694013806914da10bc61a802b1a0a01c4690818f0aea0e740dd87030dfe165c4228da10c022b6a038c0710761211601380690b2e166c4d28a6d085e30d421080a1186e34fc6d081cf101e2d647da8b1d20a209cc13c82591ac2097c4224c3780d2165c2cd89a514da10bc61a86e1016618042ef8d3904f6073c038858d17d21c7261accc1197a1b8405980310c021b1c65a85971971136e0228ffe8763143c20940718b0e15f42c88a6d081a037420f802b076215d41ce81bb09b6059c0389068958b0e941ce833094db26941d2839d15d60cc4050802704b6104456283dd075e0e9420a825b082211b45364c33800e11b41ee402b814200ac8228026805700ac25f80268057036c2c8847b0142001c28785870b0615d41ce8c330b2e009c21783db0372102c01581149867036c2c88fbb08ed30c601b85c9007130be24f83c4985b09b400681f0985702842ca4c2984f21d3a613c00b045e00f260bc00b182d309630b859497a730cc3b58bd2939301644e44c21893e118a329c6e10ca5306e58885ec983308640fe4c17845e07c260ac2bb03b5304e3ee83c69823127c16984211689208e0fe90051045303e002857d074a41a48334c0d839e2f924cac9950795302e50f8414934b185c4d24c09907216340e78d3f10a63502603d00703b930161ee846b08292ff680683c697f708545fcc25f03b12fd6177821097e7105c1dd4bf18b221af25f7c48310292fb613c81fc97d3011438a4b3f8e021bfc59f4be78fe61f542418be7166f2cdc1de4be7890611725f2d07f077900ce01980d48e33424438c4be3a00a3e2a5f0c8471f6d2f760e88b5896bf2d7c8458d9696bf120c2458cda96bb0f6c3348bdd097e186240ec04110392cfe5ae8b5f0c3e2cfa5efcd990dc236725eec3ab073a0bba5edc1d917b31e3c7c681fe97af08bc1074bd587ca2f3a5e8d0a5078d2f3e1e38b030fb12f1e1f29080978b0c343504bc384ba10445dfc0a517692eee1558608976b0e0c0dc4bb3806a0c5409b4baf8c022c442f54bad8c2e144406e847897530aa406b484f84e6213a5d3ccfd19f60eca5d2c4e7026d2e86368909120a52e7e0b88b9d80c21cdc7d44b9b8b3209141fd8b4103e20f641588ae89733127c23e8476972f127c5c9c47d08e52e461698f8a971f097c7ec4b8b83da2e261d083a705952e1618b87ca970706dc0564b8186a20a941d94b7b9c32122c7284b71990e32141d94b6d8906189a0fdcf8d03f52dae2418eca96cb0ac43044b538b462d4a5b1c11309ce131a5b0c3e71b752d6e36785190c8d2d5e1f38dde96ab0f9477d4add894e2b725a9c231041d2d46161909c969f13d42304b4d88a218825a0c599048a0fec2eb4b3d88be2cde1ef849f07b52cce1398724964f1b0c35d834f0db92c961aa86dc96430c3434f42f58776401c0ec42f185ea0e5c1784b1f87ca0eea58dc6c50dbe1aea58cc47d077d141e16c8e6489ff13fc283858a962f1b0436e83950de12c4e16c8100962320944074b0f9f6a2a22586c61708f52c0e7d383ba95ef168c57b4aff9fda0eea57dd00d07952bde11c82e104212bce227860895d311243044ae7a01a) (ReplayFast.packedGroup 6 0x972018c0b3006635f40138ac50056028438187011a9202d43068d750d8e2f743fc901b0062174c6b886010bd2179c12f876a806335d422c87030dfe160c2be83df0062316c1fd8d710926180433a403183a23f2c7c680311ae2087438e4031806235d422c802b01421c0c38086ff0b0615f42ea8215092607f424185f1183d02d60198d4903a235f401580a10e061c046bc86e10ee22c8c3ff85d281672b146be8d6d0c2218546ba87e11af100ce562803304b2009c0508213016a001c1d280b3075e09c43d7820f177219a41ed83df0c1a08545f38a96816702840198213158a083c12e80b5000e2ee41ce83a50662160c1d580d9026615f406e860d092e192412c826d16be02ca05acac5006609741ce83a501420cc412c820f0b0615f41d789bf03c20ec413890c517fe125c5af86190c9202ce1d583a50596040c6be4033958a00cc0038d7d0b0615f41d583a5016619243068615016a0034862849305962d7c081cd750e061c0437f86f30d8e00c45bf8c1f1846286c37186010c060bfc0e184df0d0a215c1e882b91a5d02d61d58ac5016618341d280270066001c05a8103059218546be85870b0615f4249841f16be2cfc5f087030dfe2cd42f18c1e82072b1430a860d1afa028438186ff0b0e160c2be87af00163eec205841f16be0f6c24f81030d8e2cd460f85e31801040e6cb8ce3191e106441440b5958a02842c38583075e0e9413887af001607842058b5d042102ce01980a107560e7405982ef042202d40138ac5000e35f401580a10e061c042c1857d075e0eac30c8c05093a040c004800d04a6174c1e68475081a2de413d41038b0e15f41d783a5073a107c1d8833104b6078413840b3804e2b1401982870b0615f41d2839d0166096c19880b50c32143c25f849d08e902d60158c03004e00cc0038d7d001a2de405a40b3958a001c1d783a5137e104c05983b10c322ffc3bd827081672b142be8575075e0e941ce81b90a2a11ac5458115218a09c2019c5830afa15d41d2839d016611645268033099603641988515020500ce5268005050e009c05085870afa0eac1d2839d07b609d412a8331181e058c06c841305de08440198077083d2a5e6b8871d8e061bfc3008977158509d601380a107b60f7c1ee8a4d016611640028287158a1c0437f857d0aea0eac1ce825b0c32040c27a8515081a03640ac82ef0422085401990990f5e077c6b8864108fa118454b87ec820702cc5268459158a186412d8275050e040c6be86ff075e0e942098bd321122ffc0b482710f5e1c7427c874992d62b5213aca4d016611640028287004e35f405087030b0615f42ba83ab073a09d428a816301b2056412d84cb05de0f741ed8211081a0f7c10a827b0d5200cc84c87af1ae2180449c8ac28067161c1d7803284eb29340598459000a0a1c01380a10b0e160c2ba83af07560e941ce841304ea09541988c0f01b2132c17783db04222ca43a44275958a104c0598a4d08b218641438103004e35f438183af074a096c844816917fe09c405a87af0d521a9c5e48a650c0209d25ffc02b04da300a526cac50c1a29345f3cd7d17c31b1c6ba4a4d958a18345f08d7493ff2dfc4ff80e314992f4e38186ff17a52f86562860d0166116438186ff0b0615f41d583a50596125c66b8be1090e0aec60f8d2f0c021ebc6b84be18b0615f422c84970dfe2d7c5bf40b3958a02cc30a8d6c95eb04fc53540b39af235f401580a10e061c0457a86e1016600c43b885e10d8e2f846c985d50ba61ebc10a83df05ea34d25f0cac50c2235d25a5c0410e2926fe2c3857d137d2d265a48b4b0d4e2d1a5efc3bd200e076a5dbc421078d2e3e2dd8b8f0bd52df63408b1096ef097c12c4b3f8e021bfc6008bff211a2dda594c03300ed2c562a5837320c9207e58e881e962318044ba4abb95760efa561cfcb152f1fdc57149d7945a03c44eb49d1944a03cc4e84a7594ea2b0c09e8bb6952b037428881669443288454b814515292b6e062803895b30cbc12d4ad7a1563e8a42fc85f16f91dfe29181808e431c843bf4ac5805630aa13dc77104f52aee0e7907e939b07444e64a99843a07f2542c3df078d29b626282ec92d72f3409e8a82928b12fc23d486f8e7e026a42fc5e1165109de0048276908b245c30f89448fff0f7c8404733a08e1cca3f7c02910a51f3624183bc8ea32f8432946758906307a038c3e50e8d00ae3f7867504be01c438186ff005618043a8897716b21fe480d85e70ed7105c358c25b08260c7427a86b08ea301c4015860101661b8433a825f01421b1c2f287511b52166c69f81cf16b2203c0138b1d1f4e0eec12c83df04e60f6421090508ea3180405986a70b22028438086fd0ce6127c53e8750805701c433a859101421c0437e8d710b2e00ac2f086c70bca02cc3708da90ce6127c422402b80e200c4370857d1ae2165c2c1802b0926166433a87030dfe1dac6d48d3f0906073c60f880f0bc61f323b5cd710b2e35d42c880a10dfa1c04339849f0b3242ac5f7471784e6096233ac0710cea1dc43b58071005619d4059860100621b1c3ff87710b22028437e87010e2e19cc24f8597108b20a467147ff9b26165c6cb46758cea1fbe0158d6c8f871fe42f546758e2e164401387c30ffe01c405086fd0e0219cc01587030dfe1fbc27a86a7082a17b41e687f90cea)) (q (ReplayFast.packedGroup 6 0x404e87430e8a3f4441c846310a6127c7a181170b4e19f433b860d04220c6400d84968cd3055412e464f84c20a8a1b8c4831e810a8e0aa81cf020a39dc0c681d11e6a000412d825d0826105412f8273050a2ed420b8421013a06ec06c873d000e05ac39a807302de018471b4155839e286c0e88f35020a39dc0c6800106f2055413081b9037605840ae8327065e3d142098415088a108421a85a904260844139827f013a02843a283151072045c42984c51e850a3e370895c82ab073c50d81d11e6a04140aa826104fe0de45da81bb064e0b84050415584b20554130c55d0aa610520aac34b06f2073c50d81d11e6a04140dc81bb0f360b841748f450dde06c40508f43041e0ac437085a312f200963008f3e803705540e781d11e6a08ec6f08235042a041473b818d1a5a34a4000828f1c6e034405883710666193c1398203012e221439e874506c21ca4012801b0d4a0be419090230b66180c13082a28c9f0e5408281cf04ae0d641ab889910f2193c3cd8f07037205142a988928c9f073c7a286ab0d52224c44d85530ddd0dc60e781d11e6a08d411c8a1b014209c41428256851f073c0e88f35046a08e450d828e82ab073c0e88f35047608d411c810514360554147c28f014209bc12d428f850a09720aac1cf1bc239dc71b80d10162221a012c1cf107220ac0e88f35046a08e40828a1b051e096c12f85ed082e104c12e8553050a2ed40dd80a102aa0364012835904de232444c80571c6d0a3e12d81cf1e8a1b1c7a086a90d96074479a82391a5a34a450d825d0f8209cc1428203004e1bac2fc89311242180c17b866920760afa082c1cf03a23cd40ce81cf03a23cd40828215050e0a3c1d38239046e0c5c1848f3f1bc2084c2d485a71e763d0c1f581cf1e7e181c3008ae3125625d4410864f15cd0a3e1bc81cf1436074479a8105050e09f612c81b1855a0d2c0504105839e074479a82870102286c107820b1772168c2d485a705a6067412c8f3f1e763d0c1a58c0f01de0b84082811103620284378828f05620abc300890d112a23b44bc88ad12ce0c041b8801309a609f409287230f55303e0c681cf0ed63ba42548af90f5d30263008be6903f207c5714c0389160ef2600c23117ff168c2ec4be7918e015447e4be1845a163c2cd859904223a2c744860705c60c343008e8d0d0225d25e9c6010dc225e25dcc20b17430dd412e4b8184ce096250dc1d10392071c0e68d4514361ecc5bc8c7f18b22e0405889bf19512e065c081d11a8a286c5bc8c5919a616140e681c7039215fc0e5887910ee038c08f888f19e6036408a80bd02cd2e060e88d4514362de462c81c9039a1ecc63f8cd31a1e05c45b38879016232a25bcc1cd0396002c117803696cf07340e389be96bf063c058887a96bb2cfc1df49bf850e029a2bac5a50ae921660e681c9137e01f420b885919a526fe4df89c5890a334a4dfc1cd0392271400689be966b105c1df49c58092071c0e58a1b138a001408a849f08be1fd40018a8b95162cd46544b3f9fce118259ac041008a343c0008b23000a03746698d6b090a41fc4e24b238392011468781c702ce13d42878b231ad52ca61ef803e964700046698ac5890a3f52545c1cd038e029c0e681c7015209540e681c7039210845628a8b0f6631fc0218d0f02ca05a4287842f01b213d46b58d6719e62c3e2528ff2958b0a1c6a2825504e616142bb83a9039a071c0e4839b0396105c2178d67158a31fc0218051009a343c4c08989076205946b580d919e60bac26484a501e22952562c25f039a072413680791a5600245624a8b839a071c5458ad7884202a2562cc590f33085c0fe8b0f0f312a2e69581cd0396293413982871a8a2a2c3c78f951f1a07f460c8215042e35bc62c803f07be0fec1e38d669517097c0e681c71516359c54bc42f01512a2e6a281cd0396076410a821718b200fc1ef8bce949b07340e380a69437073c69549c5839a072463f89bf877e105c03c49a58892268e1559054907f0f942dd83c70fc3403441047bd8b520f623d7c0fd07961d8e3b187e28ef713843b8c55505911dae1bc855302c206da38ec2af16cd1c0e062800904ee1c0603c86ff86ae419a37ec0d70de70aa412c46e38cca2c8235cc4e50d4115ae2b185690ad61aa41b38ba08ceb0c5c3de466986c20bdc82945c984ba09641a582af04e1170e1ac86da8b7f13cc18c81368b17138c27881168b0f13cc09945838b92170a2bed0550db616fc57086dc804b09bc003802501a115d626283dc89ff06ec174828c89af3f8c091449789e61a8a249c59903dd11ae2868412887f09641bb825a876f149c2968478876701fc03c82af01a90ebe39f875b013a20fc07e43ab84720b8c1084027804e2e021d2c02709fd0e7601384d685ff009c21f42cf804e4172166c02720c10b26013858a8143009c1d94031859e0e7c166402b801204ac56d4027806226946b68031014200ac2ca8613004e35e213dcfed0779009e01880a10056165430780271ae909d65d78fcb04be1f9c4e28258804f028401580310b2a0edc0138d4904ea067421786b9082909d613a8d1100620edc6a48cab008a09ec6b887af15ad09ee7f58031014200ac2ca860f134a1c0c38085830afa18043408497183909d601886ff0dfa144c4d1410389ea2be205ac417016710842084033863a) (q (ReplayFast.packedGroup 6 0xc7419382cd06523c1c7a286eb04c21b8442d88e1119604fc35944db84ba0d2c12c4321814209fc12e8105041e164c3b2886108f5089618f81cf04fa3cec00d81d11e6a286c11288d909523d0c17385a705c60c84050827f183d0ac613f82b104b10c860e78f3b1cee109400d88d7039e3cec46c84a51e7a39dc1908f070e820c74194834f06963d1446f84db0d4e23843b1c55b0ddd136e38b84da8e83006c0e7825b04de0d5c71b88b302e23af2190c01b01ba0a7e193833d02c908960e7827d1e7639dc0c78f07053e0c84112433d86ae096a190c1cf064e006c12d835702d213d42878b0f1e790a7e0e784fe844b073c73b818f1e0e0c7c13e8f3b05a6089414f84a509523cf47a180dd0c2a2b1a14fc3cb0ec603ea112c1cf1cee066c18f827d1e760b4c0e88f35143603cc4a983cb0fbe211c112827301122244225888712ce17c44b6865907023d0c17180a1055e0962112c1cf04fa3cec1e587dd204a0c7c73b8d2d1a52074479a8a1b0002242404d827f050a080c05088eb060e2da414f822512320cf419a88f904aa24d218fc1cf04fa3cec73b82d303a23cd450d8001093e30741e587dd0fbe409458e875f108e308c473827304fe0a14101809d01362da42fe82a10a960dcc1908f070f1203bc07d831f064e0cbc0508f4505c61eaa18fc1cf1e0e006c0e88f3514360c7c05082e31e861b847a285130d7e14de365853702d10c7e0e78d2d1a520ccc1cf82ef0cca089447288ef063e0c144e34225839e074400983010e8208923c4c1cf1e0e34b469481d11e6a286c77481a505c204243c2878901421eec1998327063e0e4c472830111490c8600081cf1cee09f479d849f183a0f2c3ee902511ce09cc04e8321031e3ba2473c2d3039e09f479d849f183a0f2c3ef88471846239c2aa8fd1086a0974222825906ea104c1a584f508c63cf4287886091cf073c73b801b03a23cd446b890712ba022444688e70be23d0c4ab85a708ae101c15a9055185708ec1074c23893e0b4c0e786df0cde19647a14c1d839e09f479d84ff884a39da190c49f039e09f479d82d303a23cd41748f430642307421083cb0fbe211c32c875d09fd307e082820e983b073c79d88e7839e39dc00d84250796241c46b87df0112211c44686590be2255c22b8887856a1822190c1cf03a23cd41748f4305c20b9424f827d1e7639dc1698d2d1a52286c000827304fe080c0508333084a0f2c5b486570fba409458e809d0136214c0ca82a11e8a0ca43ae893311ce0c8418189c68ebb155421a8581088a11ac263427d839e39dc16981d11e6a286c13e849f0e86221c783811104e609fc101892108420f342148c1f0eba3ba40878109000e3074209841d01a600fc007475d8002063c07e809d204a1d7260fc1cf1436074479a8743124210a424f84f5183e1fb42318f3d095a13f41644c1f839e286c0e88f350e8624842148421022209cc4438f0700021cfc130809d1e8a063c2808ee9183b12cc16449558cde159a490c9210829221e24f81cf110e13d44aa84630a1e3cf2607c6e10cb125563f687e7039e221c2898f450e86074479a8a1b022209cc2818921084210a442982c909623d0a490c4110f7a224e271839c910f073c3a1801b03a23cd450d88871e8a1e6c197827f050a096c0b4816d06ae043c06e80a105c61bc426585790d95221e0e787430036074479a8a1b110e15e420981110a6a09fc142816902ce0c9c08780dd01420b8c26548878e86127c16981cf03a23cd450d84150852044421082c904e612c47a186e110a6196442388348f571b847a147438a9a155420a46cb865e1afc361825b0c1e20da13ec1cf04fa074479a85a9085a0f72355c32904b519a64b789790d5a24e201ac21507be073c08e80350042378213ec27d09ea073c0e88f350b520f7421083db088e39dc50d811104e619a416485030a0213f47838f451e7a09843f68461039e121475e4669839e074479a85a907ba10841ed844707be39dc00083f707f213c479f86051bc2414441c882f0e8a1eb404d860115c6193e00988ac8ab321f42d8889684fb073c0e88f350b520f7421083db088e0f7c73b8a1b0002104c20b811104e60eec3e7873f0fce026c13e82c907ee125e8288f3e84fb073c0e88f350b520f7421083db083a38dc82880b11e7e0fec6f04261839e074479a80010e7e1f9c04e8853031e3d0c1748ee8822316a4088415584b20dd418481b08223083c184825d06ea041613e825c8037073c0e88f35020a006c088826102aa3cec151c5a907b9098624b84f50aba0a8a088c37f022215640dd415584c20554499849709ea006c1bf81cf03a23cd4082864f037206ec06c82e902223d0c37889530946257479e86ad161a3d12327c26102aa24cc24b84f5039e15642af895312ba1ab47a286c30c2e184c79e84a31e8513fe3708f44892f098424b82a30aba255224bc001039e041473b818d04c2055412e8273013a1d1441c81d11e6a09fc00d837f0aa606e427f85131e86214c7a24261839e286c0e88f35020a39dc21084251e76105420887bd0b52154c1ce84e307b9006e0e78a1b03a23cd40828e7704c2193c3348285176a06ec06c801b084210942088f3b0f7a162c1ce401b839e074479a810504c219a41428bb50c9e063473b84f504e6144c3778f450a1e3cf40aa81bb01b2) (ReplayFast.packedGroup 6 0x17844a788c912b6015422280d3113100960248957129a2f9c22280d31129006e50d81cf0002074479a8207004a169c50c8e7704260844139827f050a1f8400d8de1046e08ec0508f3f01d238dc02b90510c02181c41c882f0e8a209404d85eb00aa097c463834d04b5015e0e780e91c6e074479a80250b4e081c108801b1bc208ec79f821304fe286c142823701421f841398a191cee000482886010c0e20e43a2809b00b2015c47e8357118d03a60e781d11e6a081c01285a7042609fc50d82850422006c6f08237014209bc004823b1e7e1f841398a191cee000482888390e8a026c12d80af069a01da00dc1cf03a23cd410380250b4e084c10882150fc20a1413f8273143239dc50d8183051e02bc0588e3701d2105c00d83bb0f9e1fdc3f382dd00ee096c1a68496803703a420b81cf03a23cd410380250b4e084410a818300360084329c3bb0bfb1cc43eb40e9839e074479a8207004a169c50c8e77042609cc3f08211042a060c14780b11c6e02bc32987d9105e0f1c2fe82dd1e761b7c03d807d003605bc75e80210e5a1d5407484851e7a185425e867c8ca7073c0e88f35040e00942d38a191cee084c13987e1042208540c1828f016238dc057828504fe286c39487ad0042006c03d826f092f02841d58ae31e7d006e08e81cf040e006c00281131d7a047c77442dd839e074479a8207004a169c10987e1050a09fc1398a1b04de02841d58496851f000404d801f0e521cf2112c2dd0f6a0b7a0c1c3df0022073c0e88f35040e00942d3821304fe286473b8a1b07ce0fbc79d8f3f0f7a0f6c25e84b10aaa3cf40c1844501aa0b2420e852d0f8238dc7a080b10906223a0c1c1cf004a0f9c79d83df03a23cd42d383db098a3ba41f78f3f075600442588135097a3cf4103821304fe286c14280a1093e1f841398a191cee006c0008225076a117c3f6873f01360274057818f1e0e060c0588e36830709bc0c1807c844b235449180f1115100d61f383ba804b08940e781d11e6a0a1c73b828504fe3d0c1038a1b004a0a3c3a080350ca61b842d18f45042208ec11c8de101420ca412d826f1c6e034405888850ca222423a0c55b0de1194e14781cf1e86081c01a865309fe193432589288ca7089401289a5039e3cfc1478f43040e074479a865312521d0479d85a907b62e141084653839e3d0c328860112cd00d614782250fc21eac0e781d11e6a09cc7a18207003624c42fe896d10721d0407b872f1e763ba42d483db023200d410844ff925a25a4328897c851f009411281cf03a23cd4142827f1e86081c50d85550de20a3c2d483cd0422194c7a284ff0e863cfc4d288358c021d7649589790c9a25d23a1c23901420ca4574825b0ba60d645f84653839e074479a8207004a0a3c2d48211079a089414285550de2127c3f082871cee09cc7a180010dc2214c4a38839106a1d14423809b0ca61d0c11d82391bc200545d288b08e87073c79f89a50b5e25e2147c49f044a1f840e781d11e6a0a1c1398f431e761d741e58b391e89009611287e1039e074479a828504e63d0c1038925051e1d0c79d874116d20f2c4a987dd163a17f4326895909fe168c01244ff89ca13fa3a1c2250fc2081c49281cf03a23cd41428f430b521ef410883dd0e861bc44ae864d12b2174418b86b88fc3073c0e88f35050e39dc50d8421084a3cec3ddc5a907ba1d0c49047ab8036081c46881cf03a23cd411282871cee09cc7a1800111ae02743a288390bfa214c32686511e8a237446c84e50eba16a427fc211062e1ae4570869e844b073c7a18225039e074479a820706423cec3a084ff07961f7480d801b1436082c12e8259020a0c74195837b065a3c1c7a286e111c21acc27a813f08261e044654225839e3d0c0e88f35040e0c8479d874109fe08923a0c2070036073c24f84a909463ba454e8f3c89ff073c0e88f35040e0c8479d801b08420f3c27f4657862a044a112c1cf03a23cd410383211e763d0c1e586570b461e246f087d91f4e1d041124789846e082a3a0c47d039e3cfc1f583bc8caf073c0e88f35040e084a190c5a904250c7e08f8020844b081c0e781d11e6a082c109821504720c5c18782370b1e164c2d48f3f0c86378479d8f4107d60f2c34087e10b79081e0e78a1b03a23cd411282870222081a166c4f1176509f62e88252840f286c0e781d11e6a0894143820705ce169c1718c1e840f073c79d8a1b03a23cd4112801b050e26fc7a1827d040e083c08283750339081e103825909b62ee415780a084fb006c0e781d11e6a089414380ad08420b4c184830705c20c341078ee90b1e164c2d1821b09523cfc3ec86570d023e9c7a0864308fa0f941de42618b462b82112c1cf04fa3cec73b842503a23cd41128ee905d23d0c172831f04c2254c2518f3d059a0a3e0e78f431e8a1bac14742cd81b61d92130c1cf04fa3cec73b842503a23cd41128ee905d23d0c170831f05a6006c1308f3d094623641e58ff30fbe13d442384130cb2111436f86e1086a3d142b786cb1e0e04fc0a488c3126a1e04166827f04b109860e781d11e6a089477482e905c20b9418f801b1436036c19084db04e6098412d835702ca3c1c3a087658a1a2c323a0c1cf1e86006c7a286eb0dc22384465813d127909861d081cf04fa3cec73b842503a23cd41128ee905d23d0c17082e50036)))) (q (q (ReplayFast.packedGroup 6 0xa5c2cd85991eaa3d4c34d86c70d0225ea14bc1d11eb23d5c00d8a1b113e096426d826701420a5c7aa86c70b66258a14bc01b0586190434a8605052d227e50d825500b20bb401280a100ae2eec15489011196015424b489d83a2006c2228aa504b219342b38f57113a16644d28296913b006c2228aa504b2286c39ec05d083d19362b3832f0e7a1932449c56f083d19361948445081a159c00d8a1b04b2193420f805d0b22166c3d186ba8c9b07447ab85790a5a14cc35d85910c2e183c02c8f511eaa1a7c176848312c2249c32689648e7b07447888445081a006c13687811c76107c29685330d76185c3078f511eaa120c39e88c0911f154435b86ec8acf221c3a085670829221e1c2837b04b917ce4ae89790be6244a43fc95d11c2022c44d486386fa2e82430c3850e81216e35f88458d86183c36e45e38b86178c36d482d8dbe25bc0e889770d4e2b247ac47e182e2231a3dbc4110f6b10541ec83dd0f571534449405980360164183830903dd1dde30085ea811b023404588cc864710fc146405d801a09b4616805d064607d23b7c34901411c6638c86d08e63017c359c0af0075194e2d0800b1735182e30e85af0bcd16ce2458ec286470d24191451d8c022e3a22ac32f02d50fb612d825906ee0c8e15380a083cb14d40c54059804a006c0e883a700ba0ccc1f68e3b1bd200147618323042a079412183151ea60fbc22a851d00b202c408f8e810b663bc202cc89f0042016432945b383a237a47a983ef1d8638ec012811303563c440c28171116a22ec02c858b19a222f222ac0d70af611540c58917114e038445d432383a2006c1f68ec3000a0ccc6f4805d1c760e9c1cb81ef056e0c441618f5509160c8c30585b301ae15ec2c08455093a23a44558019127d182e305889f113a03ac02c80170eaa1f4c1dd460b8026005447183bd00aa1f5c3ac80ec8b67074443e8877023e006477883bd02261f5c0d587591f723c4228ec1e5062a220c43b80e101ca21e4447853103150fb60fa830f03e10cce005824103e10af6000805f0bd607a639d882c83cf002c12081f2829f0fbc1dd405d84da0034616830f03e900960e882bd1a86351c00d826b03ce009421083330002096c2088415063a0d341938349069e0ca420b84f51e2207d47ac800d001638ec7618de902e2053c45c88b5116e23243b7877705ee1cd47d3886300ba0eec1df86b308720a641f6851d03d10af600d826b03ce0af42d945499c163024744449790fe22642f08894857b006c0f38549092e28643018025003609ac1b682bd001a10841d0825b069a0c9c1a7860b0f7a1cc43bf8745111210946f683ef1ec91dfe7448e6f1b76396474283eb02e222ea3a2c0b1084a37b2398ce3f084a382a305c4210c1610141ee84e30816113415f4497840a125a2a4c26b09ff060c0f7436d801608bc39641e98a920db432341e7803609ac39883530b1e28641d0821103ce096c1a6802f01a20ca41a7832703d2001c2cc86070b360094210839f072a0afc20a8527083e15cc2c0844d0dde145435187bd08da13fc74584251ecd13fe2c785910cf2006c2cc877f09fe1d144228df10f530f9c7b2477f9efe391c3aec6c70e851d1634084fe8e8723fc464805511311cc600d826b0b32166c0128421073e0e840e88f5504b61cc41a6832706920d3c19482511e223d640f686c7001a232471d873d82e23b0a398c01b03a209ac1d0839509b6096c1a6834f06523d6436388ff11921cc471d841900aa253c44c8451082a149c20f473180361ecc062828c8e5b07c41a881f28c0708c42d182108bc70d3c12d45b383ea060e1a4825a804b006c13583a1004a2ba4304860711ee113c4a485e503060d544ad4025804a136a24bc26b04b10d4e60b822f05bb163c10842db91ee255c2f0895a857f09944a688f50bc2253a14dc26b05350af61d080d101aa003422881f506a601fa14dc7b3001a0d4c0fa4025803609ac012825a81d3002c4e0402f8f66003403f81ed08a208bc06a402586520d3c1a4834d003609ac1cf839501d21bac1328025125623f44bc8057050e00bc328875d12ce1ae41188492804b006c135834f04ca0ca41ca86eb06920c9c1a683a1004a178447b88f511e222d44798901088a0bdc1b68057050e0a6c15e86a7081a23ea15ece490f66003430080d503da09147bc429b8382178437d83330742073c02480d310fe0a84829903b057e0af436381711e45015e0e88f590dc23d5a012c2650742232447f895b00ae009402a80a31131099613285e30bbe23fa132c26511f90a5e0e88f5917a63d4a147c60112f1060e00d81d10b32124c0fa8231001a106471d40e986520d3c1a48327069a006c1358649040e03a40c185e304cb17944bb4207803607442cc849303ea08c40068f111eb21f0471d8ec31eaa05c436388c883070ca41a78349069a006c13581d101d200bc1438f530c02255c46380a3112a1ecc02a8e3a81d30ccc1ca81d111ee23f447888b511e61d8c37d82f7038224041b682db218e180c2d9402f873e0ccc1d0839503a2009402b892b12ae231c48d89770ec6070417b86f712f20db416d87b7218e1c9c2d9877f0f520a5c14c80e7115a23b444a895f09da00bc09b405786660e540e786fb0536178413288c9123e256c497904103820bdc3b1905306da25fa012c049004a) (ReplayFast.packedGroup 6 0x71204ac0570642020404684350af6160422284470db60624209863f0a2a11b406d81c1026a0bdc14985af05f6022430f88de811b025446b808d10f502562f18881012a22322f1c089011a241a2d9c0571436006c135826701420dd410942fb919e228c44182fb122916be44b88dd125a22bc17dc08901e2399217bcdf31c8a3a2c77e8b5f1e3d0a4e4888905119a240c450890f01e2187c77e41c58526071422182f70be225fa17bc2fb05ee0d1c1a088b685f7148c28c88c485ef1bec32382950be224c214ac2f705f624720e0c8951102221443c88891132225c448829503820d1c2d7906e8927015c00d826b051e124c0f181df0426164c2d386a10d3a15e427584d58db61912249c20b00ad0a3e02b801b1436166411885a3051e1754132835b00b2081c12c405984fe095402c435b84b609741358267057b0a14050428f8036015c50d82b10b320164135820704ba0a1405082651776114c60042658b4608c41868210840f09545a940598462096412d860309260a14183876e80af006c50d81d100ae105c208820700b2166420c8e3b00bb09b402e420783a2006c02b84170826106471d826d001a096c132807f0a521ad41ad40598892178a02bc0590822015c10384490c09081e0e880571ea60164300894c80af074402c84110826153c00d8a1b0b32081c21784290b421654329828f057a0fdc16485010a4a14a47ac85b30dd2015c4a8428f83a23a0402c801b1bd2101c14742bd83a201642088207085e3a042d08429003616642eb8b41047e37a406a828f911602c453b8e3a840f006c2cc81d100b2104421084130a9e286c7a78bcf07be0f9c6f4800b048a1cb40f881f304ce2ba42eb85dd0b3e0c4c7ab80a110c6221c49189510ca2015c4a5846b09ca131a02cc207057a156c21081d1110e016400d86ef084e3d4c14785a517aa3d3a147c1d10036016410382bd0ab6221c37784271ea6108414786df10163d5430085f7107220bc3ea882507760efc30583df07ca25d47a7866107b5109e2cc845a857b0a3c0e88207110e1b7c02c801b1436105415e844d084e1adc12d825d04be09ac1338273014213547a986010bd617e43f38826884f081c20a855107ab221c37742db8b361d9a15ec207082a15442938887057a006a147c207110e016400d844f051e10542938551057b2a9412d82bd0ddd0a3e16d855b0dde18142cc902e840f0164103840d088a0f5414781d1088a0b6c7ac801b0ace109c2cc85e3934a2e0482a44278036286c2ca85b30a5a2a9420f805d84b2096c21f805c85b7167c302428f83a2103422283d51eb2159c213852d05b616cc2ca859f051e3d4a2d9c1d10c1a18547aa8f510d8e120c4b14427881a11141ea84268acf14cc2f1428f881a11141ea85670a660a3c300882c8acf1114213c01b154a109c12d43d58036286c30986bb0d8614cc1a7832d154a096420f86dd0b360172103c05903a2006c20a8527040e096c12f8aa508a2113422783d50c261af436288370bda1f04405882b1ea616943ea8b1f1e9d0f560e8801b04b609b471d826704d6097420a852714363d642e182db087218047a987c10b3e13542eb82450ba63d542ca80a10cba1b1c14483d512b622643a28e8089ab090c34885dc887324e44bc86a912ed0b6e00d81d105b5081e20a852700b2006c50d8207154a09641bb82bd083e01742cc89a3084f07447ac801b154a09641bb8a1b083e178c02e82db8b3616647aa87db1ea50af60e8801b0a4e2a9412c837709ea286c286841f1ea201742cd8f55052f120c5ae420783a2105429384510836113c71d85f304aa081c194832f0d6a062416d8297092d081e0e8844f0be60ddc12a841b1c76114420a85270bc60b6c24b82070662056c14bc74317ce17842f78900840f07441a4834d064e081c5f386011ea501660e8801b0ace016414b8377065a0de419582591e221e0415e840d0a4e17cc2278aa4857b015c4708973027e232a14bc0590ace074400d825b04ba0e0c15e8415052e111449e88e112e62a940a4853502d23c4215ec1d100b209741448e810036096c1368e3b0706097c2b3840d0a4e2a94228844f057a21fc0e8840d04b6015c2898f110f0217bc49988bf027a235a15ec2bd11b6022c4ab429783a2096c00d8415088a2a9429986bf1eb20a5c49d86a7126d0a5e35486ad12e101660e8801b00b2096c1358a1b04ce028412e8567051a020414b85ff0c023d4c21385350a66149c20a86bf014a015c0b480bb1e21109e00d82430b32074412d8567154a11342eb85dd0b26168418986951e9e079c41b8de90d7a0f9c02b8946852f074400d825b04da38ec12e827304be3d5c6a18d47000217ac15e882710561f9c39c87d50fe617e42fd806107760efc3728057084210e426a851f082a1c4c27a850d0fd23d4421383c308c501662b381d11eae006c14b85b30b02114420d844f1c7617cc12a80590b3616647aa8f530d362df22f9c5f30c9a24342fa89568c9b17c42f7890680b3074400d8a1b04b20164176802501420fb414081f11d02002c6f480b1112a226c2f7888c8b671054293801b14362a9412c873d03a2006c20a8527154a09647ab859b0b323d5420f8f53001a1a042d989a3162116ce34e8313062e07b214bc56703a23d5c00d84450c9a3d6444e8579083a14d429685331c76)) (q (ReplayFast.packedGroup 6 0x1af434e8ceb038e07240b381cb13c20ea41cd80bd142603dc5008b6705d502fe63f800918b2072c0e3865113c207244ea8c7f04f604ec041800d07520e8c34d83bd0f9e1f5c3958759004203ac14e833f03aa27c40398a0d0a4210f40bf8721017d1a560e581c713c20e6c3bc90b1034e152c50b86b70ec509ee00681cb0392275450d869501ce09ea34ac3a90746072c34a473d8b462b7a375ca1b0e0a3ed40e681c915fe077420b86df84be01f235ec1cb039227541d481c70746045405e869d94221a6e0738695858e27e2348c1cd038e09cc04280a7189519a62cb86890bb119460028c7f001a0024328801318b119463288a1b0752071c0e483ad0396182c3278a29147a092412985a30cd2080c0898a5301e21c140418a19193519a60e481c7145207340538a49011232a2328c3a9039a071c0e483ad0396315c08f801319d6044c3288a29147a092410180a70cd22922328c1cb038e315c08f8ceb0226004c1d481cd075a03843288aed1552092410180a7167619a60448ca28ca30ea41d182c68c9f3e9c7da83bd01ca076a326c373142d182e07180e117bd17ce0e381cb151e03c44f540bd8b0a15fc05e45e3839a072c5778a01002626a22dec1cd03920134028898c8b670fbc1f28c5c8b5f37f41f28df886bf0c3c1af42bf87de1a041de82bf0b79156627c84628a9305940c5c52b031514e61fd83d8824b109450e40c1860a137c09290d30181133e044836f035112ee18482a704060942255c3050d0506ce0d98379037212ec2a9847a892f13e4230448989d213841ed42e588be3f9c1de42bf8faa208214ac42f08210a4e2d487bd07ba138c205428f8b46175a104c5a7205d079e1728212838b129422f41c18eb21f5a04ac413089602362a7843480af08bc00585990b462d4c0f98c17004b08441be8307004d006e61c88388033015c15f827f050e006c046825b04da009450d835b05ba0344147860700320c2c2df82110b52101404a88ed052625d44a085b51be1025600d8057057e09fc1438025143602341ad825b04da0b7414780950c0237c204ac28f0036023412d826d0382015c15f8287026a02c404a41c18c02390a09ac6011d11025600d8057057e09fc1438025143602341ad825b04da0b7400c830b042216a414784050b7e034443e8897111216c43d4401980ae009409a82110b52169c04a860100ae0afc13f82870036023412d826d004a286c1ad82dd01a209cc14780011c863a246f88f6501620064212809b07be4094609409580ae0afc13f82870036023412d826d004a286c1ad82dd01a20a3c303828504e624ac44a82951b7636c46fa8ded0e8a02545b487410ca225e209ac057057e09fc143801b011a096c136802514360d6c16e80d1051e181c142820905c60b8418681350c020a540f3880b0dd6070209ac28f0036023412d826d00ae0afc13f8287004a286c1ad82dd0c0e034409a81c48383015c15f827f050e006c046825b04da009450d835b05ba0344147860704d6070216ec00b09120c4418582dd03e5124e136825a891300dc2448c268873102c1ed41c183820a546fb402580ae0afc142827f0036286c1168203004a02821a9c6011e390afe046825c838310e433480e98a521b6a04ac0b10e8a37c43008956811b0a3c02b801b1436023413f8285050e095404a80a1004a0d241a6834f0652080c07481ef005e166c068860706a6125c15f85490162101c0e08e42880f113481b841e86a737cc6fb875d1b61025602b801b045a025417d840701a20354006857b08a221a40f68b25057d0bee074830706a5025600d805705f608b404a800b006d025600d8057045a02540068c2d03da163c1afc30704210d061f38bce85ef10945e74189884a2f5204ac28f012904d617b8e88812b006c02b82fb045a0d040f7830706260b0c10885a90b4e101404a8df11c8600647444095826a06246f68df51be60f9404a41898032062209acdb11c7e391c09a8e448683015c00d822d0b1e166c5f082110c0e0c3417182e1038a0bdc0f380b10ab20a5217bc2f71df50bee116831106160b740f742f79be202c443b811f1da10a5644a864f11d9079e6fa8b7d1be50706300829283133a147468e8b026b0fac04ac6811285023600d8057012a08b412c826d073e0e9c1cb828f1436082c107830d02220c1c18582e305c2163c0f38607080a04d404684211436015c1058111051e1014169801b04b209b40e281c1031226fc0c682950c0225d447685b512810a567bb8efb1eca12a43d74293912a23b400b8940838b36c47118e151c86180408f88ac8383101400c8ded1be210645ea4019816221dc444801910f906267058dbb1d123a141f58419179d023614780ab0be61bc4375856f0abe1e6c0c5808d0efe382a09ac01b00ae0254116820f0b1e082c18381e704b20a3c1d3860705c609b41cb80d70ae6112c37885f2812b096402b801b143609ac13380a106ea082c50d801b04d6099c0508375065a0de4195837b092609b41478057045e078c0ef81e10b66164c2d380070c0e025409a89bf01ae112c1e741359d1220d474640958c0e015c1908a1b01420d7c04080d1011a02542b785730a7215c42aa854f0db6062420481c1026a02244888913120a240c487890d1212242c14a8341054203dc2554135919a236c46988d9099e) (q (ReplayFast.packedGroup 6 0x2241d481cd038e0e8c1d6839b052601140218c7116e20e244df850d192631f46418c91039a071c0e580a7015209cc2108853107220ec806900504363e2c63b82d301b6044a149c089039a071c0e58521008204841c489bf1ad6143c6898d0d0526029c06d8113015209cc6088114852734346898d1f0b0a15dc1d481cd03920e6c17984cd19ce0b641494389839a071c54b4293895226ac0258a54824332bc2878c9e811307240e6808900120482044c0891ad5051e363848b0576189a044c5ed071213d4286850f0112011465f85850aee16241cd86ef052632942d481471976185425e859507b619cc2e3840a828f071c0e480010dc21e940a38141146d0a4e1cd83a3075a07dc1468ba28113143c2f68389039a07243d983a9075a0e6c0e58c9f1a16315404482491a1a085c14682790336331c4f3811f19cd0226287850d1a4631541c48c9f0bda162400084f50b5202242068651180a0a4c12d85950b2e0c744098d1a8113066c67385a91a4607340e485850aee15fc1cd8079082200142108cc70dde047c0448d1f0c2a12f42ca84770ce618c424e4089839a071c0e580010dc21fbc4f28089130d19462d4840d00e630ca2f6c3890ca216140e681c90b12100c3d980490cde32bc6998c61008a0f9c68a808b0a2601e403b8d9b082e097c1dd863b05ea1f446a8821504421fe46c885eb0bda168c2ff86c70bae165c6ca466f871219442c281cd0392162420187b30092143433780451946312c65f83e7011601e403b841704be0eec31d82f50fa2329410a82210ff232cc2f585ed0b4617fc36385d70b2e32da337c50f0a1a16140e681c90b12100c0248d0b1a46135c62a808b00f201dc20b825f077618ec17a87d11a1a085411087f91a2e17ac2f685a30bfe1b1c2eb85971a3519466568d7f008a19362878d12871307340e487b3038e29341c48273050e097c326850d04f607340e480490b0a162403c8411052a00242108403011616cc32883e71a961e646984651874615fc36d8585075207240e5800118de315c6268c650fde31b43e082d1093a31a436382bb13fd19360e681c9009216142c4864d00f20a5400484031afe087c630464d839a071c13d463b842e0bd2290c3a907460eb41cd8b710a1e31ea26bc43d0a1e35fc1f38c60887b344c1f38c54871307340e381c900fa09ee20680a8843f0f9c04541a598a2085c675419b838e072c06d878a82ff0ea40e683ad0396002401b80390b06092a0bdc6150b2904865458076817f1b1c60d40bd890a32ba045c585039a071c0e4857f0396001463f800d0012022c4c68985132202fc07180e11366269c24e86330c7218ec30d89b913760c1426f83470a46048405e8167136e04fc0bf8c551a161df4305904704421a1a090c1cd038e26440e58985039226341d483a3075a0e6c08a89b501e633ac628860b042a088410b8ba717fe33ba05fc1cd038e022c4c881cb130a07244c68c7f0012003400283a907460eb41cd8c4d1882333405f817b017a04844d98cc30a3e1364089819b0712087c0d28cc70a96059413d89bc843f07340e38991039626140e4898d037a04ec32686eb0602087c19f812307231c8c16f43898f0a1e1c80f872303020e44091427b8cde223a0cdc3890716135c0c0417b839a071c4c881c9131a059c4db813f198d04861d48c7f07460e6c1d6800d199a0024626808b04f6085c667821f039a071c4c881cb130a048400280bf188207244c681bd017a26cc28f817b0dd60cfc0c087270726066c34a417b83920734045898d000a02fc05e89b30a3e0e6c0e389910396261407889a9027605ec3bc90b1087a25544de854b06e6069a21ec0050392071c63f81cd011626444c6813b198e05940048c4d07460ea400683ad0736333413d821f03962614090857f0336200c19786db137509ee0e681c71322072c4c280f113520e8c1d483ad073633344cd864d0492080c053899f011e325a05fc1cd038e26440e58985022a26d40798cc28117001463f800d001202fc045843d189a004c1d183a9075a0e6c66681c70392148413d81671582331c0a1864c8a43001463f800d001202fc045843d189a004c1d183a9075a0e6c66681c7039209ec0b3864d0276331a21ecc4d00260ea40e381c9075a072c5148a3d049210f4101811314a603c4661443d8392071c51481cd014e1484524427b98fe002405f8c4d0116004c1d183a9001a0eb41cd8ccd000a071c13d8a8f049219340e681c70ca210f434ac9bf192d10f60e681c7039201140438cc7157a10f40b24651839a071c0538a9b010a325a13dc3a307520eb41cd8ccd039a071c0e4864d010604ec64b8cc70152029c0b2865105ea097c13d4651839a072420b825500f9193650d81cd03921c1457f8fb5082e1b7c0ec408b98fe02fc0e581c913aa071c4f0808b027604f4504864d1436073412a807d082e2bfa326c1cb038e27840e680a713e614860448c96811702fc0458cc7000a07560e381c90a1e059a045c0050392071c63f80bf198e05940b381cb13c227542c281cd0afe1254508851f02f60754044808b13e6283c21ec25504f7103403e41d5838e072400280bf198e059c2898165039627842bb81cd0736325c05486950dde193205fc1cb038e19444f081c913aa31fc13d813b0106003400283a9074602fc6858ca302ce) (ReplayFast.packedGroup 6 0x183c360465b8d8a071c0e48a2f0bde08940e5865b0cc6198452b811901e21b0468342258aee0e6c35286ef04491e3e0e381c9156e04fc5344733838e07243c746ad838e07240e589d3027e277a354c1a102e2048a353c13d0a462b522f7c1c70392072c4f1813d13b1173637c830509be1ccc34242278b120eb42e69054844b15fc1d186a50db6071c0e480bb0d521a9c2c483ad0c122f242f88b490afe0e8c35286db0d521a9c2c483ad0c122f242f781cd135e0a842f886e1038e2ad40e48a65179a0d1c2a583730396282c37a81bd07361ab43c9828d03ee089c57e8203170e03c417c8224844f0a8400983010c02089a3c9c1cd135e16241d6860917920a840e48a65068e072c50581c7156a286c0de8081050e1d2430087a7200a3e2c6ab87c11abd1ab62bf83a30d4a1b6c35486a7177a07344d78589075a18245e482a1038e2ad40e48a65179a0d1c2a583730396282c37a8a1b0aee06f4356843501020a1c3a486c70f4e2f8c6ad474981e20be453d81a88d5b0eb41cd842f051a1b1c0e381cb1b4e32dc0c78cff098a0ba408c46a9838e072435686a90e911a9e0e381c90d4e1e3e57a8ab88f17036c002823b0b46084401e85d90616161a3c3c50d08d611cc296878589120b223c0c0e7077d1dfe1dc877d8f9e1f4c7ca8fd1078e040c230477b870a0a342d386f08ef30a9413842e587b20f741ef849f05c91bfe29586fe88731c2c21c41bf838606fc25280f88edf1dcc0a6475d87ca293a188c31109da04da3a2c287041d1d0e15780d68e570114001472183a2000a38dc42908291c2e1ed844707b91bae27384ed08e51b7e209844508291af61f7822110a216ec3fb878e8d6f0a2414080a0817315c42b980b8876f111430b83b70c2e2c343bd84788d23121423046518eaa1e4a2dec395065a221c42d429396b22c7482840898e161fb2042c26303b1020e0418085081a022427a8651052616f427a8089010a020c2108005038e072c7f9849f094a04546794293884207340e48ff3093e1294149807918fd0a4e1e08585038e16240e58005022a31dc004840318a20f9c14945bd810a020c2108089039a071c0e584f5008616f455980a704e626fc6638d0d090a3fcc230849f0fda04647c68b908b7b020c04280430842022427a85bd161e339a2dec083010a103421080890aee0e6c27a85130dde3fcc2c28459078215dc26483a9039a071c2c4839b0396129431889bf05d619dc2de8039006e174420045bd878216142c4840318a20f9c2de46518b1215dc0428083078210d2305c27310a5020e305808316ce0482305c085081a07240e68a8b00f9020e6b38d45010a103414a808902420eb41cd828d08b216141d481cd039215fc03e807904be00340048249092a020c64b8ccb189a085c544900b17d9020e0e681cb0106328c62b8279090a2b944fa80131341020e0e68083090a26744d0821704f2312a041c4850392072c0418217147e27b4328860a8107071c625869101062a7a328c1cb13da2b9400a869081270ea40e3839b0396044c5368114810b17b42088417012602240428651077e121466e403384e600ca328c7d50ca1021e01c800b0495021604484f5010a021a34ec5890b0a0124004840b18961a6e1f7808a810f11640008fd5017a325a042c085012616241d6905500022d6458e81cd038e18048288091010e266234ac1cd0396002401c42938b7a022a049c0930526022427a8d7719e6129c23187f30ca300042c642938526024c04484590b0a15dc0e3857f0396194408c8113098e03642d08ae10a291946049865105260e6c2bf83a90aee022422c8695038e072c27a8115093e118c3f58fa710b11a5606c851504c20bb2328c1cd038e02a4090464d8e3607f2318c4a3094a340a290c6090bb9024e20884170f82022427a8092852713d40448411082e024e14b8d72811f071c0e580d905d2044a042c1cd038e023c04980851325048663f8041195102260448121082209ee2c4857f083d048613d81210712022400084210526320c62384d787ce1d1a149c40d008609ec09083890b0a162420184d70b7909ee09083890bda103413d41218526010c02081208527022463880450a4109ee149827b0b3e1a5404483a907460eb41cd80010c62010c5b88c8d0a1a18543288c928c6309ec149859f0d2a02241d183ad00021934318850d0a1e18546918d1b0ca316542cc8b5904e2406c36386b08c6302242908041024207340e380a704e626fc2088421039600046a8858d0e9e403410a8b29078d09ee0448585075207340e38589075a072c3188521008204841c489bf0ca218c40448521008204841c4864d039a071c2c28589081209ea34ac293011216140e681c70b121f043188521008204841c486950812193413dc69b04f616f234dc69b0a1e345c1f58c548c9b19346bf45bd839a07242de89b1009629ba34dcc6107d6364234ac1cd038e0a4c3e08631011214840208121137e0e24337c585075216241d681cb0ca31944125800b080200e2318c089075207340e383ad039601140218c71071226fc6418c7d0bda108405382730c62194410a824b03fa002c3cf8039201a2a12328c585039a16240e58401007d18c60218c7d190632242c283a9038e07242c483ad188e0944204821d07d628f409d8a8e8bdb07340e380a88527)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c25d8afc8247064c22182a10c8e0e4c0ba8179044642ec0d0818f0245064e1508192832f0a8426f8305068e08140c9c199032e064c1c9822321761aa2102c3470a46110c15084df060a191c2b6819503221fc40d081710649030e0a080b70396282c0e48a65039a26bc0e38ab5044a16141d481bd074615fc14c80c306020be417e8afd170e2dcc1138363179202ec221854b040a1b7434f867512d619245d8852309ba2c52102c1cb1416072453281c7156a06f430d86330c5e2f044b5851f09b21c620a0c0b70b120eb437d813d8c122f22061c0b7053a0a6409e81cb1416072453281cd135e071c55a82250b0a0ea40de83a30afe0eb41c9905305be088c85d8205212219ec5d8827d15fa004c38f8bc102821b74351896b0b5a172c1148bc903a6110c2f080c3165a0124138427d816e0a7414c813d039a26bc112822704fa110c5e4429d838e2ad40e4837306d602ec1b18b868533072405b8a65038e2ad41d1857f067e0d1c5b9846712d509f60e58a0b039229940e689af038e2ad42c281bd0726414c85d9091040a2ec433a81411782147c26c80e30c8e064c0914205a176088c26e82c08283186c316896b0a461b4209ec1cd135e0a741508afd044e2f2205bc225039a071c0de81c90bde081409e8339132e02dc2b085690ac6136426984dd09be2b345678ac115a605040c080bb04fa0a641e8829d05422a4c19a8ad0853316140e3830105fa2a4c55686330ce909f62c283a9038e21d443686e70c921a7c30d862d06c906062bb839b0cc21bc20a0c1c703920d841b38ab106c602ea05bc1c7040a04f40e68997067217bc1d481bd03920e8c0a08a9300260a74180818101761e4c56886fb088609f41b08ab106c62b4c2d8829921aa030c070874b155a411c33d8687016e186c3e2429986020a7400981c703920e8c1d6804900aa05c4510812704e21da40e9870f016d09f6180829d00260e4c19b8223053106062f78301039a071c09e8997053a004c19c81bd0b120eb437a8367066e0e4c0b882230186110c0c04141838e081409e81cd132e17bc11281bd03920e8c2bf827d02820e2c17c830505fa2ac45698aad044e2b442218363017611043248665159e1514373887310121a9c233c62f0db911060e381c9027a0d8c05d81cd132e110c19c8585037a119c59086a715aa1afc30d8dab0da221ac372880886c715dc1cd86630de10506102813d038e07240a0836306c20d9c5508ab1017610ee21d83918aee0e6c1c8443b840615dc1d483a30afe0eb41cd86db0dba187412586f10cda202a1c8c6f10d9a1bba0a0c205027a07340e389970b120eb40a082a1030318245684141840a04f413e81cd038e265c19c85ef044a16140de83d105be0e4c436872304460b045608181155a050456986750c3618bc35383658da22b520a0c205027a071c0c08aad0bde07344cb81bd04fa0ce416f87230726088c1608ac1066a2b4439383d110da050450d83a30afe0d9436e863907222b320c0c1bd040a04f413e833905be1c8c2f780e10302049a1c8c0e308762bfa1b2c205067204f411281c703921a9c56a86d10c3e178430d8aad0f1a288219ac589075a173c82a42c1802a1104093829982e2030a13ec1c70df61be4568822715a506060e38205027a07344cb85ef074616242bf83ad002a2b040c086fb0dee2b442be8ad4830308140e3813d143617bc0e689970282000c3eb801501c20ce40de81c907261c9c21d8a75077216242bf851f21820602102c5ef075207340e381bd03920e8c2bf83ad145e263c1b2829915061b7430d82050c5e18b45258a79066a0bf407284d918820cdc520822714fe0a8416f87230f62049c1608011002a074c13e8a72866f004c14e8391024d08162bf83a303920a6454186db0dba183c0e38a2f06ca17bc2c483ad1502196c82a8a7f0f5e1bb419b8335148a292c31b8595040a29042d88d6e840b0ea41d681df0496081412e46ed839207344c782a109be0c1437c861b0aee06f41cd83d110ae1bb23d7c1c905322a0c2bf83a30f53211436d46858c1e1b0a32dc57f07461b6c36e860f0d8618762bb839b0f821bc214cc1c7039228bc1b281cd131e17bc2c4833b0cb62a0430e85ad0532137c18286f703920ea40de83a307a2215c343861b0c3e0b2c525461d860a137c34286f7039207344c781bd0b120eb482a8a7f05420f441c9822321761b1430e86be8d9b184c360461d83920eb42c4905514fe21b442b81cd131e110c26f83050dee071c5178225143606f436686d10ada187430f819703261e9c0d081230eb23ee2366c4df0aee0e6c36686ed8956192437846858392071c2bb8589075a0e6c34286ed01761ebc2d690550f511ebe0e381c9145e152c37b81cd131e06f43c98a7f0542110c1e8864710ae1b3434347938b120eb430446858dee07240e6898f037a162432487930b5a1a1442b83d105330a641508a4516ca29fa3c9c225039216241d687ae8cb71b140e485ef044a16241d6865b0d7e1e4c3d7d0551b461ea63008a7e8f2708940e481cd131e071c3c98a7f0bbe178453a8a450f3231bc00a801314e617445204799839a16242bf81cb0f32174458080368f3307341d183ad039600fc01c824517291e4e0e481cd131e072c11385cb148200fc0098c6e8cb71b142c2857707520e6c32d86ed0d3e) (ReplayFast.packedGroup 6 0x1f61a5807c8afb0e14377456d85561772294c5290dad15ae1f38dc08ad3112c21a45638b1e097412c820f042608e443181b08ac3171442f4551967e0ef22a5cfb51f4e1f1c0ed83bd0b6a18922a2c7d50fe60cd61df833508c1150615d8e588a7f3e9c102438d9f4e0e341df453b80320d9e2c687d506ce3f8229cc1cf0f4e3f9410b8a8908821d3a298c5910676143420a86df0ab610d2291c70100f50f461e883da8a3f128c40a45198a02104a28bc3f709660f6a26fc79503b513762c687d51faa0d9e27a836689b31494296841289a732dc2458c96867f0cfc1828e98867f120c19f44cf901a117225dcfb70b1a3f4480684ab87961084605449b97a20ef224cc7cf04be3e3412c827303f9119e10b8a89088707f4220c25f0e2d10f60e783368877108411543b78a1a11ac1db841487d3149416443d1893e20521d5c3fb07b50e4e26283da8723126c2bc8498871b0aec7da87c70f9217945b6438b865e1b0a1b9c1cf1f6e1e9c55d88011fca189c2f281dc86df3a2c2458e5886cf2cd420943658efa0ef21b1c26f0d550d8620e82c8868f145405b43438f56105219fc48b1cb90cee286846b083a2c9a19cc411082a105c27a8b5c866f3f5455d833589ea105c209432589160aec7db87a715761d547f28417064303b43e4816f07d10c1624184851cc10bf6252848305f90c0625282fd88be1fb43f58f951f4e0efc05a83ca85bf105420884f5082e0a5a0e1c1c30e9100be136802e834314b40d042dd845e0b72162c1cf1f6d0b060e78714857b0a145dc429d8e861bf2088c11106410a6613f8b80849f002456d41238b3e048a126c24f074e0932148c0db128909f62cf83aa8457168429c42298b520f6a02bcb7900ad089e27286e2844b0c642c342238a66170a037c53100dd08161f783bc837b0844109822d04560af20d4c3150265068624a81998b02107a0cbc3590a5e1b6a0cac5a90b29064e2cd82c503dd06462128279168905e625483c882ef2c743ce41758b4e0ba41094173874e0e8416341498aa21bba0a2cfb90ea61c120a1c5a70b29050636086bf0c261d0209fc615097a11ea09ec5850b1210f4045c4030115048e2cb86890ba9030e3f385f8816f071c0e48169016e343a060c601161102de0e381c9016e03040a481450f2628c40e589cf0aee0e6c091813d01861bc433587c10cda04645168a2501ea180467d40c3827a186c09180c3039202dc0608149039a071c0a289890f2628c422182a10df6072c4e78225143606f41d1857f0176216c1b386db146a180428c833b0da2368c435886d0b46168440483d11ac6363426984dd06020be4148413d8246164c06181c9016e03040a481cd038e05144c487931462110c15086fb0396273c112858507520e8c2bf86dd027a28d436080bb0a320cec1b38601027e368c26f859f0d3e28ca091c0c3039202dc0608149039a071c0a289890f2628c422182a10df6072c4e782250b0a0ea41d1857f02461b7451a8519067604f405d86bf06ce18046d1813f09a6137426f8a2d145228cc34f85c70cba165209fc1c7039607244e78585037a1c4c323903d05f20c143738a2514661924590413d8afe0e8c36e83908247030c0e480b7018205240e681c7028a26243c98a3108860a8437d81cb139e08940de861b024628d428c833b0da221ac40484d909a6137c5158a2d146618cc0c08a2301760bf42b541238afe0e8c36d80c3039202dc0608149038e05143c98a3110b607240e3857f07461b6c30781cd1312110c0e589cf0aee06f41cd86f10c921654314862b145628cc28b86010b99030e05b80c1029207240e381450396273c2bb83a30afe0e6c29d853f145a02ec37886ef0cce19ac2ca86c10dba18d431b8a2b1446039466940c1816e071c0e480c1144e050c50d8fa28183030c2bf83a30f5207340e480b7027e262c3c98a6708860a840e380c301761bd406085410d5a08940de87330d7e14642f085df0c02290c52f8da302461e3c18284df0c8e202436788550d0d048e0e681c913161e646378015002629742e88a3a8187072405b813f0b120eb4061860914cd030e05b813f0392050452380c1039a262c2a086ad0aee0e8c2bf839b0de21bbc09186490c261e3c26f813d0a3229ac36e861b018612ac335866d1096298c52890b101ee133a0a0c0c1016e150409f86ad0aee07241d1857f075a0e6c37886ef0c92184c091878f09be04f428c8a6b0dba186c06184ab0cd61dec336884b14c6020452890b101ee06a209ec0b70d5a137c18281cd039204fc4c584430df615040de83a30afe202442a86830c361b7436041238aee0e6c37881cd039204fc4c5844305421bec2a086ad0752071c0de83a30afe0eb40e583630302294408c8a6301e20be42698601174e1a2436e8cff16b61cca061c1c9074615fc28c851714d6298431486dc818307340e480b7027e262c35681c7071a0dcc0ca819106de0dac05d8a4714a21e4c1b18a670f1e110c0608013087628ea05bc0b70b120eb409e81cb016e282c0618bcb09be0c140a081c914ca07344d781c7156a0ea40de83a30afe0eb41508443032e25ac36d86dd0c1e05d4091833f068605cc0bb8b73165a435431b801100262bf40ef87bf2056094a0bac1cb141607344d781c7156a07241b9819503220dbc1b580bb01822d1c5c3861d0022)) (q (ReplayFast.packedGroup 6 0x13d47ea48139d3a0364755480b894a0f0426b82f7097600645f78ec08977105c25d8485157512ee25d87dd0fff00643f6c0451f451f7674f80d91d5d12ee252801909751f6e1f2848506c91f161718212813b1cfc3ad809c85f303bc81a412781f203f417c81268f53000c3bdc7e30fea12aa373c0451fdd1aae3558f06813b027442780fc85ef165c1e084d705ee1ea41f28f3e85ef105c17b842507ca00642c683371f46403424280450dda2d5406c8eb28d2b10941e344d780e21e7426b86e70b2e1a5420a87a907be057c3bd47a9882e1e4600c908082bf03147d7824f0152057c1c1855301fe06da34ac597082e108434a8bcf0ef700641f383e50f891a562cb8421082e1a545e7471f96ce055234ac43108420f7c34a836100560f945aa87911da105562c7828714321d140aa819c8dcf135c03884170032071438f841509ea1b9c84083c314fa0b1238fc41708421b9e1a08df309062aea2a8c3bb0f9e3e347aa863b042e110a26bc071082e1e7400c84d70b2e154484083e707ca3792355c0d91dd1154620b8019018a154420a85ed0152057c2a9877d06c21ffc01545518b2e15442108417179d1546218842100320f7c1f2869506c200ac2c6877b1dd9135e03884170032071426b83e707761f3c7ca83c706e2108419c44d79bce120c1b38dc480e31e742a886e7003b165c208842100e21ea426b80db0d3e02bc05186ab07ce0072355c411084237c42d7c3e50fb5135e20884210032135c20884210b5e37f42c783c70d561f7410a8219163a1c7c6f540718b2e104421080190f52135c03847e99e7e087479a4071803201c46f2471f90364142373c1c50e3d00762c783c70fb21ca47da801f003a1b9c10a8221041e3b2408f8ef48e3f1fb43f4871e90070f9c3ed47f18032163238fcdf30e3e37223f6cde10fd30f9c20884210fb70f1c3e1cf950e8300647e545518e821e7420885970842104c00c87a90aa21f0a3e3c28704b11546208842109ae104c27a87c507ca154424284110b1e1a7c0518ac3042a08641078dc68f8b0cdc2428dce8f8713d400c84d71faa12146e247a9818a1a7a3a0c1c50e811b9e002821715121b9c00f4741882613d420884210f5200647f483370b1a121480687411ba11efe24287b189063b4a3d4c01906e23f523cec1591d0918ce01c82f5806e0f7c10a82f4876718cc2f5415986de1ea43ce806b800a104c208869f089603541d983a102b201aa3d7c2e904211eae3e784151f2a2eda3d4c1c50f3a1e4a3d1c41508422f523cec41700322f1c3ccc5971d111e4e20884130a9e15a434f478f86c6145234fc0050f1a0d5e03d807906ae1a7a3bdd00d0dd90716002877b01ba03641b780c50f1a105c2ce8771023a072c0af8415084210c41b083ff007608540e2878f1e8e3b643998f828f1f3cec7b383f10dca19c20e2c1c51e7a3dbc3998ece838b07143c74791890a02220e2c1c51da620a42528efc838b1e4424183bf0fa63f440e28e9e8f230aec24386508f1f0dc43c780891d391e3e41484a51dd1057e206815f01511e36002841302b201e23bdc36f0dd71644062870f0ef6167406f877103961df420a84310dd60d823bec40d0df9148e29184348ef70314387859d0ee2072c07f812b015210c41b04771800a30c2387c0c5000a104c38787028ed30b0426f465181d6194460a474b8ea63ed47d38b3506411d261f38c028353031400281a88e830f9c1e341a9849e06a401d47338576122c07581c183820efa33dc67b006d1c9e3e187d08e470884355471f839e0014192471987ce126a0bbc5fb02ee3062387c52b00f117f61f38217023e17f401a47018f461b0237ec0c50dae154c05446fb89f23f5237bc2ff049d1bd62428221023e0fbc10285fd8bfa0082377c221063d1bb625283ca8dcf097c057807a8643001415d83208dcb120c2428edc8113129404481c48d872d9c36146e38842126a2fbc3bf0f9e1f443f387f90bee2c6c2f346d7818a3ebc368c0a9070606da1e2c4a507ca1ab41e287d9082e2c0a366c48506711b0e14385628d5718041f28ae3107e208421087d50d561042356c4a507911aae20b8b1e8d53089401e469fa0ce01d434f46a7890a0c02035d06700d61a7e29584128cf704bc09984f1007519d627084948ccf01dc03d853520cd198e134825a8cc3028482c8585099115b6115823b041e0844113856c8cbb0f7c24f82288cb712fc1ed465786c20b2421484108c931054208854d0a4e1452323c42d06c118e603b885d00fd18de0e481cd00ed15ae1f2856a8c4f200431346358032203a2a5c54b101d15ee2bd843486a30d440c146338ff21e42317c3e517c9176e2ed83c68b87301c1df436f86de170a316c7e307910f16209841109ea10842318fdd078908d61cc83a7046a2fd21fec0090476033c1fe803a8c570dd4050436188360d8230fc42d096e02e2291c41b0822112c29145e58b22163c2f2461d869a419a2f7cfe504e620f40ed45e5895a122423b42bf84420afa2f0c4150dbe1dc22efc2e10cae08422e7c0a105c6172a2e6c56f0ae212722e5c2370421171e5b78aa701e627da2e2c5c5155603c44fe45c38b8639da2e2c0f701ea27722e1c54106e63a2a098c13113f516c61c181ba8adb0f342b685b08b6b0aa406a45b1879a2ba42ee45418a823a2a2c3c40d08e5) (q (ReplayFast.packedGroup 6 0x1b2600e84a11c811a0e71780dd1c810ae60e786c905721a0a181c41904c6018215cc1cf09420ae47b780dd1e3e3b4c02181710832098c5ce42b9839e128400e85971eda037420c826305723c740218b9e8573165c0e780051d660c0c021841904c61e547d48aff03b21cdc1ef83e705711a0e00e86e30d06165c72246e3839e1b260bf858c8d070074721456980323e8a2b1c0411cd5154602187a8894312842cc85970aa2158c34185688d873a2c38f8f54828b010c0e782bb02891a0e24280190d3e121435580710bd73bf406c8f1e8ad3006476984831d3e106406c85691fdd158e35387b10601154600e84d11c2a38dc0388e44894315442b185eb090a1284341404b8342107c226845114e2012c4d9468380321a0a19ec33d1d111a7e20c8ff08d073bec20c80d91fde010c78e45eb9da200642f5463b8086000a2f5ce9f10160364001856980863aba2b1c6a7078b0f147684551803a38542428e4309430f94250454384c61f2219ec71f1ea506160c2834d067914c613982928a57166c2c8851315b20cbc209826b0e01148e0208fa28a373aec38f8e5686e312141b844d1890a120c70e44a18dc61b3224ccfef0006105c3fa8b4f0825110612c81e3041d0f8e20c8b1e8607386c17dc0430e290ae610a87311b9d07e61318bae838b1b1c5f541878dfa10520bfc3e5201a1f543c94159882a09cc2108724828f096404bc43f0a561874017407782fe01140c784211f523e8420a877304be13d412d831d02a1007603b801d012e09b429580dd0926187412c843f005e049613682590a560374249861d0f660aa421f8599000a1c7c06280a3082a1434198839f06a2035612881ec812f01dc00e859d0882105c06e801901b60f0409280970f3a071438f80d50916425206acebd1b923b0c1f38035042e126431d409781ba036c2208417024a00641e080810a62025c24583bf1fde1f4c02288011e46051c7834097803201246698eaf1d3e025c06a8ec2824b00641e08f411ae63c7c77e80d51eaa067c0e28df307ce154207ec2790e4903561e086c30ac605641398186812f006475e8cd51d5e3a7c0228be9031e209c3848fa90f2a1e7c1ef83e307ce0f8439f875b0ee6372404b827304b2097412f831d03ba07641a28151057207e428d80fc80ff180410e88230b7501de181826d000a035429584930c3a01fc20b87b304b2007403b8125087e006401780c520fe1282017c7b3055209b4002828d0c7200bc17d8351059504962cc8f8507ca124c13680050c3a1ecc03f841707761f3c7ca87f7024a2b8c74c871f018a3d7c10e8dfe81ab0014181826d092618dc12c843f02c60c9c0ab84150dbe1ecc05182a901aa0a3417d80a086070c0c03b8f3c89430efc01a848b1b990dce7f787110f2a105c3aa83208607007403b8f6f1d9e033e245807185760dca035cbf904b1011e2898414803b166c00e8441082e033c00c8bc70b36165c79f401d819e00742cb859b00ee3d2c1f28019078220a40388417178d00762cb859b00ee3d2c30080190c3601241e0813901b23bac0238417003a01aa023c3e5163e2bfc3e78f950fee04940bc83c90b6e16ec02384d10606212c34144418782104c20880710d3e1414040856882ff011422040cf819e03742cd8077078205fc2098411003a141427e852282ff05fc20b8423963e057e7d38634819f166c1e080cf010201c420b871f02fe00642cb8077163e1f5421184a102be1e8a250c7470e4637aa211cb1f0fa21fe43e78f950faa0f9403b8049027203645ea8aff0e8e0f2421080471a9e354c77984a10a86105430084230bce144c38986c91ec1033e0bf859b0782033c0ac418996ee17aa067c01907ca209c03b8f1b078201ac20b818880d7104c208806b0f1a142c06784348bfb16442c7868b0ce50bd620e80db0b221df420a84310ded05fe41c882f0b360f0417a80810e3e01c40bf85fc8f1f2f640ed45fd8b360f040408071082e1c7c06d85971be23bec76885fd1ea505fe06d877d082a10c420e859b0b2205fc37bc361091e11cc27386f685eb20bc17a44419f42110439242f58b360f040ac859700321fb478e415f881a106c20e8417018a057c05484010aa61e3c17a483980ee20d62cb8f6c85eb031400280df0cce00ac095825f05e9148e0028522905f165c03b882d81ba3db2414c8271e15025e00281fd012e1ace10a86b2904f01143958aff0fc6204e20b80b3078d202e1f287e30fae1e4e1e380b5163d1e0e24784728eff11ac28684170f4514ae002841d082614ac03f474784321e543cf86e783b214ee2208c18813b108404e44d7818a00da17ec4850a7501de03b82f7890a0b7e00c84dc80ef0bf42088417082a135c17b859b0b320b7c1f2877f07ca166c0028e61003216345618baf0faa085412f803503da37443c180c500ed0b7e16f8ee285fb006417e83e508421d1a17ec4d705fa0bdc2cd85991dc63a9466e8e5f090610c42c68fd50faa13d4209841706c20ee401a83df0056373a1b2c3e509060d9226bc4d700321b9a3bfc4830efd1b9e2c6900d0249135e17b85991da10bf61e282fc897703bc06f42fd85ee166c2cc82fd1dc50dc62418ee285ef0f0426b80810f26105c1e084d7003212ec17b848510523fbc25280450d550bde1e084d705ee006425d880b06e2105c37388129037) (ReplayFast.packedGroup 6 0x85c08f865085eb122c0e7801d028a3fbc38a87051c7e105c3ca8753064105de0358297019e1df209ac48b0576073c2a540eb9e3203747b140e7823e03aa035c353039e1b0c07382f5063e1d1c38a8043039e1d1c38a8891043216b42c788770f6e108409a806b02ed0c7e43b87991d150bd607386c303ee22841a98139039e074c00e8f6711323b346b388ad1d0a1cbc38a8219008638fc17a8ded07de0c7a17ac2f50e1d039e3618353039e011438a874701cd1b0e36187570e62073c2c787b510ee32a442b47318eae0d4c0e780771d86334c398475786a600747a78ecd0e3e01dc74246c386a61b0c073c75700ef01140e780771112039c0a648ad9ece165c7b248ab85920e9424884728ddf0fbc37748a986a20d7c16343af8422083c16983ae8fa3001412c84db0fa209c41d382ad055e19ea452c01d1d8a1c7c72d48a18fa60d4a44fcf9b17d920fe0e787ec8e6320fc3dd4353852e227c4508731003a3c642c783529143037414b801d11423d8c451c8771d0d228644f82970e62086461447878b1e0f743858591085a1e1a44fc89f1142037478848a1852e3d4244fc89f052e16b4398489f9142228c45481cf113e343c45248a9803a3c62451c8a1113e03740e782970b1e228c6b588a790be1eda452c7bb10bf108442f48a381ba00747b148a1852e1eaa40dc1cf1035227e0e78fa2913b0064001489b8a26104a2e7c27f0b9d1b9e10c86e690630ca4418438b90c2144c1c54899803a3d3c7b38f3b0b2e1d1c7b2489784c622522e7c2850b9d225602186e3883205c437183be9123001463f8a8b0c6d0a5e00c829686cf10640208fee852f0a5c1b3888f90b216321b3c367052d22363008e9291171c9c1df4889808a063c3888fef0eea105c209841109ea10840a880330e49221e0e881cf1e6d0d9e242801906ce00747b3859b110b10f479d48778b1e21aa14bc45901de0a5c43b86c910fd220e2108279003521fe757858f10fe22064358e5890ff166c66985991da200642c780810f6e00bc13ac42104ea38523dac58f1a8a1ed4740435390d616b41a98d0f1cde1edc13c842102ed21f632385090a02195a43dc4171fa221e650f84128037006c82843b584321d3c035c7a704e63f94035429790ee0a5c2d6859d1d7a334c2c787b7084200641da8fa30432217c761481b800621ca2b6c56d07550a5e00c8297082e1d5c241881b08250a5e43b88790b3a163c00c875719a61edc21784831cb22044439849f00060f6c020829707ee385427a864690f3165c7684877803a3b321d7c273075d21263f9884890eb203c40a8fa7166d09d620c827490e7163c42d4647882a191c209486d8962055e1fc83da805f09b4249843f04b2055c017434387120d0a435c42f07121eda42fc2750526105c13984130106044242ec83f0f6d216e3fa87d70b712166242858f0f5b1f543f985b9967a0ef21e8c4a710290ed62c78ac303b60f7c1e841db88fa203c41287ad1f6a180456185b903b60ed433f82b70bce1b1432048578f6e213e088884b884214c20fcc41903f121162c78d3b0f6e10bc73f883f88422ccc088482d8b1e20b241ec67910770e043b146bd8c021af241ccce1082a104c20b8647105e387241ac3f709620f6a417c263103920b626c87848f6b0a5421787b49053163c26c848909290d0e14a842f0f7a0d0c15145fd896217f2413cf3d01b63ba2411cefd01b63dba3fbcefb01b63db23e9c13909751a8e18686a28fa303147d780a704ba15741bc81b68f5720b478e47a99e3e03747b742b98572037406d8ee68f473b3c06d8e9e8f273bec06c8f1c8efb3b3c06e8eae8eaf3b442cb8ed28e631acc06e8f1f0b2e3c72361c33d0b2e1b0a37bc591164d1b2609c80de89433b1c06e8eac85f304e417c42b18562181a24dc49b0b32166c781449b9dda165c77741c5893616640e2449b9e1a165c78741c58b363cba0e0c15109ea11ca028c41903823ee2025cbb71f5d00762b4804b00a2007425080431c6e38542cc859b1c8639141f2848b0936108420a841109fa14342348529083e071472444a180960374028801d1e0e3abc2cc859b1e3a3c7c1f2848b0936108420a841109fa14342348529083e3c8c0e2c44d0389012e3ab84a10f261664398801d0d92010c767848b0dee3cb40c283e50936108420a84110a4e012a37bc6c909421e4c3ab841900021664398852b1eda3dcc37b80be8da311441a2c6d1015505660e88fa2829b063c38883450eea0c740a6825d09ea05623abc7a30d9204e4398861b0942007420c8757072206147678171091623023abc7930b321cc4250877d0ead1e8e39884a1003a1a0c767848b08321e7600c8fee8f2701442508f3c8f1b3ce438f8e7a8efb000c40547579dc2122c7f74755808a38c2398c05109421c8e7b7859b1e791bf6390880a8def0f9412f805304b62c7c0b187aa8dc72b2c03046b3906a3dba15ccef901b23c6a0bfce4101b6388a076c17f0e8d017e2ae81b680a3073c15c86e301da037402f87570faa1c5402180511d5d017e3ca86fd00861bdc0e787051f4e3ea439b80050832098c57f803500be07641ef86b31b911bf63ca80ed01ba150c75740ed89421bf43ca80ec8dfb073c3ab87d50e2a3b3c028c2bb00a11bde245814481db150c7674051891603b402883be8dc7007415c80cf1c29)))) (q (q (ReplayFast.packedGroup 6 0x38f21a9c001101e3e9c19e87ed195e01745988e0e867b00042178389052a043420a805d082e149c1dd841f07be15cc2c084cb07ad04362178389052a105402e8527083e113422883d7021a2a5a19bc2e50b4a16a42c980770b5a000479c860103a22f743f6880f0ff239ec7d3842f052a105c1dd83bf0bce0f7c23e848b0d8a0f5c7a683218c8a18f418986b8863f35ac42b42e580ee0706435801903810aae3958e82828b07443f6406b80d605d40a285750aba2ed20bbc4d908e50276237859480ef006406d80dd0002180440787a716b23e9c8028b1d024a164c2d485a5013a0a5c0bb80771e423c440a8814784f22a1a03bc0db0c0200645ac8b1d02ee0bc406e8077028d05de77f8ef11e02399437082790bf101de00c87a70e5605dc03b8e80852f10bc14a8415082e11b41dd83df07ad01de00c87a7200a18042d682d9150e09cc00d807704ba136c370833106f62eaa0bbc0191aee3e8c021805d1c8d051e00c87a7200a036c06e85ad1e863ba479a872b05b22a1c0ff8e7704e61fa43e88de0824b00644078fa700021654237847107b6104c1ef8bf281d7105c14a40779af63c8c00d805d030a01dc724409d88d6105c286841508420f4c239847d0bed01de0b88a588037181c13382ab04b1000600e801b1d9a007400d80011dee036c7b18485110a007400d80011dee036c7b1859b05fa3d9a017cf470b323e0200dc00100361f74000801b0f4600bc0e780771da2165c3df833680ef006c01781cf19a601dc022829701d63b0a014c25f15b1006e00080290572121422c802f03a6163c04e87930b2e00c41c885eb05760e343f5801b10b2117c7f28843093e1f245b683db04be158204ec147005300a4022802f03a6027443b8e890b2e0dba04ec09d01b600a40228125114500a61728028828b15d403580a502e900a604e80db005e00a4359848b057601440a24029805202720a2c1451c8100a606d8d6b005e073c43b8e87052e3d443dd802902ed0b96242881b005d0a5e0e78219113d051624581cf028909d60b88302813b000401781cf10ee1fb4732402f813a00bc43f8ebc813b00bc75e859b0b32163c09c8ed10032334c03b8081013a09d43db41c588b21b22017c001003200bc44782b8805f00bc00c888e805f00bc06d801910ee07063f68e8682ef10846b588771d0e4144139827902223d42017c001005e1aac0a385991df5051e0008125057100be0008139005e40d441385990fed00be01781258b5a12142c782e50852181422c88290c02257c447402f800204942458001005e3be2092c8270b363bf208cc3850ec503f617085ca81d7163c42b406b85d213140358392813b09b40a3849280d70844166811880371214439400180020a5c077801d01d604e406f801b03a2007414b800101d601ac766859b1ece122c34f8e3f11120494742406b800200740358f3a8003006c04e800101ba01ac783806b013a00642c78d2b0f6e21dc21080fd1ced027600d8001013a03742cc858f1d5e3b4403b8cd3008a063c44187b6813b166c00c82970b1e02746b987a910ee1edc18f8e8a813b122c000802f8032163c4078fa7013a0efa000c2971d9e01ac14b8f3d0b360a5c3e98f6f091600040e880ef10ee05441b38683005e037a0aac2d91da9054674380dd1cdd05361f78afe813b0ef420b83df082611b41ed401b803602743da801d1e9d027604e801b029a166c000801901ba054424588891e21054600c80dd0fda3c5a0a6c01b00320a5c3f684a0813b006c000801901ba01ac00e85910b1e3cdc7828ebb1a4e21dc3db8e75084210b42148889008a063c392882d1f521c240a682730ee61d6c071825d01f20c7424f81c0803700040aa83210b32006c19e8019013a212c0bb409d8b1e110204bc0190a61006e2cd8019052e163c04081510036122c1b38097008a063c39587090fae027204bc0dd0d06343c088826d012e124a00dc59901ba3abc7688cd30035054600c806b038a163c022818f0e120ebc0f180450e221dd40c7810384b6096418e827302a2040c39241c58b36006406e81c51a36213c0bb401b82ee011400d432182aa0004035832106a61c7c73b435386a6122c00c80dd00d62224783435380d60d4c1b980190b1e1c7c65188571cf90dce0358353003203742c78569008a3c3468588a686a7006406e806b0b5a165c42281c486430554000801901ba01ac2c78ccb1d56217428d41558002006414b801d0642166c1a980eb1ece359c245815511123a121a9c0010032037400e88a50fda3ac2190c01901ba01ac00e8d311e1205543f68e78813b0ef41ef83db07b2127c04e41778b32163c1ee83d908221eec271844d16f2102a000c56902ee01ac14b80011e72166c43b8e830082011471e802f1e2900062b4817700d60a5c38f80010b1e1c8c190878d195e16643db885f1d2d0c8630d871f0082011479e8f1b005e390200dc111031e1084139801a82ef0a5c00e81771eb50bd62458ed882ef0a5c00e806b1e8e166c6bf81551d2215a402280411e4a00bc72541458e2a0dca03bc8771cb101ae03b814500d6186c0e9887706dd01de17a81cf02ee051403b858f19a61edc18fc42101f90bd60e78177028a01dc2c78cd310ba3b0a0a2c177027201ac30d81d3003a0fc4766848b028a0bd471f80451d0a1c7c3758f4f1bda) (ReplayFast.packedGroup 6 0xdcc27c8019158a0ed400c800119a63af42c682fb00ba38521dac4f900322b1427c8ec31fd23edc7e587a71da63f447c68fe50ab2128c3738ed50f823b42012c5a300490ece71f805d1e750dce1b983af80063b320a1c60d02850e2e50c874510c621c21b9c48500321bea1a3c48509310cf62518558864b0e2c3cd42e58dc21aba155c32704b50a5e2a284de83130b947544131890a10bc14a8415082e13d44068690802303bc008811f0261049624185b88207169419e40eb873615fc1d18331068d01ae2d280d900d502ee1d981d88007000c0e781890206168405d80eb0f4e16343f68fe5200a1f5437382971d1103ae05d81030b52062400181cf101e1e9c7d3872b052e3a0205dc1030b4216940c481390176000c0e787a708de401407580ef0e5604947d1804305563e1c74b8e4f05b210bc0ff8187042e37f2155c1250006076e0e783b4826b40147f286e6824b03ac07781030006073c2c687d5017611bc3d385a10b52062409c8f5d055607e421782951c7a061c20b814f1bd503ae00181cf0176040c23785a10b5206247b681351ea2208c3f6821903b63a1c0758aba820704940c48003039e040c3d3886b0e563a1a12bcbf904ad0c1624283348313000c0e7818908b2037415c83050b5216943d3858d1e2240143ea8297028d0c1609281898006073c0c483050b5216942d08f510f4e401415c8f7116261eaa182c189057202ec00181cf00020014435859502a20c147a882791f461e9c02090050d062a1c1928f6f0c1a3dc2182c1890006073c15c80ef06e6037c4358d6b1ee21edc088842110c210b413982850fde06ec1828f7286e7062405d800303a6000481785950c1a3dcc4548f6f07221b1c15d848b16fe0dbe294851a860b0cbc28985370281062605d8003039e11ba086c00509ad040e29880bb8006073c05d80dd1d5e16343f687d506dd02ee00181cf031202ec0818ec70f4e1fb48028e5d085e21ac20885a1082e3b8429d8bae8207062405d8003039e3b0c26e87ed0f7e0434236888081770624001834301761e8c72e85a9039e01140c78fa90e121c141d787731f6a08540ec825f020502ee0c48001032a16a409c8003039e172c76a8b5909ba2c743df860f06e63b5c21684f9060a1b8437487a50afe07240e3831d0a2a02ea2e5c001032a000c0e7860d0f7e13720c4c003039e3b3c3ee81891d86172c2c985a50b423b5416284a705b21e9c7e88847181e401476b81ff100a08641978f1c8b971f7400181cf000216544358e5904f213743d38483200a2a1c76a860d1da506263ee80ef1d9e000c0e780010b5216540c48ed5094e0f442c68b5909061f543f98b1d08c613d420a86df08261084216841707760f7c1ed84cb0af216142728111060a09cc5dd88611dae0a4c2e9860f0d963cba0c4c003039e07dc76781890906137228dc56708250c163dd81110842182a172c0d91d71062600085a50b2a183400181cf1d9613742d280010b2a183400181cf10d60c140028eb519c21edc0888421085a10a4139829306e220d417282c91ba2140c41c410d839e08640ed401b907a19ca001c5cb1d7a000c17b80030312006c2d48ec303a204e422c800101be043428d45eb9e42036477f41898312172e17b800288df121426e4189803616a400c800308de3edc7e887dd0312129c20b887888df006c2d28ed483131f742538b591f6e3f2c3fc88471f1a3b0c16c8a870cb209cc2f8818880370064001801b08de3af22b0cfb70a97211c607446f800614c400c846e80a30004002804300a114fe29f880e854b2de415244a18c1a1282298c0190035014602888170dc5146e3f68e5889431a24321446f8b1a00044358cd31cb201745a58e14828f39bc0a38f208883010c705438d890a216a1b9c64907b90d4e34486728037121443a400380360e3400185a11ed90b961fd823b041e175c01d84571775043e08782108007000c1a9838d0036209c000800506e63db2001c001071a0d4c413853103a221ac17287a704f2000c3a78041042a30b471280d91c610dce6b580251ea10d4e00c801b071a12841a9800508de000407784411aa221ac1b9446f800200147ae851b1b22000443587b70222017474b842104e6393c02080b11f52409404d4353894200042378352832f190c0cb863e86a721ac1a94531871a0702291c3f30c11146e6c88f5d054a37f2250c38d1e7911be1c687d288db168476844418462009410881f303e21cb41cd858907520b2c5b2812305dd0a961b68bd7045e305c10881f3054a0df41af80a0871b006c220838d0249110600c801b024a16844078fa7052e1fb4744438d8b421eaa012cb53046207cc01281f0867b19e4339883b07b9006e00d8ecf00363af419e85a902490cf606d833d1d3e169400c87a7200a203c7d38ec31daa2a1c13c836f852e396219ec01900020cf410a8ac307be02741ed433d8032000400281f104be2ebc20c826d1c290c7e1bd86f08037006400d40778a66107a00dc01b00ee16a418f401b803601dc1b785a51e7a3d444078fa700020cf41a9436f803601dc79e800110d60dbc6a883739d0601742918e3c86df00041a9c7a7200a05447d18bed008208546168682866f0174136863685cb39c406c8e6880370b942d285a900ee0cdc09c85ad0002006c1a981d11436017430081850fc2)) (q (ReplayFast.packedGroup 6 0x162404785850806359c62c83e719a60ea40e681c9074615fc0e58d6b092a121453889b3142203840098b75160a0b1c0ef87b3165e015463f40938126066c6b581cb038e1c1408a849f113a1fd44e2845e81271c141c48b231951023e0e681c70396334c3828115016600fc047819b079a1b346b5408f8e0a001c00481cd038e024c4df81210aee162421a808f0829024e0e681cb016600fc1ef81c70e0a045424f811305a60bb412c82731a8a024c6b387a11f1502ce0e581c70e0a045424f811305a6001c00482ed04b209cc1018d450126359c13d80b316890bb61768d2b00161c1400342ed87460eb40e980e50df209c2047c1cb038e1c1408a849f09ea334c6b382ed1ad61bac242808f08ba351439087f485db072c0e3811502260ea41d1839b0a1e1434260833108120bb2382c0db0df701446b546f9839a072400480788ddb121422745eb890a225a2f1c5e30bd6355a2f1c217043a34da10fc5850b120f04201821e88132de41d183ad000e2e5412d42098b0a0ea42c483ad081209442f140eb838e07241d1839b010602dc0b384790c2e0cc2047c08f01d6071c0e582e90226007410440978842025a375c5850aee071c0e584c7022914a62d9852881d715dc075462d913a18b2362c1c703961b1450089e101ee284a362c6c5171a03cc55746c581ea03c455f464b940a280c3258a068be30b646bb4315908e18ba160c3c7113a1f8a072c4170b1215fc55285f104be0c5469581cd04be07240e58a8b18b20b043ca889d0b8e1b143ce8cd303b21f5c3c080e5002e260218ac005062a34aa374c48b0f391b8e3e4848b0f2d006600c8b4a8a3f006428f46d980322fba24cc01909310d1e00c83468ac300642b042fb80320bea0a6c019029914fe00c853e8d9300647f4469f80321a7a1b3c01906cd07e600c81f88d8b00647d046c380321caa35cc0191fc102fe00c80be8d67006460d46af80323f52149c01905251ab600c8ac28d5700643f746a780321d42352c019175d1a7600c87a48d0f0064384467580321c12328c0191f5118ee00c87108c6700643d3462f80323eda315c01916b1182e00c87248bf300647ce419185b212a40c845f78032020c7d145f194b616242bf8aa507460eb413845eb8442087469345cf803220722e5c00f000d171e00c8afe8b67006438a44e38b6631941f38d82892313d418e80b6862b07340e58632851716641454153862a054a22bc6d901d2124436d437f89ce13b423b41e389c63e220ebc1df03c619120dac59903ad045e1bf811703690b2e16582c70c22166c31e42b585d60244177423d88ae0ad20f8c267047a07c2152c5a905491246248853a8b8b0c1c31545b98b4216522c6c5c50b8d15b63c284348a631364298444988922eea2a8c55116d63b1a2a8c48b090a3d7a2a2c5150a4e104202fc0a700be02aa15ac2b501a514f639482170c9e008229dc61108f1073e0e7862e8a6f164c209847908f614b4298c4e10bc1119629284650ce914a63cf8fc2864b0c9402342db8b4a0b6a28dc4830a89145e29a841e89f7073c417436b8b4e173a0e8c6171155070e1b581c2833f07440cf42358b4608d219dc61706750b761d382dc89ef16b434e44df8b4a21b226ec5a11069135e2d08516875716841d543938b4a0e4a240c009018a00ea23fc47f0a16191a23fc6470a06195a237cbfb04ed02462d3828716ce1f14048445384322f6a21bc5a50b290f860068336878b0fec2ec43b388a62d921d7c0b507750cd619a838f8b2e0e3a012c59900490e3e2d1856c866b168c11583ab07f608ec2aa85d909ca132a16bc5a3047608420d3c5a3034d0a2e122800b03e502463a282870516041202ec42f07b90146028809100ba17ac00183e109461f7424282d680bb0244028800307c21f7402e800108b61f6c3c942d785ae1b320dfd00d102501a61ff802a80a3006423780690766000402e80510412001476a84a3066e0cd2034c46f0766000402e805104123b5475e84a309ba1efc82f85a31da206fc1624051803211bc0288ec300d2000400282f9066e385217cc1d1166101a6000805d1d7a07447db858d101e3f2c7e8900d1f6a3e3425586e705f101460018ecd090a00041c781d300a201a21c7c0031d9a221c237436d8fea1f5c18243358aa2385217cc4a31da2116c76a42d7884226520dfc87b178d069e5b38287033a1d1412c832d047206c20bec7f50fae120c19a412786da2de41178c1704ce0eba048c3b30d4e0ecc1e2805d076612940488ec30b462b8400c82d6812307441d984a505f2017435288151f6e16347d1848108fe1d7c7e8900d037e118c37686ad0a7a10dc1f384fb0ffa1fec3b6817d0e26049c1c78091034d11b6253844e8767000c17b8ecc8603006431d418988fa1912034cd670765017602e806906020bdc0c4430180d23b5c242800306023daa227c01910290f8678c80d91ded0a2e173828b042501a617b806887a3113c15943af857a0282034c3af00ba00643ee806900ba00641d787dd094a1d7476887c105af2fbc76940699daa12942b083d10ea216343ae806905ae120c240847f0df21a1c806876109ee21541e481bf07c22022230c5d905670acc30443738fae1fd419a405d80ba00642378ed680bb01741b984f900020ed434884610ab21efc25181431da90ed600c8fd280bb) (q (ReplayFast.packedGroup 6 0x2e21dbc379037503ce296844d01c9034e22880d280fb0d3403e40f1876e03c44f780f713d103c607880f315e10ede54889db01ea2a321d6c34906ee028205dc601017507b6133818f03d90ea60238513065e05021d2c29901420cac0da40fb85b212a407d43a38086158a1cec0a504ba136c198439b85921b7c25f842f085a11d426c827a871313bc22380e4870f130c1ee436b8fd2085c1108f5286c33aec10e8ebe86b70f946f6430b8432371a17fc2191be106e61f3853c822f045c0dc42f39da20aec7ba42a38a9e02e2045c115023613b404542378356045200ec01d0b2900b617484c50059084e2af838701221bc2016c5a5054608a41098211000e00b411b84390ba2070c08c8676846f15c427781c30afa19da061c60101861d02119c233046e0282176cde11be60aec6e44013802614c2168c0130bc10b2600985368543004c2e2427b802615b2124c01308fd00960098024843f004c3dd420980260daa0e8c01303a1077e009887c83ab004c3c341cd8026191a0e5c013076d07260098360838f004c32b41bd802606f20dac01306b506c600986b680b3004c02c4105802604120c7c01307d9052e00981b0827b004c3db411180260442013c013004d04de00983a48243004c1ce40f980260bfa072c0130591028600980a081c7004c2c783dd0a9e1c2c23b85e507d1034e0368742817b057c1df409981a61884379408b861604da00ac01507b1021e2d286728107275c52a40558c2e11ca00bc4bd054500562d284ca8027005400981d50df5005600981c7039217dc0b3401380aa004c12484170b1215fc20f82090f3a00546638c550dd212140a68d1b1a2a345c2cb86110b7100562bf85890492107c07280550712004c20b85c707be1a1c3ad8651204a1e7431b80050242020c0a6808719ba325c2d0818f07b2005c21080150131021e1ef83890242047c00b818f0116134a00bc3df024207340e381cb01f2260c24f801707b608a481385a1010d022e23e8389049202f4659853b0b4210341ec40838492105c00980e50b1215fc20f820900aa0e243ce847d0d0e1d6c31b80050242313462586e9090a063c0a58c6918c2038c30880f9093e11da02ac0130492039420b80550b0a15dc2c4857f083e0124104863703be001404584e3027a087c3ce8c4d08fa12142458c61010631a209ec0050492105c02a85850aee336462e8d3107521e7423e8485010635fa05bc00b0369020e3e08611099a11da009c2490b1215fc20f8013010602dc12480e5082e04842c285890092082431b81df198e315409e8d0b023e1ccc68d8259054209ec205869b1a2d09ee1d1839b04c20cc2009c0830492039420b81210086011413d82f3041218dc0ef82ed0026312c27b841504b2047c10f8cb3084209cc3998cad0b4232dc57087c105a1004e04180b707460e6c00943a98492105c090811f043e1ccc6c342f38afe162420f824884f70114021824901ca31cc64b82090c6e0e24626821f19b1052e090863b0eea063c0a5849104f50bb66518c570712087c69842d1997e1aac65d42a1875a0e6c1c4828c84f7063c3b78650849317dc209405b8e6e016a104c0090df2039431b41d581ba07520efc1c9039a1eca009c0130661070e3098678834b0fbc02084190b8d021e1d481cd075a072c043825080270e24009419b8002001a009c19b002607340e389bf0cdd066e0e681c7137e01541d483a3075a0e6c1c481a50cc2066c0ef861305d6070a0efc38903362b840d280550bda10846b38d731ad618c4241899483872b842ca859903bd066e0d280130336164c0e180091a1e35ac63f8cd30407121434f41df80aa0ea40e383a303960b446798d731a56334c15d858c834b004c1c480550b0a15dc30b81a50386167c00284cd0ec9070e0e681cb0072160c01b41a5802607340e5846b184a09ec3b8886683370cbc28980b683033e343a040138712004a060c5b30e8d004e62c81cd038e26fc02a83a9074616241d6839b1ace077c1048cef002609445d383eb043a4154060401380aa07340e389bf041233bc621819b03be359c62c808107520e8c2c4857f075a072c10184270f8206941248cff0dba0f9c4cd89eb151e2bbc58586cf030218240098b090a8e0a840e142099ace31641f381df1ace31640e681c7137e01541d4839b05da082417586c4802707340e589b51426004c583420983be01542c285770752071c0e4839b093e132454a82eb07520eb412881cd039208242f985e30f660bcc10e8d6e85e7343463e80430c590bb60ef82030d8a06061d4819b00aa15dc2c284c9084e1f041d681cd038e26fc124859f184a127c0ef8d670b1215fc30483c90bba1f8c0c086f701062272101c1cd038e26fc02a83a907360baa0efc5850b12100a0cdcc591ace07340e389bf00aa16142bb84cd03361e7c09081df0be235120efc121039a071c4df83a9073601541798d77039a072c25489ab1406351400981fe833707340e3900d03362b5c1e5419b824212a46bb412180aa33ca059c7290ce9022e02485850b12022a049c25f00b5023e36187e30d290156382808f18b2024c6b385850afe0f9c02a80b308fa127430883bd0f9e1f5c7ca889d0106105423d80eb884230ba059c0550126359c0478c5907ce334c075889d0fae18b43a4849f1ae6184423b40558126) (ReplayFast.packedGroup 6 0x14bc25c81cb0676104c00284150726156c2d584470ab912e60e58393000a14bc0fb84b90b55157633584728973143420a846b0b2612e422384730cd619f435d4447882e11f426c8447088a13b433882150432085c01e8dfa897312e42e684728a5f14342c9859f0a5e0cec20984150ab60dee378839506f61c02297c59f0a1a14bc0e5841301b6105436f8431026e15e420f4137888a133409b452f8a1a105436f84350ae217342aa813683ff1bec0ff41c18aba07047b1413f87da1d9430b850d027e12dc297470f9d0e09e47b68c190f3e01142d947098086030232bc2170c6f1bec5f6452f8cae14bc36086370d7515d602280c08abb3094262c00103950ba60288f1a82eb09e4429406b82ea0ba40358575098a15745df4707895215820a5ca19050e1d140ce814b04b1095e34e8635063a3ed412b45838b061fc21e2c23b07891c163d687f08e0718d47da87411f1a119c6ed46ff81c6165237dc5b30f3d1be61de889d0fad11be2378480818f031c05346f780120792379c2d91dcd1bae10c89cc8dd3085c4e646dd890a1b3a2a5c54b0fbd1b3e20c80bc823b185436740fb823a03ea367c5990f711b162d3801c8d6f184439e46b1840a272c54c45ef8d5617bc31946a38b360f8203fc3ef00fd1a7e1d787f08cfb104c36f807689a713b42748038888b11142694587897e036c23a45498a9205b20aac1551d3d045e80181fe822b045c08a457d8c2a11e4009857c82a7037406d81a90902093c2bc857102a613b438185870dad19ce33986a30cf90d661ac80e908251316262811a8d370e8414645898856162234ac0e101e913562d2817a826f04dc02a43138b260d54350839f062613521aac5930a4618f41aa86da8d0311ec23a86110b99187629a861c8cf31134200462d81ba18b2337cae915e6104204ec0010139199e29a83b68cc31b0418586ba8caf2c9c1858b168cab0d1406b8ba907322e0a323c5a115c118ee2088383082518de25e830a87bb0a5429381a285230a4425f859307b918c63f8842517f918b628782c88c43140c20a461b8f3e2a62309c4190e4e0eea1a6c505069917de02285f3890a1e722ddc48b0179151e10e85ba869f0d3c322402785020a2401385468be3011470445ed8192017a061c6e1018502a62aa80a88bcb00044d640e38002038a2f1c4a30ef5038e25e80e281d703ac23b45e18f2a1e7c23343b9a01a1f5440983b8802b16042b980150991176e0368b4c8bb30d643bc42f59bf23d1c017859b1f060bd429f45d18b36201a2e2c681062a19522dcc425043516d61f282c08b1310c4072446988d2104a2bbc0dd1e0d155e0018f3f0b3e168c7a185570ac7014479e45579e763cd4028882705b212a42b087411e8a3e542868af9043502ce24784af08e5008605980208a8f0eb412d451f808218ea275c0c50aee0de405344a185c606f21e8c5d907a2174a1e7c415079e1dac0ce446188c2174a1c0c37504b50d3627e80e482931a241a6867907020522079c63f0c8a13ac5e240b9817203ca19bc399066d02e62b980b88737036c1cd43f18c360fc21f4c4ef07d1066e006819a83db0e9c0f6435b87de0d6a223c4e9093900b6035802c838701ac0e1434d8c1a0d321f6c61707d90a9600582a4846f036411b41e3888e078a0f8c00b03e10c262cb84a082970c240a544cb8c2a132a260c5270981102606e8408884f036c21340f389d203ca191c5a318550aa61548322863700c418d43f1891614da1edc4850a3d0c6e126831a87273d9c1f88f3a87130b647bd43618a8e3a7a185c557063d03de284841481eb0c2c2b183608107020c4e880f701ea273a1c1c54f0a0210a407242e795ce1fc20e1c393098a168417481750f5e046c2e8838303850b8e17382e3014105de2d28615097a16540ea801b071213f40bb4389897a10b42d2838907b516161ef86ac8b071f543f981248aff18d430087068afb185423d41bf87ca108c0df87f085370314136829a8aef031402f456d87ca2b8a206c39f04de10320e1c575098a16940e187630ced14ce12d86bf0a6620da037c06f000d158e10b82211d91157e7508ea709463a8a2a3c2bb1df913ce3e181788617373c1858dc4863313cc18c86a08a7b2e240f745378f623b3a298c509024113262b98581099114961f28c0280f709e4149407980f21bfc03d417382e60a82291c58f0b26190a1c3c5a5070d14463f8842515f513de215841089c7157405285b0821f16a4087822889a714b407240a38896028a19bc3ad07060592106c5a7045a0b8c106429b8536199a0cdc19b066d132e00284c38b4a12f423d847707ba1c2c2a7852509120392150c349054113062a7844501c90d4e2d085d90a461752082c2a7074e0e64082434d8b3e0d4a0f2c003000d059e0b68167069a079201ac4190069028e05185b489230fac2ed885088ff11fc1f28b5688ff270c793445f8892177222ec25f0d610ede0b383b702d501be5d6851115b20cbc037816a881b096c12c832b064e10320abc4b302ad0ebe80687d5075e0f1a22ac51308a910ce1f2843288732c7c1dd843387de37e2204c5910a1e102423d4427897e038a206c27f014110262c8850f002611e2071c59101c611ea1f6c50d08f10fa62c084e5045210d21bac33106ee09620a5c37502950f661a583cd865a028205cc4030866))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc78e845b03223c8205dc02900e202ec0fb837b1e3502ee0b780bb00e200a47178f1b020e010473740bb817601c40148e2f1e363b9c28684151e3239bc0bb80190f3e051a05dc16f00e200a407782b903963c6a014c0290176226c0238513070a01d6197879b15b2029403a8168870b07dc1bdc89b083a144c197879b0b7a198c146436d9136115403a8ad8835b0fbc25540bb88e63c1c239802900a2219c381402982de11cc783816f08e638bc0148473017603b478e40bb805211cc05d87c11d5e0db47f285431e3d02ee75783db1e4100a60148473017604c478c40bb805211cc75880510176172a014c16f08e638bc014816f8a260cbc3cd8ad90bb20ea41c286be805300a42398e6f01da010478e889d02fa3c7c3e085e31e4105b61bd8b2680c301042b44029835a12ec02880470a2600a4216832f0f3616c40b640299d0a38fc02080511136105c02385130ca21cdc26783b702de00a403044cf8ade156c36544bb88e63c6471784731cde0104239889d02fa030478f86471e3906b602884730976226c2898167035a1e6c56c85d9075112ee7378e2f01323aba25cc3eb0a8d12be1f584ab843a1ab2239c45901350fe62d2886a82430fe409044418b4a40ba19dc043008a381a18fc071063e1ffc703431f80e204e41d18568813701c404d8f3d048e01c4028831b90ce3784154c3e70d3d091e03885cd1c6d07ee3f881b78fe6403425184aa82530f9c1d7409b813601c479e8f3b01f310bc3668ebc818f1684435409b80e239dc063809b00e201ec79f40c780e239dc04d80711e7a011403887210bc605f47a187c11e81026e0388e77013601c40228f3d1e76031c0fb805110ce37841b581fa818f191c3388f408167155c00e409b80e239dc71b80711e7a3af404cc48506cd01c6038809b019a15c42bc8099078207dc09c81290a1a185c0e580db003a00141b185bd036e03e42d580b3095e0cec239818f0cda197c276831b0362031c050418f818a134a07cc50d082a15c42c085790b3e03e4378833a825301c404d82a9013203b414b8f6d027237bc06680df90ce01a406f411785b212a408b40cd819a104420a85090391033621885890392146204dc0990972026c286846b082a1b7c20b80cd063e202c08380451d11033621080db0c2e00041e0845b086a03342aa8b92819b0efc29787cf1cca3a347ca821a81370aa438784b9055201c404c813909763a1c14b80451df216cc3ca83630882033421286870e7e0b041ef809a819b085412381d904be063a04dc00506c600f401d8129015e0334050809b065a159225cc0710552072c74380450b661784259c8671bdd110606d8dee863f04d43618e88855302641548070862f0f7c12f884109010aa602880ed052e219c6f88dc907b6033c18b407180e2173404c82a91c821dfc72142a98b9a01c415480011c821434235831f18490aa60e58e4080e3173404c8e1501da12141ed8e4300e20aa219fc2a91c850c5e6fa87c11be50aa672387c11c8901ee212807a810b0864042429787ce0ebc2f041c18832383a083c50d0c2e11ac20a841708421e745cb85f881eb010c0228e10813304e40e084b90132077c083886b0b4203d2083c107052e1ffc0ed85391b81041e14b84b90b422b8408381c0852f026416381c083fb0aa412c4099813207040ccc0510b95041e0838dbb042e0a5a083c045113a05f41b984850cae374204cc4b901ee070409c8099052a10bc1ee81a309ea0664072853108a20f5c54b80ab068a127c0838273007e085432640bb834613d414a841703ee21ac2d083dd085e03dc22c819901ca1254298845107ae2a5c0558345093e041c14084cf007e0854125830f062e148c26880bb06e1066614a83dd0331026625c80990381041601c803b025a041412541fb808a18da04cc1fb013218ec20b87ff03fa121424c83bf00861f5c09a8e1083fb380c3848e5e8133160404c81fd1cb21214220849883fb0fe4022857504f216cc3cf81fd042a00fc273812b07ae10843058efa83f7168457083ab0456127c214809903f618ec20b87ff08b20cfc40841fb845610841fd83ab09ae139c01f821503f60a5e22c8541067e0a5a0fdc04504f2182c1b0876881eb00ac217829503ee07ec36680f483f7105c2b88051000e019c055834504e612cc1eb83df0b160eec16981fb0f9d00ae217857107f200aa338c89d02f917360218568897312e42b480431c7d157671f85eb1d9912e625c81c08a430fbc35644b9858e14e46f642c780a2219a0e0c1c1058e12e42d085210ab903de21680f68abb3db43848e408177098c05d45218b42148414a870e805700ac36b4521882e3db400188671bde053c3ea874689733d8c163c1c1058e11ac2c985a503a20b4428684150dbe0f4c239844789b2107a168c50d03be0cec209857106f507462c9850d05a2105436f83d3085a0742168c4ad0f050b1e28684470972104c20b841d058e10542c981f70b5602cc168858908e611f42978e84858f143422384b90826107420b86df082a164c07c855d039103e62c9858f091e1a4c239863d0a4603e436a82c7074e0c3c290455d8aaa11cc23e80bc8a5f01143ce44b9888e14340fb846b0dbe0c7c2d585930166107c2b786d303a219ac35d431f8dbe164c2cf867d083e1b0435d856f063d111e286859303ee) (ReplayFast.packedGroup 6 0x5c217829503460f742828aeb083e032c1a24067822a1bdc03380831df6375c03f81510e2d020e03381f7049a005c17882d9085e041c14a81a307ba14141ea815115d6096c0e3861d0ed6040c1ba84ad00620e7c1eb812f0f9603c4041858d0d2a192a0f5c9cd0dd20bfa033c01703d6005c0f2842f052a068c2828aeb00ce0d120f5c13f1e6a38ec20c8263022a1a947a941d180160a6a0c8c01710d610bc14a81a307ba14142c7862d068a0f84228841e8247219c00480c501ba048c33d4151802e10bc57582950c3e034c1a2413f8b520e2a091c39700bd045606380168207005c4358017085e068c1ee841103a214141a28451069a12b424783d709de0b42071c38f02a1027624586ce802f005c0718103084e036c25f809d0b42194c26b83590e16196c30f834d022a161c18882cd03e5038e00b80e301b6064404e84bf0eca040c0ea89ad000e0a44111861f06b207ac27e81150b260c6423b837f214e1272071c103084e036c25f809d0b52038a00bc181002e048c1148e6e802f048c00b809d1d1a3a0428381071d1e04fc744859907c21734705413f8dc217143f88e8b05f61a8c7054017824604fc00b85a91d1e0bbc7464123813a041c09184bf01b6109c0818291135a187c00384fd022a0d642df85930b5211dc1bf81d50622065c24e41238ffe08a40c08f210ffe08a4091822b1dca1bcc386422b8ffe08a409183531e2108a604e850f076203742048aeb0dbe0f842168517076d048e3ff8181020e0274088821f046a048c13984210452087c210811104e616a417782931e6108a61498f3283ab096412d83770d360dd2090c3d70a0a0482083c1070a1a072c23584150e360004612841f07a614b402a41038a1e0a42071c3590e16411432d82a5004a102c216831e802f132c30a84bd0b4a027401280170452038c081870b054a09dc205412381ba09ea080c42907e61ef204ec09d000a132c0918e7702020754732410183963a3c746810106f63a02091c22b013a048c77481d586b218b41644123813a048c316835903a9048e091809d04560b240a28ee6859300141ac85930709048e115809d000a048c316835904f63bc2091c22b013a00141aa85930b520b240918ef086ab0d5426583591de20bbc77f4355800a072c7ac837d1e0108ae077809d000a08ac1b08f3504f60c34783422b813a001407784cb06aa08ac0eac3b1082e18b42878005027a1b7c21683b7157614d423e81d484570d4c1158f2086ab001407783550a1e0ec420b8abb08fa11d425684b70dbe199c072427b8c5a09ea1aac0050396132c1cd83550b520bbc1868f2087373d64791830d8b520c3409e43858592048e28284fd000a12fc08a837f069a071c0078429024509ee28783b1043e1b7c216827a86fb16a41ac437b8b520bbe08882ef02790d6600284bf0e16196c822842d0522143c18f834c85df09cc21086aa84f70edc29a827b03ab03942568474813b02740ea83591d1e39dc74081011fee3992080c1011d1a06062d282ee82030604080436183220d4c7a14359813a11641ac8361000e051415c436186a6001c00080dd028a1354790422b84f201142ba860b0cae10840c88f77045637d21acc00701ba0d563ff8f1082ef18b42048594813b07542d481771cee001c00080dd1d7a3c1c36187d7013a0654114861107be300c7a041778b52001c00081771d1e087c0ca84210c2a184474685410bdd05de06d80010b520d540bb821f032a108430a86111dfe0d842f7417781ba16a4088813d02ee09cc210860b0d563c821aac0dd000216a47918ed70d861f5c04e8195045218441ef8c031ef90c36088842106190d4e16c870c83ab041c28681cb0002105438d846b184a01d42238054827f143430b85a9032a038c00081d507da1984314813e8683057c1de410185b215843748101093e36ec1d58e88866f0b64294431f89e20452186c2730c150bbe30a86fe846b180c2d08231041e0df42cc823505de0c341a943178e6a19d20a4c59f0291088e111835885a3163c1aa42a3872e0cda148c39b052102e627480b884ef15c41f441ed874207b2123c54d0545049e2f28126835b00043c541918c2a130a0c7c5a70f5d05a60e9802882a316841e240fb800a03ea037c0dd00dd032606480a6828f38fc4338dec82470fd41eb41179c86219c6f841058012031433d40fb831e06a2015c02b0766048a06fc53707e212147b740cd862e09da05dc2171be1026e028807180063d8a015c59f0cd100a601481cb00e200dc014802b020e01c479d402b80521434038802b0396068c06e8247006e3c22015c31f005201c42bb802a80eb15541e98434806f185c3bf80b28057072c014c071005207dc05d809b00563d1c03a8f4b006e12bc6f140379e9603340628009020a0f7c2788037042a1ab203ac0cd00ea037c1548de2805700a4038809b00ea02ec06680c700563d2c0d68de2813700a403881f701760dec04d8f0a817701c4014816f1e16173471c4071817601c403ac5131136011c03a816e80e302ec0388029028e14340e5846b082a1b7c0d180050002036c15c84311e32108420b834117aa376c78e845b1e4204dc10d811707fe1f7c10a803d0ebe03ea0a3c07100523c6a083c1cb0002309430b844103a20b4205dc0bb03960374000807100520ae40a880031e32)) (q (ReplayFast.packedGroup 6 0x57c0a74023868601dc018806500460a1c12c825f033a0cb43cd84db034e02ac7b686bd1bdd02ae119820b015613ac0ae827081570b8408580c9014101de1438023000e00c4032825904be136c0d3871d015610847b68f6300ee0f9430088670c26390203bcf6d1bde12447b1403180a202440188f69050e008c12c84db000e1c74055842104be02440d380371eee12446fa886703f2391a018c2870046096426d80070e3a02ac21589bf042606740a5859304be1c7c0b080f300ee13d435a8163006206520b1c6c91e9103ce143802304b2136c003871d015610ac4df82130f360674196805f0296164c048871f034e01dc28086b50b1203cc0b180a104d2003a0b1c2e10d2e082c187863e82c30a1c011825909b6001c38e80ab085610844df82130296164c18c807681e708cc105817301e501de20986bb14b601da0aec2830bd904ae18a865880db120c15f4023804608dc14384db04b20974134806d06620e5c43182bd06f20c6c827406d850e096412e815d02c626fc036841280e7128c2528e2880cb04ac7a34023868605840398023000e0a1c12e80650122136c156832b001e02843c482d31ec63dcc7b887071df101ce048802305ee3b5c003828704ba019426d82ad0656003c050878905a601cc76a4161850e001c12e814b09b6168c198839707320af41bc886480e7158425184a71ded0196143825904ba019403989bf02c2104a171c48518190abe110852085370fac17340c985060322113c4851129065631986af1fca11f40ee8645072504c631087e4824b3db41f18e4082431214022849881670b6425380b30ab1034e242846c81672124607405d806e04c402e4061850e09640ce832d00de072c23580db01a6017a02ec061024a0484014805d1e7202cc00188670d9e38d202ec029032a16a4088821f04e60a1413f842100ba39ec001816f1e16182c775806b02ae03f4430863b07060284102c32905e1017610f8421022209cc0718029032a000c02e82931d7d0176433816f055e16a402e40e381c60eac130822705ad065621783431e721b3475d412580c204840ca8f3d1d7a378473b848500a205bc7838045113a1fd43eb82051e7e168432381251e81025e08880970279091e2c88460832b0484030834300523cd2052c0a502cd018601b80610263005c79d40f9802e0d02030c061024203e479e8ebd1e8a3c1c27c80510d2204c44338fd11cee147c71b40f980c20d340908061085e068c123854480c3065409080f91e7a39dc028886700c103e607c8f3c832b04840ca8f3d1d7a378479a8485026239dc13c86b11e7e0b8c124857109ae0f54774846d089e1c347a1849f05a60a6a171cebd026239dc030c0611c6d07962d285fd0ecd06562d488a903ca087c088811904fe0a141a185a9049210342bc82770912028422486db0c820b8c30c81950b3a0fdc11c85dc85c70b8c258867683cb003c0f24121806e3cea059c4851d7500de059812b006e0d52059c12b06aa036c06e8f451e0e02cc1b48e77084a011404785b507be0f9c79f81ad1bc102ce22c88270782048479a85ad016618541ac831f1e850da61e7814b084216bc2ab4361882e02f21acc411082a105c238842301650d5609587f10faa0ebc1f38de110ce38dc20c83bf1d7a11f417d8f070916143c29d8f40856b106c27b429d88960a72156c19d06560a1c12c83a7055a0ad4105434d9cee1ffc783434581ba143c2be434181ba143c57586df086a1554340431f88420c7a19dc19d050e052c12c84db0c5a168c198839707320af41bc825304e20c6e06289be8257158c095833b063638da19dc0611ced0c4628d87f0855f0cec1d18e2a846b128c28841918826105436f8893086904ae79e83c1025612940fd8f4302421f0436c8f4082570f0477482351e6a04840148f4506221f0431a87f11e823e9c3f983af09060f9c24b83bf1bc23c1c20b812b082613dc0c88ebc846b02441884023850e136c12c819d0046218c1708331014206ac15789be8047052c2d1828709b609640ce8091000e08d41058331055a0e5c1bc802304a50c7e25482d90a96086a041c4a901050c6627a8ff4862307ec7a1406795ee168c03342f18d0a14ca166c77904e209741cc8330846f0a1c0ce85c9014e02ac0ae8379073904ae09584b5046d0b261ca83a1051a136a0e3c041038d0a962a7857b0a290a6e347867682df0db40b74235903210c411a427b87ca09ea148c3e704f71d047ca83c917320d02089c3d1081d02a6287847908f61384266855515d5004e009847a8047044c08d812b004602a4263423583562d8c551422b87ce18c2114c3e7027d079e22884c106d1071e058886f0d0d064627a834d0d723cf20c0c4a3181d05d6212817482a31b0c0be413f890a0d02090cf3b037e3cfa08ac0430df9041e30086c70afe18bc3158417109a1fe422e85e8802b00541eb410383620972065c0030686032a078c3ab05ae199407140cb822200b4104829f0b62138c1c340b9876a1562033c0a1050a079a02ec89d0719005e03380db097e005c065842f00ba0a541eb8593017211da065c067097e005c21781a302420a52033c18100cd020e16c856080cf064403380cb0106019e0338f4301e23d5c37b85391be903c609f801680cf019c04180cb802e10bc14a81a30a0a2bac36886548107) (q (ReplayFast.packedGroup 6 0x29436f89ad09b602ac12185d50bae1a6420140a5814a03e20a7cf751be604a430d4149813a3d9c0df8f74814b143c1d880a515d5049671f82a91b610276092809d091604063678e40813b122c04e80b58d9e38fa04ec11d091602743f88e490252040405a8db0823b047430b850d08d61b7c33e84470cc20152092c1250291008628680208293122c3678e42824b049404e8e3e804311ac36f8447004104960af852482430c0478d411980860c5c7cf40218c2e143401080550cfa1aec33585aa82270d84235407380e63932087c2a70519042e3f881bf0252373a084c8210ad9040e749853f1b79040636386270c5d00ae122802b016d007e10e801e81fb057c01a40d587420d2c06a40f79bda1ac47b240f38b9a3c6a078cdb30552392a071c1b1014206bc07140eb84d60aaa073c1b10155038e056829d014d02ae055825881a704947b140cb87123bf2064c3d9020502d615b828a8163099c11f853c805b03240164027804e0962055c25d04ce0cac05040a38b02079a04bc2dd001d0196032800e80c30184007407d83a6003a011c023001d01be2c7831280d701040ac401d816a171a00dc573083d00462a981ba801f003c01b8011001e006c035806f0b4e00743f8406f9d1a1fc4806801d0b26168c74483e5039e108c0bc847d082e399420880db01d5007607c8e6f1cb201bc7058867003a18440678e8a80df1ce472c804304e901ae0088e870c6a18bc7d38fd1060a3962026c2630c250046026801b001e0f041a081bf0ad201140208f1d1c5e1adc008404d8036003c02684250c620b1431585af07be200458e8f6d0b4608ec19182730bf617fc2eb85dd0b2e19fc7b780df0c4a0aec767404d801e006c2b4804100a2219c70a80cf03f606fc19f403f808a01aa00dc00f009a00fc04b801b0c2205da00dc097001e01bc2128803078201f43f88631084a169c806835b003637c2037c097007e003c307806e812f003c21288031be6033c6e4407d9bde08d46fa401b8d12165c30683cb078e127c1ef81490036044a037c16f0d8a0c92035c0411c5d00fe01f800f1cde08ac6ed403f8ffe00fa026c2a91b7500fe0078b610d3e003a016ce710086383a010c617003a072a007c05d004203e40078e850ffe3c62010c00f1d9a0bdc7b140138c22004c29d40118b4608ec16b832310ce0ff413f8001035a18242ca83ff0baa1854590400f8042004400b8e871d1e16a4088813d00ce0bbc746802d1cca003c4338dbb0146396445486f500fa3a22007c01700ce001c026803f001d013670581f91d110046035804d0b52005c01f806f1bde0bbc7b881c309ba1f0477c8ecf11523dbc06f839105760042037c06b009a01bc01f85a90042044409e80a3015622a403e82ef012d01f62d4813d085a044413f82850202137413e87c1039a0724050836f059e09bc03e835c812f3b540908f2080df01ac01f819880d7013401085a9002e01bc7b68111027a0bbc13984211ee2025c001806b0965025e2d4813d0842044413980171c82071c6f7802d1df2182c0658f1a80df02c416385a9022204f408c8097022209cc2d4813d08420bbc0358ed11eee12140168373113a3bec3ac804501ce3c7403782f2816316a4088813d04e6108405882931c8502c602081f9068e3b4204bc5a9012e37c2026c0211dae005c7b986ed0cba0b8a00fc3ef0e5e1f5400f804d029d00fe00b80f107560e3c11d82d707f60cd40878109007e0a3c433823c8157044413f82850b5204f4206824901420fdc13b823908bd01be0f2824880db10642e74021804201b47428f3b00a23d8c037883f1e3101b6001802080cf0144743402180ce00840e58f6280433cec742816f1e32011403682611eca0084433855c804337b41ad8221004219d43278ecc80db01143388f6680cf16a400b80671d0e01b413085831d1501b60b78e6f1cee3a240368dbb10ce39647058171008602aa036ce891cee16a409e8421022209cc035c22107de207c8284067800e16a409e811102de005c03580b110c201b40338f1b061a3be2058c0e309ba077c007406d84c216a409e811110c2019c0368f1f1e423b9c241846c80db0114186806c80cf044413f85a900ce04f2036c6711df901ae0b780f702222ed413f82850b5204f400b806d1e7a3db478d830d1df201ac2ef8861014203f41b180a31bde094c720822101620fbc2c2899a80db01740b785a900da034c43388a9021603cc0a981511e39042e2d4813d0852044407b810a82a30c3474f85eb1c45034e0b780f702222ed406981531e3a0c3477d40d3822209fc14280070b52177c0508363001d01b62d4813d022205bc0a8886100da03f40a98f771df6034c76841518b3a1102036c06d1eea054478e406d8ffe3c7c6ed806d1e41054e2d4809681fb16a40ab81df01f904de1498e9681fb044413f82850b5204f40ab80fd0706028433e83290d7d042e26f8209070620c407240f381c616a409e801702ae03f431d86a10706068433e8640819301043aa40ab8832098c18181e90eed019e26b80670c760e0c1024077883213ea032c09100c30184011801700ee036c03286170a1a11ac20a86df086204dc2bc816c80ef008c0e5833a80c301940118611002e14340e5846b04c2105436f80db086204dc2bc848f083e01540f1815300c1019619d80228063) (ReplayFast.packedGroup 6 0x5c7a8805110ce38ec761848504c6106444585c30dc6180415b8f5506123d4a026c061009a1f047aa80cf1d8501367a781d31ea618041f2804d1c76023c7a8805110ce37a4094836b0211023e7a986011e9e0f940268e3b00c2074c1a28f11011e3a0415a80a90c0a37a4202824d06d62c22054c027018a00240c3842117aa105c1ab40a7818609cc12b406183a6018476180a71e9e005c17b8f50814f074c0308ec31eae0f6c7a886330fe20aa439d8de9019e3d5405380db004e004c71d850f0832098c7cf8f10814f403477885b90436029c74084211c762bac0c340a7a01a086c17d842115d63c4204ec0c7085e0a540d1840709ea30841eb409984be075203fc07f1cda0104716407f808617c203dc6331fca2aec60684170199018e2688b7a80971d044e68f951f1a08547c5848104e60f7c025402b82d2008602e801f80421a8c00f402781b6219a00fc01f002e009c0108e151d9e014420c89ad1b920b6c76a863517ba00c47d38b1d1da20eec2d080c70c8e0f7c72c8ed704f220cc429401f8056009c00f8ecf00a226b200fc027003e3854015800b0042184405482f91d5d00ae01380f71d99007e01380210b36007c01580b704be016e70a8ecd014e3b4200fc02700421f0408587f11c2e372c76d801f0b6500f607a8e32804f00842cd8027007a016c00b80630fe21f543f9801900d70c147434063804e005c17b8e4080b7005c435842f018e068c14a83dd0b26105c0d0841f0b02113403783d706421ad412d825f0d9a050201ec0210b36183421b80278042009c3e0803d023a183c192807b02ae18cc3678485024100f6031807b0042009c3e0803d00c6055c2cd806b01d6064402d818b001602740f8828b1566028405582a300ce01440208f71066e3be2035c101090a03ca031c063004207dc01e85d10c5a075412f8419023201ac737406380421744316803d1c160514717403d807a018c03dcf63090a02d2031c021004e1f0401e81570b36016c00580b7013a26b412f826b01ce0544174405b8d9e03f42428dee807b00842e8862d007a38fc2e68f18807b0084013803d0b9a1744316859b0d9e03f434f847d1bb60f7c00580b7013a09141458ff704d6088c35482ca807b1a7c1ef812500c6002c122866f1fee1aa42ee40278042166c01e814f008e009c02d8e3f1ec63c6474284190bed016e01380210b3600f40a7804700f60264010859b00fe02dc12f841902b1009e010859b007a053c02380271c7e3d8c1018f18804f008401e80270b36053c023805b00fe02667b682031e3901fe1ad83af1042045430084b91bb5009e2cd802680b7390c720860107ca01441d789ad1042035201ec02103ee00f42d585d10fe21f543f9830501a500f6010859b00b638fc7b28419007a3a1402082790be601fc7b18ded068a02dc0588f18807b38fc20c8f650042032478c8043029a37b44d6803d00a23d8a02dc05b032201ec056850f037e3db404c8e88815b07dc0ea825f014e054478e40a787ca057a03dce4300f6382a02dc021015a04cc06480210b3603a400580b7013a07c44d6825f04d606c4050825d06f2029c05782e9008605c402d865081d300840fb814904be03a47b682271e3903a61ad815e81931834064825904b60a24140832701420b0c34690a701d219f2064c60d0b3609ac06480e6826706fc72140ad804218340fb815d02da00f6306859b001602dc04e81f11fee09ac11181b10142058412e837902c604cc0568679007a10c422281d682db0d142cd814904be088c0b08163082e046423f815f1e39058e208841309fa16220b0c60d0d16123c31e414984b20e04140814882bf1804309415d8042166c72183e50c020ebc410882b0ada12e42db82151b6219fc7fe800b013a26b40cb826b04461474165841708d1056608c8f1d00f639ba080c2df0201055e72083db1c8d02a655980dd0151054620c811882930e7c1288192804f002c01340d5897236c2064c2c30d1a065a058c25f0231009e0f8809d004e09ac0644027804e07d204ec24116a100860fb8021013a003413683e1087e09642c780d4813b008400b809d02923b4a010c19b004202c20a7c46b0a1a185c61286df0cfa1b0422380550d7619ac1854021813a3b4c010809d08b205260a48e14804302740fb8021029d02de0f8800b04b2096c19983ad03e900867678e15083202dc76b811d004102de05f81bf04be02dc768414f813a03de1548dc881633b3404ec1f7013a003413683e1087e09642c780b101ab21ac1468b8903d902c604e83e10002219c058809d07c209b412c82730b32053c7b340b1813a0f84000886701aa09b412c827301620f8206ac09d07c20004433809d07c216641368493001a07dc06a81511bde3d8c2578f6c81ab0e7c1a880d48163121c2cc80b101ed0546000840903960dd204ec09d002e07dc0a881590b32031c329815704be057436e8e9900da37fa0aec2f71ca105660a8809d02b21b7400b8f85000610644d680311bfd056600b8e511ca60144242853f135a36d20a8c2fd02a1055e12c825b06ee0a34153853c82a3027400b8e4102930fc436741418d4a3db204ec2f7013902c624386cd06ca108438c8df0808f0cbc02385130f3619f40c882890281027604e81491ede16640588e450cde05442e68f1e82a3166406e850f0c5a)))) (q (q (ReplayFast.packedGroup 6 0x4ec341404b8052009400f8001006a0174046802b03ee0374026805304be012c0ea4053804a007c5ed805c809700940008029006a023400f805d009a07dc12680dd008a0614015800301de09641c0827305120e7c7c5812f05d61e7c2d9804b0f1e28e44f4804f01c23852026c21705fd012e5ed8453017501160008029006a0234012801f002e017406e86eb0ad207ac7b28f1d0096011201ac0250006007c01480dd002e03bc02e804d1e323da43f8835305b21d0429c82fb1d0a27347c68ded1c7e085401a8a86809b00a4012801f00ba013400180dd01de000407680531e423ddc0cf8e8d052e37d43f8863505f20ebc7da8e4707be0ad4025807b0902093c237848b056608941e880cb00020094015800301de120407d81a90b8202e201dcf8b007609cc057809304b1014e012800305b212a43f88b43025640342fa821a809b00a401280170056000c7668ed701063b52022c029002e01140138e8480730ad4082810d090204b4200403584e6048a012c029009a00e406e80251e223cd40298de90002021c021889d0fae00d2029c56901ba3c4400080450086034c71d40258ad200140328025037e00043d58043012e390a01cc0dd002e3d3c78c80010fe20bec04b8e3e805301c401c80291e7a014c03380ed1ed9019e00181691ee6020c7b8860d00021ee2029c0391e7a3b3c7b780df057615a42dd86350e961d340298e40805300a47a840398052007c7a840298006008c0148071007212a47b84039804603240388def000a009414d8f6c805300140008299005207d40c1802d8532169c25040298b4e02da001c0510052036406d8f1b00a200a406d8ecf000600b400f80510052036c0028f631e7a0be43f886350e8205140bf8fb503723e3403386e71bde0ebc7b680c507be01a401c846f039203fc2188200805f007c02e8e89010a382a00dc42f0036068a016c02d0052036c074402d805a00a406d809a805b00a41e080db00460324002802501b2000401e8097005e08b443482e1015600b2017c02305320244017828709b6038a064c00101aa002a05bc26b094100a60148051057100a601480511df2005c77b402980520f0400087f105f6032405b8e2081ab08bc61640c9800a019401287f105f600040df83e11c4d02de02683e1016d00a60e28001003e00a477487a31df203b477d808d0fe20be40a28539075e05fc7328dd707be01ec15a824f009606a407d848109160acc11280cb017315e406a402183b6008205ac349069d02a625280b8805b3a2c2b487f1016a00b203ac00f09fe0e0202bc299001e08c43378075007f168c11885d5040e09940da403d801e0f8401f8568805f0644152801b88221514293801a801f015c2f2871f0b3200042c8800f005e03ac01e80271ce500f614887ff1bbd00be2cc8057001e02a4158859b06de179400b84050e3e00bc01e87ff1d1636f474a83ef111a1b1c5fb403d9e5211fc79586c70c022fda017c0171d261ffc793400f80ae179438f85990002074c06480f3001e00bc74b8dfd043e0444595842104e6071c727400f81e6032402b871f0b3200f40078e92807b00042cc859b00ae1c7c0648f7509062cac3388367007903ce06480570bca1c7c2cd859901e638041158e8a81e7032418885991ed903260df80f501e6015c2cd871f1d1617940008df31e3e0fbc0d280451656032470e40f5862203ce02b85e503a6054c17a405780ae03cc00f8f4e81e703d4079801f0b360f943f88551077103d6079801f0b363d542cc83111eb903ce00f85991ea6015c00f8f4f01d700042c8827a80af066c00f858f10d6015a074c0511ea1039e05e87910dca10cc7c040e584ca175206ac2d10ba5034e0e88e80819b120c05e40c9890a1be2008c16b00220592061c04d016f00dc79b40998a4239ca007c00f0b363a2c2c780988063003c2cd8e8b0b1e00c42c1800f0b363a2c2cc87f1016b1f5424187cd0ad6040a018c00f0b3200046df8e9700622cac0e04099802e160c743407f845a0d7c0f7405780fe15a202ac9ad001d009e02b8e8b0162003c74082f900ae3a2c058800f1d02017402a8e8f1c1603b474487c11d1a14e46dd80271cca141c383405780ae003c02e80550c6a3ed409c8e5901321f2202bc0551d1e1fc43ea801f1d02015c0838e8880af015c72c8b611805015e02b800e816302c406d801f1d02001443480b5025e005c0128405016e396c7498e671b7a047c1f782990c0e223450a40b78162007c74080b501b6166c7328b6109e6050c74640b58162001400f8e8110d2049a058c01f1d021adc00b8e850c2209ec744407584b6180c15081ee80ab14342628c25022611f402a86df00ea1052044cbd506e20222056c377021d025e1f0806480c3107c030408f8152023a005c22f0bca049c00581f3012e0c1c055c2870415024614c80908153066c03b408f811e0172048c1b506520f32047c169009902362cf817a810f0f8471d401d803a0b0203ec04d00b901de0e58001029d0186209808d08210136030804d012201f2026c061009a023c6f485a510d63a0404380771c75021e030804d0b4a21ac74080171ea201440e980a90f823d54241817d06722274214842d008a3c440b7824907aa12c41fb868f048e021a054c061009a023c6f482af1ea5023e26f85a5027a10a421680e509b2) (ReplayFast.packedGroup 6 0x1f0429b843c800b00840078001003e0174011800102d218d43a08fb51f1a119c0188039007a3b5401880010e823e5431788471fa200442d080c7027a108400286ab09f209e472a401180220cf47664031800218bc423875f17ba2c7476a8ed71b9200040188e5904f205d4355843b1d9900c600080c7004a009c0c681ab15ba05540c08ea0804f009c01d831d0d3a13d4018841280233adc75884a303020f2c1698421082a19242a28553002100f63178fd1007a031c01f8eb71d36020c758403f8ab2157c05980a91dbd00f601f803d1b6e374c1a98dc2807f3adc72a83531d3500f63178fd10ab2127c1d5855f016605147314039800205a475c800102d21d047c686351f6a119c6ea802505f2387a010cecf001f000400f805d02d2003c0108ed6801f003c0118ed30f823b52011c0031da10086007802100263b4a010c459000613d401080010fe20ebc315901b000a0b9421083c308221584353841705aa123405e4021802e3b32007c021001e00946e440218002007c02e8e150c6a3ed413184190d9e077431186b2801f000400f805d001b14e40004003804200060068003007a005c0618023007a000403e83e10812003a000c00d000600fc788800d000600f40478f5900723d541d88417017e097c0008258807300fc0068003007a005c30880130a1e3c4c01c8dd8807f1fc4006800305f638ea00ec4130a0a00745e1403d801a000c7a840018002029201dc0010a91004e00080128073000414840358002051a019c001022d00c60008166805b000404540298002115a013c001053d008e00089ac803b00040d940118002046a005c00108e9001e0008611091e190c27284768007007403282990cde001c02b80110005001e0118065003a025c0058299005200b4013814b0c5a001a013c0770cde034407c80b106de3a2c31a8825004e38344468e950d8e17a44e485e6804f009c70280fd1b7100b6032808101f200f2014c02300ca007404b800b00523e046fe80fd1c9d00a60328023003a025c00587f10faa03c420c8438800f0004032800b0532001a011c01d00ca005c1a1821f022200e42108273007a015c09b401d80ca16640078409003a087c088842104e61d043f390511ed90076032800f081217942cc81d305ea06fc1548dfc801b003400e4011845a168c072400d800200cc22c80230532074c01d800300860154008858f0b32166c01a8029001a09b4249863902b6104c20a84170842039c5ea8089019a126a014c459004600ec00180110b1e00d401480430066064427a850b0a060f5403080010b021164011859b0b3216442c78055099219cc01887f10fe61b242b48463008201ca008c00100861164011803b00060e7c1cb8033012e011c0c884f50a06062c0308581092a00fc022801100b2095403f802d00de1b24745856900960b7a022c0010076116401180970066011c02181910a0601842c0849509ea0154001822d031e0b8457b821100de1fc43ea87f3060a1abc28d86e50552374201fc459004600ec0198097008e010c0c8850300c2160427a82990cde000c12c803f08b2008c106822d0089012e0208062808b116424a820f00de037c357404380021164011803302961f1c59585a304be1fc43ea87f3060a016a01dc00108b2008c14c800f012e002c01d8007800e1f1c14381e104d60af410580a105c20f3c02f842b01ad00ee22c8023001e025c005803d00ae00cc6dd803b037e0fbc09f8e5a8077397c1148e928067000422c80230b520d0c10f8111165610841398033027200f402b82931cbe3844242830110b500e60008b2b0222087c2d48003073e00e403f84e304aa1522019c00102220a141a18459004626b414c803300720244050800304d600f402b80751b72085404c40398b5200d61cf82e1037900ce00084590046044410f84e3165616a438284850066000c14f8549045a0d7c12a81ef0b36037a019c343007a395200ec07d000200747a782a9135a37a200ec1d3003900a6295800e804b0004433401d803a017400089ad16560ed404e401d80ba0074136825f000226b474080251b5e1b746e3402580da0bdc709401d803a3a04761848506ce38ea00ec05d001a096412d86a3087e02b45c5828c800b1aac019869c80070e9419381b4800301440018029002e009400f805d000a00043a380ed0e5e3b343778dec800300940008029006a023400f801700ba00147b282971be1001600282d3004a00a400b8001006a007c02e808d0056000c06e80ef0072007401d8f651e3a067c0138187084210c41ea80430fb21f8c7da900508860762021c3cb078e127c1ef8677044a093a01dc021004900760148025003e005c000803500ba023400e8e3f01da390a00ec029004a007c00b805d01ba0074060804301da3c6201cc029004a007c000803500ba023406e82191e3a00e417c8e42807300a4012801f002e000401a805d0432023406e80031e3a3d940cf8e89042a03bc01c401d805200940008035011a037417c8f1c800b00940148017000200d400f805d011a037400280450096013c10a82191da23d9478e8e4300860bec0b8801d0ca21e7c1ef87370075013e025802901ba01140c28025003e000401a808d0056000c0fb80ef000a07fc029825f04b207541c0828905020e7c125867b05d6027c51c8a8d009e)) (q (ReplayFast.packedGroup 4 0x18cc7da8f951f1a04d423380210592075412f82cd03ba012400282b700661f042cb8007001e06dc01440078026141430880010056007c1668007032e00740e4868900f200246f840299e360514743401d800200ac00980290a0a19140e484650822007403c842100120f2c0168df50952375a010c001003e00dc31a8fb50e823e3423380030c6604d43178fd11f4e1fc4008800b0042077415b803105f63c7418281210b2e009a018c0330b2e0c140138def004a3902013c001005618440038163082e159c0c483be8043000400f80370c6a3ed43a08f8d08ce18cc09a8fa70fe20044005802b04be098c12c825b070200cc13982810b2e0ebc3a7866f07be08542ee85d70d26164c05a847d09b212541df841702c500460058001003e00dc00186350e823ed47c684670022033c6f98263004a3912008c6351f6a007c0ee87c905da3c7c01282f91c89002e0088aeb0762143c21084170c6a1d047d38f950796127c58c800a8023000400f80370006004401087c10c6a18bc7d38fd100470c140678f6e8043000431982f7026a3db2008c0010056007c01b80030c6a18ac3a08fb5163a3e34233800f03f63dcc6f7808302ea3be474380250356009a007c2f71ee1001600081f703fa176c04a84108007008400780030002007c02e80051da2) (q (ReplayFast.packedGroup 3 0x1fc43198fb51f1a002c6dd8025005d002e0008bed026a013401280191c85002600180070012000431a862f1fa218ac58e8fa70f82005c007800d001609e4035400b90a61084005400d800200ac1828f728017168409e40098006000400f805d0c6a18bc7e88fa7002e008a003c0050002000c00f805d000200ac0038017018e0fe42178295034613d431a87411f6a3e342338009004a006c09883f501460052004c001005637d40268df7014e37c2003c0070002076c7b24007801a16b401a8263019e10644568f670c6a1d3405e8fa7056e12140138f62800b004400580030002007c01b83c1005607dc31a87410fe2) (ReplayFast.packedGroup 1 0x28007001200043178fd10c6a3e9c7428003028a3c6407c83051ec50026000801f000e017400485390002007c02e86350e82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36713 : (runProg 6 (evenMask 217) (s36713,get4 s36713 0) p36713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h50 h51 h54 h55 h57 h67 h69 h74 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s36713 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z962 u3 3) u51 51),Z4992,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1865 u98 98),Z5800,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u55 (R u54 Z2841 54) 55),Z6871,(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩⟩,⟨⟨Z300,Z3993,Z300,Z300⟩,⟨(R u85 Z1177 85),Z5184,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u34 Z2141 34),(R (R Z6060 u25 25) u89 89),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3054,(R (R Z7096 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z541,Z4365,Z541,Z541⟩,⟨(R u32 Z1430 32),Z5370,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u101 Z2329 101),Z6284,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7352 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z697,Z4733,Z697,Z697⟩,⟨(R u96 Z1605 96),Z5649,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2481 112),Z6576,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,Z7776,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3799,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1005,Z5058,Z1005,Z1005⟩,⟨Z1977,Z5849,Z1977,Z1977⟩,⟨Z2962,Z6919,Z2962,Z2962⟩⟩,⟨⟨Z335,Z4065,Z335,Z335⟩,⟨(R u32 Z1221 32),Z5230,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2198,Z6112,Z2198,Z2198⟩,⟨Z3103,(R Z7179 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z573,Z4465,Z573,Z573⟩,⟨(R (R Z1488 u21 21) u25 25),Z5413,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2363 48),Z6344,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,(R (R Z7442 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z745,Z4819,Z745,Z745⟩,⟨(R u96 Z1649 96),Z5696,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2604 113),Z6668,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1029,Z5083,Z1029,Z1029⟩,⟨(R u48 Z2048 48),(R Z5887 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2995,(R (R Z6985 u25 25) u89 89),Z2995,Z2995⟩⟩,⟨⟨Z378,Z4161,Z378,Z378⟩,⟨Z1333,Z5272,Z1333,Z1333⟩,⟨Z2231,Z6168,Z2231,Z2231⟩,⟨(R Z3156 u117 117),(R Z7212 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z626,Z4573,Z626,Z626⟩,⟨(R u32 Z1532 32),Z5524,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),Z6400,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3385,(R (R Z7519 u25 25) u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4877,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5733,Z1765,Z1765⟩,⟨Z2663,Z6742,Z2663,Z2663⟩,Z3615⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3870,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u54 Z1111 54),Z5141,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6002,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3031,(R Z7050 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z471,Z4249,Z471,Z471⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨(R u112 Z2269 112),(R Z6222 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u55 Z3222 55),(R Z7272 u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z660,Z4661,Z660,Z660⟩,⟨(R u32 Z1573 32),Z5573,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2457 48),Z6444,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3428,Z7617,Z3428,Z3428⟩⟩,⟨⟨Z921,Z4927,Z921,Z921⟩,⟨(R u34 Z1819 34),Z5765,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u54 Z2749 54),(R (R Z6795 u25 25) u89 89),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,Z5002,Z980,Z980⟩,⟨Z1869,Z5815,Z1869,Z1869⟩,⟨(R (R Z2890 u118 118) u119 119),Z6888,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z308,Z4009,Z308,Z308⟩,⟨(R u85 Z1188 85),Z5191,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u34 Z2154 34),Z6078,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3080,(R (R Z7122 u25 25) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z548,Z4397,Z548,Z548⟩,⟨(R u96 Z1444 96),Z5378,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u101 Z2335 101),Z6292,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3319,Z7402,Z3319,Z3319⟩⟩,⟨⟨Z721,Z4751,Z721,Z721⟩,⟨(R u32 Z1627 32),Z5661,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2485 112),Z6592,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3465⟩⟩,⟨⟨⟨Z181,Z3813,Z181,Z181⟩,⟨Z1015,Z5063,Z1015,Z1015⟩,⟨(R u101 Z2004 101),Z5856,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2978,Z6930,Z2978,Z2978⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4085,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1235 96),Z5237,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2209,(R (R Z6126 u25 25) u89 89),Z2209,Z2209⟩,⟨Z3109,(R Z7187 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z599,Z4489,Z599,Z599⟩,⟨(R u85 Z1501 85),Z5436,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2377 112),(R (R Z6357 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3351,Z7458,Z3351,Z3351⟩⟩,⟨⟨Z749,Z4839,Z749,Z749⟩,⟨(R u96 Z1653 96),Z5702,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2617 113),Z6704,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3528⟩⟩,⟨⟨⟨Z247,Z3856,Z247,Z247⟩,⟨Z1036,Z5105,Z1036,Z1036⟩,⟨(R u112 Z2064 112),Z5956,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2999,(R (R Z6991 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z385,Z4181,Z385,Z385⟩,⟨(R Z1355 u89 89),Z5289,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2237,(R Z6176 u74 74),Z2237,Z2237⟩,⟨(R u54 Z3166 54),(R Z7221 u74 74),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z634,Z4589,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5540,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2409 48),(R (R Z6408 u25 25) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3393,Z7536,Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4899,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5743,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2670,(R (R (R Z6753 u25 25) u74 74) u89 89),Z2670,Z2670⟩,Z3619⟩⟩,⟨⟨⟨Z287,Z3875,Z287,Z287⟩,⟨(R u85 Z1124 85),Z5145,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2116,Z6018,Z2116,Z2116⟩,⟨Z3041,Z7061,Z3041,Z3041⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4285,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1406,Z5336,Z1406,Z1406⟩,⟨(R u112 Z2279 112),Z6236,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3258 u119 119),(R (R Z7309 u25 25) u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z668 u69 69),Z4681,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1577 32),Z5583,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2466 48),(R (R Z6500 u25 25) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3436,(R (R Z7703 u25 25) u89 89),Z3436,Z3436⟩⟩,⟨⟨Z925,Z4940,Z925,Z925⟩,⟨Z1824,Z5771,Z1824,Z1824⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R (R Z6807 u25 25) u89 89),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨(R (R Z986 u67 67) u81 81),Z5014,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5826,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u113 Z2927 113),Z6895,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z315,Z4025,Z315,Z315⟩,⟨(R u32 Z1203 32),Z5202,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2168,Z6094,Z2168,Z2168⟩,⟨Z3087,Z7138,Z3087,Z3087⟩⟩,⟨⟨Z557,Z4413,Z557,Z557⟩,⟨(R u96 Z1451 96),Z5393,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2340,(R (R Z6308 u25 25) u89 89),Z2340,Z2340⟩,⟨Z3323,(R (R Z7412 u25 25) u89 89),Z3323,Z3323⟩⟩,⟨⟨Z736,Z4774,Z736,Z736⟩,⟨(R u32 Z1632 32),Z5669,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2508 113),Z6630,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩⟩,⟨⟨⟨Z185,Z3820,Z185,Z185⟩,⟨Z1019,Z5069,Z1019,Z1019⟩,⟨(R u101 Z2018 101),Z5862,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2986,Z6939,Z2986,Z2986⟩⟩,⟨⟨Z354,Z4117,Z354,Z354⟩,⟨(R u96 Z1242 96),Z5253,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2223,Z6144,Z2223,Z2223⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7193 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4509,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1515 u89 89),Z5480,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2387 112),Z6366,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3359,Z7477,Z3359,Z3359⟩⟩,⟨⟨Z768,Z4859,Z768,Z768⟩,⟨(R u96 Z1657 96),Z5712,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2646,(R (R Z6720 u25 25) u89 89),Z2646,Z2646⟩,Z3566⟩⟩,⟨⟨⟨Z256,Z3861,Z256,Z256⟩,⟨Z1040,Z5127,Z1040,Z1040⟩,⟨(R u112 Z2071 112),Z5966,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3018,Z7019,Z3018,Z3018⟩⟩,⟨⟨Z400,Z4205,Z400,Z400⟩,⟨(R Z1359 u74 74),Z5303,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2248 48),(R Z6184 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,(R (R (R Z7242 u25 25) u74 74) u89 89),Z3181,Z3181⟩⟩,⟨⟨(R Z644 u9 9),Z4617,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1556 96),Z5558,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),Z6422,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,(R (R Z7581 u25 25) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4909,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,Z5747,Z1799,Z1799⟩,⟨Z2674,(R Z6761 u74 74),Z2674,Z2674⟩,Z3635⟩⟩,⟨⟨⟨Z291,Z3881,Z291,Z291⟩,⟨(R Z1147 u118 118),Z5150,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2128,Z6030,Z2128,Z2128⟩,⟨Z3045,Z7075,Z3045,Z3045⟩⟩,⟨⟨Z518,Z4317,Z518,Z518⟩,⟨(R Z1410 u89 89),Z5357,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2286 112),Z6244,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3262 u119 119),(R (R Z7321 u25 25) u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z676,Z4701,Z676,Z676⟩,⟨(R u32 Z1581 32),Z5597,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2473 112),(R (R Z6512 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3443,(R (R Z7716 u25 25) u89 89),Z3443,Z3443⟩⟩,⟨⟨(R Z932 u81 81),Z4956,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1843,Z5778,Z1843,Z1843⟩,⟨(R u55 Z2796 55),(R (R Z6833 u25 25) u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨Z161,Z3774,Z161,Z161⟩,⟨Z993,Z5028,Z993,Z993⟩,⟨(R u54 (R u34 Z1943 34) 54),Z5836,(R u54 (R u34 Z1943 34) 54),(R u54 (R u34 Z1943 34) 54)⟩,⟨(R Z2942 u89 89),(R Z6910 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z322 u3 3),Z4041,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1215 32),Z5221,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6104 u74 74),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3098,Z7155,Z3098,Z3098⟩⟩,⟨⟨(R Z563 u67 67),Z4445,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1458 96),Z5404,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2351 48),Z6328,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,(R (R Z7435 u25 25) u89 89),Z3327,Z3327⟩⟩,⟨⟨Z740,Z4780,Z740,Z740⟩,⟨(R u96 Z1645 96),Z5683,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2552 113),Z6648,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3824,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1024,Z5076,Z1024,Z1024⟩,⟨(R u48 Z2039 48),Z5869,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,Z6952,Z2991,Z2991⟩⟩,⟨⟨Z365,Z4141,Z365,Z365⟩,⟨Z1325,Z5266,Z1325,Z1325⟩,⟨Z2227,Z6160,Z2227,Z2227⟩,⟨Z3150,(R Z7201 u74 74),Z3150,Z3150⟩⟩,⟨⟨Z618,Z4537,Z618,Z618⟩,⟨(R u32 Z1522 32),Z5508,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2401,Z6380,Z2401,Z2401⟩,⟨Z3378,Z7494,Z3378,Z3378⟩⟩,⟨⟨Z774,Z4865,Z774,Z774⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5724,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6733,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3589⟩⟩,⟨⟨⟨Z263,Z3866,Z263,Z263⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5134,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2083,(R (R Z5986 u25 25) u89 89),Z2083,Z2083⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7042 u25 25) u74 74) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4229,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1380,Z5307,Z1380,Z1380⟩,⟨(R u48 Z2255 48),(R Z6198 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3206 u118 118),(R Z7258 u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z651,Z4637,Z651,Z651⟩,⟨(R u96 Z1560 96),Z5564,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2434 112),Z6428,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3420,(R (R Z7587 u25 25) u89 89),Z3420,Z3420⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4916,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5752,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2678,Z6780,Z2678,Z2678⟩,Z3642⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3977,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u55 Z1167 55),Z5173,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2134 u97 97),Z6040,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3049,Z7086,Z3049,Z3049⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4345,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5363,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2314,Z6268,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7346 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z680,Z4717,Z680,Z680⟩,⟨(R u96 Z1601 96),Z5624,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2477 112),(R (R Z6528 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3451,(R (R Z7722 u25 25) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z941,Z4981,Z941,Z941⟩,⟨Z1853,Z5785,Z1853,Z1853⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6849,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3759,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z967,Z4996,Z967,Z967⟩,⟨(R Z1866 u98 98),Z5801,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u55 (R u54 Z2844 54) 55),(R Z6884 u74 74),(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩⟩,⟨⟨Z302,Z3997,Z302,Z302⟩,⟨Z1180,Z5185,Z1180,Z1180⟩,⟨(R u34 Z2144 34),Z6066,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3075,Z7100,Z3075,Z3075⟩⟩,⟨⟨Z542,Z4369,Z542,Z542⟩,⟨(R u32 Z1431 32),Z5374,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u101 Z2330 101),Z6286,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7385,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z705,Z4734,Z705,Z705⟩,⟨(R u96 Z1606 96),Z5652,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2482 112),Z6578,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3460,Z7779,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z178,Z3800,Z178,Z178⟩,⟨Z1008,Z5060,Z1008,Z1008⟩,⟨(R u55 Z1983 55),Z5850,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨Z2965,(R (R Z6921 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z336,Z4069,Z336,Z336⟩,⟨Z1224,Z5231,Z1224,Z1224⟩,⟨Z2203,Z6114,Z2203,Z2203⟩,⟨Z3104,(R Z7181 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z588,Z4477,Z588,Z588⟩,⟨(R Z1490 u21 21),Z5414,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2364 48),Z6346,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R (R Z7443 u25 25) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z746,Z4822,Z746,Z746⟩,⟨(R u96 Z1650 96),Z5697,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2605 113),Z6670,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3848,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1030,Z5091,Z1030,Z1030⟩,⟨(R u48 Z2050 48),Z5891,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2996,(R (R Z6986 u25 25) u89 89),Z2996,Z2996⟩⟩,⟨⟨Z379,Z4165,Z379,Z379⟩,⟨Z1348,Z5280,Z1348,Z1348⟩,⟨Z2232,(R Z6170 u74 74),Z2232,Z2232⟩,⟨(R Z3157 u117 117),(R (R (R Z7216 u25 25) u74 74) u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z627,Z4577,Z627,Z627⟩,⟨(R u32 Z1533 32),Z5526,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2406 48),(R (R Z6405 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3386,(R (R Z7520 u25 25) u89 89),Z3386,Z3386⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4879,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5738,Z1770,Z1770⟩,⟨Z2664,(R Z6748 u74 74),Z2664,Z2664⟩,Z3616⟩⟩,⟨⟨⟨Z284,Z3871,Z284,Z284⟩,⟨(R u54 Z1114 54),Z5142,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6004,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R Z7051 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z472,Z4253,Z472,Z472⟩,⟨Z1395,Z5332,Z1395,Z1395⟩,⟨(R u112 Z2273 112),(R Z6224 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u55 Z3226 55),(R Z7280 u74 74),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z663,Z4665,Z663,Z663⟩,⟨(R u32 Z1574 32),Z5574,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2461 48),Z6446,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3430,(R (R Z7698 u25 25) u89 89),Z3430,Z3430⟩⟩,⟨⟨Z922,Z4932,Z922,Z922⟩,⟨(R u34 Z1820 34),Z5766,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u54 Z2750 54),Z6799,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z983 u67 67) u81 81),Z5007,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1870 u98 98),Z5816,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2892 u118 118),(R (R Z6890 u25 25) u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z309,Z4013,Z309,Z309⟩,⟨Z1191,Z5192,Z1191,Z1191⟩,⟨(R u34 Z2156 34),Z6080,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3081,(R (R Z7125 u25 25) u89 89),Z3081,Z3081⟩⟩,⟨⟨Z550,Z4401,Z550,Z550⟩,⟨(R u96 Z1445 96),Z5380,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u101 Z2336 101),Z6294,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3320,Z7404,Z3320,Z3320⟩⟩,⟨⟨(R Z723 u74 74),Z4757,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1628 32),Z5662,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2487 112),Z6596,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3467⟩⟩,⟨⟨⟨Z182,Z3816,Z182,Z182⟩,⟨Z1016,Z5066,Z1016,Z1016⟩,⟨(R u101 Z2007 101),Z5857,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2983,Z6932,Z2983,Z2983⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4093,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1236 96),Z5241,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2212,(R (R Z6128 u25 25) u89 89),Z2212,Z2212⟩,⟨Z3115,(R Z7188 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z600,Z4497,Z600,Z600⟩,⟨(R u85 Z1506 85),Z5453,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2378 112),(R (R Z6358 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3352,Z7460,Z3352,Z3352⟩⟩,⟨⟨Z761,Z4843,Z761,Z761⟩,⟨(R u96 Z1654 96),Z5704,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2626 u119 119),Z6710,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3539⟩⟩,⟨⟨⟨Z249,Z3858,Z249,Z249⟩,⟨Z1037,Z5122,Z1037,Z1037⟩,⟨(R u112 Z2065 112),Z5958,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3005,Z7002,Z3005,Z3005⟩⟩,⟨⟨Z386,Z4185,Z386,Z386⟩,⟨(R (R Z1356 u74 74) u89 89),Z5291,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2238,(R Z6178 u74 74),Z2238,Z2238⟩,⟨(R u54 Z3167 54),(R Z7224 u74 74),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R Z639 u9 9),Z4597,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1547 96),Z5541,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),Z6414,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,Z7546,Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4900,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5744,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2671,(R Z6755 u74 74),Z2671,Z2671⟩,Z3620⟩⟩,⟨⟨⟨Z288,Z3878,Z288,Z288⟩,⟨(R u85 Z1126 85),Z5146,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2121,Z6020,Z2121,Z2121⟩,⟨Z3042,Z7068,Z3042,Z3042⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4289,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1407 u89 89),Z5339,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2280 112),Z6238,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3259 u119 119),Z7313,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z669 u69 69),Z4685,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1578 32),Z5585,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2467 48),(R (R Z6506 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3437,(R (R Z7704 u25 25) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z926,Z4942,Z926,Z926⟩,⟨Z1828,Z5772,Z1828,Z1828⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6811,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨Z158,Z3769,Z158,Z158⟩,⟨(R (R Z988 u67 67) u81 81),Z5015,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5827,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u113 Z2930 113),(R Z6904 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z316,Z4029,Z316,Z316⟩,⟨(R u32 Z1209 32),Z5203,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2183 u98 98),Z6098,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3092,Z7139,Z3092,Z3092⟩⟩,⟨⟨(R Z559 u67 67),Z4417,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1452 96),Z5394,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u101 Z2341 101),Z6314,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3324,Z7414,Z3324,Z3324⟩⟩,⟨⟨Z737,Z4776,Z737,Z737⟩,⟨(R u32 Z1642 32),Z5671,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2512 113),Z6632,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3493⟩⟩,⟨⟨⟨Z186,Z3821,Z186,Z186⟩,⟨Z1021,Z5070,Z1021,Z1021⟩,⟨Z2021,Z5864,Z2021,Z2021⟩,⟨Z2988,Z6940,Z2988,Z2988⟩⟩,⟨⟨Z356,Z4121,Z356,Z356⟩,⟨(R u96 Z1245 96),Z5257,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2224,Z6146,Z2224,Z2224⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7196 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4521,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1519,Z5482,Z1519,Z1519⟩,⟨(R u112 Z2388 112),Z6374,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3361,Z7478,Z3361,Z3361⟩⟩,⟨⟨Z771,Z4861,Z771,Z771⟩,⟨(R u96 Z1658 96),Z5713,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2647,Z6724,Z2647,Z2647⟩,Z3572⟩⟩,⟨⟨⟨Z257,Z3862,Z257,Z257⟩,⟨Z1041,Z5128,Z1041,Z1041⟩,⟨(R u112 Z2073 112),Z5968,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7024,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z403,Z4213,Z403,Z403⟩,⟨Z1360,Z5304,Z1360,Z1360⟩,⟨(R u48 Z2249 48),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3190,(R (R (R Z7245 u25 25) u74 74) u89 89),Z3190,Z3190⟩⟩,⟨⟨Z645,Z4625,Z645,Z645⟩,⟨(R u96 Z1557 96),Z5560,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2431 112),Z6423,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3412,(R (R Z7582 u25 25) u89 89),Z3412,Z3412⟩⟩,⟨⟨Z883,Z4910,Z883,Z883⟩,⟨Z1808,Z5748,Z1808,Z1808⟩,⟨Z2675,(R Z6762 u74 74),Z2675,Z2675⟩,Z3637⟩⟩,⟨⟨⟨Z292,Z3885,Z292,Z292⟩,⟨Z1148,Z5152,Z1148,Z1148⟩,⟨(R Z2130 u97 97),(R Z6034 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3046,Z7076,Z3046,Z3046⟩⟩,⟨⟨Z519,Z4321,Z519,Z519⟩,⟨Z1411,Z5359,Z1411,Z1411⟩,⟨(R u112 Z2287 112),(R (R Z6250 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,Z7325,Z3264,Z3264⟩⟩,⟨⟨Z677,Z4705,Z677,Z677⟩,⟨(R u32 Z1582 32),Z5603,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2474 112),(R (R Z6522 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3445,(R (R Z7717 u25 25) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R Z933 u81 81),Z4969,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1850,Z5779,Z1850,Z1850⟩,⟨(R u55 Z2797 55),(R (R Z6836 u25 25) u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3793,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z996,Z5040,Z996,Z996⟩,⟨(R u101 Z1954 101),Z5837,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2946,(R Z6911 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R Z323 u3 3),Z4045,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1216 32),Z5225,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6106,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3099,(R Z7173 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R Z564 u67 67),Z4453,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1463,Z5405,Z1463,Z1463⟩,⟨(R u48 Z2352 48),Z6338,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R (R Z7437 u25 25) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z741,Z4789,Z741,Z741⟩,⟨(R u96 Z1646 96),Z5684,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2557 113),Z6650,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3500⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3825,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1025,Z5077,Z1025,Z1025⟩,⟨(R u48 Z2044 48),Z5870,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2992,(R (R Z6960 u25 25) u89 89),Z2992,Z2992⟩⟩,⟨⟨Z374,Z4149,Z374,Z374⟩,⟨Z1327,Z5267,Z1327,Z1327⟩,⟨Z2228,Z6162,Z2228,Z2228⟩,⟨(R Z3152 u117 117),(R Z7202 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z620,Z4545,Z620,Z620⟩,⟨(R u32 Z1523 32),Z5511,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),Z6390,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3380,(R (R Z7513 u25 25) u89 89),Z3380,Z3380⟩⟩,⟨⟨Z775,Z4866,Z775,Z775⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5726,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6737 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3591⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3867,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5137,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2084,(R (R Z5988 u25 25) u89 89),Z2084,Z2084⟩,⟨Z3026,(R Z7044 u74 74),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z447 65),Z4237,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1382 u25 25),Z5308,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2259 48),(R Z6208 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3208 u118 118),(R Z7259 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z654,Z4641,Z654,Z654⟩,⟨(R u96 Z1561 96),Z5565,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2435 112),Z6438,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3424,Z7598,Z3424,Z3424⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4921,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5757,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2679,(R (R Z6782 u25 25) u89 89),Z2679,Z2679⟩,Z3644⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3981,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u55 Z1168 55),Z5179,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R Z2135 u97 97),Z6042,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3050,Z7088,Z3050,Z3050⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4349,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5365,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2319 u37 37),Z6270,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7347 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z693,Z4721,Z693,Z693⟩,⟨(R u96 Z1602 96),Z5628,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2478 112),(R (R Z6530 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3452,(R (R Z7730 u25 25) u89 89),Z3452,Z3452⟩⟩,⟨⟨(R Z958 u51 51),Z4984,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1854,Z5787,Z1854,Z1854⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6850,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z4999,Z969,Z969⟩,⟨(R Z1867 u98 98),Z5810,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6886,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z303,Z4001,Z303,Z303⟩,⟨(R u85 Z1185 85),Z5186,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u34 Z2145 34),Z6074,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3077,(R (R Z7119 u25 25) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z544,Z4373,Z544,Z544⟩,⟨(R u32 Z1432 32),Z5375,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u101 Z2332 101),Z6288,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3317,Z7398,Z3317,Z3317⟩⟩,⟨⟨(R Z718 u74 74),Z4741,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1607 96),Z5657,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2483 112),Z6580,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3462,Z7820,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z179,Z3810,Z179,Z179⟩,⟨Z1010,Z5061,Z1010,Z1010⟩,⟨(R u55 Z1996 55),Z5852,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6925,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z346,Z4077,Z346,Z346⟩,⟨(R u96 Z1229 96),Z5234,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2204,Z6118,Z2204,Z2204⟩,⟨Z3105,(R Z7182 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z590,Z4481,Z590,Z590⟩,⟨(R (R Z1491 u21 21) u25 25),Z5416,(R (R Z1491 u21 21) u25 25),(R (R Z1491 u21 21) u25 25)⟩,⟨(R u112 Z2375 112),Z6348,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,Z7454,Z3339,Z3339⟩⟩,⟨⟨Z747,Z4825,Z747,Z747⟩,⟨(R u96 Z1651 96),Z5700,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2615 113),Z6672,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3854,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1031,Z5097,Z1031,Z1031⟩,⟨(R u112 Z2058 112),Z5918,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2997,(R (R Z6989 u25 25) u89 89),Z2997,Z2997⟩⟩,⟨⟨Z380,Z4169,Z380,Z380⟩,⟨Z1351,Z5286,Z1351,Z1351⟩,⟨Z2235,(R Z6172 u74 74),Z2235,Z2235⟩,⟨Z3158,(R Z7218 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z628,Z4581,Z628,Z628⟩,⟨(R u32 Z1534 32),Z5529,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2407 48),(R (R Z6406 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3388,(R (R Z7521 u25 25) u89 89),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4880,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5741,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2666,(R Z6750 u74 74),Z2666,Z2666⟩,Z3617⟩⟩,⟨⟨⟨Z285,Z3873,Z285,Z285⟩,⟨(R Z1116 u21 21),Z5143,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2110,Z6006,Z2110,Z2110⟩,⟨Z3035,(R (R Z7057 u25 25) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z475,Z4269,Z475,Z475⟩,⟨Z1403,Z5333,Z1403,Z1403⟩,⟨(R u112 Z2274 112),(R Z6228 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u55 Z3228 55),Z7294,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z665 u69 69),Z4669,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1575 32),Z5576,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2462 48),Z6448,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,(R (R Z7699 u25 25) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z923,Z4936,Z923,Z923⟩,⟨(R u34 Z1821 34),Z5767,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u54 Z2754 54),Z6800,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z984 u81 81),Z5012,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u101 Z1899 101),Z5824,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u113 Z2921 113),Z6892,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z310,Z4017,Z310,Z310⟩,⟨(R Z1199 u119 119),Z5196,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2159,Z6090,Z2159,Z2159⟩,⟨Z3082,(R (R Z7126 u25 25) u89 89),Z3082,Z3082⟩⟩,⟨⟨Z551,Z4405,Z551,Z551⟩,⟨(R u96 Z1446 96),Z5381,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u101 Z2338 101),Z6298,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3321,Z7405,Z3321,Z3321⟩⟩,⟨⟨Z724,Z4758,Z724,Z724⟩,⟨(R u32 Z1629 32),Z5666,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6598,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3488⟩⟩,⟨⟨⟨Z183,Z3817,Z183,Z183⟩,⟨Z1017,Z5067,Z1017,Z1017⟩,⟨(R u101 Z2014 101),Z5859,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2984,Z6933,Z2984,Z2984⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4105,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1238 96),Z5242,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2217,Z6134,Z2217,Z2217⟩,⟨Z3121,(R Z7189 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z611,Z4501,Z611,Z611⟩,⟨(R u85 Z1507 85),Z5459,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2385 112),(R (R Z6359 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3355,Z7468,Z3355,Z3355⟩⟩,⟨⟨Z762,Z4848,Z762,Z762⟩,⟨(R u96 Z1655 96),Z5706,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2628,Z6712,Z2628,Z2628⟩,Z3545⟩⟩,⟨⟨⟨Z251,Z3859,Z251,Z251⟩,⟨Z1038,Z5125,Z1038,Z1038⟩,⟨(R u112 Z2067 112),(R Z5962 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3006,Z7006,Z3006,Z3006⟩⟩,⟨⟨Z391,Z4197,Z391,Z391⟩,⟨(R (R Z1357 u74 74) u89 89),Z5293,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2240,(R Z6180 u74 74),Z2240,Z2240⟩,⟨(R u54 Z3175 54),(R (R (R Z7239 u25 25) u74 74) u89 89),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R Z640 u9 9),Z4605,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1548 96),Z5543,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),Z6416,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,Z7549,Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4903,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z5745,Z1796,Z1796⟩,⟨Z2672,(R Z6757 u74 74),Z2672,Z2672⟩,Z3632⟩⟩,⟨⟨⟨Z289,Z3879,Z289,Z289⟩,⟨(R u85 Z1127 85),Z5147,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2122,Z6022,Z2122,Z2122⟩,⟨Z3043,Z7069,Z3043,Z3043⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4297,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1408 u89 89),Z5342,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2281 112),Z6240,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3260,Z7314,Z3260,Z3260⟩⟩,⟨⟨(R Z670 u69 69),Z4689,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1579 32),Z5586,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2471 48),(R (R Z6508 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3439,(R (R Z7712 u25 25) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R Z930 u81 81),Z4945,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u34 Z1833 34),Z5775,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R Z6830 u25 25) u89 89),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨Z159,Z3771,Z159,Z159⟩,⟨Z989,Z5017,Z989,Z989⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5832,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u113 Z2933 113),(R (R (R Z6906 u25 25) u74 74) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z320,Z4033,Z320,Z320⟩,⟨(R u32 Z1210 32),Z5211,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6100,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3093,Z7144,Z3093,Z3093⟩⟩,⟨⟨(R Z560 u67 67),Z4421,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1456 96),Z5395,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2344,Z6322,Z2344,Z2344⟩,⟨Z3325,Z7416,Z3325,Z3325⟩⟩,⟨⟨Z738,Z4778,Z738,Z738⟩,⟨(R u96 Z1643 96),Z5679,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6642,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3495⟩⟩,⟨⟨⟨Z187,Z3822,Z187,Z187⟩,⟨Z1022,Z5071,Z1022,Z1022⟩,⟨(R Z2028 u119 119),Z5865,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2989,Z6946,Z2989,Z2989⟩⟩,⟨⟨Z357,Z4129,Z357,Z357⟩,⟨(R u96 Z1247 96),Z5263,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2225,Z6148,Z2225,Z2225⟩,⟨Z3141,(R Z7199 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z616,Z4529,Z616,Z616⟩,⟨(R u32 Z1520 32),Z5492,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2389 112),Z6376,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3372,(R (R Z7490 u25 25) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z772,Z4862,Z772,Z772⟩,⟨(R u34 Z1723 34),Z5714,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2648,Z6728,Z2648,Z2648⟩,Z3575⟩⟩,⟨⟨⟨Z261,Z3863,Z261,Z261⟩,⟨(R u85 Z1070 85),Z5132,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2074 112),Z5970,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7038 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z404,Z4217,Z404,Z404⟩,⟨Z1369,Z5305,Z1369,Z1369⟩,⟨(R u48 Z2253 48),(R (R (R Z6191 u25 25) u74 74) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3191,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3191,Z3191⟩⟩,⟨⟨Z648,Z4629,Z648,Z648⟩,⟨(R u96 Z1558 96),Z5562,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),Z6424,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3417,(R (R Z7585 u25 25) u89 89),Z3417,Z3417⟩⟩,⟨⟨Z894,Z4911,Z894,Z894⟩,⟨(R Z1812 u97 97),Z5749,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2676,(R Z6763 u74 74),Z2676,Z2676⟩,Z3639⟩⟩,⟨⟨⟨Z293,Z3886,Z293,Z293⟩,⟨(R u55 Z1155 55),Z5160,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z2131 u97 97),(R Z6036 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3047,Z7082,Z3047,Z3047⟩⟩,⟨⟨Z522,Z4333,Z522,Z522⟩,⟨(R Z1412 u89 89),Z5360,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2295,(R (R Z6252 u25 25) u89 89),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7326,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z678,Z4709,Z678,Z678⟩,⟨(R u96 Z1599 96),Z5610,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2475 112),(R (R Z6524 u25 25) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3446,(R (R Z7720 u25 25) u89 89),Z3446,Z3446⟩⟩,⟨⟨(R Z934 u81 81),Z4972,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1851,Z5783,Z1851,Z1851⟩,⟨(R u55 Z2807 55),(R (R Z6837 u25 25) u89 89),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3794,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z999,Z5053,Z999,Z999⟩,⟨(R u101 Z1959 101),Z5847,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2958,(R Z6914 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R Z326 u3 3),Z4057,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1218 32),Z5227,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6108,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3100,(R Z7174 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z565,Z4457,Z565,Z565⟩,⟨Z1466,Z5407,Z1466,Z1466⟩,⟨(R u48 Z2360 48),Z6340,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,(R (R Z7438 u25 25) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z742,Z4792,Z742,Z742⟩,⟨(R u96 Z1647 96),Z5692,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2574 u98 98) u118 118),Z6652,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,Z3501⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3830,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1027,Z5078,Z1027,Z1027⟩,⟨(R u48 Z2045 48),Z5871,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2993,Z6964,Z2993,Z2993⟩⟩,⟨⟨Z375,Z4153,Z375,Z375⟩,⟨(R Z1328 u25 25),Z5269,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2229,Z6164,Z2229,Z2229⟩,⟨(R Z3153 u117 117),(R (R (R Z7204 u25 25) u74 74) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z621,Z4549,Z621,Z621⟩,⟨(R u32 Z1530 32),Z5513,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),Z6392,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3382,(R (R Z7515 u25 25) u89 89),Z3382,Z3382⟩⟩,⟨⟨Z777,Z4867,Z777,Z777⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5727,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6739,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3613⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3868,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5138,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5994,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3028,(R Z7046 u74 74),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z450 65),Z4241,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1384 u25 25),Z5309,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨(R u48 Z2260 48),(R Z6210 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3210 u118 118),(R Z7262 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z656,Z4645,Z656,Z656⟩,⟨Z1570,Z5569,Z1570,Z1570⟩,⟨(R u112 Z2436 112),Z6440,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3425,Z7612,Z3425,Z3425⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4924,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5760,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2680,Z6784,Z2680,Z2680⟩,Z3645⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3985,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1169 u21 21),Z5180,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2136,Z6050,Z2136,Z2136⟩,⟨Z3051,Z7089,Z3051,Z3051⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4353,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5368,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u101 Z2326 101),Z6272,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7350 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z694,Z4725,Z694,Z694⟩,⟨(R u96 Z1603 96),Z5634,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2479 112),(R (R Z6532 u25 25) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3454,(R (R Z7731 u25 25) u89 89),Z3454,Z3454⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4985,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1863,Z5788,Z1863,Z1863⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6863,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3761,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z971,Z5001,Z971,Z971⟩,⟨(R Z1868 u98 98),Z5813,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6887,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z304,Z4005,Z304,Z304⟩,⟨(R u85 Z1186 85),Z5189,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2146,Z6076,Z2146,Z2146⟩,⟨Z3078,(R (R Z7121 u25 25) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z545,Z4389,Z545,Z545⟩,⟨(R u96 Z1440 96),Z5376,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2333,Z6290,Z2333,Z2333⟩,⟨Z3318,(R (R Z7400 u25 25) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R Z720 u74 74),Z4750,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1608 96),Z5658,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2484 112),Z6590,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3463,Z7821,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z180,Z3811,Z180,Z180⟩,⟨Z1014,Z5062,Z1014,Z1014⟩,⟨(R Z1999 u37 37),Z5855,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6926,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4081,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1232 96),Z5235,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2205,Z6120,Z2205,Z2205⟩,⟨Z3108,(R Z7186 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z591,Z4485,Z591,Z591⟩,⟨(R u85 Z1500 85),Z5417,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2376 112),Z6350,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3341,Z7455,Z3341,Z3341⟩⟩,⟨⟨Z748,Z4828,Z748,Z748⟩,⟨(R u96 Z1652 96),Z5701,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2616 113),Z6702,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3514⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z3855,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨Z1035,Z5104,Z1035,Z1035⟩,⟨(R u112 Z2061 112),Z5954,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2998,(R (R Z6990 u25 25) u89 89),Z2998,Z2998⟩⟩,⟨⟨Z382,Z4173,Z382,Z382⟩,⟨(R (R Z1354 u74 74) u89 89),Z5288,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2236,(R Z6174 u74 74),Z2236,Z2236⟩,⟨(R u54 Z3163 54),(R Z7220 u74 74),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z632,Z4585,Z632,Z632⟩,⟨(R u32 Z1535 32),Z5537,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2408 48),(R (R Z6407 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3392,Z7532,Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4882,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5742,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2668,(R Z6751 u74 74),Z2668,Z2668⟩,Z3618⟩⟩,⟨⟨⟨Z286,Z3874,Z286,Z286⟩,⟨(R u85 Z1122 85),Z5144,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2113,Z6008,Z2113,Z2113⟩,⟨Z3037,Z7059,Z3037,Z3037⟩⟩,⟨⟨Z478,Z4281,Z478,Z478⟩,⟨Z1404,Z5334,Z1404,Z1404⟩,⟨(R u112 Z2275 112),Z6234,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3234,(R (R Z7296 u25 25) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z666 u69 69),Z4677,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1576 32),Z5581,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2465 48),(R (R Z6498 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3434,(R (R Z7702 u25 25) u89 89),Z3434,Z3434⟩⟩,⟨⟨Z924,Z4938,Z924,Z924⟩,⟨(R u34 Z1822 34),Z5768,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6803,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3765,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z985 u67 67) u81 81),Z5013,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5825,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u113 Z2924 113),Z6894,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z314,Z4021,Z314,Z314⟩,⟨Z1201,Z5198,Z1201,Z1201⟩,⟨Z2165,Z6092,Z2165,Z2165⟩,⟨Z3086,(R (R Z7127 u25 25) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z554,Z4409,Z554,Z554⟩,⟨(R u96 Z1450 96),Z5389,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u101 Z2339 101),(R (R Z6306 u25 25) u89 89),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3322,Z7408,Z3322,Z3322⟩⟩,⟨⟨Z735,Z4763,Z735,Z735⟩,⟨(R u32 Z1631 32),Z5668,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2506 113),Z6600,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3489⟩⟩,⟨⟨⟨Z184,Z3818,Z184,Z184⟩,⟨Z1018,Z5068,Z1018,Z1018⟩,⟨(R u101 Z2016 101),Z5861,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2985,(R (R Z6935 u25 25) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,⟨(R u96 Z1241 96),Z5248,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2218,Z6142,Z2218,Z2218⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z7191 u25 25) u74 74) u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4505,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u85 Z1512 85),Z5466,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2386 112),(R (R Z6360 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3357,Z7476,Z3357,Z3357⟩⟩,⟨⟨Z767,Z4854,Z767,Z767⟩,⟨(R u96 Z1656 96),Z5707,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2645,Z6718,Z2645,Z2645⟩,Z3564⟩⟩,⟨⟨⟨Z255,Z3860,Z255,Z255⟩,⟨Z1039,Z5126,Z1039,Z1039⟩,⟨(R u112 Z2070 112),(R Z5964 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3009,Z7016,Z3009,Z3009⟩⟩,⟨⟨Z392,Z4201,Z392,Z392⟩,⟨(R (R Z1358 u74 74) u89 89),Z5298,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2247 48),(R Z6182 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u54 Z3176 54),(R (R (R Z7241 u25 25) u74 74) u89 89),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R Z643 u9 9),Z4613,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1549 96),Z5547,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),Z6421,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,(R (R Z7579 u25 25) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4904,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1797,Z5746,Z1797,Z1797⟩,⟨Z2673,(R Z6758 u74 74),Z2673,Z2673⟩,Z3633⟩⟩,⟨⟨⟨Z290,Z3880,Z290,Z290⟩,⟨(R u85 Z1129 85),Z5148,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2125,Z6026,Z2125,Z2125⟩,⟨Z3044,(R (R Z7071 u25 25) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z512,Z4301,Z512,Z512⟩,⟨(R Z1409 u89 89),Z5353,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2285 112),Z6242,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3261 u119 119),Z7317,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z671,Z4693,Z671,Z671⟩,⟨(R u32 Z1580 32),Z5592,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2472 112),(R (R Z6510 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3441,(R (R Z7715 u25 25) u89 89),Z3441,Z3441⟩⟩,⟨⟨(R Z931 u81 81),Z4946,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u34 Z1834 34),Z5776,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u55 Z2795 55),(R (R Z6832 u25 25) u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨Z160,Z3773,Z160,Z160⟩,⟨Z992,Z5020,Z992,Z992⟩,⟨Z1924,Z5833,Z1924,Z1924⟩,⟨(R u113 Z2936 113),(R Z6908 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z321 u3 3),Z4037,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1212 32),Z5217,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2185 u74 74),(R Z6102 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3094,Z7152,Z3094,Z3094⟩⟩,⟨⟨(R Z562 u67 67),Z4429,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1457 96),Z5396,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2349 48),Z6326,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,Z7420,Z3326,Z3326⟩⟩,⟨⟨Z739,Z4779,Z739,Z739⟩,⟨(R u96 Z1644 96),Z5681,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2550 113),Z6644,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3823,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1023,Z5072,Z1023,Z1023⟩,⟨(R u48 Z2035 48),Z5868,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2990,(R (R Z6948 u25 25) u89 89),Z2990,Z2990⟩⟩,⟨⟨Z359,Z4137,Z359,Z359⟩,⟨Z1307,Z5265,Z1307,Z1307⟩,⟨Z2226,Z6158,Z2226,Z2226⟩,⟨Z3147,(R Z7200 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R Z617 u74 74),Z4533,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1521 32),Z5505,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2390 112),Z6378,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3375,Z7492,Z3375,Z3375⟩⟩,⟨⟨Z773,Z4863,Z773,Z773⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5720,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6731 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3578⟩⟩,⟨⟨⟨Z262,Z3864,Z262,Z262⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5133,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2076 112),Z5974,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7039 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z405,Z4221,Z405,Z405⟩,⟨Z1370,Z5306,Z1370,Z1370⟩,⟨(R u48 Z2254 48),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3205 u118 118),(R (R (R Z7247 u25 25) u74 74) u89 89),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z650,Z4633,Z650,Z650⟩,⟨(R u96 Z1559 96),Z5563,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2433 112),Z6426,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3418,(R (R Z7586 u25 25) u89 89),Z3418,Z3418⟩⟩,⟨⟨(R Z904 u2 2),Z4915,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5751,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2677,(R (R Z6768 u25 25) u89 89),Z2677,Z2677⟩,Z3641⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3973,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u55 Z1166 55),Z5164,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R Z2133 u97 97),Z6038,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3048,(R (R Z7084 u25 25) u89 89),Z3048,Z3048⟩⟩,⟨⟨Z531,Z4337,Z531,Z531⟩,⟨(R u32 Z1414 32),Z5362,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2307,Z6260,Z2307,Z2307⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7344 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z679,Z4713,Z679,Z679⟩,⟨(R u96 Z1600 96),Z5618,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2476 112),(R (R Z6526 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3447,(R (R Z7721 u25 25) u89 89),Z3447,Z3447⟩⟩,⟨⟨Z936,Z4979,Z936,Z936⟩,⟨Z1852,Z5784,Z1852,Z1852⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R (R Z6838 u25 25) u89 89),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3795,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1001,Z5056,Z1001,Z1001⟩,⟨(R (R Z1976 u98 98) u118 118),Z5848,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2959,(R Z6916 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z334,Z4061,Z334,Z334⟩,⟨(R u32 Z1219 32),Z5228,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨Z3101,(R (R (R Z7177 u25 25) u74 74) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z567,Z4461,Z567,Z567⟩,⟨(R (R Z1487 u21 21) u25 25),Z5408,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2361 48),Z6342,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,(R (R Z7441 u25 25) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z743,Z4816,Z743,Z743⟩,⟨(R u96 Z1648 96),Z5694,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2603 113),Z6664,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3505⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3842,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1028,Z5081,Z1028,Z1028⟩,⟨(R u48 Z2047 48),Z5872,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2994,(R (R Z6983 u25 25) u89 89),Z2994,Z2994⟩⟩,⟨⟨Z377,Z4157,Z377,Z377⟩,⟨(R Z1329 u25 25),Z5271,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2230,Z6166,Z2230,Z2230⟩,⟨(R Z3155 u117 117),(R Z7209 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z622,Z4561,Z622,Z622⟩,⟨(R u32 Z1531 32),Z5514,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),Z6396,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3384,(R (R Z7516 u25 25) u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4875,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5729,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨Z2660,Z6741,Z2660,Z2660⟩,Z3614⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3869,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1095,Z5139,Z1095,Z1095⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5996,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3030,(R Z7047 u74 74),Z3030,Z3030⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4245,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1385,Z5311,Z1385,Z1385⟩,⟨(R u48 Z2261 48),(R Z6212 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,(R Z7263 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z657,Z4657,Z657,Z657⟩,⟨Z1572,Z5570,Z1572,Z1572⟩,⟨(R u112 Z2437 112),Z6442,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3427,Z7615,Z3427,Z3427⟩⟩,⟨⟨Z920,Z4926,Z920,Z920⟩,⟨Z1818,Z5764,Z1818,Z1818⟩,⟨(R u54 Z2748 54),Z6787,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3647⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3989,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1175 85),Z5183,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u34 Z2138 34),(R (R Z6058 u25 25) u89 89),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3052,Z7092,Z3052,Z3052⟩⟩,⟨⟨Z539,Z4361,Z539,Z539⟩,⟨(R u32 Z1426 32),Z5369,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2327,Z6282,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7351 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z695,Z4729,Z695,Z695⟩,⟨(R u96 Z1604 96),Z5636,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2480 112),Z6574,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3455,(R (R Z7732 u25 25) u89 89),Z3455,Z3455⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4989,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1864,Z5799,Z1864,Z1864⟩,⟨Z2840,Z6866,Z2840,Z2840⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36713 ok36713)
