import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s32102 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3490121) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 7379409283991684235292) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 1157515273583230988) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 91269800181786) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918820095555379332) (lf 3219847) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288702993) (lf 7822230222052832739358) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 10335821850) (lf 16174948497) (lf 16174948497)) (node (lf 1135041812513849524) (lf 1044950569250865202) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1252047979033116695) (lf 927848736225869854) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622839) (lf 9372080991117006307372) (lf 16711622839) (lf 16711622839)) (node (lf 14967038151) (lf 13288874054) (lf 14967038151) (lf 14967038151)) (lf 114852675792889672658288700)) (node (node (lf 8117414157133615939724) (lf 7379481334988652527632) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564857) (lf 9372080998813587701818) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 9003056017858387312648) (lf 16980353243) (lf 16980353243)) (lf 3211543))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289447) (lf 9297933718055750565916) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 725162012908371982) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980517069) (lf 7748380198661611896868) (lf 16980517069) (lf 16980517069))) (node (node (lf 9961593097067841052682) (lf 702640709056036880) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 32439284441139) (lf 7600959365160463040542) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 11006910500) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1144050661036179670) (lf 127557442535506) (lf 1144050661036179670) (lf 1144050661036179670))) (node (node (lf 1677910025) (lf 981891932828155950) (lf 1677910025) (lf 1677910025)) (node (lf 12819325083) (lf 9372026949020989390894) (lf 12819325083) (lf 12819325083)) (node (lf 103972048106303450790821912) (lf 15570313320) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1153061709118423230)) (node (node (lf 87421577519247) (lf 6862891440528599253016) (lf 87421577519247) (lf 87421577519247)) (node (lf 565315) (lf 9372081009808703979598) (lf 565315) (lf 565315)) (node (lf 14967070935) (lf 127552744914956) (lf 14967070935) (lf 14967070935)) (lf 3408159))) (node (node (node (lf 756688309946753156) (lf 3162467) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1425580) (lf 7822257242551085383708) (lf 1425580) (lf 1425580)) (node (lf 5436465223) (lf 945844441963970574) (lf 5436465223) (lf 5436465223)) (node (lf 8523702319) (lf 115459727441956) (lf 8523702319) (lf 8523702319))) (node (node (lf 82209907429036952849072140) (lf 711652308504789016) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134153036562613) (lf 9150368779262130241576) (lf 134153036562613) (lf 134153036562613)) (node (lf 121510330785989) (lf 11141128230) (lf 121510330785989) (lf 121510330785989)) (lf 16712114361)) (node (node (lf 32437673615371) (lf 1117002666804314179) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107373) (lf 8043618185729653817398) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 1157562559563251828) (lf 52232909905947) (lf 52232909905947)) (lf 3285391)) (node (node (lf 1319071) (lf 7895963151853741735960) (lf 1319071) (lf 1319071)) (node (lf 918844288368394372) (lf 1319041) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827037) (lf 7748524301755060109326) (lf 1827037) (lf 1827037)) (lf 3391789))) (node (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611185293) (lf 9372080982320913285148) (lf 11611185293) (lf 11611185293)) (node (lf 5436465169) (lf 17248206870) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 127554489745446) (lf 16846315731) (lf 16846315731))) (node (node (lf 3557007385) (lf 1143997876692082712) (lf 3557007385) (lf 3557007385)) (node (lf 105015642742935) (lf 7822320299542938452008) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 141301337702450) (lf 47834326425623) (lf 47834326425623)) (lf 67627146502203)) (node (node (lf 981871590655615122) (lf 1144046259834699888) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341855) (lf 9150485882748046737466) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051418) (lf 91268592222216) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3522827)) (node (node (lf 98967590600869) (lf 8043618169236979400728) (lf 98967590600869) (lf 98967590600869)) (node (lf 1035945575865442498) (lf 1157533965012746248) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 876579) (lf 108861718052886) (lf 876579) (lf 876579)) (lf 3506497)))) (node (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 7895918118056491204636) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 1157532865769537548) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404841) (lf 1098962979258777626) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7527046286980976582788) (lf 3416479) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703057) (lf 7600878300367170224158) (lf 7583703057) (lf 7583703057)) (node (lf 1522263958689046594) (lf 1157552657918656538) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16712097975) (lf 7748524331441874059332) (lf 16712097975) (lf 16712097975))) (node (node (lf 100615985504407) (lf 783718698635870248) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416524441) (lf 9371756733043346669614) (lf 12416524441) (lf 12416524441)) (node (lf 8191327264458147414166) (lf 1157540566243360838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105067245789)) (node (node (lf 34636696870935) (lf 9371765723749927010320) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548473) (lf 9298239987019668127816) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 84671790792716) (lf 14832803997) (lf 14832803997)) (lf 3375385))) (node (node (node (lf 1188989886728896521) (lf 3391835) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 128105521160357) (lf 6862999529118679597084) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249052440094493409292) (lf 1157515273717448718) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16913400012) (lf 891802890870865956) (lf 16913400012) (lf 16913400012))) (node (node (lf 95668115996815) (lf 900799095143424016) (lf 95668115996815) (lf 95668115996815)) (node (lf 1378133375436873762) (lf 8043708244528061857822) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5973385299) (lf 1157552658589745188) (lf 5973385299) (lf 5973385299)) (node (lf 1144050660230742198) (lf 137454523727976) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 119307280507017) (lf 819754092724666420) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004373065261210) (lf 7822257255745224917044) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 16778215457) (lf 14564384921) (lf 14564384921)) (lf 1056889)) (node (node (lf 105014031999119) (lf 6198817661073102192664) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 9372081014206750490710) (lf 1630403) (lf 1630403)) (node (lf 14967038159) (lf 82472901722126) (lf 14967038159) (lf 14967038159)) (lf 3260709))) (node (node (node (lf 900812294652559497) (lf 3342691) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11068316686594672459788) (lf 9297996768450533867548) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12322848423588720590862) (lf 1157559254183215118) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1648386740366983214) (lf 9002956954059747770404) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 97316511015049) (lf 878297595049787416) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 7379517376979811090472) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1044926383820439590) (lf 134705007206597) (lf 134705007206597)) (lf 136905641238713)) (node (node (lf 10404224882845128286218) (lf 981897981551394894) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058205) (lf 9371846809433940754486) (lf 12685058205) (lf 12685058205)) (node (lf 12765570287955625000986) (lf 639585917232857096) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3350935)) (node (node (lf 303139) (lf 7600842268271616311320) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 1157502079175065608) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 137448483930126) (lf 1826977) (lf 1826977)) (lf 3227955))) (node (node (node (lf 9887797121270329483274) (lf 3277173) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4228243495) (lf 7600815249972386922526) (lf 4228243495) (lf 4228243495)) (node (lf 7583965257) (lf 1157559254720086038) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 891820483057057842) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 151736094523416) (lf 810733699330375708) (lf 151736094523416) (lf 151736094523416)) (node (lf 855785096552431766) (lf 7896134297435675148328) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748167) (lf 891820489163980868) (lf 119311441748167) (lf 119311441748167)) (lf 140204713140411)) (node (node (lf 1286173) (lf 7895891089861657165840) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 9298086856935755857978) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 9127215112) (lf 6241869909) (lf 6241869909)) (lf 3244303)) (node (node (lf 1368103) (lf 8043681219631762702360) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 945844441561317384) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 134150485868566) (lf 1990851) (lf 1990851)) (lf 3195205)))) (node (node (node (node (lf 13221568645) (lf 3162451) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 9297870667660967264284) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 945844441829752844) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 115459056353306) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43431850270731) (lf 3539325) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686383) (lf 7600896314765679738910) (lf 16174686383) (lf 16174686383)) (node (lf 133605092925651) (lf 747687708901818404) (lf 133605092925651) (lf 133605092925651)) (node (lf 16711999703) (lf 137452107808836) (lf 16711999703) (lf 16711999703))) (node (node (lf 118208171532435) (lf 927833887450095656) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 8855337970971087274030) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 1157559257941311558) (lf 8120901719) (lf 8120901719)) (lf 9445872513900345000124)) (node (node (lf 52231030431771) (lf 7896107262643771342864) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 9372081008709192351820) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 891789696731332620) (lf 6376087639) (lf 6376087639)) (lf 3490073))) (node (node (node (lf 110510650499205) (lf 3318163) (lf 110510650499205) (lf 110510650499205)) (node (lf 6789194545579406164104) (lf 9371756723147742019612) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724033677) (lf 882794047180668942) (lf 114912724033677) (lf 114912724033677)) (node (lf 16913105068) (lf 1125990074983792676) (lf 16913105068) (lf 16913105068))) (node (node (lf 113261375897743) (lf 954842291477176336) (lf 113261375897743) (lf 113261375897743)) (node (lf 64324987412517) (lf 9150566932148176764958) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704933445) (lf 1157562554194542628) (lf 5704933445) (lf 5704933445)) (lf 66528306077753)) (node (node (lf 7969822190145161576584) (lf 954870335466537012) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107771) (lf 9298059832039456702516) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 1044950573076250706) (lf 16711885001) (lf 16711885001)) (lf 2105593)) (node (node (lf 8191210140627843104918) (lf 7379409281792660979736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459208065542299714) (lf 9372063002007264231514) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14966972575) (lf 90169483231246) (lf 14966972575) (lf 14966972575)) (lf 3211559))) (node (node (node (lf 1197971795471335435) (lf 3342697) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 11879686285) (lf 8043708243428550230044) (lf 11879686285) (lf 11879686285)) (node (lf 999913480378695822) (lf 1157515274254319638) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16175145169) (lf 11140481062) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674566190327676371080) (lf 918817891968114712) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638307680279) (lf 9371765736944066543656) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098997070630109380) (lf 107762944606258) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 69827377979483)) (node (node (lf 87421711769747) (lf 1135024762163740707) (lf 87421711769747) (lf 87421711769747)) (node (lf 16980091037) (lf 9371909859828724056118) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139035) (lf 8559928836122088685576) (lf 138003542139035) (lf 138003542139035)) (lf 3514795)) (node (node (lf 29140078370853) (lf 7600869289869380583448) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757849154) (lf 1157507576733286408) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1810593) (lf 84672461881366) (lf 1810593) (lf 1810593)) (lf 3359031))) (node (node (node (lf 112709673787525) (lf 3375481) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 8043555122140730982430) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 747686059164614682) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576181) (lf 945864778902454322) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 900805692213452828) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 9371927866530652176424) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 13154394180) (lf 119311441649815) (lf 119311441649815)) (lf 1144052860663513306)) (node (node (lf 51129237069837) (lf 7379400270195359711248) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 9150566947541339553850) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 107761266884616) (lf 6241820749) (lf 6241820749)) (lf 3490065)) (node (node (lf 1324087979945549858) (lf 8043744270026546003992) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 48933166948361) (lf 1098966828892192776) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 9003056025554968707094) (lf 15638257831) (lf 15638257831)) (lf 3162439)))) (node (node (node (node (lf 882795696314450053) (lf 3293523) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 101716168335525) (lf 7379454319987958022172) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769540) (lf 1098966829160628236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110232232) (lf 747687701452734500) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 25840603750411) (lf 3539327) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879653521) (lf 8855274911780210950174) (lf 11879653521) (lf 11879653521)) (node (lf 120410953375891) (lf 882795697723179044) (lf 120410953375891) (lf 120410953375891)) (node (lf 17114652887) (lf 137452242026566) (lf 17114652887) (lf 17114652887))) (node (node (lf 963870386017198226) (lf 1116985074618228776) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11585104751533025091610) (lf 9150512897748741242926) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385241) (lf 14093918290) (lf 5973385241) (lf 5973385241)) (lf 14093889002893577273406)) (node (node (lf 86441664234464075638292494) (lf 9372026932528314974224) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105521) (lf 9371909873022863589454) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 1098955282677383180) (lf 6376054863) (lf 6376054863)) (lf 3391773))) (node (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123400) (lf 9371765730346996776988) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13758931085) (lf 9529729038) (lf 13758931085) (lf 13758931085)) (node (lf 8523751503) (lf 108862657576996) (lf 8523751503) (lf 8523751503))) (node (node (lf 26939175854089) (lf 1080943082922860560) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 9372080983420424912926) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 891803996489564198) (lf 7852433477) (lf 7852433477)) (lf 13872528070709319761976)) (node (node (lf 32437673631771) (lf 1144013269854871604) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 8043744285419708792884) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978131) (lf 1126015366369067090) (lf 67626206978131) (lf 67626206978131)) (lf 3195139)) (node (node (lf 270367) (lf 8043492068447412797464) (lf 270367) (lf 270367)) (node (lf 112713432342661) (lf 9372081028500401651824) (lf 112713432342661) (lf 112713432342661)) (node (lf 761945) (lf 945833992576712718) (lf 761945) (lf 761945)) (lf 3424553))) (node (node (node (lf 24740957888523) (lf 3375473) (lf 24740957888523) (lf 24740957888523)) (node (lf 1417381) (lf 9150566931048665137180) (lf 1417381) (lf 1417381)) (node (lf 122059683840142) (lf 141297310908438) (lf 122059683840142) (lf 122059683840142)) (node (lf 16846332147) (lf 7748515307749944885286) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403111059) (lf 981868287690825752) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579666835849238) (lf 9150422822457658785832) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 48934106587207) (lf 409633) (lf 48934106587207) (lf 48934106587207)) (lf 68727731871803)) (node (node (lf 102815008776339) (lf 1144034165206794330) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309023) (lf 9372062982216054931510) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 90169080578056) (lf 138003407855771) (lf 138003407855771)) (lf 3211529)) (node (node (lf 1315079681447600162) (lf 7379517368183718068248) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 127008023109831) (lf 88519813251080) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105553) (lf 91269531746326) (lf 2105553) (lf 2105553)) (lf 3375425))) (node (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (node (lf 855780697969049742) (lf 7895990176750040891422) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 882794047985975322) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 14093533234) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 981891931620196380) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639513) (lf 9372080988917983051816) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 1098986072023400516) (lf 122609976631447) (lf 122609976631447)) (lf 1144052310303523002)) (node (node (lf 121506572230797) (lf 7600770206279531741200) (lf 121506572230797) (lf 121506572230797)) (node (lf 516145) (lf 9298239979323086733370) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 127552476479496) (lf 6241755165) (lf 6241755165)) (lf 3277077)) (node (node (lf 127005875364007) (lf 6346391615862070296604) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485861384) (lf 725162012774154252) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 90170288537626) (lf 1908841) (lf 1908841)) (lf 3293511))))) (node (node (node (node (node (lf 141841429446666) (lf 3539273) (lf 141841429446666) (lf 141841429446666)) (node (lf 26940786663461) (lf 7526983236581629083676) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 747686058225090572) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621357445551554600) (lf 891797393312727066) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 918828891648401540) (lf 3244411) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703085) (lf 7896017198347805163550) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 17248239642) (lf 1728595) (lf 1728595)) (node (lf 1135043461982617780) (lf 1099005860212703282) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 87421443301523) (lf 981891931754414110) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622761) (lf 7379508373079091216430) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 13288611910) (lf 122609976533143) (lf 122609976533143)) (lf 14020102025499227422780)) (node (node (lf 990895282853224588) (lf 7600842263873569800208) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564849) (lf 8855365006862502707272) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 639588116256112652) (lf 14832853149) (lf 14832853149)) (lf 3277079))) (node (node (node (lf 40134926082057) (lf 3211609) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 6862972507520915324956) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 1157507577135939598) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980517037) (lf 8560036937906308562980) (lf 16980517037) (lf 16980517037))) (node (node (lf 9961593105863934074890) (lf 702640711203520528) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11289668611578937106466) (lf 8043681222930297585694) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 8929206034056095482002) (lf 17248321572) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1144050661036179638) (lf 134154512400466) (lf 1144050661036179638) (lf 1144050661036179638))) (node (node (lf 5972893705) (lf 1080971124630487086) (lf 5972893705) (lf 5972893705)) (node (lf 16845889723) (lf 9372080992216517935150) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 17248878696) (lf 14564384981) (lf 14564384981)) (lf 2105473)) (node (node (lf 122606218076311) (lf 7379400274593406222360) (lf 122606218076311) (lf 122606218076311)) (node (lf 581699) (lf 9372026969911710318676) (lf 581699) (lf 581699)) (node (lf 14967070927) (lf 134149814779916) (lf 14967070927) (lf 14967070927)) (lf 3178789))) (node (node (node (lf 900803498022609028) (lf 3195235) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1523884) (lf 8043618171436002656284) (lf 1523884) (lf 1523884)) (node (lf 6375989319) (lf 1044923633766301710) (lf 6375989319) (lf 6375989319)) (node (lf 7181295663) (lf 127554355527716) (lf 7181295663) (lf 7181295663))) (node (node (lf 82209907429036952849072136) (lf 756688304778575896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134152768102564) (lf 7379508369780556333096) (lf 134152768102564) (lf 134152768102564)) (node (lf 134705007206611) (lf 17248337958) (lf 134705007206611) (lf 134705007206611)) (lf 16712016089)) (node (node (lf 50029859659787) (lf 927853678659469347) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107357) (lf 8855274924974350483510) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 76974940848136) (lf 67626341195803) (lf 67626341195803)) (lf 3293443)) (node (node (lf 1319069) (lf 7379472332187444281368) (lf 1319069) (lf 1319069)) (node (lf 954873085387358340) (lf 134151224172660) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1827033) (lf 115458251046926) (lf 1827033) (lf 1827033)) (lf 3457325))) (node (node (node (lf 42334217707533) (lf 3506545) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992653) (lf 6715371534432717832222) (lf 12684992653) (lf 12684992653)) (node (lf 5436448841) (lf 945844442500841494) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 134151559610406) (lf 2007157) (lf 2007157))) (node (node (lf 5704491033) (lf 711654507528044572) (lf 5704491033) (lf 5704491033)) (node (lf 12819292327) (lf 8043681228427855724584) (lf 12819292327) (lf 12819292327)) (node (lf 12617996333166656897094) (lf 141302814277682) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 13946297033705294348346)) (node (node (lf 981886983952629915) (lf 1144052856904466556) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 8043699252721969889338) (lf 12819325111) (lf 12819325111)) (node (lf 1126020867820241050) (lf 7748380183268449107976) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3195149)) (node (node (lf 94569275629700) (lf 7527172385566955733016) (lf 94569275629700) (lf 94569275629700)) (node (lf 1646665) (lf 9127075848) (lf 1646665) (lf 1646665)) (node (lf 194620672196642) (lf 9224263832052555104278) (lf 194620672196642) (lf 194620672196642)) (lf 3522881)))) (node (node (node (node (lf 13020315780) (lf 3490125) (lf 13020315780) (lf 13020315780)) (node (lf 57727112241161) (lf 8043492070646436053020) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 891801246301208588) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 1125984577425653786) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 8043600158137004769310) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157712302146) (lf 1098966830100152346) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 17114800359) (lf 115461874925636) (lf 17114800359) (lf 17114800359))) (node (node (lf 118208171548823) (lf 810740296400142376) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 7600878309163263246382) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 1044943976006484038) (lf 1777753) (lf 1777753)) (lf 16980598973)) (node (node (lf 52228882915351) (lf 8043618164838932889616) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548465) (lf 9372026963314640552008) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 90169349013516) (lf 16980353229) (lf 16980353229)) (lf 3408153))) (node (node (node (lf 1188989886728962057) (lf 3440987) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 128104447385737) (lf 7379508363183486566428) (lf 128104447385737) (lf 128104447385737)) (node (lf 1495245659191222284) (lf 747686058359308302) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16913399980) (lf 11006263332) (lf 16913399980) (lf 16913399980))) (node (node (lf 113260302041231) (lf 900799095143686160) (lf 113260302041231) (lf 113260302041231)) (node (lf 1482805) (lf 8043735266125826129950) (lf 1482805) (lf 1482805)) (node (lf 64327672045651) (lf 1098968479837356068) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144047361695858870) (lf 137455329034356) (lf 1144047361695858870) (lf 1144047361695858870))) (node (node (lf 828750302635278472) (lf 900818886352986164) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124085) (lf 8043618184630142189620) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 16778535034) (lf 14564368585) (lf 14564368585)) (lf 1056881)) (node (node (lf 122606218043535) (lf 6420178589958019465240) (lf 122606218043535) (lf 122606218043535)) (node (lf 1728707) (lf 9298239996915272777818) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 8559964868217642598414) (lf 17114587351) (lf 17114587351)) (lf 3309861))) (node (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 1351112876781576204) (lf 9371783744745506291740) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 114912858267791) (lf 1157562552718147598) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 9224317882944665042980) (lf 1974385) (lf 1974385))) (node (node (lf 97316510998665) (lf 810731500307120152) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772796967) (lf 7896026211044618059816) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 1157552658723962918) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445854496202495295672)) (node (node (lf 10404368998033204142090) (lf 1117005965339246659) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091061) (lf 7896134305132256542774) (lf 16980091061) (lf 16980091061)) (node (lf 12765696389844770185242) (lf 7305550239107557474312) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3416479)) (node (node (lf 319523) (lf 7895990173451506008088) (lf 319523) (lf 319523)) (node (lf 12027664488512367419458) (lf 725157614459142152) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810649) (lf 8560235084195285319694) (lf 1810649) (lf 1810649)) (lf 3277107))) (node (node (node (lf 9887797121271134789642) (lf 3309941) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3154436111) (lf 7895963155152276619294) (lf 3154436111) (lf 3154436111)) (node (lf 5436416017) (lf 1125988427595989014) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 13153894450) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 151738242007064) (lf 837755297094647836) (lf 151738242007064) (lf 151738242007064)) (node (lf 3825655849) (lf 8855364989270316662824) (lf 3825655849) (lf 3825655849)) (node (lf 14564384979) (lf 1157533969039278148) (lf 14564384979) (lf 14564384979)) (lf 139105067229371)) (node (node (lf 1946378253) (lf 8043465042451602014224) (lf 1946378253) (lf 1946378253)) (node (lf 12819292335) (lf 9371873833230728282170) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 945830694041829384) (lf 6241869901) (lf 6241869901)) (lf 3375377)) (node (node (lf 30239724216359) (lf 7896134288639582126104) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 1157540562082611208) (lf 40136939708425) (lf 40136939708425)) (node (lf 16242229442) (lf 137449020801046) (lf 16242229442) (lf 16242229442)) (lf 3260741)))) (node (node (node (node (lf 11074117765) (lf 3195219) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826477860678582280) (lf 9371657643955939688476) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502109321) (lf 1157540562351046668) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835670185) (lf 127553684439066) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 25840603766799) (lf 3359103) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686313) (lf 7822257243650597011486) (lf 11879686313) (lf 11879686313)) (node (lf 118211795902611) (lf 1157516374705487908) (lf 118211795902611) (lf 118211795902611)) (node (lf 16711999671) (lf 115462009143366) (lf 16711999671) (lf 16711999671))) (node (node (lf 118209782210711) (lf 963862685005930536) (lf 118209782210711) (lf 118209782210711)) (node (lf 33539064487963) (lf 9150485876150976970798) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401625) (lf 1157562556476244038) (lf 5973401625) (lf 5973401625)) (lf 2089087)) (node (node (lf 34636696838159) (lf 8043681215233716191248) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515681) (lf 8855401038958056620110) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 9395650572) (lf 6376087631) (lf 6376087631)) (lf 3244315))) (node (node (node (lf 92919001325701) (lf 3375457) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034123428) (lf 6863008536317934354460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432077) (lf 1157532865903755278) (lf 14027432077) (lf 14027432077)) (node (lf 8523751531) (lf 107763145932836) (lf 8523751531) (lf 8523751531))) (node (node (lf 1187857) (lf 954842291477438480) (lf 1187857) (lf 1187857)) (node (lf 7852171315) (lf 9298140884738121613342) (lf 7852171315) (lf 7852171315)) (node (lf 7852433491) (lf 91270270042150) (lf 7852433491) (lf 7852433491)) (lf 13872528070710125199448)) (node (node (lf 972878685320454280) (lf 963869282075697204) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094074925) (lf 8855364995867386429492) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 1157552661676752978) (lf 14564270233) (lf 14564270233)) (lf 2105585)) (node (node (lf 8191210140627843104910) (lf 7600770210677578252312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459212463588810818) (lf 9372081016405773746266) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 17114587295) (lf 91268994875406) (lf 17114587295) (lf 17114587295)) (lf 3260711))) (node (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (node (lf 1450157) (lf 8043735265026314502172) (lf 1450157) (lf 1450157)) (node (lf 114363102445710) (lf 747686058896179222) (lf 114363102445710) (lf 114363102445710)) (node (lf 16175145137) (lf 945847186716246054) (lf 16175145137) (lf 16175145137))) (node (node (lf 7674638256168252850316) (lf 927825091357073432) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 7379535391378320605224) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 141300398063666) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 69827377979451)) (node (node (lf 102815008792731) (lf 1144031961552699427) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 9150666024534118629430) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 82472499068936) (lf 138003676356819) (lf 138003676356819)) (lf 3547567)) (node (node (lf 10773132750418941878306) (lf 7822230218754297856024) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 118211393167559) (lf 725164211529007112) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 90170020102166) (lf 1777873) (lf 1777873)) (lf 3522871))) (node (node (node (lf 112710479126669) (lf 3408249) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745419407) (lf 6715398556030482104350) (lf 11745419407) (lf 11745419407)) (node (lf 16174948559) (lf 1157516374034399258) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 1044943972181000242) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 30238650343447) (lf 927827290380328988) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639541) (lf 9298239969427482083368) (lf 8120639541) (lf 8120639541)) (node (lf 14564384919) (lf 945863684692525124) (lf 14564384919) (lf 14564384919)) (lf 1144052860663513274)) (node (node (lf 6241624093) (lf 8043483056850111528976) (lf 6241624093) (lf 6241624093)) (node (lf 17114325151) (lf 9298140900131284402234) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 108860778528776) (lf 8389369941) (lf 8389369941)) (lf 3522833)) (node (node (lf 1324087980348203042) (lf 9372026936926361485336) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 57729259970569) (lf 1157559253780561928) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892551) (lf 9224416954439885979670) (lf 1892551) (lf 1892551)) (lf 3211591)))) (node (node (node (node (lf 1122313) (lf 3342675) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 8043537106642709839900) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 1157559254048997388) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129196200) (lf 7231871364596804927524) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 43432789794827) (lf 107212047671312) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174686377) (lf 9150422816960100646942) (lf 16174686377) (lf 16174686377)) (node (lf 8929206034056162730178) (lf 1157532867380150308) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17114652855) (lf 8560235114981610897478) (lf 17114652855) (lf 17114652855))) (node (node (lf 963870386419859607) (lf 1144006672785104936) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107355) (lf 9298086850338686091310) (lf 12685107355) (lf 12685107355)) (node (lf 8120901705) (lf 17248698450) (lf 8120901705) (lf 8120901705)) (lf 17114816735)) (node (node (lf 86441664369572614550798358) (lf 9372080975723843518480) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 9298140911126400680014) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 107761535320076) (lf 8523604055) (lf 8523604055)) (lf 3440925))) (node (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118009301034107016) (lf 7379535384781250838556) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14832738445) (lf 10805690382) (lf 14832738445) (lf 14832738445)) (node (lf 8523751471) (lf 8560181053094384680996) (lf 8523751471) (lf 8523751471))) (node (node (lf 44533509398537) (lf 1116971880478695440) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702859460773) (lf 7379481348182792060968) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632900) (lf 1157533967026012198) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 113643749955257345633878072)) (node (node (lf 50029859676187) (lf 1144021519950659638) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 9150666023434607001652) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 1157562557281550418) (lf 51133398278171) (lf 51133398278171)) (lf 3219847)) (node (node (lf 270365) (lf 6641584554839210524696) (lf 270365) (lf 270365)) (node (lf 117111478853765) (lf 9372081032898448162936) (lf 117111478853765) (lf 117111478853765)) (node (lf 761937) (lf 1044913185855258638) (lf 761937) (lf 761937)) (lf 3457321))) (node (node (node (lf 42333143932939) (lf 3408241) (lf 42333143932939) (lf 42333143932939)) (node (lf 12684992653) (lf 9298140883638609985564) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 882794047717539862) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 9002893904764476096550) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 1080947480969371672) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9297996775047603634216) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 1318962) (lf 48934106587159) (lf 48934106587159)) (lf 69827243630683)) (node (node (lf 120409073901723) (lf 1117024657037197379) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 9372080996614564446262) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967399051474) (lf 7748371176069194350600) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3227913)) (node (node (lf 99517413531813) (lf 7600878297068635340824) (lf 99517413531813) (lf 99517413531813)) (node (lf 963883583378350274) (lf 882794046778015752) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1712289) (lf 10066739222) (lf 1712289) (lf 1712289)) (lf 3408193))) (node (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719405) (lf 6715425577628246376478) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 1157533966220705818) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863572) (lf 15570108466) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1252030385236410391) (lf 1144000075715338268) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639157) (lf 7822230229749414133804) (lf 12416639157) (lf 12416639157)) (node (lf 14430134471) (lf 1157559257807093828) (lf 14430134471) (lf 14430134471)) (lf 2072701)) (node (node (lf 846764701413228684) (lf 8043492064049366286352) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 499761) (lf 9372026955618059157562) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 134149546344456) (lf 8389369885) (lf 8389369885)) (lf 3293461)) (node (node (lf 126455515512999) (lf 6641539521041959993372) (lf 126455515512999) (lf 126455515512999)) (node (lf 114912455614661) (lf 1157507577001721868) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 7748371185964799000602) (lf 66528037642313) (lf 66528037642313)) (lf 3342663))))) (node (node (node (node (node (lf 1204357) (lf 3375437) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 7600770212876601507868) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 88520081686540) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598065704) (lf 10335174682) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 918828892453732493) (lf 3375485) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288670225) (lf 8043591150937750011934) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 945844442769276954) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114800371) (lf 1126027458379579442) (lf 17114800371) (lf 17114800371))) (node (node (lf 100615582834835) (lf 1116999920575774750) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 8043591159733843034158) (lf 12416622745) (lf 12416622745)) (node (lf 14967038103) (lf 17248600134) (lf 14967038103) (lf 14967038103)) (lf 14020102025498824769596)) (node (node (lf 1302559) (lf 7379508356586416799760) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 9150512912042392404040) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 78074720927756) (lf 14832804045) (lf 14832804045)) (lf 3293463))) (node (node (node (lf 1188972293469110281) (lf 3293529) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 128105521160359) (lf 7379481341585722294300) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 725164211931660302) (lf 1679437) (lf 1679437)) (node (lf 16174915757) (lf 9002758795676143108132) (lf 16174915757) (lf 16174915757))) (node (node (lf 9961593105864873598986) (lf 756683906732064784) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1378131176279400482) (lf 8043699237328807100446) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1744981) (lf 945846092506480676) (lf 1744981) (lf 1744981)) (node (lf 1144050661036048566) (lf 137453047332946) (lf 1144050661036048566) (lf 1144050661036048566))) (node (node (lf 84628054252200188107210760) (lf 1116999921649516590) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001528610971) (lf 7896026217641687826484) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 16375881844) (lf 14564384969) (lf 14564384969)) (lf 1056895)) (node (node (lf 105014032031887) (lf 7895909108658213191704) (lf 105014032031887) (lf 105014032031887)) (node (lf 680003) (lf 9372081013107238862932) (lf 680003) (lf 680003)) (node (lf 17114587355) (lf 137448349712396) (lf 17114587355) (lf 17114587355)) (lf 3195173))) (node (node (node (lf 900812294115631236) (lf 3260771) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1523886) (lf 8855274910680699322396) (lf 1523886) (lf 1523886)) (node (lf 5302181903) (lf 1157552657113350158) (lf 5302181903) (lf 5302181903)) (node (lf 8523472943) (lf 134151425392676) (lf 8523472943) (lf 8523472943))) (node (node (lf 82209907429036952849055752) (lf 774702703288090648) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134153036538020) (lf 7822230227550390878248) (lf 134153036538020) (lf 134153036538020)) (node (lf 134704470319301) (lf 945847192018108454) (lf 134704470319301) (lf 134704470319301)) (lf 16712016057)) (node (node (lf 50031738740763) (lf 1117004865827602499) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 8855337975369133785142) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 5534662808028219293704) (lf 67626072694811) (lf 67626072694811)) (lf 3318163)) (node (node (lf 1319065) (lf 8043555118842196099096) (lf 1319065) (lf 1319065)) (node (lf 954875284410613892) (lf 137449759055994) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1827025) (lf 127552879132686) (lf 1827025) (lf 1827025)) (lf 3162419))) (node (node (node (lf 42334217805837) (lf 3539313) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 6862945487022662680606) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 1044923634303172630) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 137450094542886) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704687641) (lf 878288799225069596) (lf 5704687641) (lf 5704687641)) (node (lf 12819292311) (lf 8855337967672552390696) (lf 12819292311) (lf 12819292311)) (node (lf 12617996333166656897046) (lf 141303619682354) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 13946306040904549089338)) (node (node (lf 981886983818403986) (lf 6198790635077291409424) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325103) (lf 7896134307331279798330) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331868826) (lf 882780298319118344) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3244301)) (node (node (lf 98967322140804) (lf 7822320290746845429784) (lf 98967322140804) (lf 98967322140804)) (node (lf 44535120453701) (lf 10805641224) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 115458787917846) (lf 1990887) (lf 1990887)) (lf 3547567)))) (node (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 8855148809891132719132) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 10805673996) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 107762474844186) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 17043571204107) (lf 3473789) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879702697) (lf 7379535385880762466334) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846519874) (lf 1157559254988521498) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 17114800343) (lf 127556503011396) (lf 17114800343) (lf 17114800343))) (node (node (lf 118209782161559) (lf 900812289283219496) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 8043618181331607306286) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 1157552660871446598) (lf 5973401685) (lf 5973401685)) (lf 16980549853)) (node (node (lf 34636696870927) (lf 7600959357463881646096) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 9372062992111659581512) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 9224110704167666089996) (lf 14832738461) (lf 14832738461)) (lf 3424537))) (node (node (node (lf 84122371432581) (lf 3490139) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289417) (lf 7822230220953321111580) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249052440094493409292) (lf 88520215904270) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16107798700) (lf 945846087204618276) (lf 16107798700) (lf 16107798700))) (node (node (lf 113261375783055) (lf 918813493921603600) (lf 113261375783055) (lf 113261375783055)) (node (lf 33538661834789) (lf 8043744273325080887326) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241820755) (lf 1157559255659610148) (lf 6241820755) (lf 6241820755)) (node (lf 2039929) (lf 9003056058540317540434) (lf 2039929) (lf 2039929))) (node (node (lf 972865490711134344) (lf 918833285130903604) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124077) (lf 9297996781644673400884) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 16778272890) (lf 16711885013) (lf 16711885013)) (lf 2105599)) (node (node (lf 7010483411371519295630) (lf 6641539518842936737816) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 9372026973210245202010) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 693632411296284686) (lf 14967038111) (lf 14967038111)) (lf 3326245))) (node (node (node (lf 1812045835) (lf 3211625) (lf 1812045835) (lf 1812045835)) (node (lf 1351112876580175884) (lf 8043681221830785957916) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 122609439662223) (lf 1157509776696098838) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584161873) (lf 9003056033251550101540) (lf 7584161873) (lf 7584161873))) (node (node (lf 114908697043081) (lf 837753098071392280) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796951) (lf 8855256902879259574312) (lf 31339772796951) (lf 31339772796951)) (node (lf 990910679573217476) (lf 1157559255793827878) (lf 990910679573217476) (lf 990910679573217476)) (lf 2056315)) (node (node (lf 10404369013426366930954) (lf 1135020368882270286) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12684992669) (lf 9371900852629469298742) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 78074452492296) (lf 138003542139091) (lf 138003542139091)) (lf 3449251)) (node (node (lf 417827) (lf 6715425574329711493144) (lf 417827) (lf 417827)) (node (lf 1468216364308684866) (lf 1157503178686709768) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1810641) (lf 9002956941965119864846) (lf 1810641) (lf 1810641)) (lf 3309875))) (node (node (node (lf 86321394720901) (lf 3342709) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702695) (lf 8043537107742221467678) (lf 11879702695) (lf 11879702695)) (node (lf 7583965201) (lf 1157562553255018518) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 1044942872669356082) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 151738242203672) (lf 878304192388087836) (lf 151738242203672) (lf 151738242203672)) (node (lf 3825655833) (lf 9150512894450206359592) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 13153894433) (lf 119311441748119) (lf 119311441748119)) (lf 139105067032763)) (node (node (lf 4093878299) (lf 5829873768000938803216) (lf 4093878299) (lf 4093878299)) (node (lf 12819292319) (lf 8043735281518988918842) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 1044909887320375304) (lf 8389369947) (lf 8389369947)) (lf 3440913)) (node (node (lf 10846928735012546469922) (lf 8043708241229526974488) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 57729259986953) (lf 1044923633363648520) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908967) (lf 9002956946363166375958) (lf 1908967) (lf 1908967)) (lf 3293509)))) (node (node (node (node (lf 13221601413) (lf 3227987) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678565896) (lf 6641584557038233780252) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595131529) (lf 1044923633632083980) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465800) (lf 134150754304026) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 43432789811215) (lf 3383707) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 7896044219945569435678) (lf 11879686289) (lf 11879686289)) (node (lf 120410819158163) (lf 90170758414372) (lf 120410819158163) (lf 120410819158163)) (node (lf 16711868599) (lf 127556637229126) (lf 16711868599) (lf 16711868599))) (node (node (lf 819742003801809042) (lf 981891932425502760) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 67624059232307) (lf 7896134300734210031662) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385289) (lf 14093533217) (lf 5973385289) (lf 5973385289)) (lf 8523833439)) (node (node (lf 52228882882575) (lf 9150485859658302554128) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105529) (lf 9150548944137946316878) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 945832893065084940) (lf 8523604059) (lf 8523604059)) (lf 3277083))) (node (node (node (lf 110511187370117) (lf 3408225) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560081976655523119240) (lf 7379517370382741323804) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14832738501) (lf 891801246435426318) (lf 14832738501) (lf 14832738501)) (node (lf 7584178255) (lf 7748515306650433257508) (lf 7584178255) (lf 7584178255))) (node (node (lf 9346855575561) (lf 963849490866397200) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074917) (lf 9371927861033094037534) (lf 4094074917) (lf 4094074917)) (node (lf 64327403610181) (lf 141298384650278) (lf 64327403610181) (lf 64327403610181)) (lf 13872528070710125199416)) (node (node (lf 1269787) (lf 981891933230809140) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 8855392017465150701620) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 1098993768604794962) (lf 16711884953) (lf 16711884953)) (lf 3162371)) (node (node (lf 8191210140627843072142) (lf 7822131139562495524888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1459212463857246274) (lf 9298276037806919712880) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 778333) (lf 891790796242960398) (lf 778333) (lf 778333)) (lf 3309863))) (node (node (node (lf 24740152582155) (lf 3285391) (lf 24740152582155) (lf 24740152582155)) (node (lf 12684992677) (lf 8043744272225569259548) (lf 12684992677) (lf 12684992677)) (node (lf 122059751022734) (lf 1157516373765963798) (lf 122059751022734) (lf 122059751022734)) (node (lf 1153054011328954544) (lf 1044926379994791974) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7674638256168252850312) (lf 954846689523949592) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638307581975) (lf 8043618178033072422952) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269854716100) (lf 108862456250418) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 68727732002907)) (node (node (lf 102814874558611) (lf 1117012562409111619) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 9298239977124063477814) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 9224047651573859532808) (lf 122610245066907) (lf 122610245066907)) (lf 3383707)) (node (node (lf 1315075283132653602) (lf 7896017195049270280216) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 127007486189767) (lf 738678858701897736) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105561) (lf 7748371183765775745046) (lf 2105561) (lf 2105561)) (lf 3359035))) (node (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226767) (lf 6862972508620426952734) (lf 12819226767) (lf 12819226767)) (node (lf 14027448465) (lf 88521021210650) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028021) (lf 1098987168514752562) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47830836387863) (lf 963856087936163868) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825541145) (lf 9372026945722454507560) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 1044942876494856260) (lf 122609976631495) (lf 122609976631495)) (lf 1144052860663316666)) (node (node (lf 85837127663781805736280076) (lf 6862900443329807499280) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9371806279240076607646) (lf 9371927876426256826426) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820701) (lf 8560181037701221892104) (lf 6241820701) (lf 6241820701)) (lf 3178773)) (node (node (lf 100617059377319) (lf 9372080980121890029592) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877828) (lf 725157614727577612) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892519) (lf 9224470997635414523926) (lf 1892519) (lf 1892519)) (lf 3227975)))) (node (node (node (node (lf 22541666230281) (lf 3424597) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 6862963500321660567580) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 1125988426924900364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621220008) (lf 7305658340891777351716) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 43433863536651) (lf 684626310546522128) (lf 43433863536651) (lf 43433863536651)) (node (lf 16174686353) (lf 9297996769550045495326) (lf 16174686353) (lf 16174686353)) (node (lf 8043744303020015894674) (lf 11006148641) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114521783) (lf 9002956972751445442630) (lf 17114521783) (lf 17114521783))) (node (node (lf 963870386419851410) (lf 981891932693938220) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16845873339) (lf 9371873826633658515502) (lf 16845873339) (lf 16845873339)) (node (lf 5973286937) (lf 15570108449) (lf 5973286937) (lf 5973286937)) (lf 17114816703)) (node (node (lf 86441664369572614550798350) (lf 5829873772398985314328) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 9371927887421373104206) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 108861046964236) (lf 6376054815) (lf 6376054815)) (lf 3473693))) (node (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (node (lf 12550791341) (lf 7527109337371195686940) (lf 12550791341) (lf 12550791341)) (node (lf 990906280989720716) (lf 9530515470) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7583948847) (lf 9002902910864219226148) (lf 7583948847) (lf 7583948847))) (node (node (lf 82208726765350394861289480) (lf 1134986279256612880) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 7600842277067709333544) (lf 103366442524836) (lf 103366442524836)) (node (lf 119311307530437) (lf 11140382753) (lf 119311307530437) (lf 119311307530437)) (lf 16712114409)) (node (node (lf 50029725442059) (lf 981891933633462330) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107741) (lf 9372026952319524274228) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 1157559260223012968) (lf 67626206978075) (lf 67626206978075)) (lf 3227907)) (node (node (lf 270361) (lf 6715371531134182948888) (lf 270361) (lf 270361)) (node (lf 117111747289221) (lf 88519813898248) (lf 117111747289221) (lf 117111747289221)) (node (lf 1056849) (lf 107761669537806) (lf 1056849) (lf 1056849)) (lf 3506473))) (node (node (node (lf 42334217674763) (lf 3441009) (lf 42334217674763) (lf 42334217674763)) (node (lf 1548461) (lf 9371927859933582409756) (lf 1548461) (lf 1548461)) (node (lf 5436465229) (lf 1157533965952270358) (lf 5436465229) (lf 5436465229)) (node (lf 2056435) (lf 108862791794726) (lf 2056435) (lf 2056435))) (node (node (lf 14161240211) (lf 1116976278525206552) (lf 14161240211) (lf 14161240211)) (node (lf 12416639143) (lf 9371783751342576058408) (lf 12416639143) (lf 12416639143)) (node (lf 52232641470535) (lf 1056818) (lf 52232641470535) (lf 52232641470535)) (lf 69827243630651)) (node (node (lf 120409073868947) (lf 1144046255204073507) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228243487) (lf 8043681238323460374586) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253867162) (lf 9002749773083725561864) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293449)) (node (node (lf 95119098552453) (lf 9371765728147973521432) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035941177416278210) (lf 1157532865501102088) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9445732885817342951584) (lf 1044917583901769750) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440961))) (node (node (node (lf 112711552966797) (lf 3539321) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719377) (lf 6862999530218191224862) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 10335035418) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982863540) (lf 16375513138) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1252047977422454807) (lf 810734798842003486) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639145) (lf 8043618180232095678508) (lf 12416639145) (lf 12416639145)) (node (lf 118211661586583) (lf 1126007669787672644) (lf 118211661586583) (lf 118211661586583)) (lf 14020102025499227619420)) (node (node (lf 990879889489084556) (lf 7600815242275805528080) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 466993) (lf 9298276008120105762874) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 137448081276936) (lf 14832853205) (lf 14832853205)) (lf 3326229)) (node (node (lf 126456052383911) (lf 6715326497336932417564) (lf 126456052383911) (lf 126456052383911)) (node (lf 119310502125765) (lf 725164211797442572) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 9224110711864247484442) (lf 66528037642281) (lf 66528037642281)) (lf 3424585))))) (node (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 7822131141761518780444) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 882794047046451212) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803303) (lf 1044919782925025306) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828892453707908) (lf 3391869) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7583703081) (lf 6863008537417445982238) (lf 7583703081) (lf 7583703081)) (node (lf 12470404365078758056002) (lf 1044923634571608090) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16712098007) (lf 108864805060676) (lf 16712098007) (lf 16712098007))) (node (node (lf 118207768879251) (lf 1144001175226966046) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 9297969756748374245422) (lf 16711622837) (lf 16711622837)) (node (lf 14430036119) (lf 945864784204152902) (lf 14430036119) (lf 14430036119)) (lf 16980599029)) (node (node (lf 17044242358287) (lf 7822230214356251344912) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105535) (lf 9371873840927309676616) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 82472767504396) (lf 16980353237) (lf 16980353237)) (lf 3326231))) (node (node (node (lf 1188989885655154697) (lf 3359067) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 128104447402121) (lf 8043564128240474112028) (lf 128104447402121) (lf 128104447402121)) (node (lf 1495245659191222340) (lf 738678859104550926) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 16980222125) (lf 9224119724561060380708) (lf 16980222125) (lf 16980222125))) (node (node (lf 113811198828687) (lf 810727102260609040) (lf 113811198828687) (lf 113811198828687)) (node (lf 1378133375302656034) (lf 7896134291938117009438) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 64327403610195) (lf 1044925284308811812) (lf 64327403610195) (lf 64327403610195)) (node (lf 1117025763931635894) (lf 134155988795496) (lf 1117025763931635894) (lf 1117025763931635894))) (node (node (lf 101715094462601) (lf 1144021519413788718) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845856923) (lf 9371765743541136310324) (lf 16845856923) (lf 16845856923)) (node (lf 16711885015) (lf 17248977012) (lf 16711885015) (lf 16711885015)) (lf 1056893)) (node (node (lf 122606218076303) (lf 8043483061248158040088) (lf 122606218076303) (lf 122606218076303)) (node (lf 1614019) (lf 9372026971011221946454) (lf 1614019) (lf 1614019)) (node (lf 14967070879) (lf 8560235083095773691916) (lf 14967070879) (lf 14967070879)) (lf 3227941))) (node (node (node (lf 900812294652502148) (lf 3309923) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 1098966829294845966) (lf 6375989263) (lf 6375989263)) (node (lf 1648379043382935598) (lf 137449960325156) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 79724190736521) (lf 783709902542848024) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 9297969753449839362088) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 1157540564095877158) (lf 134704738771141) (lf 134704738771141)) (lf 16711884985)) (node (node (lf 50031738707979) (lf 954876383787122766) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058221) (lf 9150485880549023481910) (lf 12685058221) (lf 12685058221)) (node (lf 12765696389844770185298) (lf 6051171642093026263048) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3326211)) (node (node (lf 1319057) (lf 7379481339386699038744) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 725156514947497992) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 134149948997646) (lf 2105567) (lf 2105567)) (lf 3195187))) (node (node (node (lf 9887797112474236461066) (lf 3178869) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288719399) (lf 7379454321087469649950) (lf 3288719399) (lf 3288719399)) (node (lf 5436448785) (lf 1157552657650221078) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 9002956955159259398182) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5704687645) (lf 783712101566103580) (lf 5704687645) (lf 5704687645)) (node (lf 12282290327) (lf 9371846801737359360040) (lf 12282290327) (lf 12282290327)) (node (lf 12617996333166656798742) (lf 141304022384690) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 140204713140467)) (node (node (lf 981886983952621714) (lf 7379382255796850196496) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325087) (lf 8043708259921224646714) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 891787497708077064) (lf 1810525) (lf 1810525)) (lf 3211535)) (node (node (lf 98967590576260) (lf 7896107267041817853976) (lf 98967590576260) (lf 98967590576260)) (node (lf 48933166964805) (lf 9127862280) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 127553416003606) (lf 1892547) (lf 1892547)) (lf 3178821)))) (node (node (node (node (lf 11074084997) (lf 3457359) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 9150296715071022415900) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 9396297740) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 108861986488346) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 25839664226315) (lf 3506557) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879702673) (lf 7527109338470707314718) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 1157562553523453978) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114800311) (lf 134153572876356) (lf 17114800311) (lf 17114800311))) (node (node (lf 100615985488019) (lf 918826688061136936) (lf 100615985488019) (lf 100615985488019)) (node (lf 9150418326558640242840) (lf 7600959373956556062766) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401673) (lf 1098987171535028294) (lf 5973401673) (lf 5973401673)) (lf 16980549821)) (node (node (lf 52228882915343) (lf 7822320286348798918672) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 9372081006510169096264) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 91268860657676) (lf 16980353181) (lf 16980353181)) (lf 3473689))) (node (node (node (lf 92918464454789) (lf 3539291) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160329) (lf 8043591149838238384156) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432133) (lf 141296774037518) (lf 14027432133) (lf 14027432133)) (node (lf 138554572898476) (lf 1044925280483164196) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 927837191354318991) (lf 927848735286345744) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3557187621) (lf 8855419026968287068190) (lf 3557187621) (lf 3557187621)) (node (lf 64327135158341) (lf 1125990077601628196) (lf 64327135158341) (lf 64327135158341)) (lf 66528306077785)) (node (node (lf 972878685320454294) (lf 927840484519862324) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124061) (lf 7822320306140008218676) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 17249026170) (lf 14564368537) (lf 14564368537)) (lf 2105597)) (node (node (lf 8191075032088930599054) (lf 6862900447727854010392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953868503918762827842) (lf 9298276025712291807322) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 17114587343) (lf 84671925010446) (lf 17114587343) (lf 17114587343)) (lf 3162407))) (node (node (node (lf 1812062219) (lf 3309929) (lf 1812062219) (lf 1812062219)) (node (lf 11879686309) (lf 8043699236229295472668) (lf 11879686309) (lf 11879686309)) (node (lf 122059751022790) (lf 738678859641421846) (lf 122059751022790) (lf 122059751022790)) (node (lf 13577380161131920359472) (lf 882796790993535014) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 6493974569610265067656) (lf 900803493190197272) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34638307680295) (lf 9150404808059149271080) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269854716114) (lf 1157562554328760358) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827377979499)) (node (node (lf 10404369013426501148682) (lf 1144027568137027662) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091053) (lf 8043744286519220420662) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 7748272096877392019464) (lf 121510733439131) (lf 121510733439131)) (lf 3482023)) (node (node (lf 1351717) (lf 7379508360984463310872) (lf 1351717) (lf 1351717)) (node (lf 1468220762355195970) (lf 725162012505718792) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2105565) (lf 6051225692985136201750) (lf 2105565) (lf 2105565)) (lf 3326259))) (node (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702671) (lf 6862963501421172195358) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 738678859909857306) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576213) (lf 13288128562) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 151738242203676) (lf 900805692213190684) (lf 151738242203676) (lf 151738242203676)) (node (lf 8120639543) (lf 9298140890235679752232) (lf 8120639543) (lf 8120639543)) (node (lf 14564384967) (lf 13154656324) (lf 14564384967) (lf 14564384967)) (lf 140204578660539)) (node (node (lf 6241361947) (lf 6862891436130552741904) (lf 6241361947) (lf 6241361947)) (node (lf 12819226783) (lf 8855419042361449857082) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 1125974681821003784) (lf 6241869853) (lf 6241869853)) (lf 3457297)) (node (node (lf 1324083581899038754) (lf 8043735262827291246616) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 44535120437257) (lf 1157552656710696968) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 9224317875248083648534) (lf 15638257863) (lf 15638257863)) (lf 3342661)))) (node (node (node (node (lf 13221798021) (lf 3277139) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 6862945485923151052828) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 1157552656979132428) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621465768) (lf 137449289236506) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 43433863553039) (lf 3506559) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686381) (lf 8043618172535514284062) (lf 16174686381) (lf 16174686381)) (node (lf 133604958691475) (lf 141298250432548) (lf 133604958691475) (lf 133604958691475)) (node (lf 16309215415) (lf 134153707094086) (lf 16309215415) (lf 16309215415))) (node (node (lf 963857191877664914) (lf 1080956277062393896) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 67623924949019) (lf 8855364992568851546158) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 14094180434) (lf 8120901717) (lf 8120901717)) (lf 8523833407)) (node (node (lf 86440483642843358226989070) (lf 9298059812248247402512) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1450145) (lf 9298122896727891165262) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 1044912086343630860) (lf 6376087583) (lf 6376087583)) (lf 3293467))) (node (node (node (lf 110512261111941) (lf 3440993) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118005452542083208) (lf 8043600157037493141532) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793800333) (lf 1157533965415399438) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584178223) (lf 9002893903664964468772) (lf 7584178223) (lf 7584178223))) (node (node (lf 26939175854093) (lf 981863889644314640) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852171301) (lf 9372026940224896368670) (lf 7852171301) (lf 7852171301)) (node (lf 6241820741) (lf 882796797234806822) (lf 6241820741) (lf 6241820741)) (lf 13872528070710125068344)) (node (node (lf 17044376608779) (lf 1080962874132160564) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107765) (lf 9150539922645040398388) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 1157559258746617938) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 1318945) (lf 7895918115857467949080) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 9372063014101892137072) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 9529868302) (lf 778329) (lf 778329)) (lf 3326247))) (node (node (node (lf 42332338626571) (lf 3309935) (lf 42332338626571) (lf 42332338626571)) (node (lf 11611185293) (lf 8855419025868775440412) (lf 11611185293) (lf 11611185293)) (node (lf 999913480378695822) (lf 88520752775190) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2007283) (lf 107763280150566) (lf 2007283) (lf 2007283))) (node (node (lf 7674638256168252833928) (lf 963853888912908312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93694038668630720082395158) (lf 8855274917277769089064) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 141300532297778) (lf 1761367) (lf 1761367)) (lf 68727732002875)) (node (node (lf 120407060603027) (lf 1144034160575987779) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341883) (lf 9372026953419035902006) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 84671522357256) (lf 138003676356763) (lf 138003676356763)) (lf 3178761)) (node (node (lf 1315079681179164706) (lf 8043591147639215128600) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 127008023060679) (lf 747686057956655112) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777825) (lf 9224110709665224228886) (lf 1777825) (lf 1777825)) (lf 3350935))) (node (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015105872015) (lf 7379481342685233922078) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 141297579343898) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 1126008766681628722) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832447000599) (lf 981870486714081308) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639529) (lf 9372062974519473537064) (lf 8120639529) (lf 8120639529)) (node (lf 14967038163) (lf 1157552660737228868) (lf 14967038163) (lf 14967038163)) (lf 1135045111048782010)) (node (node (lf 103914386186381) (lf 7379409277394614468624) (lf 103914386186381) (lf 103914386186381)) (node (lf 516153) (lf 9150666026733141884986) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 115457848393736) (lf 8389369933) (lf 8389369933)) (lf 3195157)) (node (node (lf 127005338443943) (lf 6198817663272125448220) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877768) (lf 1157503178955145228) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 7305649328194964455450) (lf 15503777959) (lf 15503777959)) (lf 3260743)))) (node (node (node (node (lf 40133852274697) (lf 3359063) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824393) (lf 8043555121041219354652) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 1157562552583929868) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1007723) (lf 91270471270436) (lf 1007723) (lf 1007723))) (node (node (lf 43433863667727) (lf 684626312694005776) (lf 43433863667727) (lf 43433863667727)) (node (lf 8855234388183685070992) (lf 9371783745845017919518) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8929188018558074372242) (lf 11007172644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15503909047) (lf 9224416980828165046342) (lf 15503909047) (lf 15503909047))) (node (node (lf 1253401) (lf 878301994572759086) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 9150666020136072118318) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 15570575464) (lf 8120901657) (lf 8120901657)) (lf 17114587327)) (node (node (lf 86441664369572614550765582) (lf 6715317487938654404632) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1597507) (lf 9150666037728258162766) (lf 1597507) (lf 1597507)) (node (lf 8523603999) (lf 115458116829196) (lf 8523603999) (lf 8523603999)) (lf 3359007))) (node (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (node (lf 12483674284) (lf 7600896313666168111132) (lf 12483674284) (lf 12483674284)) (node (lf 1695823) (lf 17248141326) (lf 1695823) (lf 1695823)) (node (lf 8523702351) (lf 9224263839749136498724) (lf 8523702351) (lf 8523702351))) (node (node (lf 82209907356971112272592904) (lf 702645109250031640) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1098981675520925860) (lf 8855220874082240544808) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771155) (lf 11141390374) (lf 134704738771155) (lf 134704738771155)) (lf 16712114393)) (node (node (lf 50031738724379) (lf 1080973869248479299) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 9372080995515052818484) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195859) (lf 1157562558757945448) (lf 67626341195859) (lf 67626341195859)) (lf 3260675)) (node (node (lf 270353) (lf 7379454317788934766616) (lf 270353) (lf 270353)) (node (lf 954875284611965122) (lf 88520082333708) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 106390194915959185433296928) (lf 108861181181966) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522857))) (node (node (node (lf 24740957921293) (lf 3457393) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417357) (lf 9372026939125384740892) (lf 1417357) (lf 1417357)) (node (lf 5436465225) (lf 10805755926) (lf 5436465225) (lf 5436465225)) (node (lf 1990867) (lf 115459861659686) (lf 1990867) (lf 1990867))) (node (node (lf 115459056910483) (lf 1134990677303123992) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416639127) (lf 7600959370658021179432) (lf 12416639127) (lf 12416639127)) (node (lf 52232641470487) (lf 2105394) (lf 52232641470487) (lf 52232641470487)) (lf 69827243499579)) (node (node (lf 837756402579759250) (lf 1144046255204073539) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341871) (lf 8855337977568157040698) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675162) (lf 9224110701968642834440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326217)) (node (node (lf 99517145063557) (lf 7379535382582227583000) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575462789314) (lf 891801246032773128) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 876611) (lf 107762206408726) (lf 876611) (lf 876611)) (lf 3473729))) (node (node (node (lf 774704907479523460) (lf 3187075) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288703017) (lf 7379508364282998194206) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 10805788698) (lf 14027399313) (lf 14027399313)) (node (lf 1117027414004367540) (lf 16778215474) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1252047979033067543) (lf 878304192522305566) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639129) (lf 9372026947921477763116) (lf 12416639129) (lf 12416639129)) (node (lf 14430134423) (lf 13288128545) (lf 14430134423) (lf 14430134423)) (lf 14020102025499227619388)) (node (node (lf 990895282853224602) (lf 6715398548333900709904) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 9372062984415078187066) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 8560235080896750436360) (lf 14832853197) (lf 14832853197)) (lf 3162391)) (node (node (lf 126456052433063) (lf 6862900449926877265948) (lf 126456052433063) (lf 126456052433063)) (node (lf 128106595147973) (lf 738678858970333196) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 7305658335394219212826) (lf 62129453998121) (lf 62129453998121)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p32102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c144c4833d00ea3e3249dc72d0e622d6449d85d507360e5428885170a36147c5a88b4d169227742498eca9f2b00d40054b278e5e1cb43988b5916b60e541c786630cce2c9c78282c6991b1ccc397862b0e620e541c78c8d0cb63e5433e4f478f561fb641887ec991b1cb47a387330e5e18ac1ca838f191a3e645934c8d8e5a1cc45ac8b490a361ccc39786290c5634dc5ad87230cce0cdc17986bb10e61d2c44387050af628e403e8c8c9e8f1ccc39786290c561cb43988b5916b624ec1ca8f470e621cbc2ec85d50cb619ec2f583b70c163e6c20c4d378e5a1cc45ac873316ae24ec39785d90baa17e42fe85fb15a22d2469b8f970cb618ac314867b1f360edc20c4f978e5a1cc45ac872f16b61ccc5ab85fd15a20e543158f479e8e2c9c3338ce51e0a1cb43988b590e5e2d6c5938667055e32b269bc72d0e662d5c3988b590bf62d243978f970c5618a469b8439076e1cbc3968b5b0e622d645a68665191934de396873316ae1cc45ac85fd15a20e541c78d371f33076c1634d378e5a1cc45ac872f16b62c9c3338d370baa173c2658cfb09622d327cbc7330e5e18ac7cc8f969f371cc43978399072a17ac33e85f703b608ca7cbc5d50b9e1334396873116b21ccc5ab85fd15a21cbc1ca838f1f2d3e66399872f0c5218ac3968b570e622d642fd8b490bfa2b441ca838f076e3e5e3418f9583b60af27c9c03700153ce679c88729f230ec43f3c5e30fce3e2e43f88409de71ccc397862a991b1cb449d85cf07360e541c78c8d0016060c51c8ef3195a0b1c7c54c8d98361cb47c78c8d14713e3e2e7839b071e060a7c6c18314713236646872d0baa0e6c1ca838f01b20b040978b2701c22772646c16b19193e2e59382af19c93bce39685d507360e54779800f169a04cc07189dc9f130e3c1c38ee906513e1e1048af4902f123439fc003102e215439f4f85834205827c1c5d90baa005400684229f0300a47bfc7af0eaf21fc3ab4f2b9e0207ca3dbc7b71e560f3a7bec2d31de93dee27e83e09ef303740054f77856e07627bac7330e5e18a27b9c72d0b5e17727b8c60f0d953dbe14981db046128867b78331065a28827b7ca1d067629227b6c7290a2216442df43e187520f827b2c4771ec905560aa800a9ed7070c0bf4f69954215727b3c6590bd53d961db841a9ec714ac2674f59874e168c7b18f589813301c604839c9ec715f42bf83c49ec31f6c1bf4f5988e23d642ee4aa1893a127c330856094ef2a8404b809514ed2a865508093161d3d7e118823b0be207fa7aec3a707853d6e32b86a29eb30ff422846a58d4a17943544f578bd2002a7aac753107d3d4e0fa82e89ea31d3443a4f4f8b7e1e64444883484930dfc12487db1e9b22243e04f4b8386163403e818090771d4441d85be911b170c228480b907a202a3e1c7c310c22232449c89511251e0644087808f2721bc3c94cb18c261b2a600c293068e076c5ffcc0117fe0e72657ccaf19620e727a4c65d0bd53d1e0ed8f45868e0afa7a1c5f10bd504ae0e2812a9e830edc2114f3f838207144d44131838a04c20d6c1c106ce06b23fac7f51e7b21bc3b44f3b89be136c2df47d5912a1f5279cc8890f313cde1bf885f10c21f7a441c86f11053cd612b807e903f225440f480d912a203277bcf0103dd2b6642185e295af1ecc3c1c8550f051b3e397872d0d9e1b5c36e86e117652b4e399873115b22b4c2fd8ad68db7197c77b46cf8e5e1cb43678b750daa2e02367c6db0d9e2dca799c8310ff13cc677287ae9e5f1cf43c947498e921eda796c3d11e571d243fd473b8e760e8c3f983d09e530e9478e476791021d9a77ac1cb1dea07ca793c3a303961ccc39886150c2e0f8c10083cd03de1f2e3fc88310f691d063e587411e4b1cfc0014f238022002a790c18502392d4e39987310bfe18045a94f1f81b6002a78ec3d1091a3c6e3f9888110253ba6397872d1dd219743784f19876a1cde3f387370e6b1cd40014f178fce21fc3e246418c823b6278ac4cf16991eb63a487ac89170e942454f139d9e2042788c395071e0b02782c7330e5e3c12762c0031d8a07623bac87f0ee93ba62e785c71dd215720a6c04d02d60532787c25903c53bee0e58efa903320c440c4f0d85822cfa422c8450bc53c2e2f1848b108b2114784c855102d3c1e11e862a9e0b09643154f0387fe1852780c5e30f6222044214eff874a12341548efd903220c43e64efb84d607ca76cc5e31db20aa277cc01500153bde398872d072a0e1c35086a309fe0ba2774ccdf0cc21cbc3968ee90de53bd63d8873b0f8e0aa2779c5d50b9e005c26a4ef182d603ba777ceb50f8d3bb615287c70e761ec40f84eeb908a178a774c31103961ccc397862b048e09646518ee11a4e0ac476d81d91dcf1f14772c87f0f453b8e76d8ed90bc53b86398872f072a0e3c76fc2bd0cf93b7612f862a9db70ac41534ed9908a3b5e42a87ca8e7b21bc39e4ed5818e02b2769cca30412348a768c73d00053b3e43f87e69d9b1cc439684fb0d413b2e005803502653b260f98ebf9d7e1ec2763c5e3108e1d0e3a2874300053b163d1887f0e693b0e1e88ec18fe63afe39d87398e72000a75ec5e307a23aee4218eb991021fca75bc4fd09453ad644087b096771ccc39886010bfe2cea759c1cb03e53ac62fa86a2854707341514eaf839a0a92243c3a5090d) (ReplayFast.packedGroup 6 0xd543aa8bad0f3e165c0cd424d8e5e1cb43998bb90e622edc05f8b3d0cce0cdc08889610e4605540058b7b02ae2eb42b686d90e010926397872d0e661cc405f8b3d02221d1455b8fc913e6258407a80f3174e01f434b80e114be092400580dd0cfa0932124c5cf07360e3c0bf40bf817e04441ca838f057a095c0f140bf8e5a1ccc1ca838f057a0b040e781db15fe092405f895f8e621cb47ad478d8e621cbc262865b0cf502fe2fa80be84931cbc396873317720cec3a28ab7017e1cc45db8fc913e60be40de80530e4607d4590835d04f609223a6c37f0fba1d3443a86b68ea321dc3c641118e5a1ccc0884745817e1cb43998fc913e625842ec85d5072a0e3c2fa874500163be4009800d057a1d4432f8ecd08362e2c7da8fb317b925766758d108ea31cc439785d50b9e093426686828e8b1cb439983870b8e0e6c3a280bf05ce06c409a8731176e3f244f982f90a3e06f4029872f17721c8c08780dd14be09342bd833d0cc605d479c86b68e8b02fc39687331f9227cc39885f50d46195c32f824d8e5a1ccc2ea85cf072a0e3c16084cf049909a60708a5e82a31f741bf4111871e0e5400982bd167a3f244f9872f01c2297c03b80790c5d043e2e7839b071e05440bf40bf8e661cb44b0873104d202fc0058745156e043c08886a48e8b1cb439980bf04d225840058fc913e61d143318731176e0be428f87230ea21f063a5879990e61ada3a8c72f0e5a1ccc5dc838f017e09a44b0800b01b2173c1cd817f14be0cf42bd8fc913e61d1433180db037a014c39185c70f32221c0ba870102761b342af8bac8e8b1cb439985d50b9e0e6c1ca838f01b6036416084cf02fe28c45d140bf84d21cb43998fc913e625841ca838f017e002c3a282c10e661cc4397872d0baa171c1ca83870cae0ba433d807d01ee2e9c2498fbd0a111d1639987310e5e1cb459e8f970e5e1cb43998bb90e622edc3338ce484d31ccc7e487310bb217541cc83950026003400a82311f6a3e0c20d82678bde185a126cba301ca2cf205fc399070e093413c80bf0e5a1cc43998bb71f9227cc17c851f037a014c1cc839501161d1400d800d018e04944cc804100861e34205874d04661db412b80bd05022bfa126cc550e5a1cc43998bb71f9227cc17c81bd00a61cbc5dc8723164209ac134826718463f3c5e881cf04ae2bfc19d8248817f1cb43988733176e3f244f982f90a3e06f43978bb90e460e541c780bf003604943c8875110f609342fc86bb0cc6199c1608b3c849b1cb43988733176e3f244f982f90a3e06f405f801b024a1e2c3a587c118aa0e641ca8c67049a08cc7c38c50849b1cb439980530e5e2ee40e7825715fe0cec12640bf870e02fc1cc82791f9902fe62a8c5d1fa2099405f87459e0a2f4205fc08b0e5a1cc43998bb71f9227cc17c851f037a014c4af895d00360034063812513320104021878d04020f8c3a681ef0eda1ed405f874508c21fe41e64fd18e5a1ccc5908fcd1f9f022c39687310e662edc7e489f305f2147c0de80530036031c09289990f1a09f43a6876d01793f365e8825704812f465e88c550e661cb41cc8395046231441038af49f971e3443b876c9f933edc7e487d38e5a1cc408381050d491d4e43e82d90ea61f4a7e4cfb90e661cb44b0800a8fa322543e84fb98baa0e6c1ca800d02653ede1cd83950baa04ba7a7cf4f02e93ebe43d883d0f2133ae5f983eb19f500862ff802090b7199c42d4bdd9f6e2f7467583ed19ed33966728ccd072a0e1c63482e91f5d2b9e399872d15ce17ec7dc4ae78e661cb45738b8a9f5717f47d54fc78b7e03043a788389f8b16fc3c68877106d1d3e3a7876e9f8722543cf4fc1862e3b627dfc1c9039a325a7dec7310e5a17cc3514fbb8e621cb41ca838705d2195c2f985070d413bb60e58eec9f6f2f741f98fb69f73180457a4ae78bfa2b9a010c02117dd3ede1f58d0c9f6b1ccc398861d0e5a2edc4f98af5171618040118bee9f671ccc39885d90baa0e641ca8231083617c430a4fb1882a0f027d7c2d300f93eb63a987729f5700745f74fa987963aee75d85e29f4f1cc439785d50b9e19f4341865b09993e962ec839b073200f406b4fa38e661cc42f8821d0c2d210642085e29f4303742674f9f8e9e217a7cec663058d3e6e39987310c2e00fc30a4cad8e661cc469e8cad045618725eecbe117ba0fa45f747ff8d760fe443c88610ffd3e5e32b867c946303940718a309f1b17b430a4f15801a002a765c7fd10ee217269bc399072a08cc11c8c8d801e002a5adc3f9075a13525acc7530f7d2d5e11581e296a31cc43978395071e1a0c1e2801705792d3606c800a9693196c2f54ad1876e135251ccecf0fe124ee144846d018901f6396873116b21ccc39785d50b9e18a449d807d0a2e146c5a68b49076e13324eec28908da193a42dc3370e0901f649d87330e5e18a4315872d0b9e0e6c1c78b5110b628e403e818290b734dc396873116b21ccc5ab872f16b61c8c2ea839b072a15ec19e8705164e221c1be82f705f21d2c56889dd10b604cc327803f08d22d225a8c72d0e622d643978b5b0baa173c33186651e292c9e19e857b0d761c1443989899112221a49dc7330e5e18a43158d370e5a1cc45ac8b5716b61c8c2e7839b071e323456882f7050e2c9c49d86bb10e621d43a5874d110e217432785bb08da)) (q (ReplayFast.packedGroup 6 0x2e3c2fd8bef003e04844cd8c6700da2d32341c72f0e5a1cc45dd839b072a17540cd813313ea147c17c838f0b9e04440c1805302fe198c4b180390e4617642118f83075a002c0ab8bb30cae1adc33d8873076e22245c8880708ca10a62b5842883370e3c2e7839b0222060c0bf81350cc61cbc39687311776258c01c87230baa171c1ca801b001a002c0aa80dd021e055c06c8b8115722ecc09783550372165c4fa865705f2147c35b867b10e2133444a83ad0f3e1f6c0cd8b8f01ea10043e942f79f562be2088c72d0e5e1a0c59f87311776258c01c839b0bb217541cc83950d6a0444099842313ea2e3c2fd87c117de008c0908af918ce08ec06d81df0015044635a872d0e5e1cc45dd80390bb2175408885fb05ee2e3a088c72f0e5a1cc45dd81110a3e0be400d86b514c206ec33189630e460e6c2e383870f821aec071887b174a20f43c8812501e21eec006800b01ba12540d88c89176604ec55c47bb8f761cbc3968a610d6a1f043418b3f12c60e541c7824d01ba34dc10d82bc8f771cbc39687311776198c08882f90a3e1c8c35d887910c21eec00d8683167e00e41ca838f15f20a1c10a81cf0579044635a85d90baa044417bc0bf083104461cd83950baa1cb439789f5025e1ad43318731177600e43918b8f08d217ec28d87c101b6044457c828705ee1aec43a887710ba193a088c72d0e5e27d44b181108f831cbc39685d50b9e13343e08ba48d6b1cb439786b5171e00e4397872d0e622eec2fd8d228d6b1cb43978a610bb2175435a80bf08411ad6397872d0e622eec35a87ff85ee0be457c803f13e91ad600d86630e5e1cb43988bbb00721c8c35a89f50a3e1ffc2fe8af9007a266c35b803908da0a24397872d037621d443b876d018a01840718b91076e2e923ffc72f0e5a1cc45dd86b513ea147c200801b0f1a06ec33180390e4617542e38d330d76038c43a887b174a21dc41e83b7106e1e445c8812508ca15e40788f3b0fa714245d446b5803606ec331872f0e5a1cc45dd80390e4600ec01f899b15f20a2423685fd0d6a195c43a867b10ee0edc3b68b9100c20312341c72f0e5a29843318731177600e4391839b0baa0e5415582f31f4e1a0c1d680e113ea04cc00d87d30fb711a42fd851b0ffd1f4e05c8b8e8f8333dc2588d328f43196c77047998e621cb42ea85c70a12041c35247558cae1d2e2f685ea8c17182c2f5402180422e3a3a2c4fd022d1c06398872f072a0e3c00583bd002e0af434146678752004420083c08b3b17bc21142678e661cc413340bf875202fc2fb85118cae17aa05fcfbb017d0de6399872f0c5d09a62fb85ea821b043452e8a4b028a284a086c10d153e04ec5ba424d982e05ac64442498752036c32d8eb6833f1cbc39686f4832f3cdc327413180721cc43968b7f0bfa2b72086c13f02722ad205fc6571f7900e6399872d0b9e0e6c1c780bf0072060c52f40398e5e1cb43998bb9067a15ec3988bb70e4600e44f9851f05f2043433187050f82221a086c72d0e6600e44f980e11e222cf2083c395070e17d41744039807203c47db40b7891e133201cc72f0e5a1ccc5dc833d0af61cc45db8723072a0e3c01c874b110e02dc42d87051f3a2cf2081cf1f099902de05b800f0e5a1ccc4b08103167a03844f9800b07360e542ea87d3025d040e08386631e2102de01c874b020e198c399872d02062e8c2ea85cf016e02e426a41078e661cb401c874b110e1cbc5dc833d0af61c8c38240b78e5a1ccc1cd83950baa04cc4f980e1167a17641cc80bf01ae26645c58fb5016e076c02f8afe82071cb439988870e5e2ee419e857b0e622edc39186650e0902de39687330bb20e641cd80bf01ae26642ea83951792007c09989f280731cb439981bb017e1cc45db87230bb217542e7839b07321e2c439803913e6147c17c81250036038c06b8ba31332007c5c580b9084602dc26a40b9876e3dd205bc6630bf21aea01cc5d507360e540978873017e1cb43988733176e1c8c2ec839b073202e45d38511016e266406b824900722bd417b86b8816f1cb43988733176e02e45d380b705ee040c57a40b78e5a1ccc05b8b3d01722e9c43983950e5a1cc43998bb70a221c8c1c782c10cc61ada081c39b072a1754099872d0e621ccc5db8511106a1cbc5dc857b03762584391803f00662e2c23585bf0b3a2adc081800a81731cb439987db0e5e2ee419e81bb0e622edc391810b020e043455b807d05de0d641bf872d0e661e840dd80bf0e622edc2ec85d507360e641ca8133017204c44cc803901a6092430e808b182e05ac0cb41318e661cb44b0828515ea0446019800a81731ccc396803b007e26641428af4816f1f6c3d0872f0e5a1ccc5dc833d037602fc3988bb70e4617641cd839905e603844f981110b6e144428d8ba717163edc085810d156e01f41ac837f033e022c069899901721ccc39685d5072a0de414280b715ea067c01f8ab7021604c205cc72d0e661cc45db81110a362e2c2888ba70b6e03844f982f30fb61e843978bb9067a06ec05f872317f6042c0868ab700fa0d641bf819f050a02e457a803f1791092601c803b15cd044639687310e662edc179872f1772199c3918798817f1cb43998fc913e602fc59e82690492044439687330e8a2adc7e489f3037a25842e7839b071e05fc09a8155049a002c5bd888502ae) (ReplayFast.packedGroup 6 0x13540cac9f501ca2e92036c0210e5e1cb43988bbb00722e3c2fd806d00eb00cc69e8ca90e5e1cb41ca838f0fa501b639880790e6617bc30a4021839e01e4019872f0e5a1cc45dd896300720e6c2ec8399072a0e3c010899b01aa034c007806d171e17ec6568195078201d40cdc2c103cd01b6019872f0e5a1cc45dd80390802102c01e819515f217f469e402180f200cc397872d0e622eec01c839b0baa173c1c78021001e01b40c18a610336100420584d5032a2e9469e8c1b01ce17f402f8b3f15f2076c580419b8e5e1cb41c785cf07360084007806d0306298401c80b30e622eec4b185d5072a2e3c02180450bf604bc1158b4d049901b600d803908da0a240df8079078e1cbc39687311776014c06287730ede1f94430883f10061e3c0368b8f0bf6146c1fb406d803601e4019872f0e5a1cc45dd80390e460e6c2ea85cf0b8e0e1c200840b09aa2e9428b8195189234f467d85fd096e2be42df803f13ea066c17c806d02490656397872d0e622eec01985d50b9e13545d28089872a0e3c0c940218042004c04441938cd23c3205cc65f1d990226397872d00a602e45c7839b072a175409989f5016601e40198731177600e42e7817314c2038c5d284d507fe022417b40b98e5a1cbc1cd83950baa04cc4fa80330e622eec01c801f032a1e445f940218e5a1cbc1cd83950baa04cc4fa81cf00f200cc01c85cf071e060c53080e301c22e9459f84d50172017c0308b011722076c1db8af904ce008205cc3ad0e5e1cb43988bbb00720e541c38bc9032a00745c78af9076e30041bc407980661cbc396839b0baa173c1ca838f017201e40998183022327d453080e11e1901e6397872d00f2298402985d907320e6c05c80d513361cc45dd80390baa0e5409989f5032604441d68195171e1ad400e808915f11ad605c8bcd0d6a2f820cac51f08da0a240df85fb003e03141fc87730fca200a088c72d0e5e0e6c1ca85d5026627d401985cf0221064e019872f0e5a17642ea80150026106c380895d171d01e6397872d12c6064c005807900ee217458041938e5e1cb40c98b8f0bb20e641cd80b901aa266c00280330e5e1cb44b1839b0baa173c2e38395071e04cc0bf89f5169a03740ab801f099e14245d98beb174a12145d44193817217542ec841b002a05ce019872f0e5a258c1cd85d50b9e0e541c7813302fe27d400580dd1ec60b045d280e5167d02e6397872d0e622eec4b18039073617642ea85cf0b8e0e3c1c3801b0f1a17e42fd85fd171e2be43e08419007e00f401b89f5133606f417c851f08da02e406287710ee61dbc41e87e510c21f8441f878f024a03c40da8ab901ea2ea4284817301123de40bf408980661cbc3968395071e298407180e1174a2cfc1db82c703b602220b9c72f0e5a171c1c3839b01e206d455c87230b9e0e3c5fb818303260654530837f02e616fa05cc72d0e5e00e43988bbb0f1a17f457c87bf043602e23dfc05300721cb4397873117761e342fd8b8f0bfa2be401f89f500661cbc396839b0b9e0e541c78183058e1eee53080e1167d1e36397872d0e622eec3c687ff0f1a1f043dd84150fb61cb4397801b10ea21943f287bf10be218443c873117761c8c4388af9007e08ac4fa851f0e021aea43ac0390e46193a438c21303d202e242ec72f0e66091c31747db80661cbc3968039073617642ea85cf073211b4232899b1722034c01d807313ea2984088c0e302211f4e16382b7167d1f0601c872f0e5a0a1c1448af9007a266a3c6c78d0f77311468686b58e5e1cb42ec85c7088a1ad23c8c0330e5e1cb42ea85cf075a12e4088478d8e621ccc30e8227017317642e38399070e02e2380c0330e5e1cb43988bbb0baa173c1ca838f058e135459f866917491ad622b8ba0822313545d240b988ae09e4397872d174202e401c4103907a1dc205fc28908da030205cc63d164501b60da8195157100ce03685f90cc61cbc396873117761ccc39180bf0d6a00cc4fa82f90a3e1aec43a887710ba02e47d28110817317e401c872f0e5a1c8c4ee899a80671cbc39685cf073601b405c80bf082a00cc39889630baa0e5408146b580da02e405f841500661cbc396873112c60e6c2ea85cf072a1ad44fa8103825e3e6c2f281030cf51ad602980b9003601b42fc86630e5e1cb43988bbb00721c8c0de82f90a3e1aec43a88770eda1ad449d899a8d6b1cc405c806d017e1ccc01e81118bda185a05fc38f072a01b405c87330e621874115872f0c2a179476f4033817201b42fc86630e5e1cb43988bbb00721ccc3918111171e187428d8033005e27d44cd82f9017d0446397872d00da17e43318731177600e43918035006227d44cd82f90a3e02fe35d887510ee21744ee40b98bb2175408880b9017e106a0cdc72d0e5e27d44b1839b0baa173c1c78b4d02fe29840718103174902e608880b90e5e1cb44b181110d6a0e6c1ca85d5026627d40cd85cf071e2e941e280e314c205fc06c87008d6b0ee41dd8b5083370444036819b07fe099c2f78fa700da0e541c78387057a0874174895e833704442ea85d908361e340cd46838e621cb42f686a0833717542e385090e621cb43cc86570d4104463978731072a01b4399861d0c2a17942f8867d1ede3bca036c72f0e5a1cc45dd896300720e6c2ea85cf072a0e3c088817f0306066c09989f50d06))) (q (q (ReplayFast.packedGroup 6 0x1ccc398872f0e5a05fc06e8d370ede041c35284d709fe126403e81eb199632d43cf87f9057e0c443d08f070fff1ccc39888748f4332d40e683a30c720f443f98f0511021e8464987c71db6333215fc5e71a6e1dbc665879f196a1cbc1ca838f13e60a843698f050f420afc5988b3b158d1fe60e6861f09ae0e8c3808ebc83d7135c06e876f0bce34dc399872f0ff2338c3cf81eb0ffe3c1c3cf87330e62090451888748fff1e7c1218a31110d1fe61698c6083d71ccc2ec85c70e0207ac31d844f15d501f626b83a30fa6332c67181cb00fa0c4477a82a90e021dc679687ce8933333c69f898d0fa5041e06e85d90b8e1a7c08381a1089e1ffa0bfc5ed0bce1794398872d071e0e1c1948243048a09940bf86a50592041c06d849f0ee21fe44cd8ccb196a1264639499b8c3e25861d181cb1e551fe61d18ccf191e307c0e5804d1d911dc62f385d50b9e095c77c896089330c5c4f9417f871e0e1c19485ed0bca1cc4397872d0736173c2e383950d3e13fc0d887f90ee2333c6658cb518e60c5c4f98499092605fc33d810d199a0b044fa4771870e171c1cd81b109ae0e3c19482430e661cbc4c6899b19c6284c518877116f227cc368849916dd1dc62f387330e5e00843698bab093234dc3b787709463072c12383a30c720f443f88f0510fe325c3d1820903a9284e6718c7704861ccc397872d07320e541c786291e0a3d2c119810d0f3e12643b7499b8bca1cc43978395071e0b4c6338c4d062e266c4f98499092619ec1608c6913eb0acc59686d1165527ce2f387311a6e1dbc56988870bfe17f45b0499b98ce0e641ca813113333c14119498d99ce0b4c63647f9871e0e1c19483a300fa333c65a8c730c3e07ce0e68fc080fb01f426b824504ca0e8c399872f039607cc3da88310ff20f4431c8b4316aa1b4c6974963862e3df24b0c7a109a90a966678ce7039607cc3d888810f8e0a94155867d1a820ac47828cae92bf0c5c77a484990921a924aec3a30396200a3c8c7330e5a1e4458a493b84ca3bd2443c79f0e661cc43b886d315a62ddc3008b5e8ee31ccc398872f0ee11e7e398872d00722b9c3cf85ff171921e62fe85ff162521d658f8abf0c022c42438c6d11e391efe0d087bf0151217606c81a10239214e06c81a102cd21261648ed8908b0e8c7614803908a12323ffc5e7073617641cc8117001602ac7dc802d805a035a3e9c7330e621f4c5a98b450bfa2d1a3edcef519c51f4e3998731159a2b3c2fd8ac88f833c040f847bf8bce002c3ddc39b0baa0e5408a802d02651ede5758aed0bf62b7a3cfc7310e5a2b9c57b4791973218ec5c9478f834202c23c6c88110a51dce42485e28ee32ed4579860117111dbe2f385d90baa1064791842080431b7c36c80208ed31cf45ce86d317351cf6397872d16ce2dac3688b688e4717642e385f7089d1c06322863d00711ad60e58ef68d071ccc39784390c5119be5878b870c762e0a28dca771319125e0c380a500061cf43b444658cde17aa20fc34d0305107639582870bfe193a1bcc29501a50bde240829d01a9099e20e85d3083d09362378450833b11dc2bf85dc832b071408581b4832719e42c387108307070c0c14157867a1c0a087c65d0e9502e60088fb080eb14942d484710bb900ce0018f2f02910086396872f032a0934010808b0e5e1cb44b180390736173c1c780330036031c005899b017206fc144846d018629843b5817f02aa043c0ab8895026a2e0455c8bb30f3e0d542cb819c806700cc1ca838f0e5a1cbc2ea80750b9e13545d287311776064c396872f07360e542ea813313ea00cc03a85cf09aa2e941268963071e2fcc071812114c231a45a6817e849b01d4006801304cd06567c780b914c105ce32e86f2817301d4019872f0e5a17542e78395071e13545d280e71e1901d603a80330e5e1cb41cd85d50b9e0e541c78011002a005c0c182c702660bda03ac72f0e5a258c03a800a81131edc0f8407580ea1cbc396839b0baa0e540448415026627d405c8ba501c605cc53040b9806617542e784cf092e124c341408980ea1ccc3988f8c80eb00cc397872d0e622eec01c85d90baa0e541c7807501722e9404485fb0bfa2e3c57c8421007e27d40728f0c81131cb439780b9174a1cc45dd8033011234f205cc24d00ea008404580330e5e1cb43988bbb12c600e42ec85d50b9e17ec2fe8b8f15f210841db83bb007a006c3e08b910016266c23281bf01861dcc3f2883f099e124c24a8ba9176615ac7b6407580721cbc3968731177602e45c785fb0066258c2ea85cf00ea005c1e1800b1f4200e4397872d0e622eec5c785fb12c60e3c1c381951f120ca466585f71e9106566448ce300421cbc3968b81062e34fc7748ccb022309cc12240b98e5e1cb44b184010172005c00580330e5e1cb41cd85d50b9e0e541c7811101b2037409782c1099e0652088c0330e5e1cb41cd85d50b9e0e541c7813302fe044217bc7bb13e909360198d3d0e5e1cb41ca838f0582338c1598b3e81731cbc3968731177600e41cc839504762be42fe807480f31ccc39885ef1e0501b62f980b88043008403c806d049a102c1ff826780661cbc396839b0baa173c1ca838f058e04cc26a8195832a2cfa126c06d004201e4019872f0e5a1cc45dd80390baa173c1cc8395071e0b1c03a8b3f0bfa2be411d8401007e) (ReplayFast.packedGroup 6 0x17541c783870cde0ca40d080ab005a1c8c1d386150c2e00f420d402d834203642f4802c8ff311b42df883910c2217c4ee468384d61a0a3dbc3110f43091c12141dd83ba34123b8c273016107760ee86cf8cbe01bc3d041dd8d9e01bc398872f0e5a17542e381dd0cba05cc37886a30d420c4429b82c909ae14241738cb5198e07ce0e68efe83bb01bc2ea85c70ff2077428482e703fe34bc399872f1e0e19ba0eec7f903ba1cb439886a505ce171c2ec84570b9e156c03e877106221c0469d8c6d09c207cc3c8477185920e8c3db8d3b19ce31b40e684e10ee11ede16483a30c3e0f2c1d1872f0e5a338462c84e11e3a0f443f988811086178c4a886d112a5077603787310e5a17642ea85c707320e541c78387089e1fe4139876903f6091412080b1015a0b9c19481590a121a842f4800b03ba1eda3fcc6cf19851f6e33085ea8f77004421041f383ea07ca3dbc02f04751ec612f824280fb01f461f479980f6002a3b4c27303fd1cf61938244805b002c055802d022a1a5c08b46db864e05ca367c6cf0db634bc0b9c72f0e5a05ca36dc6cf1f120c9c69746cf9a0a01bc0f486db0f3e1b3c337c5cf0b8e1b342ad85d9089e1c0403e8cdf187e214c2e785c70d9a156c396866f1906151c18b863916e91c0639e80210ed11b3e2e3806f03d21b6c36685d9089e05fc3cf87310e5a0e3c1c38311065203643cc807d0e02337c61f8ef505921a8c3678f568f331b341c7838706520c4430f81cb0e621cb42f1884311021fcc3cc83d104ca09ac26b878f109230ba3d1c72f0e5a25244a686d1129d1e861d585ea8ed31cbc39687688ee31dc4154479f80de1cc439685d50b8e0e541c382e90a121aa23ccc7310e5a1fcc3d883d10f3e3aca3b7c3111de91c8e03785ea8d0701bc79344979d820f321cdc1c90f4505fe1d183a51a1101be2fa85ed073205fc0374107809e125a037c72300de17c4691406f8e4617dc2e385d900de022c22b87990e4617dc2ec806f011617c4083839b0baa0e641ca841908421dbc00880db025e010434180d28f3301f43cc476f8bee17c43b7472380de022c1cc838704f21c8a3ccc7330f6e1e6430085fd17051e663998731173e17fc5c247238be61e64037808b0bb2171c22b807d0e4617b4691479f89ae0b243524799998609ac03741d983920762391c7330e622af458c85fd162d041e2f985f5020d07ce39987310e5e1cb45b28b9317322e545cb8ae90bfa1b4c69f410780de022c1c3839904f21794397872d048a041c3d086f0820f1cb439881f309ae1a94164806f01160e1c1cc8279048a0c443cc85ed071e0ca406c876f0ff2041c39187db1995041e2f687f90ede041c03741f380de022c1c3839904f209142f2872f0e5a07cc37883270a6e3e2465d8cc70f763ca20f9c06f01160e1c1cc8279048a171c2ec84570f3217b4397872d071e0ca406c876f0ff207cc3918d0d1a7e34cc1d18445163a21c458d47238e621c8a0f9c06f0bda041e135808b070e0e6413c85c70bb2115c399873119961eec0f9879f0f6e18ec08347b78e661cc43db47f98bce34da3ddc44519751c8e3ff8879158217ec55d407d888a3412037cc3f00fa17dc2f3827304821c8c037800a8e4701f413987bb0e5a179439786f3064e0e6c2e383870ff2036c39181b101611fe639685e50e5e1eec37886f30f430c9c3d047d3839a0aa23dfc3a307991eee03e87bf04e61eec12085e7001617dc03747bf80fa17dc2f287330e621cbc6258c37185e187c1d181cd0c563c141238c290f460aac158867d18911eee03e85f70bb2171c1c7838704e609141948159089e02c23d1c1d90bc63e2c3d147a18b9e171c2ae407d8be601f2367c1a10f7602aa337cd1b0a8a320a01cc7310e5a00e45d885fd15e1190606e855a8a8f1ccc397803917561b4c5b7407d8bca1cbc396807d0de60c9c7748cc28933151c38c882d107a225a15fc01703c501be399872f073617642e785c70732113c056806f01ae0044152c43d0c5107ce399872d0cdd07ae75a87e8820f18045cf407d8bce1cc43968c3f00fa1e640838d131976335c684861f03960e940f986a505920a9406c81a10016045c0f5815f06223b62152ccd71a120e946898fc118f507ce68981cb0c3e1e642f387330e5e135c34f82a501b206843df81f300150a9668483a51a2631ec2a28802820f01f43cc85e70e621cb41d1810701b2068400582bf054a1a9408b82c903d600b40af80a9062209944cd8cb50c3e0f2e0e68ed8805b3ee41cd85d9073200b215fc5e700fa1e6408380d9001617b43b78d3703420e8c398872d199e339c69f81cb0f3e0a943528117059207ac0af83110c823bd2152c5e701b2002c0d087330e5e1a7c3df81f3822a07ac783815e83d73ee47c74107874601f42f687330e621cb42e785c7071e0e1c194855f020e0b2435284d71a5e07ac6658cb5198e31cc2a28317091a2dbc5b88b75102617ec31c88810fe60f2a0f5c6cf1a36320c2a2895c82ff0e544cc4107871e0e1c194824504ca171c2e7855f0746041c3678961196a07cc6394107871e0e1c194824504ca1794398872f07320e54152407d8bda179c398872d00fa32ec6868cd702fe03740838d370ede1a943e984ff05a631720bfcd1319ae343465d838f070e0ca463d8245062e09944f980db1efa317203ec5ed0bce)) (q (ReplayFast.packedGroup 6 0x2e5612f843c97273afc0f84b919dca07525c7c21b03f52e3651c87be97170fa47c84b898afa15825c3c0a717052e1600b83c097070dbc0d9403f807e0c240994b81986230cc2ee4b7f8cc215645bdc0dd09412dde1f1861896eb02c40558b6b851e035a5b4c11f008d2d9e2d7844e96cb319c632839c96c326247b04b5f859207f25aac4d716a7129424f4b518ab2037455f4b4787160e441604b4587563de25a1c1b101612cfe1a3828b07392cf66098c1107392cee257866c966308040f74b2d85560792593c1f116470804550caa103c92c7e2f88b1e964311cc1ee4b1f843a07ea58ec30304712c6e14e80ac963308a415c81e4962b1224589c3e31623135c1ef4b0f89ae0f42580c5ef07b927d620a89f495f313f47bd83df08e22be257fc7ed07692be61ef8abf080e2b4a57bcf1707692bd62b483b495e73d1c0ea485f8942126c00284d710bd2bc61f483b095db09947594aeb841607c2574c4c507892b9e56084a095bb08cc0204ad38a9a154c2ee4acf802a0f02566cee514252b262628ac7893e2b0600283c4957f19842514ab78be22ada55cc73707612ade11282db03f92a861558eae94c305840e181790bb9297e259848894bb00440224a4b87f60f72518c5ef07fe0f72509c20703a927d60088f5c93e711bc1e049998bde26624eec7810201266e29b88528ffb1ff43b0499987fe0f7a4c6cebb079d258621284a5078925761d385ea92a70ac4757495187c612947ae494f8556079a4a6c3e9079d225e1f683ce904f209c2f1489587820f141f18889894a221e1e788819e36122243fc0ff0f063c9243bc74310eb1f347574325834202a218fc31f064921c675780e5091121be1598eae864b0c941ce48698dce17aa2c7c58f06a2060a433c7910f8910de21b83c490c30aac153485f9eba216e1f183ce90ab0aac33f484d87d60f3a425c4b11c6d212610881d4908f20643d54843855e20da41fc4b3056620f62448efd1d5d1c2632c87090ded20e62588822906f3abc41acee703b120ce1d38f66906312bc244482d802e0f12414c3a50005209e40c8488904b005c0f3482389123c4c1da482187522d3240ec4010085203e15081d890131c9c593480787562a820abc72702ad200e394885a90031cc47b847ff85fa3d4a3f2c73119610ed61d083b48d771ca435d46b98e521ae2359c7290d6505d60dd81748e331c9438c40bd837e02f21d7c3a1075d0ece1d083b287630e841d846b78e521ada37fc7270dfd07560e481d4879f0e8c1e741d78392075a0e9c1c903a503160df80c4818306fc060464f8e56193a092c1bd02491c1639387048dfb1c9c37e47038e4e1c0a028c7e500a11f5e41e880080071f5c00147cf8fae1f3a3c3c7d70f0d1df63eb877c8ebf1f5c3af4521906214823cbc8310f2d1e1641887848ef720c43bd475d90621d723fec861101d1fce43088088fc721dc41047e190ee20723efc8770ff91f7644488288fb3222440347b9912a209a3d1c85510d11e5642a87948ef321543bc476590de1d92388c8810e211e7e440884c8eb322043ac479190fe219a3b8c87f1095178e42385e28b7f20fc2df4761907216fa3a3c8370b7d1cb641a85be8e4320cc2df4521904a1482388c8230a410dfe3f0837e8e031f7c1bf40518ec20142001c7470005126639385950da215b424c4489874a1222246c3a5091906e61d38ef8833306e40cc40c3837e030a367c1cd1db50a9e0e682a683e3072c0f841ed839607b20f7c1cb03dd0f461d183d0883b11a420e41958b5a065220fc077083d09362d1824c83271cbc0c94379838e0de21e1c017078502fe0df80be8d971cac4ee46a983923dda341c52b1ec919be1818f6e8cab004c79a40d7838e035a068c1c701a1033e0e380ce81ab071c06a43c1874e0f02069c1c701a505f60e1817c82f7070c0bd4181838606020dac1c1036906c60e081b08bab1ccc32a43c5874e0f1224fc3ab093d12761d5849c89370eac24d43bf874e0efa1efc3a907bd0f6e1d483da87bb0ea41ee44a187561282251c3ab094504ce0e28132825b0714096412f838a04ba22cc7310d9506be0e081ae836707040d944538e5a1c821e6c72f0e210bde0e382f681730e9c05c421384260dfc3ee88770f710e3e1bf85bf1eaa1f8a1c3c7d906fd0aa61bf87e50fc507760d080aa82ff031c041417388b21714229410784d61114083402d8d9e00b20acc017033501f61d1807c805b1cbc39685cf0b8e00b432e81730de20c9c2ae40899d721e92016c02d1a0901f60e58088805b34bc037873103ba1ccc396802d05520b9c30a83e31f461aa426b81591f7e05fc30f807d1f510aa62e785c70ab61764016815908ae077403787330e621cb42ea8395070e142435286150c2e0f8c7a982a91a7631b403e84e10f210aa6398872d0baa171c28486a50bb2115c0bf807d0f221c041e683110fe622043e382a919c2138462c415983ba3e8c03787330e621cb42ec85d50b8e0e3c1c382730ed204440fd82e70652089c28486a10bd218547d9844f00de09cc0fd8771015a056477c8fa4805b0774016866f199e312c03e86828cdf0e1c1cc802d04f2173c2e3855b0bb2113c3cf81dd00de1ccc3988395071e091403e83290f46036430a86171f263c1411842a9839a0b24154402d9a5e1e7c2ec85c7089e077403787330e62) (ReplayFast.packedGroup 6 0x2fea69bc259048534ce00b8d089a5f16841ce85250a460f0a693c0750b520f0c291839c995b16846564d2384b218c268dc5ad1705344e4db8d1184b20902671cc1304f123be0098257072a23bc67181e69a1b0cfc1624d09848609040f181e719ae0cfc6844ce3867e338a684c36519c70a341624ce18b1a060a66fc7e90765335e0f3830303c5250e1f983b091df095c00983950606079a0fbc1f7115307340e58e5083ef26dc12a8ce3136e33840fb876919ce250c4db825519ee335c00b8013087e0e2c0e6824306860c6c1a28cdf18c234244778d0d115211147348d6707e639ca477c1cd1b7636b46a48db507da05ac4774d0d816a11146b34d099b2211146c14cdf9a0a18aa0fbc1f719bd338612a8ce103c1341623e85d499ef003c10d8cf699f716141ce4cf783c60d1c0f24ceb8a0e0462673c21d0be207f24a1c9b7039a072c12a8ce5067e0d140f086310c56109465d8943043a3942672c2550485338e0f38ce1867e090a66fc2550481335e1c580cf01aa004c23d81e70692021a4a1cc6717f611e44a14cd38ebe1fba667c25f010533362378454999717dc0ff4cc7824200aa01fc533007d330e1f483b2997709141a08240996b16bc2294cb38636057c658c34d048532be11381fa995b14940ce4ca9887a18b2651c25d19370c741214c978bee07ec17e824506c631d663a824499270db42d8817308aa06d42fb847102260f7a647c25b048531d61208c5785260d0416249b78392073471548b189720eca450c5f10c3522761278240913707340e581c30382071c65989b70caa32246028bd9113602d463d8c2c913731d40e681cb196626dc6448bd90bae071c0e081c30ba20714450889d1136038c09088b118ae0364005811702c2005c05b4c75839a072c65989b719122f640e181c70caa301463a816b1906228405a8c2c9913071c0e2800f04360102641c1c7038231ee13980a8982f17cc60b4c77884a0ed2566cf13091527ae10381ef159a1eba4dbc1cd039232524b4c1c7038207144f58969012a26da639c017069618840c983c498db18ac316834b18d3162c1e64c6788e60a442ea4c659e66213a630c5f707b931763188c598c56178623c85d48bbf17842ef873898ab001475c87591d6a0f3c01581f118a3135c3b1c11f05920462034c06900521d643b14c4d86ce169c0ad81b09897072c1d187e90fda3ae475a85e30f7e190c0f74b9383960b4c5c94c4981ae31161478240987f1a2434985ea986f036c27f8c338cbe127a3f2c30b0fc930c67a6824a985f14d4186813298530a7406b4c238416181457781f0983f14942998118983714d40974c178a0e0f82562c53508b128564dd8ac501c62852567c439159d304e1208365048530062bf858509412cfe11282dd03f900860108b3e95f3008457c4a6180422982569c02115a50c7e010831e833b00840ce4075804201d22eec0211eb10e7601085dc858b00841ce42c3858a0e241614bfb8baa0a445fbc25304812fce39b83b297df08040f64beb8622091252dca5b1565292609d8a4897c319b4245886b903221aa5eec84709152f461d98f4703ad2f3610081e497930e8476349a5941203cc4d2499f93fa03d44cf4b638592135c41f4a71949e2a9409c8b6294df03742ac816093f327e4538813f14dd2eee247855c9773031c0214bb7864e090a3cec74f0f391f060e587c0976b082c0f74acb801a2d12531ca63159603d44de4bb385a63aba5d8c3a10ee5296e5b9813914b52ebe27e84a2973b1d9c051417f801a05fa5becf510e8d2bce25783b2953f3bac399ced71d5d1cc63f683b28e5f2bcc1d946db84ca090234bc1cb1e023bea2eccee503b1173e54a8a8701ee26ba2e3c6d1153d0e6625283b2872b095c00981e2854b0b243b4419f86760e3a016c00f005901e60dd833900ca3d3a037c20903dd00b610d81e280432e740108079005901b615b81d68043348c399872f0bb2173c39887b1054a1cc4036819f0bf201bc0108d2e80df3c14016869700de17642e38399072a08cc11d827308022df2036c02d00da173c2e3855b0db615725cdcb9b054d2df622a83dc96f308240ea8b2d9e6207ba577c74910a11f6e1d587da95b70c9c3d8454785923aba098c201165900862a3802080730ea400540218262008401c47318d2e1ccc3978f068a8f1ccc398872f0a8e00843688b7916fa17f456d45478e5e151c5d785fd15de1b4c56a4baf8e621cbc5d786d316e12eb60e487e697573b3c1d9488191020f425d4c18302c12e9e7a381d8974b080412381d4833f1a5c399872f1e0e067a5d1c61f1d8d2e8613581ee973f013c3a1472390321fb4257872316272c4c1d94723895e121a34bc02d07521a5c3914b9184be09023f3c7e7076500c601880d6961326243964697805a2c2403c872f0e6601bc5c881fb03fe18ac1cc839504b208ec200869707bd2c260378b9103f608040ff82c916122e7c399872f0c56091c12c8c9b048a075418887a919a63b5c15882a297231ccc397862b0c5217642e78b95005a01b432e8ba11722330a5d0c61f1a5d2e46016807903961ccc397862b048e346c1d2825910823b4c5c88ca29613195c6934b0785a60f2a582cb09160a1b445834b9f875a2e7639787330c5217642e78edd087918ce31985e297373bf42454b9983aa2e5e3d28eb503e1)))) (q (q (q (ReplayFast.packedGroup 6 0x2f5a05ec1df000a004c00681ed03f2038443f801d017a2f5c4e382d5838e07044f4839303820e3416a40bd83f200140ef8013001a07b407080e307661fbc3d681d906721fa475a887f050a007417a839303820e344e38a2b017a0b5604682bd14fd02f65de81b7017a040c1bf82d51d6528ae0e381c104ca023c0548bca944b1af430d41f9800a077c009800d10fe00740f6839303860e340fc8bd893d331ec5e549c78742226c0e381c300061cd455c87ef1dca10941d9808501ca091c0ec487f874207b444d83930382070c1cb81c51e5e2eac5008a19046208ec2f8887f03ea045451a80f30e6a02343b48c2090ff070c0e08a0103da0e4c0e3838d015228940498c2d03f30af41578a2a83db0e4c0e381c103860e5c0e28bd502420074627811503da280450c823103ea02a40fc8a2483db07140e08bd50242313c08a801d0726071c1cb80e103da2b0c53f823103ea02a458181f98126309a0f6c393071a0af20efcf1d0726071c0e081c3071a0e5c1c28c0703f207b44bb8a0110fe299c0708f2f14fe077c5ff41ed83f23c7460383a1000a226c1c981c70382070c1c68397070a07b41888c1902be25c47968bfd10fe2f1c0a0800f18161cd20f6c1f91e3a301c0e381c303da25c44f480e3180a271c398c7310f9907b60fc8f1d180e0e4c1c68397070a305443f8bf918062cbc7958f2d05922f1c0f6800f0f5e302e5d58bfe97f307e443f8f1d180e0e4c0e3838d072e0e140e28bf9178e32240248bff1e5e3c9c0fa8f2a97f307e478e8c070742226c79689e917f23cdc3e647418e821f4a5fcc9c718092eae7678ee5076603940eb49c781c20a8a43fc1c7038a080400e8049178d07e678e8c07074200140e381c1038607144b389a313622cbc4f48c1513b2271c0fc82e717f221fc26b83df18161384608865f093e129466f8bab0fe1337e3df81c7038210fc04a80ab17e921fe44d8f3510fd306600281c103860c4409c815f17f927a659782c913d208046c149e9800a07140e082c9022a2fe460c8b2f1e3a301c4f4821b03be2f1c090802b139e1d640738cde93d300140e281c1059204545fc8b2f1e3a301c1d0889b0726071c1c68397070a2ffc7978967136227a407c89e7016e279407381d70f563cde3a18f35811a320c5fa4f2f81c603845e84c198382071453380f3137d30560e381c11e692cbe0e381c5165e01245e38c031e3a301c2eb85d11e5e26fc1058c150bda186c35e8c18816f175c2e880b693d307140e089b1000a070c0b089e902762ff2797cb2f038e07140248bc718063c7479780050bae07042e880e302422fe408b84d71e6e0074570807d099a13f46054f378bae071c2e8898f09fe1332797c005038207147974c1989aa306425c89e4965f300c00281c1038a2cbc797c2c9022a2fe41698c04965f08040e381c1038a2cbc4b389b11e5e3cd6132809301522fd2797cf1d180e0e4c1c68397070a3cbc5e3800f17fe07b43da87af0fda3b941d980e703ad3cbe0158f7f03d92cbe1008f1d180e00142eb839303820e342e88397070a071407180e117a22ffc00781df178e2cbc09084cd17f2045c26b84fd00fa302a796c01b1e3a301c1c981c703860e5c0e289711346007450c8f2704ca3cac16481f50462300c0ef81ed14561ed407287309e5707140e189a3038228040028115146a03cc5fc4f278386070450081c71e4e25c278ec0050726071c0e081c3072e071400b8011002a2f1c78e89711402268c090801d17f2286408a823103ea3c9e0548f2b14493c760088015178e3c9c1008f1c9e4f004400a8bc7002e00141c981c703820e341cb81c51e4e04840708bf9022a0af44c28a7f158608c40fa80a916063cae0498bf49e4f004400a8bc7002e226c1c981c703820e5c0e288cf12ce26fc4d8823100561d6439c808d18f62fd278ec015002e3c747938385072e0e4c1c68bff038a0af460282af139d3c9e1c981c7071a038400e82bd13093c761c9838d038a3c72604c39303860e341cb8385038a302400b801517fe08c45e38c03040e286478ec9bf01c20af45614c09800a175c1c981c103860e342e88397070a07146048cb717b6004c64c8231040e286453389bf026e04840718c7918b62b840b080b7022d2f7e1f983e917bd3c5e11180491e270bfc0fe4f1186060bec0fe4f0d802609840f34bbb8afa16845dd4f078342214c06c8f0582be3c0e2c181829e03102c1ee4eff875211cc2274efd8bd219ec33f834b06060b1277bc2f90a3e04947e580c29de70bf414681f5047106d62d981b49dd30e847434367835a0d9c0d984f90b4e128a770c52b0a460f7a76fc5c10b9a115276ec4af1db7122476ccf130765064e1a581929a4f0ea41e98d27170a16141e14b219a0a2c842ea4ed38522319c6828c609d9b34142ea848100893b0e2fa8f489d7b1d5c0144ebb85c207fa75bc4e1091139a63be87ee9c6f11fc06a49b783fa0dac17d802083ef26dc0fb8d369b6b108c1ef4dad9b6e344e2228e6e915311d406b41f7915226dc44d8d1304da09c411e8dad058a07dc19f81f503c136b64db88a9043236460f082fb1b0717d40fe4ce784da08f46734d418486091412a824f1a1b09c41624ce7843a09041218ce703c209c417d8d0c91df095c4774d3f84b218b269ec00f04563c3a477c2410486304c4774d3b8bda) (ReplayFast.packedGroup 6 0x3c9c0e081c314b53cd61ab87189653175c1c9838d0ba2038c07082c1099e2ca2798c259047d2d0677887750e692a1e09c8a2e94b307040e18a5894673c9c0e081c316822a1c09d8a329e5f1e443364f2d8382071400281169e5717d42f54f278382070c0b18c7e9e3b197c27d84a280f7106c03d4bd380822f4a785c5c9070a114a30ac6bd0c29185e35e8616956b114c2e3c5c70db21b4c55a45c78b8e2a5a6dac6870bd534be0e181c1038a2674289851f14121a345074c5b9f5a316a66fc5c90bb6113c27d8d16817f02fc236828902df05bc1c740bf851202fa0c8c28905f20cf466f80bf8322063c1bf8103017d337e19e857b08da0a2428f82f9071e16fc0c68fad017d33460e08a9703860d841ac810d0d1e2d02639c10318e529b62eb81c105ea0bc45368a850cee1f9244cc8990e3132662e4838518f330642294c73803e11ac62dc16b0189306632e86f689cb1d1c3f184e4982b071c0e0897505122a62558c1c103862a6c09d8a46949307040e18a48934307040e181c5134204ec4d740bf82d602fa52cca5902722ac2605c1390af62aca604c1c1038607144dc8139134d2df639482f90a3e2df435c4c078382070c36f86d314b52a760e081c30da229265248a9c980b2cbc3fd87be980707f4023861b05fe306a5fcc57f0e11212e259884a97eb2c0c6da4bf38b4214220a5c793029526361d183e913192f1e1828bc18a5e04ca5d5c27303f5044e08985ad03612e06183867708b10a5614a80d696cb013c0014b49898e13241ce4b2f8396000a581c3df08e20f82561c347057929fe32e86f894cf196438386f6946b11cc2ea4a2b8c5a31cc31849e987562d224f3cf250ef23b5c07789e5827e0a9a4f1c40107bd277e0028f8493b315fc1e184771a5d273e13a826f058910de00a8436938f19ec18386808b3b170c2e283e10b3a0f6a4e1c25f0f620e9c21c801502aa021a4dec2af136707644d8c7b7054d268e1888242933f12c424543c3874e0f0a4cbc7790f51263e2f6895c92e30e9478540b78a6e07141c285d1038607040e383930b9202dc241855d0ab6263c63d832719b61cf40af826501b20ba462f8971197d265600a84390101264e2f783ff0c3126460028080931f02dc24185d10b92156c2ae8bb704be261661d804b18191cee39d881292f307647988eb292e30b4c75987b50f66206476b848d09163abc073899e92cf07040e288a18a0e045a43fc87f0096013c5fe487f97ea013461248359d661f4c3e4c26517d51e760248043001e08ca3cdc311054d1d160e081c5136603dc553471785622f4238ac1c1038a0364372c2e7022919e627082d3107d145630f8eea811f071c0e08099013a023c4bc44b787c6080430d4335838e070405542d597d20fb4698420f8f961efa106c5d7038e176c0e280410092004420c419f87c6010a05bc0b7038e07040e185371a2e30ec025804f181a31fc32a8a6f01ba327c695815f0622336c30f8bc1036e0cd421282d5001a00545f28cef055e0a9c0f687cd0f8a1f243f68ee511060ed41d881d70dca1b8c28a84b707de083c10687170e2a067a16ac1c703860b5403f4335838e070c04282d5848e07e615781ed906a0a9a05bc1c7038202ac05485c90bb6320c05b844e83bf0abc15340b784ca07040e18d17197e07b462f81df181a013463f80dd02be0c4405b41df83da0e4c0e381c3072e071432a81df001a0104021840b046507b60e081c501b61d120efcc5f038e070c32a8c9f197e0e4c1cb8385038a2f94118820705d2336c1698121137904de35e867c817b197c2f540b79efa336a03dc5d7038e07040e185d1038a001478e81df0026003403d897112ce25dc07180e1131e261426a86770cf2198c4ca899705f2147c19e857b017a02dc0b08993027605d463c8bd318de1e6c7978f5104221aea05ec1c7038225dc0e28967038625c41c9838d072e0e1408b899101ea313c5e78c5b1e5e0804108820716ca2284629407b83be003478e85d70b92071c0e085db0ba2071405e89b103da023403d8c0918f62e0203dc1c5038202f44d881c313463c740ef81ed026e0234009800507260e3403d8c6f184e05844e3887f189e07040e18161038a26c41c98385016e279c07c89d919060ba203dc0bd03be0034009807b03f20ecc3f7877d01da0abc5ec41f9838a070c0fc89a280f707140e080bd1362070c4d18f1d03be07b409b808d00260e4c1c682d507661fa43f787590efa00ac0768285066a07444e1807b13c615e423381750f3a03020fcc393071a0b520f6c005002600340f681c50386268c467889b03f2039c5f941f987260e340e281f883db0714467889b17b632640f683110e861f3439a8757005608041038211196e33d42f881fd0592334415782a2938f07140e189a3072607041c68117016e21fe4f282d581ce07e615e89ce83db07140e089b10386268c0af89df027231e205ec1df001a004c78e800503da02f45ed812118b607e416a82af19a10b560e281c1022a0b2444d8393071a334415e892b10ed07e600281c5038202f478e81df001a2f6c0908c5b022a007400981ed0bae17241c981c7071a176c2e88c0919a20af41578a7f158602340fa80a9170102f600281df002600340f681c1038a21fc00e81f901c603841d987e91d6a02f45e781150592271c51582d51d66)) (q (ReplayFast.packedGroup 6 0x2bd20b8c0bf1e4e07040e185950b2204343468a0882df07040e18ab1028a283a0a8c0bf0bae0e4c0e18151148e1bf44004151817e3c9c2eb83930382070c0a28a0f0dfe200205fcf270bae0e4c0e381c3017e290c4b98151050a0a2450d8a5702de296479b880082df02fc0a88f270386290c0e389730512295c0b88285143609f4513837d0382282c0e289a7070a147c0b7812501e203cc3ff8a3682df02fc0a88f5314b6070c0e389730502287c7938a430512295c3128a4f0aee0dec3c5898902de1c0a0c7c187031e3f1409241718386071c4b98285143607144d385db072e007c0c88a4c82a307040e180bf0b3605420b6c5c90bb611520a8c1c3017e290c79381c11416050447b889b02a21b34785810d0dba3b1a0a8c1c3017e290c79381c1141605040e289a7038e25cc47b889b02da006c00e8a1b0e861eac0a8832d0656287c0ea8a2f0cde076c0888c2682a307140e180bf134e111c0e3897302da007450d801f149a05c452c82f90e52290c79381c11416226c0a088f70e86006c1aa88f90bae0e4c0db85db072e05447a882f114fe1b9c305842104d208e2178c1c5038602fc4d38a1b149a05c452c82f90a3e213c0e088f71e4e226c1c685d1079a198c78586bb021a062e319860282e307140e180bf134e175c3f286750ce628bc0728a5282db070c0e380bf12e605c4061876b1126040c52181c114160d540e289a71e4e05b452c8ef701e603d40c58a3714aa1c6434e810c82db111c0e180bf14860704505835511f206dc178859f06fe0cac517816d0d0a15ca2cfc1c3017e23e479381c10e4a2f1408686e70ae71a2c2f542f1838a070c05f89a705da0bc451b8a2f0d1e05b2223c171038602fc5218f270382282c0a08355038e25cc52d84470b6a15dc2b98a7114a605bc64c810d0dea167c2dc80c31e761daa2dcc1c50386269c0e3897311ee226c00f8a4d157216de1db8cfc8b3f07040e180bf0b37282c0e389730b92176c045809508aa2942223ca5b088e05be36685c9070a07040e18f2714b602fc0b78a42888f070c05f8a4306621c9c0e08a0b06aa07144d38f27036e1c0c442889111260aa417682f9146e2964347810d0b3e1c620b8c1c3017e290c0e08a0b06aa07144d381c712e63c9c0db83970b7a16ec233846d08c229c452b8a510c4a188452d8a2102e21c0c44882a905ea0be450d8a590c1e28d20b8cf270b9207040e183850d9a05be36980c188a6043205fcf27017e04e40b78171018207040e18357021a0d4c54581c112060cbe2e4838508a61a6c7a44171838e070479380bf027225ec0e1872b0e4e295c55986210c462a940428061177d05be0e381c11e4e02fc09c897b0b92070c1c28281051227e452b862318f2071c0e08f27017e04e44bd828914ae070c14089f90c4a2a94030862314b61bd42e387b1183903060e08f27017e04e41978c09036e070c1c685d1018216dc28985190a3e14745568aab14b22a8c3468a6d021a0aa444c86cd180e19cc1e640c183823c9c05f81391812070c06082ed05f20bc45458a59150a1a3c086816d14b6302c6038157110a224c38c859b0d2a2ab20b6c38d0ba219d453f83cc8183071c0e08f27017e04e44bd832f181206dc7b0837f18e605b4060816f1e4e02fc09c81c102e22a8a0c8c6110ba905c604581c11e4e02fc09c89030b92070c2ed8385088e2aa422b83d307aa2ab42cd810d08a6197443486f6818306dc05f832f1ec205b415488910e021d3c0e381c11e4e04e44bd85c903860e140b880c10b6a017c03089f914e2189c52d87030d9a2ad20b6c1c703823c9c05f813912f60cbc0e1846708da29c452b862513f2017c61840bf9e4e071c0e081b70386176c1cb81c5152e27844c5816d1eae3d642dc8a590e52147c0c88a671e1604341b080bf15fa2dba0b8c701071e1d3c0b880c0832307144f085b914b2147c3948f5902da071c4c581c1152e24f479381b703860e342e88cd116de0644144846d017e2dcc1b0818d03120d741ac83cd021a3bdc5868a330dce006c00e801f15aa2d743058ef299a3070454b893d1e4e17240e185db072e0e146688361021a1754087845299a307144f085b914b2147c7ac8f5702da071c4c581b70bb60e5c57ecafd178717e42ea4b6d8af61c1257ec72910121aec5b9887d0c460aa41408afc8b733d647ab816d038e262c0e289e11e4e175c1c981b719a216e45e184590bf2065c5b788010c1a2b54024801d17e116e67938cd11eb23d5c0b681c7131607144f081c1152e06dc0e18a671e1604343928f3716de0a2405f82a90b7214644488b6d0e0a19cc5b94f59838a278417c8a5905da28cc49e8c3e9eaf0e3433181c513c20e4c07082c1165505b60b68f269eab1c142338b08832f0a2423681969ea7070c0e3897314863c9c1408289143e188c52b4f4f8c422a727a5c46700c21cb43ec842a96e3070479386ff0dfa04ec4d08673155f038c54946fd9e4e1bfc4d086630382070c4768b71021a1bf433986751482039451446fd8382070c4ff83610b2e292454e856d1e961bf237fc6631e4e07040e1813f028a23945b8810d0dbe16541ab8aaf14220cc437f8f4b910a3cee4498718955f07040e281c3133a19cc33a8a0701ca27ea52bc1c10386295c09c8aae9e6f176c1cb86bd0ba92dc6345851094b33c9c52c8b7094b7) (ReplayFast.packedGroup 6 0x29140a880c3011602540b68a3e8207070c51e88ed11d6071c4b7889b003e0a1451d8ab90c160edc3308cf28187071c0e1896f08da0a242eb85d10186040c43186cb0bf613541db8a3a850b071c0e1896f0bae176c00d801f1e8228ea0c7c1c7038602fc7938171027625bc0608a4508da0a244758597028605444d082f90a3e1ca444d81b706b61fe439085bf1076285c2fc87d11f5a03141bf8333031e063451186371d8d063e0c780c2831b070c05f8f27027623ac0a1815113420be444d8393072e006c11c8ef30e8607a451987cd01e60a9c16b40c582a23c9c05f89a10a3e071c0e18171027625bc0608a4508da1ca42cb81b70b7e3eb43fc85f905f20d6c50b8289031a0d741ac80c3144628cc00d8ef28183070c05f8f2702e204ec2cb81511342147c39485c9038206dc1c2835f050a285c1bb85bf0ec220ec7d687f3111e0fdc50e80c5147a18841be80c114910fde1af81c307260e343118a4910063e6451440c5838e070c4b785d70bb60a0403180c5085a006c00f83ad14761844211437d86be070c312862114421c0c5244377817e3c9c0b8813b03860a1450b81c712de11ac51d861102dd0a1679380bf02760d7c0e381c312de165c0a889a105f2147c39485c9038206dc1c2835b08ce28f43108a49050a030636686d101810a1609d81c3038e25bc0db89a10b2e0d7c1ad8467147a188452486251442007414282f50e060624445875102490d7e0e1856d0ad629243108a3c86b700741428355831e16fc7d680c285eb071c0e1896f036e16ec2338a3d0c4a18845108a490552224438141719e4e02fc4d085d7038e07040e185d112ea27fc0b8810d06aa0bd4233846d151e2a64312862113f21bd402f8c1d01c610e426a8a9282e307040b88a65038e25d40a880bf1e4e17241c2835b08ce11b45478a9908a6188460c435b934207040e38975003a0a140e189ff0ade23fc28f8729036e0e342e88c5b112221942df854302ae29241e686e7042a2a643a5816e842b17f43654171838223fc0e389751e4e070c2ed839702e2305414089f90c4a2a3c2338355042a17520b8c0bf0382070c4ff856f038e25d40a88f2713420be428f8729036e05c40868595058e2a3415a82f506aa119c2368461151e2a6454886250c42319c4fc8a4914ea0ce4381835f16c10d5679380bf0382070c08682f50b2a27fc2b781511342147c39481b7071a174441d888f02ae29241e686f90cc22ca217ac38d0ba21b341e68a9c856b07040e38975036e17e430882b4858f007c235819198b616fa0b8c0bf0382070c4ff856f11fe071c4ba81511e4e268428f8729036e05c40c885f9042a0ad63fc8a98842b17241c286091e92114a0c8c1c111fe070c4ff81c712ea176c1cb81910baa2a620c8c5c9072606dc1cb838508da16fc62d845300361974795823882e3070479380bf0a82164c2c88a9119be2a520b7c5db072e17520a8c0bf1e4e175c1c981c7038207140a8813b027e25d44d78a9b02de05c43f2845910022a342fc8a99182a1b2c639886282e305bc05f8f2702a204ec0e0813f1536176c1cb8171182a183c2ea41718cc6054479380bf027e04ec0e08a9b16e2292419e856f0e0a221444981c314ce3c2c0868a9d0b2a05c41bb871882e3198c0a88f27017e04fc09d81c115362dc4524833d0ade1c1444881c314ce3c2c0868725036e0aa40b8835b146505c60e088ff187d05be05f8f2702a204ec0e0813f153607144d78a6502de038c549867701c229f20b7cf27017e054409f81c5038204ec4d781c712ea00741428a9b11fe175c1c981c308b217b40b78171018a017c03089f9151e189c2f58a490d0a1a24343865d0b8e173c08d8c6a82e307040e389750726175c22c816f0bf207144d7801d050a17443b681030fbe218c071864f15262a643068a8d0a3a2d6a0b7c46d08d62a643068a8c82a302fc79385d70726071c0e1816f0dfa11640a88171134225bc10a819108da11ac522860d147506460e381c312de285c00e82850322030a10ac1c7038625bc50b801d050a0bd40e089ff0726175c22c85f9036e0e340458187012a063451f8355148a1cac365819710ca2d6410a81cf056a0b1c51443558bda17240e385db038a18340248457179e0bc628383de8323071c0e1896f142e007414281c113fe165c1c985d708b217e40db85d1038a1db40818fad0fbe218c3278a450c1a012451d8bbd0a3a0fe42df83ad0ad2135452041718726175c05f86fd08b217e479381c70382070c1c681c5028a25b44ce817113ee0bd4142801d03222834306804914022fc417887bd042a073c15b82c713f50bc60e181c7038225b423581c5133a14742e485db02061f5c06183f701160f1c2228457140906460e081c503863c9c05f8145133a071c4b6801d050a0bd44718147113606dc395846d0d96216443188651126040c5ac80c5042a3c9476887790eca0644697810d0dbe3cd20c8c83b0ad615a477881d100d5054679380bf02de0e4c2eb86fd08b217e40a887e50322226c0e381c1036e070c4d0896f11d627fc5228a3b0286165c395846d0d96147400f88630fae20ec1fc856b0ad23c620c8c3930bae02fc37e84590bf23c9c44d81c7038206dc0e181c5028e05144b688e3133a2834500872b08da1b2c28e801f10c63e7c3eb83f900061fbc0b887610ad6))) (q (q (ReplayFast.packedGroup 6 0xfac10383b30e5e1fa41238eb50b9f090413281ee8b8f0ecc51c83ce8b7b081c50981ef0b77091c36d45b99dca1f1436745b788160f7a269c2b11765134626985cb09a116d61328b908b5f0fa4037859f83d60eca2cdc31105920a8a2cac37b0ee515de132806e8ae708241f48bd08adf1dcc16985698e920f2c3e48eb28acb3b9476b89b28ac7135c16486ad0d4d157e1f5820717a1150e12d8c9a8a7b0c5c2a281f28a3b157c05d446d8562119a235c86b0cd5119e18b85451735111e0e68a9e885b0e944134429839a205a211c1c91dc501e62bc8078883f17bc57c40c5850203121fcc1bd16f90fde0e68b6486ff0e9c4ec437d83921d0a0c7c46f031d063632d818c86f70e8c59743778096177a1b0c29518910d7e64b8cca86b709b444e4359801a2ee21abc45d085102fe28f80be86ab17b430a42378bda185a11ac237072208d219bc0db175d0cce2f68b3e82af15ec0ab411386da044a198c52d17010cbe2fb83e0865716bc77f42f98bde3c020dac37303690bd62fb83de85af0e8c77442c7861a2b1215dc48118510ad61868c1a8513162420f428587e60eca134c1fd03fe086410b8d0c842b002c02180d9061204ba0dbc3a904d1065e15d81e083230abc0eb418f88e20f020c6c4c5093e062e0028f5c82e315c4215416d8aca17042b14151896625c2086c5f505ce07fa081c5810799030e1a286eb0799030609282d90fa21e2205fc2f90d7102ee2e481c103860e1479380c1021a31e40e081c31e4e030408680bf0176051409f810301861644504869911ca21a478541038d9a3c2a061cf27017e02ec09f81450382070c06180c1021a0d4c4fe88e5065d0316031824a818707040e18f27018204340a880bf017604fc0e28145133a0be428f81c712da239439485d70b9206dc2ed8385018a040c4fc832d018615b42b585691422280c5038621141a065c2fc85fb1402114c1db88690be61062061c891038206dc0e185bf0e06030c50841038386071c0e0896d036e040c2df846708da280c3128a0c820707040e1816c818b054479380bf017604fc0e081c5038605144ce82f9038e25b439481b7020627e4062816d8ada15ac50886271405031679381c3038202fc05d8145036e0544394813f038e25b40e2899d05f2040c4fc80c1021a147c47285c907260e5c1c280c51422030c3b08f9f0c46283414487f9042a0e3c2fc89f70656114c4fd86e703b617ac2fa823282070cb414082a8818b054479380bf017604fc0e081c5038605144ce82f90a3e071c4b68729036e0cc438182a9111e0a24140883b141a27e42338625140503060a88f27017e02ec09f81c1038a070c0a2899d05f2147c0e3896d0e5206dc36f859506ae0304508856d06621c0c447889110760aa4233846d0502280c506862513f1030605d8357017e165436f81511e4e04fc0e081c5038605144ce82f9038e25b439481b7018215ac50186210c4e28344fc8289065a0aa444c40c19e4e02fc05d813f028a030c1ab85950dbe05440e081c50386267428f8729036e0302061c1c3038e07044b6846708da280c3108a0c81833cec39040bb82a21ca405f8f27038e07040db81c31342147c060866314ce02ec09d856f12ea3c2c08685950186007c23582c7018a20ec1bd8281111e1c144fc86231491030e05f81c103863c9c0608a67017604ec785810d0b2a071c4ba856f02a2268428f8729036e3d2c05f8f27017604ec0e081c30182299c785810d0b2a15bc331815113420be428f87290bb60e5c54780c3018a18845248bc3101103160e081c712ea06dc54c8c1508da0642061c1c1151e2a340e389750a3e1ca42eb85db0036007453282b508460edc55740bb8182299c79380bf1342226c0e381c1038625bc47589ff0286030c00f8a3b017615ac2b4853d147a2ae42db8a40817702fc79381c1038627fc44d81c712de2684061814311d61d0c00f801d0182299c785810d06c2165c331815105f2147c39481b70176031443d887d10760aa4233846d147a291431286211441031642782f90a3e226c0c586ba8177070c0e3896f1e4e02fc4d080c3003e28ec00e8a17038227fc0608a671e1604341b0859702a2147c39481b705120a0413e80bb148a287451187211076184431187d1111e2924401818c818707040e18f270182299c785810d017e27fc2cb81c712de198c0a889a105f2147c39481b701860314522810306f60a0450e86250c4628f47aa8a488207070c0db89a1038e25bc0e089ff0b2e0314522836106aa119c17a8f4f14790316144846d06a9030e0e18f27017e15b42b58a49147a189c12140c182a23c9c05f89a105f2147c39481c7036e070c0b88597027625bc0608a45051211b40618a1d018a0d542b6856b1492189c51e40c5838602fc79381710276030c50e81c712de0304522846d0b2e05444d0851f0e52175c0db85db0036007c51d80c51492189c51e856b0ff21d842fc87f308460eb421340c5817e3c9c0b8813b038626840e3896f003a285c00d80c3143a0304522846d0512165c0a882f90a3e1ca41c981b7072e15b43fc85bf018a17e4154823b066e076c51440c3838e070c05f8f2702e204ec4b7814313420e342e8818f0ada15ac2b4853b149229041e680c3003a040c50b40c39e4e02fc0c781710276070c2b58a3d0ad229040e3896f0182) (ReplayFast.packedGroup 6 0x2dce1138c02856b0ad430d421b99ee2e3c10d802d03fa0794145836b1e220b125b8cbcd03e126de58f821d03ca26dc0f14b6f9e2200825b4ccbf11de363a5b0c8ef04ae1daa597cc8304e60d7a513c1cb144d2c96592810d165e305c2d88b8296bf0aac1328bef03c92d761698ec896b7391c5acc5f31e912d0606c8e0e95230acc71e4673941a19cc3bd8a91133d2cfe1238bb6965f305c59280a7021920a6258828510521fba57cc1c904122be2595c209032127561d089d495fb00143d8825f06220a9c3e6877b0fda03bc57e83b4964b0b9c2838b2505e12ca618887d2964b07f401f811a8b370804123859a90ef0b4c43b4b15867e0b0249dcb9112761ec2345c7c70f9a1f1475a87ed0f221a2c0f8474185a61d021ccc3e30731151e159844688770acc2a34433886610ea589c12101d92c3e06e8e0e961b0fcc6634a6d840229b257fc21103212bf621286de95f33afc5d04af5889a112c1ce4215842a0112576c1c917911c66136871895ab10b43f68b128b7708242dd47138a8a25c2324c7130c912b360268d84958b091c55cc26516f11c6613887188f2b0e8478c414f8f2a053a392c839076a1fbc3be87cf0e492ad6120893b862224ea2b7c1cd0add1026277840907bd2ace40d87ef155d2ac63f68819155f2c541d94aab9086340c03c4aa985a63bea552c3ed0242082c0154aa38966122a54fc4451b612a766ed80db1cf12a6e6ed80d91c092a661808458952f0b4c3a18834952b2a5406e80db1b9d2a566fd80d91ba92a4e1918244948f073452347f39ba603646fc47618fe61d82548c0ef027a2672547c6fb0cd927764ee87d29467073451949d5839a2752546cea101ba384a545ce4101ba37e2543c4af085906f60de80dd01b637420dece1101b23792092c1bb037a03a205fc0bf1f5e0492542c3e9025d2a0e1d18ec1025d29fe1d18b8a92f309944bc4a4589722912445c88b01591a5625c869493670abc0e483a3136529f62d881b094f710fc5874a75940a0824538c7af14db3b940c849b38e8626ca532c2650151296e2578eb694b301340e482b71681295e02680028e7f07341d1873e94a704bc78d8eb694a33bc41538a4f8eea1f12526c16b145905ee0bd83431961292616988358f6a1f3441a4a47809e2672522c2b31de1290e77382a694470f8c5114a419122267a51fc4af198528f6026874289a7134c7778a0494771d9c0504a398f9a0a9a395c4b90e5528de1598bb2946b2e5c0c841078746041a395c2b30e5515a62b4877294670ac44ec47ff85621ffa514c2d3040e2e5c0eb4a27809e3b1a511c0b3008928861008b6893671eac3e689b2943f0b4c50ec2af0fc9286e3568604942f1e943d48eb51dae01bc3e4c7c9054d28461d18b9e941f08243d587b50b7707542dd806e82eb0ce40ba4a0d8f9a1eac4de4a05841228124eec9dd0f8d282e063804094130e8c5b24a07818e01fa502c2d303e1280e16e81fe939b13844e6812e9403047c07649ff888a1efa4fec7ad0f9e26ca4fcc201008127de0fd81ff05fa08ea4f3c27304811a6e257869a8cdf1eb433741f3902607cc3c081418282040244dc89b0f49278617381fc8b37090c2cd81fc93b33bac2b2884093ab3bac4208ee51dae26f24e6cf1b091926be799889892e70adc2598972932f265c07649a1856603b24cec00313ce262e40d848a931308444bdc37d0c2925d609082b7096608444b9c0ed132e01b24b7c3eb116125b61f584af10f524f61f58903896221ea47fc3eb0f7d23e62e085cd089d23b615b84b901da39a41da412b8256010244dc759113523ae1f5860891cb151430f8970913b12c4108812107e60a14669802a91370fb41088cc6913313841e84893884a2bfa448c13d01dd1cee270873b1d6d1cde39b8284911702ac1b781b08e7f1cfc75b4885896221f61f4887b876628e409745af87d208242d785bb0e5d04be27083ce825704ac0978533008921ae29184cc90d317042e5850890cf01fc041858d1ed521961288242887710ec1ce48598b462e2241dc3e309ae0bd2413c0050816011a40bc3f304222f423b5c1c3038e01fa1a4c349068e1dac1c58349068e035403f48098eba1eaa3d0c7a103b1200e11082c490033adc1f58ed88fff0b4c3f247e787d20e843f347f981121efa3f2ceaf106e1f1c1238eb515da09023efc3eb17a11f5e5d383b48f7b10cc06680828f171fec1e7478986e21a8a3b6c27103fd1dae043847b00fd1d461b182c48e9f1d3c3a889fb027e2a123a8c145150d1d3e5148b2b027629f2399c3431ed51cc6376834507991cae39882a68e4b3abc07b80ec8e330b1416e822303f91c165928a7b01ea273237fc6ff150603cc4ea470185fe04ba37fc0f901ee26b237bc49f0dee128a37ec28f01a91bde2be84d48deb075c39987a88dcf0dc422946df82d2021a131c26304a20b1236ec7a30cd51b4e3f786cb8f5a1f3c33a46bb856219d234dcacd07651a6618887b08d2b3b94767879103ae1a2e1d986010cd51a26433866c8d0f1eac3e686758cea075a342c1d90cef1edc367467584022d7c75746739022206c772866f8f9e26f231bc227008d18ce18584588c4707243b987ad0c4515de2bb8b908c47081c50985bb0d69185e1f583b289e3101c27883de8c2b1eac0eb460f8ebe2142305c11f005518265c683b28bbf)) (q (ReplayFast.packedGroup 6 0x398236fcbaf0dbe39ba5b8c1f70bc52d063e689bc8dbf073403c8baf0012043c7618e5d0dbe05bc71c4a97845e0c3a3eac783028a04020f9c4e103e61232370c1f714ad10ae0e58a9680f310ac03c86e114a50c663ea831894a737ac06c8e168dc301e473f86e109621cfc75b881b14a619bc1f4809d00f200147238e651d5234ac4db4afd87d2082403e4aab87c61c96356861a8dc301e469744db85a62c9a03cc42b09b601e454d42b585560a845b8407980f2136c21586e101b20ad43f946e189b610ac3f98c5f187d01e61578725096210ac0fb83a113fa206c3f78bb1133e12241da83b30a7e1b8426c83e5054e2bf43e6877b0e8603bc0f6805b181e01e2392c4db08562ebc36ccb411bc1145629186a6813b12c475b881b0f9e204c75a87811d72138400282d3079e3acc0f880ff1d5e040439d83e307d6099404e8201023e0aac1578185087e011c0f280b11a8d09de171827703fd136e26d84b103ee0e8434585151d6d1a2e5d78e6e89b7136c34584b1127a3adc40d88111d9e0ecc1f1866f110a03c40fb8009000a1b6439285f519fa2aac10d8bf0955739345b98d5c8e4b0024392875518b6388a392c1691c491b662588eb71022206c3e78791056619b415386d90dae0542345c4b109b615be75b88191491136e2158baf001215bc26d868b19fa334a345c169175e38e226dc4b1175e0abc392868b0bea1b2c5cf881b0fde1dec4cf8489076603bc076853f09b6118c07b8aaa8d172ebc72e44df85661a2c43743f989620acc41f8b8110de137c3e687c50ef61fb43c880ef01da0ecc335857908c60fe236fc2d309622ebc00283a1055e210c3928eaf048e10943e6877b0e8603bc02e86df1b391c4e1f1812e8adf0e842b7442b88561c4c09a82b51c8d267615580ee885736043898e7f0e2607dc337881b0fde12c41d08489076a122c1d984dd09b234a4696853b07ca0abc396899d0fb201342154d818e2634be5d78e989a1b07dc68647138c3e07dc258871294af0e8452b4d0d896225c24dbc5f1136d342632b86bd0cf533f632b8f2a99ef09cc65d81110ed20d8c19442b5987e096415a4cdf9a3e30fc7214cd3997230fc70e4ca98a8a3a625d7c483175d16ee75a8ee50b752ebe2f98bae992f012c6c94baf80ca2ee45d74c6b84ba0c6c1214c6383ee325a5d7c009175e17aa5dcc61f17711456784851481ab0a6406a4c5d848209bc62e4c1b848e2ad655a82429807187c7524b7784022dda51ec3a114792efe15582011dd915be30f856e955f31dc3184a8d8c96191a545c4af155e2aca413c7070d01066e1d0882682df30fc0b7819a88cf380406c8dd883370eb40028c3f04b2066a15ac385071a0ca4121419b8ba2176c3b58ca880cb119c07880df026a17cc032819b15160abc5df8e5f05a629d47578a8d0f8a3b940c88201040e0ad46bb4bbf80ca17cc60d8ea50c3e17cc032846701e2037c09a819b18062a2a5d3cc6b14712e7e1578686833717cc00485eb0cae05a6002819a80cb119c2f98009177e17ac32e865702d22e9c0328b9f1c3d2e9e0b4872b171f187c7234169839e2e9c631800504362e3c5f28c3e80cb12c41578b8d0e4a1df43d6842501de07640328168973f2e7c7224cd185a632c61578eaf19331f3c5c64c978742325a62dccc9187d066e61f8259071a0e4c0cd4b8f896200140908c5b055603b43bb877b0eea1d643e688111d5e122416484d703fa0f7c1008b8e97e336045f889b6992f000c5c64c79949e03b25dfc5f3177d31ce0278dc298d707343a14c63997e30fc70f4bef9a8635645f288ee9787387c7328d8f17863c323a0c1cd0e812b5630f8e16955f0ac43654a1b895e2aca4ecc2ab143619fa40ac4af155d119e2f989d905e20f8c40a8467001217ac32b82af13fa1fbc1d984b91d4527662338815001217cc1d08c1b0a2237b41588def039a187c4ec4a95839a2fba236c4af08d920562f98c0b08cd1cae15786cb1719119e2f9800915aa036417883e308ce17ac32e8657102a2a5418b872b1a6a30fc7244a959c9634e461f4815952a321461f44678be62b5400485eb0cba195c6318c6b062e1514258899f08ce205415582b30f2605346d18f0d1c8931ae7238d2b187d318e06c87f318fe30fa56acad51baa318c61fc00504b2342256acc1d0be600242f58657039a2b546eb8c3f1be92b5630f8ad48d37151434d451d870a17441c683290a392c962f980d91649319e1608c5b84b2079a624c2b308cd30fe5c682b30f9e0a9c12c89a298631fb41424c298c3e37aa60ec5f3183700247a44997932e075a60cc7490f5a16ea60ac5ab08a5302e3378b8c86930d2415e4a0b800a282a604c2af17561da41008c0785921bd20b4c2af000a1df43d687cf01de07647578169048e0b4c0438d8e98070abc0e483a117df1b2c3b94bcd809e061c5e68f24979f0b2408d480f901e3aca0a7c545062e013c0c3814f1e4921563568854979b1e0c0804bc99bce03647094bc5997e23ba5e1c2ab08cd086e644821a970312c45c04bbf839a2b525dec65717652ee60fb8ad497671af433f4baf8cba39fa5d3c00505a62e343a487cf164d2e7e1698b97971a1f3c4374b8f87c6331a5c6c4b1156515a60e5856897171af43504b8185661c9256ac4b107422b542f1482787ee2aca15ac40b056a209a5bec0091ecd) (q (ReplayFast.packedGroup 6 0x1d4617d875098f30e943a14c7589660acc63c886e8f871c1c53386f30b4a15f42ae424b896601b43548ef101de19b413f833b04961f0c0ab4c498966312262dcaeb04163dfc58647058bde17aa37fc6ff0e0930262be85a507392cb61038b2d03ad27964f2848a980b3a2c2a28e9097e337e472385451c812f360b98c930b622e0c6654bc3879a18aa5dfc26d17ed2ece00b81e4974b15fc2b04b9988e618ba5b9cb731cb212cc72d4b73897212c47334a7d815229f4056423f869a08fa5b0c29d01a52d7e32d84a08fcf0dac14882c4839307243f34b5d8c5a18a41a7858707992d6e32d84c5093d125e1f6849696830c1408c4ac98afa123c4354a838afa148c2d0839c9407280c7ae4a5b85f60c0433e4a57867e0af2501c3c5195a12824fbc5a3073927767ae83c10a4633ea4dec15f0b4e0592477c7b51df523960c280a49053096455a47198bea1c620e5c1cb1051041e0e5810690470e8c3a14429874a10a240ec3a318091ef600687bc86ff0dfc41647ff8bea280a204c5f308111c8e008881c8b6f196c56444f18bde13c2178c5ef0b6d0b462f982f083e70034063804482832e940bf4137826e2214168813702821e1c6e2804f03e50b4609b82d10282398226fc1e7177e078a0b7c2651e6104de09b816e805f00bc4fb41cd8cb206da09bc1cd026e07d61d48ec2826f07342fb83a111ca07342fb8135026e33dc6e44137896204da0e6c5f307523d242f983a903ea073418b8e6509be144475544df85a612bc26f41cd8be6073473282d319321f4a0e6c5f3039a19d61d483f98be614420e6c545039a0fe4257846d0e462acc3e687d305a6295c5e143f99cc60b4c1fc893b1b4507d60a08e611d520b4c2a283170fa61f3440c899e82df0e843ff814f1d32340433a85f5104638e412c816f193609040fa826890470e843ff81cd009e3c9476b87351dca26f2401c7070de11ffe33a87871b7d19d60a08079074219d42f38e951a0239744018e3911de32346ce8d73009a082c5c946758ffe19d441149cd839a2d72411c7ff1a023a6471c8e5d062e0fe44778d9c8fff1ffc401ca751cb91ffe0a08e948ceb38e433a8e5c8fab2bac0f582848f0f17d41398c8314061ffa29ec20917310c4e25882af054b2d04778422180262d820b7cf49000e3c3a0a0c3a102de1f544118141127a088213bc5f11756320c13b82251005088635e8657039a17c42708be5054a35f47a488771a9a013c5e6873f0592129435181fd0e3a088477e42a5829e14f41528d4c8283208c1d0816f0faa17c40a0821d17560c4c257896d0e7e013c6a643138be208745d58d251b8e20dc0a78ec31d550506411816f0bf20b442708313095e296c4b6873f10362f8c5f38d5905620502189c82302de07343ea8d7b07d60c4c75588770f0e371a411c3a102de07343ea85f109c2089c0fd8aaf17560b245e6853d1876372465187188f0f013c54143138a8a2732168c3a1028d05063c387ad0f9e075c0ec8141054e09fc16682d10626084a3eac3a102de051c3ea804f009a36cc6c78823127a3582411c00d16c2387c25880c7001a138475b88231db6204421283e31dca05fc5d280448fab05bc0f9c4b10e7d051e27082d30faa07cc0a3814313b91f5616984e1039a3c9421487d50e8105060a087d2963f0b4c49d414f839a053a557c5f1044e07f243bc5f116e519ce0e6887682df05bc36c8672953708ac00781e491cb0fdc5c646d98752043a339c16f1a0217b43398e390db239747a48837800e26da36cc5ed0ceb0b4c0e68f49000e2fc41fc8a3d06221ed43e6824516be3aba339c16f1a0219742f680f1039a0e8436c83330ffe36fc02783f70e6a3c9440d886d1dca3b5c2b18e970ce612945d982ab0ce9158e25782b10cd612242b18eae8fff2eac139827718e91b660b780f10db23a5c33984a50e0e3422339c4830ce51b663ff8e5c8ce71af432e85ed0e0e342404e82ab08ce0b2435186a70e36148c28444679d5e20dc3e682470fda2aba1fcc3a1009a1d020cdc3a90ea905be25885ed026e3a641d483f91cca066c0b78dc887f317e416983f90eaa3aaa0b7c3a90bda09cc6048b1f16b504de0e688e4813b195c09b40798ce6027454d8c5b02de316c03c80090ce60274761846709621b64339809d0fe62f241578572951b2a345bb4baf8e0e18c236ccbaf0ce6027436c4c5b80f21a2e004810e8ce719cc3458c5799b630fa625c70718951a2e3458c5700123b0c03c4c578ce638ac258867300f200240878e510ce616bc73d468b8ce61a2a625c25f0c6119ce03c8009021e19ca5f8cb611b3919ce0b7867297df05a44fec2590e0e18aa339c07900123b0c33989fd1c3d2d063bc877b0f522d025d8c0eb030a047c08d49fd839a12c44fe8079090604d406f80090ce6327c0878e4307d20ecc30487ef1896111452b8201041636c46518d8b17de282c5c88127139d19ce25881cd07420abc33949fd896202745d78d0319fe38e415789fd10361fbc4cf8489076a0ecc2a0853b08c6143c390881f09cd2dde75c8eb50f7e2ddc0f74b81895e221a5b9cc8304e604445d582410646089462b4a858df61b7a2ecc2470bb11b7e1238630813b12c436f809d001201e475b88131d722a140878e7a885b07dc21644db9dae1d2426d409d8dbe01e4004810f1d8612c4442873f013a) (ReplayFast.packedGroup 6 0x7040e180d902be058418880b7174d067e16a81391a6a0acc1c68393058217442eb84cf003a115c66281c1038a1a4c10680d9022e045426b82c9033e132a106c139003a115c66285d105aa175c267838d07260b0469a82b30d2632941e381c70382071428e8c850cba1a7c100820d0082263c00281150592132a34fc1c7038201b43d287ab1d6a28443a94693994a1a4c5f444578e2a115c28e46938726070c1cb81c503d2081c1188a1482d3081c4bd4145895e1f7a09cc69305aa175c1c981c3071a176c2e88397038a051400480d90a3a133c16084570d3e17b42ea845909660acc09c8b37166a321c2fe8a1502d208ca34fcf490a3905160a286928d3b10a43a185370f9a2ca405d469385aa349222bc6e51d850b5616a80d91ccd0b5600e851d0d3a07140e082d50236135c08a845716fa1a442fa80050cb2071c3498041008608041e7869f0ff633143a48ba10ea707bc5328c408d3f0f3c44a87f7076e3b5c784867f091a0aac29b8753054d1a4e5be85ed000a0f1c2eb85db12ce10844448f5c88af2df42f68005038e07040e283e300863d744b384a51a3e0fb4440843f015611145e542d585ce1a7428e8393038e176c1cb81c505aa00440208043082a08cc2ea89fc85ab176c1cb82d50baa115c34e42d5803a0b5419a83c70b92176c22742d58d3a0b5422bc3a70a3a17b47b342d587260b9c1cb82390bae00741e385db084217241c2827908ae26fc00e82d517960fb462142d5803a0b542ed83c70b92115c1cb838505ce09e434e83a70a3a3d9c1c982e7072e08e42eb83c70bb61084349869f1e5a3d7425289d3079221e41f6898304d6332243cc393072e08e45f68bd704d62af443c8b1693a7111444049bf8a3630ac5e58c4304162b9455d863d15bd1a760e081c50a3a26fc08a81170d3a19642e485d10aba200a4dfc9bf0bda2df24dfc01d078e071c00281c50bb6175c20c804316161744266839303860e5c5be89670bea01e411c8cf517b632dc1058a19137e038c5704967874629ca00ec01d12ce036428e8d010be62df24c3cbeb054d259e4b38d0091df1d0c47748a187fe3d7200ec8a10382071400e80d9130e0abc1598cab1a1e0ea408a81170592135c4e9848910361f3c3e98311017614dc05b842893a712c467c80171699261e06c88a10382070c0e28115022e0b2426b8eaf0f9a2064246853702c105160e081c5022a2d8c08b401d871a0e4c16085d10bae133c45085c9038e07140a28c8b056612cc4c389d313ae31bc2ae80bb06220a9c3e687c510323b9424481d709ae080400e8f2d17a5275e0e38987038628b432a8bfd00be096457d414591422d2c0a249ad8006206a0a2c38d07260b042e885d7099e0e940e081c3027226b44fd89d7028a050c5d349d78b92070c2e8855d145d26b62e481c10ba2071407189ad027615744eb41398382070c5168a81027604e45cd48a19142341a265ccf30bae0e4c0e381c3071a17440e28d3509960b0443782b309721f34516898713a61fb41da83b300c20f8c00f8c1117d2003402148a1914234c228ec5c90a3934c60e281c712ce0194679872317d20014662839303820e5c168850707fe37bc08d8d3105922bac3d98ed71d5e0aac15781e51949067e0e381c5002201040218415033d1e2e001878a94e703646428009000a3b0c0e381c1198a39a46208335015210fc1328a730e7202dc02680bb182208f43b54e6984d6013c2228a730e7133a600285c90382070c2e880bb02be15725c9cb93185922860e081c5164a22825e7ccdb16970acc6924aa782422f924b4c5c90bb611440e08a8912d22d2c0798aa696172c2c4bb8ce8961725dc67a83ed17b5067e1c981c7072e07141008239033e01f2544c4451a0129ce0e081c51d723ad41e88eb309ae2f3a4d5c0f701f226aa4e4c7bf00061fea4bfcb0b12fe02545394983838e07144e48983003a2af23a2c1c10e8a2a224c8c1c703862642733c5c90382070c2e8816102be0c9c2ad4c4f874a345a372c1c1038a00243724bff874634020fcc31103f121fe43f8393071a0e5c1c28c2718de313c5ff818702d600ca63cc3a1097239620fbc1f718f1125e0fb8496950f07dc5434a3d83ee28f22cac1f70b292d960fb8b6494ff07dc53f4e5b83ee3b12508c1f7142128260fb8a089cb307dc78c482383ee208a39bc1f70e6d26360fb898c82a307dc0a84e4d83ee3b1a4b8c1f712e11ce60fb87388e6b07dc39a4e3d83ee3b42685c1f71e491dce0fb8772992307dc775484183ee210256cc1f715b1000e0fb8002908b07dc422403383ee00ca5d1c1f717452f7e1d68b958bb617445ca4a778422082c6484981871a0e14194451b838e070428d474383ee1d0a3cac1f70f2925de5ef8bed07d6342a28dca770a36260404f89768a37071c0e0851a9c4717240e381c10bb6113c0554dfb8a6e1d4e18880ba8daf1d4c35c45e383ee1fbc3f587ed0f9e1e8c2f182a70dae19b26fac293047137be20083ff047137b6297812c9bab16142674c6587da181463283ce9b9f162439945c787d2171a6c0c1fd051a07fa380c52f0e01357614c80d69a8f148c2c3839c9a5f0db408c81ae99f70d2c1e64cf7823206c2654ce0f19523a4a3eec56b0a971cb43ee854a99a711e421e4c9985d2324e2fa81fa96c312045b04c838bee086a261c4c316bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17242eb80e10a12038e3918aa7161503862e485d10ab602ec1888b0b003a0e4c0e081c3071a0e140e289f1155a29540798b4f05d2048407080e31672057464482bc841b198424d419f841a067c585423192fa2fb45ea820917ad083658581c1038a298a0cfc19f01f203dc79f419f961607040e289c101e629aa0a5cb0b038207140a58b0b038207144d54159874e3b0a09cc9671131020600e8393070a1e4c174807b074e2c2c2eb85c90102313c28e83351e9217cc28484d51856309461a8c41028e30b2040c07b0cbe1e4c2e48393071a17441cb83850102158419a87db04f217cc0ac8139002e004412282bd0dda1a041184159803a01ec05b8bff0e861f341c9838505d22c2c2628bbb09aa30ac6168a37188d04e63c9865f00f602042e485d10ac2263c3ed85f30bb60e5c2ea8393071a3d74534813913fa09640ac41398726071c1cb81c515b9024e13c8b90810301ec32f87930726071c0e1838d072e0e140e280bb06520cd43ed898f0be6024c00a86550ed608cc0408f5d008229a2040c07b002a020400e8393070a0ba41d384c509a61354249879881270e141c680bb06521f6c2f98bff00f6197c2ed8397131e17543c9833504f2172422a8311003a175c1c9819f0d2625a41db84c5027221d422c823310fe134c544851b10f20834103809292d301ec32f85db072e263c2ea87db0be60e4c0e381c51eba12845348bef15b91a4e0028692833f0e141c680bb06520cd44c287930fb617cc03d865f0bb60e5c4c785d504f2172422a85d707262b9c262845912d2005c00883bb0466134c28d819f041925a605d87930cbe0e141c6832900f60cd43ed85f315ce0f045348bff003a0e4c1c282e900f60e9c58581c7038a002c0208493040213545c98c2a8f2701ec1d385c9071a17441c28ec3166d1d1600284950789135654485c90bb6115458581c50e8a25a407c80f513b505765f48b9b17b1050e2528eb6810b003c5ab407b9306057405b879317ca33bc2e885db010a10f457d85d700f6198c26a8425161607040e284b9024223b44f789b5028631ba0aec07b19de02142128c7880f7070c2e885db010a10f403d879302ba071c6778bdf00fe004c05b8b2907260e3473382bd0cbe17ac6928cef074202142128e59094a127c348867e80f7260c0428cef17be17442ed843d16521dac53089810bd60cd45c88397070a1e7403d89770be209e24c0c5d10bb6021421e89810f6129862ed85d1010a10f43d8838d070a0ca432c8d2493970e842128e589307176c2e88085087a260c6774793810a175c2e481c70382070c2ed85d1087a2e54530800500fd05760ae87b0829729e407989ca810b02146774081838e070c040414989c22112042ca65010a31fc0e081c3064e29bc5b1815e810b0e845328085009a38f43c98335009a2c2c61d816b030e05246fd814a810b071c0e1808518192cd61d080028297061c0a58e3c94cb07040e18b3d19de299418880bb166a057a532ccef167a2df405b8a651616336c1d08ba38e8232fc3a187cd054e33f45e74b35816e037403c8b351a712df60e081c302c203745b1c0791a2d19062e481c10386174405d864102bd2d2e270848c967b17241c685d1070a2cde194856101752cd61d08ba2962f09944df4983801a2c5c4c14b29800e1daa042c25f01092c5e5ef876a95f7070c0e3865495cb0f8c1e14abd8cba1a9a269c01d185630846218c2d188e134c613479d87522d623b7c2791a210cd61c981c703820e5c0e28c7b157a0cd4572876f1c460f543ce476f8fb6071c55e81c519b6388c3918b0b0ede0194677476f838e070463d81c50e462bec1d480a904ca1dbc0054b0b803a317a3b7c2d30ede33a257dc01d18a632dc6628065026e399c6384ae58db2388a55ec1c7038231ec00e8e230152099455e8c5f197e336c16983a90bde3d9c6928ae19d661ecc76b886e957b071c0e08c7b197e071c0e08c7b01522af400e8c5f1a3e099464f8b79048e336c56fc2d315692af62ed83970baa0e4c11c8abb838e070c32a85db0ba2096431681e3002e10f2540c0171e1d29de1d5810e94e7071c0e08c7b003a0e4c1c282e894d3175c2ed8421131e106a532c0090756399c2e485d107561572517cee500d928b602687429433081c7c081f080f7014c2eb85db002a01ea50ac04f03ed27fe2588eda93f728243fd89fe93af081c0eb49d39d661f2c1e749bf874626fc0f74983838e070c0068080803b007466d497d93a629dc664420d997208345eb4093838e07044c1897d012629a24e9c2070416329a4dfc7430f6925fe0e381c112fd12361d2848c92cf3ae456c448d935a1232444c14d0f2638f243ac1c7038a010a42dc3ab1e851f7e3a188748ea70abc37a4715984e132c37a46e58382070c0b04231872e0e4c118838d057a070c0e28cbf193e2f945e7820714291a7e22288448d270ef425044cb855e309a22bc5f112b9007600e845709fe3cb222bc01d05ab036c1d5800a841b0fb4664419f872e0e1413c85c90bb61144544887904d6260a09cc393071a005c1e184c518cd007600e813908ae331416a8d350746175c1c981c70382070c1c685d1072e0e140e284cf05820acc0cf820d190a195459e804d0e8605ac1bd87cd145a1fec43784b9059233cc08d83c309ae216a106c2d5027234d4159801d0746) (ReplayFast.packedGroup 6 0xe8c44449ed800a27762f984fb0946276e24f83e11606168c2be8ee102b9273e30f8b7088a30cfc22849c58b4611bc0ae49c18b52134a4ddc01105e227d433382f90a4616142d485d702b91c161ff85ef09f60f7a219c4331e8514b61d487048a2b14b428a49b98bda2e2a4d6c9ad091126de7578a4f162503ce1d38415002227d4079800a936b005c41281e3055608045898cc7094a2b924d5c16702c20d0c67049a98bee07f24d3c2591e1e090c12081e719ae0a343b547f987da1fe44244809901200a24d2cbb7158a1cf218fcc6105ea11bc18f49958c6a180a4c8c2e7021a2e0c08e4985808e010423f84189307135c5a983b293032dfc2ac8bb7064e0a240b2497f84860904190831b04da052a4bec66b0f2221024bbc4fb09fe37824b5c24716f2397a4b4c3e11606058a4b3c28f1c6d1f2e1b987ca92cb0a6c17e814a81a70a3c06948a18b46115243fc32906ca090243cc4c110ea0efc1e988f890eb2b0424e47bb878a1eec1df48718a4a057242cc3450295212e15b84b9126120de1d585a50ab51f9e00485b10b52045a19ec323029506ee19e8b6c82af06ec2bd8b0902ad184614d86111a0916761e484488837106c226859c8a2f169c0d942f38a2e0bca3eec1090f9716cc0d8479993be2d323c9c58508ee05723b5c33f06ca052a26ac0170bee07ec0fe8bb303c60dac26a4751897a05721bfc35b02960c841bf474183520684053824519760ca239fc1a102291ade1048d6c85e719a417986b68e47259c3df471988720f1238ac967079d1c060ec8f4707651bfe69781b28ddb0acc72246e5909638d425c8e488d3b0abc73e4697855e0adc74146558b2611743ee46418b4615f425e839302ba067c4f9407b822e0474297807a89e3068408b41c58bde3dec19b84fd038a13c42d185d11606153c0ae463785a63acc56b81008bbb187c34b45db8dce1a92111c7c7102621c210fc21f0446052a2ebc46f081a0f022e8c49f10b2128a2e4c65b098a00721d7c3e9075d007600e849e8a3b1f2c1e8451b800e17aa00ec01d1405135600e8b6e89a700744ee44cb803a351a246c01d0fcd121e00e8c0888a700745414451803a1d42219c01d106d10a600e8432883f00744db439d803a30fa1cbc01d0e310e4e00e8af484c70074131438d803a2d22134c01d04d10e1600e8efc86ff00746a04379803a273a1afc01d19590cd600e837e863f007469342c5803a339a118c01d1a65071e00e835e8043007401041c5803a107a0e1c01d15a5070600e831e833b00740ce4075803a01d20cfc01d0bb9058e00e8f7282bb00741ce414b803a0b120a1c631020b0a5c68240f3955e18dc082870081cf069c5ba40e187420ed405dcecf108102de00e85f30afa133427d8b0313ee0f82047c0d306f23112040c1a110ba045c03dc2ff026500760e181c700f6265460680b7084a023c58580e10746000c71e881b0eca0204270801d062202ec1218537048e0964243842900d632540738e5a803b0f1c2e48483003a175c2848b0b09c2023c1d187430f9a07040e181c519b61cfc34e82a701ce2692040c0e100f62c2c04783a30e861f34040831119b61d041538cbf01c62f3a040c0810382070c0af80dd1a2d038e1d38cfc81c303cc680808f010207040e1853702c2037462787430f9a336c04081c1038614dc0b18311054e01ec1d385f30a222f3a05bc0b70102023c58580e1064e02ec68b8537091a138407940e18102023c03d83a7161607040e180e101e614dc0b18311189e2e8c66d40e18102023c03d8b0b0382070c1d180031036038429b8161000a345c0a183c481c32c2c68b84e101c102de040808f00f607040e180dd0dca057c29b831101e60e8c3a187cd19b60a9c5e782af098a20b464f408f8382070c04080b702c2023c4c880e31c462612047c15d19b602040e081c3016e058400281c7066a07040e18081016e058c1938627047a038c03d83a7003a17241c9838d0bb60e140cf8451130a095c15e814b0592326417482010e2a114c0478cfd179e2c120a5c0810382070c05b816107260e3415e801d0b9203742eb80e30a122c2c0e286ff0996023c0a5897e82bb388c071c0810382070c05b816101ba00140b1807b074e175c0e385d101c602ac054819f0d9a09cc539823d02ba22842f78511099d057603d81c5038e1c8c1d38393071a176c2e883970baa08e43158abb079a0af40ae83d90a21038e26980e3038a01ec0e38723010207040e180b702c600742e48393071a176c1cb838508aa261412b823d19b628c415e823b1932332c11889bb1352259404684ca89a702dc04081c10386058400281c7066b01fc4c2419f81020c9c69540e3838a01ec0e380e281e703cc68081c500f6071c39184d7033e266400e8393070a0ba403d838d072e08e40ae8a810579067e19781c70b9207042ed8c7b08a9057603d8393072e08e40cf8bb3046103ce04081c101e6070c5378327017602dc3ce8d0708523352079cd0101c201ec58581c7038a1c8c0798aa709f6235a079c07b01c2020406e86e5016e190418887430f9a336c1538bcf09f62d6a070c0810b92071c0e081c30ba207142ad80bb01c2269c4b580f30dca02a4002823d00fe271402f8c0c81e703842e485d10ab630ec0e381c512d607044dc85c90bb6025422a89ec81c3071403d81c7003a)) (q (ReplayFast.packedGroup 6 0xb5c32d867b0c42189c2c788db118a22fc1fa805f1186357444f42d791ba0e8c74b86690586232a147c3a1074a0b5c2748e8a80632d343c780ab051e00c25b7c017134d2db61d38f2296c709644124b61898a00825afc661086a13042a68ae696af12e47978840894719840ae81c309f2128a5a7c0170e0506d60da864e880f17bc581840707bd13362c284cc969312c43ca40e189720382588c20b0c05101e203815c842f085c10c814a81ff331c09083e3162203fa4a8c52f023117467ae8dd507810d4609789511d6d097627e8f7b0fb617420c0c18106a209743174b3d874a3a2a59cc4b10e0103260a58379019229f2235c4af08d620c259bc6fb16752ca665d814a963709945fb4b0b9392022444b4761842231920b8c7ef0ff60fa43df83cf15e20ecc2cc845d02e215c4286876096130f8c1684b0587561d52080c18709c2040257dc3eb15e51b5e335835305de1b5a25ac4b507ce0eca2d6c7ab0f6a16f20d8c5ad021606c242cc36510b1034623d80d094f7149428445b98b7229ea25fc4bf09d6126a111c22301fd291e1fe84e907bd0a061d28a4680ab01541408fc6908f01b44238a5e95eb14a41ac4ae586123c4a56ece7915af151473f4ad38b261d841ab4a9184122a42521c2af14860642548ca9103212b4613281c694e329c403746478f1a191a562c241083a219a548c37d0f552a0e15b806d0f561dec40c84b3154603bc09e81f693cb2794077487f90fe090a53dc2b1139129a6295848694af0a2c147886694ab03fc56b8eb2949709142a1837888371dac1db841a946f0b9c08e4a2b93c610040c7c18f13820f720c7c18f1495272610881d68837171420d47c387462722176c7c30041030617680c08b3b16642ce408181b20202073c5c501cd051e1d18146829f0e940a7473787421cda4f6ca2b104927162958ad0935b12cc54147dd86da1f724b2c00f190513c606c84f090d300242f5421b801e086a413c65f13d91e4e2bf89c48ed714ac3c947318b021cc2393c5f1195d16561d18594872b1af432b867b06962ef2130c6a70b561a8a06acacf087209841ca86110c5900f623f803d01a91c6e76981fa8e070e7400546ef9f0207ba347c4e113191a2600b8a7b1709181e1d289ac8baf17bc2eb4349800a02c4055860706922daa234ceb908d20f3a327c6ab0d4621a453485ad0a4e0572303ca3716e911a675a878101fe008c0f8441d851e338a1fac4690bfe107476583f48a6315fc2d1855b01ba2e9215ec2bd0cfd0d7e1af847d0c591236292847f02b902fe16980be86570cac73a82b71c5111e6169875286e72c24381434988f60f0218cc319070d0cae1578a90860f070c55f429d86e20d94379428784a6052a0e0c2870c9d01ce23789c502c6200a010c82700e61964383867b060e00820adc5cb0ba610f2010c34704a6052c19186f3048a0dc401040738cb21c1c33d8baf0c5611e430383ab00e6056c2d981c117f212320e0c073175e181c1d5815b06e61c1c31581c10cb219ec23c83a9069200241d38007104e0c1c19f814b0ca60a6c14e8531008a1a3c52a415b8e0e196437988030afe169c0ad855c838301cc383865903821bcc6268802838301cc30387070c56196433d8827060e0cac3e581b50d1207041488b1a8d1301cc32c87070cf62ebc315847917f216cc246c6bf02b901ce32c87070cf62ebc31584790c0e0d240048827060e1a24039848d0d1e1bca246c33f06c612344b28c988d1311e43838659023a1a3c379868908a10d26293834903c715fc2d0815c80e7209c32c87070cf60c1c5d7862b0c0e01cc38d81e280e70ea423c87070cb21c9c03986f30dde168c22746ef816202ac147876a80e711e41d3857f087a0eac004832b0b4a1bbc055855d00e6057a393c80314ce0cac19f8369016202ac147814a8e370eac1d4852717e60d26346880283c71c1c38d8d09175e1c1c315847903c60a6c2ea41e38cb21c1c33d8baf0c5611e430383a9074e14c400381e30e4e0d22298c53108311c9e022804716c214d421443498c0e0e9c0038baf0e0e18ac23c86590cf6209c18387270afe0d2421e47278e0e196433d8827060e295c533471b8c0e179c32c871b0d55181e32c85eb175e1964383867b0c56181c56041578e4e055a560c47917f51a263298bfa85c71a2415342dd85c60b740a54abb801a00e24c1c7ef13052ab600289c107bd2a9e3f6881910292a2632f84a2947728ec5428a8397ba1aa2540c0c714f929ee78786111a7d29e61698c5a94e725bc7a3806c83f717dc0fd49b98d7a17b44dc8abd0e3a0ba224bc3a3092d175e1ff85d6820b1c1c1e08baf020a18a24c0c3ab1302002a4dec009137929be5a381e094d7005c20f4a698b8a174c2844a659de219b43be886c94c7112c1fd83da91630fa445849ff87d227fa413c659104d29862d185a701612956617811890a70e9442048038cb2200a320cc170a0e17cc32f89ed186e0cdc320885282730e9409c4a4f898a2d7a27ac4f50982057251dc4b3056e2f82444c04d111128de238847f0155280e7ae835508f20e324fbc3e9130625322ebc3df07ba175c4e048539dc22fd40e2c0db03891a4e262865b077e1a4c7ae41838f32214c1a181828e470fa439149f38f1e29ec42e478b87460fa43c5488d8ba622324f8c04b016a28ec39c49ef809a) (ReplayFast.packedGroup 6 0xe8c749805f033b17cc1f040f580be0f6a01dc41b00be067401d83bd0b0a0edc21c83a31cde131474b82b3094a340c67f808b1b3a0a5406e84951c1e05f40b58a6511e623d447888f70b32143c22f859d0ada1ff2038cf2b1cb900ee02f841b0076062c619403b80e20e8c0ce8de100be106c23b803b082210546b98439086a36740ae80f5093a04b406e812108a6383a07ac5a7069230ca06bc1c3041900ee0ce83a30836017c2328e9716b6037470784190afe0ee423b80711bc210e40108d9d02fa035c2b0816b0b4e23d447180ab01ea00ec45f4465833a0e8c20d83b91cde0e7c21c8435168a002c200c3a31c1e3674331817d02d60acc474839d0585035e21085c3168a035a0cec05f08360f6c1f083fd076e10042f2849f093606742d38439069101c6232841b00be036c246839f085e01c2246c57f0b0a1272038c0db02ba12f4403878f034201c4055446581b60e7c2e081ab015601c4058441b80be0e841d18e871cd60e7c1ed832f07c2395c2f285ef1d1a106c06d8ddf14ea0e74719441b88ee300424f843d0a563c5420d445d80222d12038c47b001601c421e801116d5114e0be816b117d112e460809511a5112623d86fc886f0e941d1859909c5109e3bc80ee8833131432d849a87eb0acc16989b687bb22e445585fb11750f664128cd716290f5e0c5849c87a711dc20c43838422082c72084d51cbd0d9e18b8a4286af241c47d813b12ad0a561cf800a851f130421b428987422cf400a8011037507065778b108217042c4ad89410bfe2462085c10b121a17ec48b410b8c0217f449f40eb8746383c6ce817d02d6238a06bc88b01ae2dac1c18b4280eb17bc7b3405f80be01d41d084fb167903562f787da80bf01d402f80d5086a10bc280815c81ab01d427d807501aa0efc1ff83e3105a199c1d28d771d42390410880eb1d4601b43d28759198e141c6f240eb80ea0e7c1fc40d580ea199c02f839f074a042c1e083d707f6114c27a8d7701aa0e342d58503100637946f68ea50242236447086d108ca237a06ac1c100a601d408583c107f6114c1eb80eb073e0e9426b8ea3051236d41d283ff1d42199c6bb8d191a2a014c1f184a5074225544a589450ad6164c22e83570fb21cb406a8e410422181442781230a410a2603a810b07820ffc1d28ea10cce35dc68c8d1507f6114c075805f07421abc28385011bca05742b38ded0242234c46888d908ba2b4a0e0c07502160f041fd83d70cce017c1cf83a503820a240ae84c10b12367c6bb85071e9237946f689ed02420a5445f84d311a10a262808074838301d408583c107f60ffc1f1866700be1404252839f074a05742608d9f1c8235dc7508ea304220adc03687a50f561d643bd8cc71de237945a68e10821703ac03a83bb0be60f72075c07507a60f0456783bf01d611cc09f847508b617341ec83a1038222b44518579084e202c447805f0216133c248851a838301d41e98acf077e03ac22583d90cce0e7c0dd84910bd506ee1d28d9f1aee02d46e1410b8cc60e7c0dd8465117903ae03a83d3077e12945c28acf078216a421f866700be0e94229838d02ba132c26085891b3e39046bb8ea3056e03ac36f86a881d7001400083a50f4a1eac3b3877b16263bc46f28e1102c2277c0c28dc3016a028203ac3a507463a4c02f83a107463a1c03a80eb085e03f46b981c1077e0f14416812d08e2103423f803f002a38e40858e95015636741088dbf016a22920e0c3a3051237b2075c3a107463a1c02f81c1098203aa0e0c07507460e84743805f03821eec4fa812d051303c44bb41c187420e8c743805f086a03aa03ac4f700ea0e841d18e8700be0a3c144815d086a1eec4fa81c085af0b0c49c428987420e8c1448e86851f0e8c27b807507423a1c02f84c102ba0a2607e81c19ae604844bb40fd885e103c00883c080eb0e841d18e8700be01d421a842f01d713dc0ae407581fa1ab41d083a31d0e234407588d5077e0f14416857107c6004471c8d7300ea234c22e84271016218c0e08e9504221814307802a838317e4309860d1186070446d407591f201d2075c8d101fa1ab41d18cff1a060e84743805f098203ac46980750b5213a41e08acf02ba0fd445f413f8512163c31740eb88ba0e841d283a309ae129424984c1091e124446c856b0b26109c40287d9101a1ee439684490a92022c09a813f01d622fc3bb817d0e22078e1f18ace827f04d409d813f11820d9c46640fd87460e8474388dd03c63a5c14784a50982123c46c82d711a2123427488d301fa1dfc3ba89a11cdd13a61d083a31d0e017c03a85a9159e05746ce847509a7018444f448d91a2123c46c84c1094a017c07588bf0eee1e0407e88d300ea16a41e08acf02ba0fd6144858f173103f62b583a1074a0e8c26b859308ba109c402880d0f7211242a48977030e03f216bc8dd03c60a3c1d183a11d0e0ef421783b709ee134a147c3a31d2e0e8474388d50cca19a446f88cb051e162c21c8cfb1b3a163c5bf88bf02d6383a147c82d0585078e1d083a31d0e196c262867b0e1a078c1df8ae70e8a23442d081b9091a36742c7889f00c222fa0f1c3a107463a1c02f8439085e36742c781e3117e293c0b58b0e80bf0e841d283a30ba6142c29285270a4614a41478f5d159e0f0c1df801109de36746b98e9309da378409088d5119e))) (q (q (ReplayFast.packedGroup 6 0x5ac15b88e880c3040c07a83a31c7204ec06b80d30002017c2db8e97056e058c0c3863d058624bc496847108ea0f0456783bf114e367409f806111d1061e08183a301a6017c07a8e39000204ec2db8e97056e035c0c34163820603d41d18e390002034c09d85b71d2e0adc06b8163030f0b0c49b4163820603d41d18e390002034c09d85b71d2e0adc31e863b02c60b0c4974163820603d41d18e390002034c09d85b71d2e0adc5b382d6829b11c40b1413b82060e941d18e9282070534081800101a6199c06b813b132609940fd83a51d42397c6bb820b122e18f431d82451222246c1b486e91969053606b80010c51040e00080d300be035c034814d07f6040c1e284c10276264c04f80a0820716dc00283bb060e21d43168629069e040a0a6c00101a6017c2db826501ae03441df8b5d0c522afc398824482772b44069800100be199c4cc823501eb034c000868881af034c00080d701ea017c3088b850276199c4cc82348277035c13283a31cba09ac6df813b08e61204056413b81ae03d414d861101a600042ea8acf01720aec0c340f581ae034c09d801500220aec07a847d029a061e13283a31cba09ac6df80ad031202a20a6c0d3029a03d60ce80f5033a061c23980d3069217520cec0d30276004400a82bb01ae09941d18e5d04d636fc05680a908e606262d8844e8277034c000813b0781061e14b86da8277034c09d814d87fe2c6c682413b8002034c1e2852b08fa035c13283a507463a4c72e84c102ba04ec05c8bf71d9904ee1d1826b1b7e034c1d28e93000235cc0758de11bda048434488c3040e38e2075c0db09f206ac03d40d780be035c1328c9281af034c00083a50746184417a8e930b6e0e8c74b80d3000218445c28e39056e035c06980010c222e1414d826501fa19443ff823a81af0e8c06980010c222e1471c829b040209942ea80b9044a3d7c6038e6e81a70e841d28e8b07463a1c1cf85f30179034600283c0814317cc32f89690d41027e2db806908b217cc413865f06020f1435584c112d1025602f82f5046901a625e83fd077d00061d283a3012a3a4c00083490311000602f83a5012a0e8c7498189000200ee2f989e28003062421c83a5012a35dc750805f07463a4c0c4803b01a206ec03482010002192c14d8625013e0f8c17a84110469027e301860f005101a61d283a3012a3a4c04f8188800300ec068805f012a06ec45a818901a60edc459850d07720f8c45c83a51b3e35dc7508dc31a3234541d18e93084a0e840008201005201a43ad875d05061d9479e884f00ce18142ba833901ae0cbc21f819f0142028c45b859706ba04ec2a4882f10560aa43f086b10975035e1008095074a0f8c6bb803b037600a43ae87b5000210946cf8069048e173c72f40d38076034404a81bb11720e94750805f07463a4c0c482f511560f742ff88a5046a0c2c00b83c304720cc414981e6813f0e0c452409580be025406e8a89012a037402f865f093e02542aa8189085e0a5204bc2c9023902561d1819d00be062404b803b01ae027c74b84190afe09342b085a70129027e1d1819d00be062404f83b71cde383c06b8e99062e0acc15387cd0f2e034c29b839281a706241d1814d01a5035e0c4809f076e025c02f803b074606746df866101ae08342a9849f111a104c29980db1ae637840d781210491027e04b805f07460674707803b1b7e06240c68e97013e39bc1eb84a507aa161414a8e990cc22afc06d8de1030e03ac2d981ad0df103ae1d18e971cde0acc07588fd04420b0a1eac2b303120e8c18b82a70f9a1dec77880d38872367204fc18900be025c0ce839f07aa169c01d824d0afe062404ac4390746383c01d8dbf1b3a05f4075816b11e6025404f88a301a6239a1eac57f052a062c7b44097833a0e8c0c484311b3a11ec23785c50b9a383c01d8dbf02fa05ac47988a3012a025c0758b8311cd067602f81890076067423788a106af197c2f9846f1e3a126c1db8aac849300ec46988c10896027c44f8449118d062601d83a107463a1c1d28e8b00be062423783571bbe0f5445080db091a09221eac3df0bca228419b42498492271424e435787420e8c74383570bee0e9474583bd873e02f21abc3a11cd60624237803b1cae2c7c76f843c8313017c1d083a3033a3a1a07cc44b113d00ee02f80f907420f6c01d83a31d0e11340c4876b18660e8407c83db00760e8c743844d03121dac1ea87db0a620e4a0c4c3a1074603e420d8e8681f30f6c01d846f073e0e8c0c48357080212941de83b7097a131414a89c11d2e16c473782b301f203cc72e84531e3e3782229c2d310de1f1c3e68eb50ef607c451089a081f30e8c2528d73086a37840968121136e235c07c88c0886b036c03d440186ae0f6c01d846f089e16a42d183938cbe126a1abc1890693017c4cc42958b0a1d420c4c03b03120d2401d846f00be0f6c0c483b70746113c47c8e6f0b86168c2108419093a117474b84390801062601d846f00be0f6c1d283a3031a10d425283bd0b0a12f41c9879302ba058c74b85b11cde0acc21c8d9d052a036c06e8de11c1e05f4075816b06ae29940c4849911ed10d6237818b093a127c2d187930bca291c22743db874a0e8c74983db00be106e2f983de88232c7441243db874a00ec1d18e9307422cf41a4c3fd086a0e4a01dc03b074a) (ReplayFast.packedGroup 6 0x38042fa88688287000454a412382463814708865f1bf201f40c48e0f0756127c25281431c260abc1548f231c190b5608f8118855315cc1f48e0107660a262fa86d28287384432f82a91c0a384403e8b051c2a17b432f849f1bf20eb437b851505920a22091ce051bf206247078e111aae050c70982110246036c0c8889b1ba1048e0c48e0f1aae050c70983ed1bf208447028e110cbe01f463e8c81093e1294157819101a22c2c40b87a50f561ea409081231c1a3ae43ac877b0f462d6c3df802901de38542cc846109ca15ec33641439c22197c2f688690bda355c7028e110cbe37e403e81891c1e127c25282af05520fac30b855f17a21fbc70082010efa27840a142a9931e383214ac2d51c210a2615884b910de1f142338791151d0a0e32d885a849b00346c482af00ba0762106c76110aa2c2a0bec001088d01f603e8e11015f0eac32f8f2a80fb135c0c48e0f1c2238041068e0500fa385427f8dd1015e21bc3e38eb91d6a0f443218eb280fb01f470684d71c02061c709820d1c0a05f46fc81891c1e0934708865b098a0cd400e885f01b61fdc3fd84db1ba101f6702820d030e384c0c48e0f1c02135c1f4894d15fa01f43fb8df904023b5c550824d801e005c6ab8e0d07e6082c03e420d841a3802124ce110cbe263a106ce11041a3812107c00f0e05083616984ff1ba107ee75c8eb5079e12dc0f841bb800225f20c3c5ed030d022604481d8835f213404489d6835b10642db8a470f260f820cfc00111dd0676007825909bd06262f981879c2202f61d580bc82fb306c29e4163850a07ac5da40fb802e175a057c00105a6151a04cc2d315d6384c7078eb301321f344378b051c290266000826507d60484799875d0f0a1d0c47f802701f6026421f80b3030a02bc6d7409b800237440908e010f6a1ecc799875d0f0a1d0c76b816318b603ec7028e13030a21bc70a817d1c1e0fac47f8027087e026c05980ab1b5d05f632d852c82c70b4c702414396263742096c2e7155d042e2f687db0cba1c1c35e835505da027430d865308a20cfc18186a30e3a052a07fc54d098503e61f184d7031903de0f887b50eba1e1407f40d383e20fa42cf40d1855e265a021c52f0a56010a067c4a50c0d03062d088708143170c099409580021ad2038cf0502cd01a61f187c280bf0b4c02f40618e520ac4156874c80bf14740f8404980022eb201fc6ff022d00f61f6820f1769007e7268001807a0ef41d08001074617cc743400180be00f432f806900020e7c1d185b71d2e007c06d8de11cde01c403082d315c1007e00f8001007a16dc32f806907462a2424f84c1097a057418384870aaa169c74c8e0f007e027c2fa8e5d012a1a9473782c70092046c6f0409580d20e8c01e865f000216dc24f84bd1512007c243803f013e17d472e8e9700c20b2475987b31dae025204fc6a115321aaa024c06112c500fe03483a3007a2a2400f865f093e12f4260815d0aaa383c1838e990b46121c0008061017217b435086ab185e0b2401f860d00920b9c72e895f1cdd01261d18d731bc2048446d88d30c72238201fc03d0cbe127c544801f097a01a41d18001098205742aa8e0f0b6e3a5c5c283c11c7200546ce817d0586034a00fc03d0cbe012424f801f094a00fa024c5d30b8a01a41d1803d0002034406d80dd08e211fc2078de1025a222c0d78d73024203e46df403f80d20e8c000803d0b6e3a5c03080b9081a17b46b98b851c720adc01f820100da1e943d48eb50f4607bc3358e5d0d5a012201fc6510c31007e252845b000200f42db806907463a5400f8471081e35cc01f809f06622ecc71c832b0422242a04fc0690746000401e85b71d2e340c67f8061009239741058bb5121e246448989110f6a1ebc3578599086e1dec772881f00da1c8471c8579133a2eca01fc3e307463a542e98e9700c20804319803f009239745da87b50f661d7476b8cc71bc20464164809590de39ba024c03d0cbe0e8c2fa8e6f0d4e0acc16482e7136e378200fc06907463a5425285d3000200f42db8e970cbe01845c28e39056e025400f820100da1e943d48eb51dae01bc72e85f51cde10ec353401f80d20e8c0008b851c72042c240801f023e03b43bc87a9139229746b9401f874601246b98211114a243400f88c2812b0e8c74a84a51d2e1ab43198459058e0cc4180866b119624cc495890b125221b473785130046082407b87cf054e0d4c0604069807a209c27d8705000201a41e2809f0982028201ec143019e0254308803d02c5025600083a507463a4c1d08b3d00be26643338b850129058e1d2800107463a4c1d08b3d0cce050c0b18289199e06ea0b1c3a500020e8c74983a1167a033c02f89991d42199c6bb82010d1218b47208095048e0f8c4048848819f050c1d08b3d074a0e8c74980610002061c6bb805f0d1226647208ea1042224240b1862d0516097c0dd80cf1149058e1d281871aee00041d18e9307422cf402f89991d421a24720821102860bdc38d88a502c6397a0c3c3a1167a0e941d18e930002199a0b1c2890376018400083a50106091c12b8b791c81050e1d283a31d260e8459e8349074a0e8459e83a31d26017c5318bfb074a0e8c749806100023a8469f8b2f0c5a25ac720413f9ac635fc1048d5a8277141c08e4103828618a207ac015010d035e18b82a681a7)) (q (ReplayFast.packedGroup 6 0x355c30b87ef0f5a1f3c0d741879bf238340f58e0f00fa01840f882c905ce38146e884e1030d07c66fc8e0d03e2384c0f58e0f00c217d403e807903fa0804702823509ae13846e88227023108d670789ff00f907c632b81eb1c1e01842fa807d0d7a1d5455786a71d62355c26b81fd03fe36041f583711db612941c241eb83d607c470a422b894a0082113c11f0962034210ec1151a36046208dc31f170902e605c8b6f1c1a000405c82271c1e046c70980610bea086c6ab83eb00fa01e4347898d0ee6374426b875f13c20b9c08c82010c15046e03085f50436355c1f5807d043a046c4f0887b1ba1089e00080610bea01f45b884b1156102e60008e051bf201842fa8c910ee63b5c3d680b90d76385205cc06101c602e2091c2ab02463ada0e4c5f50d46098437381fe833b005421c8894817337e4706806100fa0674100822b1c2a12bc05c8e0f0392384c1138a731aad02e603085f500fa02e4702422b83e2383c32b819d040208ac70983e900021dcc42080490f5a1dc425289d903ad08ae0f88e0f033a080403082271aae0fac000877300921eb425281d705562ef20f8c657036e01820cec0610bea01f44f08dd1033a38540f58e0f09c22a1a0f5c07d00c217d455387ab0f9a06be35d8e04833b01842fa89e11ba2067470781eb035e384a0f5c68f00f906be00080610bea27846e8807d09c21af430d83e30e29067603e80610bea26a41648cb11c0902e625782b115621852030c06116de38147008df90172384c0c7c209055e285c0c840d3802217cc51540b981a637e40308e0100fa27d44dd84a51c1e381405c8e150562063c6e884e105a620f20c7cdf91c0a02e470a82b100fa3804069806113ea129420a85f90022006c24180470402174451a806d12e6142c16587a9017e1b72023c011008e04a42e840b99c0a380406980610bda105405c80111bf2195c35e8a030c36098410082c9146904ce2f98005031e0f7a069ce011bf2355c1038e05055e034c70989c90f4a1ea475a8ed70f9207ba069ce051bf20abc6ab8e01040e034c70a806d02632cb43d482651dae261a069c061018b0e9c3aa40619c0201f463e8c811c1a01e403080c5096238140998e0f01a6385415986791ba204c470988b10b8e1fbc26b84d90efa06743b189a0826301e40428a9b045617b41a381af0582135c17d8b4081a704cc707807d0962003c03c81eb1c2622141f485c70766374426b87e90fde002c3cf877d0f9e179c09882c91646034a098c65702321a9c08f86ad01da04c430241eb8cae003c03e8085153608ac2f686bd16320d1c11b861b052e0f8c0a5887b110e374426b82e50d4d06be5c08aab08d5067600084af07d2111c75787c70f9a1f1475c87ed10321e443df83af09162cec36a8654818b01f470684831bf2067470781af1c2a12bc26882b70ae6384c2f680c509ae07ac000807d1c2a12bc6fc80790592381416182d31096374408c811f134223b43bc87a91a16093400540c580fa12bc15b85731c2603145c041eb943a38120d7c07d0cae381415784b10fca0aa41648e130bda1af435384d7110e12241f1881114da186a0cece0d00fa01e42f98e05055e12c46688cb1171a3744164877d140233aa062c3e3018904ce007813300f9061e15784b1107904ce03c8038818b01f415b884708d6080439240619c1a380403e8d571c0a01840628e15095e04cc70987d505920b4c6e881871c1e17cc0ce413380fa12bc6ab80790bda06bc707896d07d6221c6e88af309ae1fa43f78eb50f9e07ac28d813305922c9a0f5c0010cba385c15985e2826717b435386c30d8a04cc08c41af8bda06745cb807c833b01f4257807905920b4c6e88ceb1566047c3be89a0818b018403e8e051c1a355c70080c51c2619d4707811b0faa21f41648dd1030f082c1f9807d00f20a1444387e909ae1d6416a802a818b195c03e85ed0d7a046c0cd8e0f07d6221c26b86a705920ecc3f487ef1d6a1f3c75787d30a360ad2030c07d1c0a355c7068e011bf2081c0308e15095e0ac40a28a2917a2383c5848dd080c338346fc8e011aae081c70281871c2608d41f980610dea1f54575853d1846286415687b505e61fb443983b11e9a0312030cd571c1a061c70983f30cae081c03e8079090631f416482d3059e0b2c6e8819d1c1e099c03084a5041a1214571802102d901861f982070abe0a140b18edb0e5e1fa426c827b0f3e0184302419d8be6141c6758bf50a6a1a9a0c3cd57040e061c37a82ab177a12940cd8e0f03e207ac30b418980021f020c3c6bd0bda195c03e82c905a61a9c6e884d70a0e383c1f581af1db60aac091c4a51779046e258807c813318ac2c5843c80fb048c03e80991c0202be2fa821a8133381404c8dd105a6048c0ce807c8133048c0c3807d9c2202bc6ab8e050312383c700809900fa374416982491c26026e5528f7f15d501f60918d57013238447008e0500fa036c5ad8e150492384c04d82c910de3bbc575409b986e12f406d8b5b1512026c5d98825052618cc11c86a507020c242d28cf70235026e06d8c37178e046204cce01052a37447068e050312384404d8098852b38340008e11186e12940c48e0f07d6197c1d5860907661fb45b8874b1c26190c0b14187801e0a5205dc001017625ba091ce111bf2197c702812301b637440c38e1314ea) (q (ReplayFast.packedGroup 6 0x2e4103819081730e846bc40b788760cbc6bc40a594ee027201dc0b709f600ea04bc097013a02e453b80a48173013c16a8eb50cc2067c05c814d1bc2281474a40b9833e013c0e285f3017107161978e94833f19840cf847d0a5a37820cfc04f055a1de41d580f1038a3c541578d9d1de212944bb849e812f089c04b81071bb5025e02782d50ece0f1c689826b11ca013c2228845033e135c04b4227844e10220a6c5f3029a02da204c4331cf502de78e84fb081202dc24f4227813a035473741719d0e366c55d8d70813b02741138dc281d317b4512409d81d2089c04e8dc51b6e0e840268481183230f461c8b9104be05c46de83a7159e10e400a8f23090b259c04143f985920b7c1728ab505e709440a5409d9b6e17b432e813503d2146c04e84810a86097c562409d8cba17b44ae8dbd026a0dec0fb881b10da1f342b18dc705da1c1c04e422781d20bcc052c04f05aa1d9c222826b020e0cbc0cf8845014a089c6f342f381d219742f68a1110ae013c16a844504d6067c4228b770592135c32586490d55089e16484d71e4102761888861013904fe222826b044d03a607483f918e604fc6e082f30862372a179c3a918e601d455d8dcd1b7205a46a7413f87f203a41798485157604fc21b448588663a6a179c1e9093231cc73882f3081e1fbc74e8c4b0042109421c84a5076a3a221fcc3f901d212143d883111b7e37146db8abb1a9a16e42438dc6890b07a4246852d1b7d0fe6074848509360ea402781f70f9a1ec421983111cf61b3c1fc8ea68937013c0fb87b50aee3a52242c48503d21266296848d84be1ec45c88c130dd609e4329862a890b0f4402782cb1d9e04d47438e6f090a0f8c207810b1d2d121657983b304563a5a09fc1e9040e04fa074c0e9092a36fc0748481090a0f4424644958cba17cc4ae448d865e10ec0698d78890b0e9c08784331d29112e32c82ec86ab0ea403a40e98896366c22584811d0e39ac165877502d60abc074833906aa047c6ef82c919d5112e24283a9090212342258d950742043c6d3444b89020ea473c83a10896111c2f78f671d4512362428481055a3c241658775035e1f342468d930962124e15789e4891b0b2c3ba84b105ee121c24644919b6e0e846e2448d8d3a3bc2243c3a90be63d9a242c48105961dd473782af1b3a3bc425284b10972008474e4481809e2b3223fc3a91b4201d46d1447d809e0d2223dc3ed04161bba238cebd059511be1588b2c86af036479142a189620abc3eb406787da2c42019c2c9009a0ab43bc801102d600cc03382a106ad01ae651814b06f22fda019c16b09ae0b2c3ba89ef006612145d84067856a1d940358067048e02cc1208c9b04ca0de44df812713f111ae25280210dc9119679985ac87c3150c00680c71e2a219c06f824703da076418887a5048a292c75a8265024e0f840f7445391222a8a228cd970eaa3662227c9950f7d103e0d787cd0562103c367444d87c602cc52e444b855a1de41578ef1094a12e40108eac883b10741204449809a0d2221bc04f086d05a61588168866b0b4c19a435792c203ba0eac35703a9032606483791525067e027819e888f12e417b443d809a10c221dc207086f0ef45d04433809e10c60d78a0e882310e4082432d852e10441334319865a0c62215c11f01a1108e06d81b88837036c25144158c4e21fa209c295055e159414b44119dae26c20e4c657039108ee572823a881f1edc180440d84e2087a0e4c6bd039105fe21c817e880304341738b25182e04ec2d88b868173198405c43fd85ae1a1a199caa704f50a666518bbf0666052c16e876c805f31ec1398bab053200bc00543fb893e135c44b4143855e050a1fbc2c904990f861008a0a87bf2ac413d43578f5a0aa20e1ceb904d106b632f85cb0b86158425f414d835a13ec32f8a4707be2c0c1f0809f03860d5c43c814c87bb10e412f87b1010e373c1e243db835e28e21ebc65f12b90f562528c3687a30e9c08743cb856212bc5cd43c19d9e0a521dec1af0f690eee00187ee875f09a42dd8294874b029c120400180022d5a1d1c0010e450e860008a90873f00044bd439b800226221c9c00111110e0e00089ce86fb00044f8435d800217721aac0010fbd0d3e0008a2c8693000421543478002273219cc0010ce50cd6000856886630004583432f80022be2195c001144d0c7e0008546860f00045b243018002396a17bc00114b10bce00083f685af00041be42d580021ce2165c0010e690ad60008e3c855b000468542a980021dca14bc00119210a56000884084f700045b8426980022b62001c0010005099e000839a80670004019424d80020f2a124c22f008105060a081f2846b000451942278f1a2a3205fc51f017d07c62628693031a0efc2d08ba482d300040b441eb8002188a0d6c4fb035906be0008742830f000421140b989fa0cdc06d89da80fb08240c4406180c217d403080b903d601840d780b905ce374403e81f11c1e061c32e8433110a384a0f8c06103ea02e20f5c1591c1906be05c818700c2328c1344187830e0e9c0308ec301732b5405c41879bf2018403e8e0d03d6383c0c38e15095e07c40d782c905ce38146e882b109c220f20f8ce0d00fa061c70a84af1bf207ac70780610bea384c1f4887d1ba2278410087171c0906be03e84af03d6383c03085f5155e) (ReplayFast.packedGroup 6 0x28f40304125824a03065b681b900b639ec6c980c11ad10496737812500b639ec7358097183212c43f78284824b376c01d805b1cf6030410483a9001639ac6b484b10a0e0b4460b83e3006a1cbc08b8247074903064d28061009a0d5a053c4a5096600847474097849635a203bc3e3012d01d63d587b50f9a0924151405b8d16016a038c04d1b25016e1e8805b00ee01d439e8265130201c40bd8d7680e32edc123873d04ca04d4366807113d635c2038c4b113d628345f38be30539016e03b807500760304161898116da030426883270e7a01c45db8247026a1b34053805b1d163a8c425810e80b72db409a805b1d1e19e44d6899b1bbd016e15784b10542283418089310ef63c5409280ef0406016c60740c18cb20c9c383802114ce0304379841714d1029e7438e931a0633fc101407787a201d45db82470e7a099403b89eb1ad101de03b8075014e00ea060c73d04ea01ac11780e8814f2edc1238981026a1b3473c8e6b19b2337425880a71cfa0c6435440a79cd60c9c4c0802105ee19644c08e790e7a07a41678ddb12060f8c074822f137101de03a8bb7048e1cf4132803b064e0be418983a90016006403b81a702ca057c2a880a7080e2c0420180c0862727ac6b342f980ea00ec193873d00e239ba17bc86b0aa21c22167c1a109e232cc093837880e30be455d80a700e1017616982af0672210c757805d15ed09f63cc8589030500c60d08030834f155c0d381608497364c55d8e6e829b075c5e887ab07c61dec500835880eb0f4403a80bd8bda02f20a3c5ad05ee1fb40a6410b80422ebc25289ca80eb01d47458061007601d40a3808b1a3234540858d77040e0fac2d682f71e661d743f681af147a23fc01580290c2e0ec423085990a3215c402a8fc704fa27aa085ce791946042c02684331b3d042e001840f0fde3a8c085802083ef06bc2d6410b8732042a0f6c4251509051e03a86d9059d01d61e88074814b0c4477287a0813b01346cd407580ea0274030803b014a051c6b88357009a366c5c881ed04ca11bc74741ed878e008462586830215051e3668147009a0dec0fb869907f61f1c3e687c51d6a1fb477287910b7a2f8c5f38d7b05620f2c57984b5167607b42a0853b07ca0cec1b941f79a86368c15882070289051e24181f70f561ed43e682490b5a0a9c36782ab02e235ea052c09d00c201d40a3803b0496377c189804d014a366a189c1f70f561ed43e682af04920a9a125c09d00c200ec189804d0742092c1fd8311048a09d412182470f6201ac6d1822f0d8a0ac425785ed0c360f8c380424b8d9a328c1258433801a106e063840984be219a125c7c50f223b943e6877b1b460ac412543fb854e1b3c34e43a1807602741bdc4830cb20dec18882ec814b0034052437b890600840b884a505560a9c0f687cd048e1fb463b8bae862707dc50642498622090c122824704ca203a0b8c6590e0e0bb433e83230d9201aa03ac09d00c201d40b886d91d0d05c60b882490bde302a124cd9d1ae62e44132817b855e2cb20b8c04d02e2103c1ab8d7a82e301341aa83571ae501d604e848300c2006c1248e8702e20ea455d80751d1e0b0c268817b056212cc526424980760274030813706f60c4c2fc82491b3a12bc2f78ab114190c4e04e831300c10dee0068abb014a3782124c47f1b3907ce00a85d6828339ac0dc8d92813b0504030803b0492376c258837b1cde21ec04e893d07c601346b48d9303e6150c11780c886f70ea403a8e7d1506111c1038d93157635a21abc1f70b590bde232884c828300ec030814104930f4473541418962043c00383a91cde02740268d93014a177c6b440d58fda185a052c543018e219c12880a5024e0922052c543067a292a04ec4b106f61e540d787ef084a1eac2d683b31ad20f8c04e81411b25027617b810b1cf900ee01d8061014a02741ab80d901aa0abc1d082d31d5e1f142ec8bb6874326946d5409d8076018456d83570076018405280dd07f6027411383a087f7012c4d28da0813b02940d7803b00c20d5c1fd80d903d210c439e8bb7081e0a2c13c809d149237c21fdcc9700061fec06c84311bba30747398dad11310e864d28e8086af1a2c0524227835e1eac11343378096366a18cc29d0f550b3e53b8e9284070abc258829d0f561f340c881d9040a080c167429d8fda20641da83b309120a7424542cf9d5e0a9c1678318838b1eac0e2429d8b2215ac28784630a95089e15781c5967e07620cfc4fd16a101c6659807081ab26946dd40b7874e0d5a052c03b00c207a4193873d176e2b6c635828b04f20dbc038409d8cb21c1c14e403b813a00ec06a80a5016e063c6e240b7800a013c15a8f3d016e10dc222826b0402207451180a281ab035460e8dbe81ab00240278b59038902962048db6813b1a2c01d4097894a062a01dc09d012e00ec06a80a5075637140cf8dbd09223be4240419f8cc230642d787fb094a0fea0a6c4d716a6185a06ac097013a0eac05280d4803b004433080fd16be007425e841a81ab35346e28db707423c54240403b812e027401d8dbf003604d406a814d1b52371453a8db6829b198419b84fd0aa6127c01f807b17820e0428b40d581aa36fa01dc097013a00ec6a58d4901aa354453a86411a8900ee04b8dbf013a198401d40b980f6127a04bc0a5012e013c20481af0f56))))) (q (q (q (ReplayFast.packedGroup 6 0x60609b8deb08da37a2061c18f00ca030c722414f805e0ea42f98f491d2217ac32b8c491d1d044e01783a9029e044c09b8181039a053c0178113026e060409a8400829f00bc1d4814f026e0bd46ec81cd8be63d240e682d11cca0f8c34d42f58bee1cac017414f805e04d41d48e570f0e36f42008ec31bbe053c748420f8bde0cca0e6c6751cc506066ec89651ba5044e72b89651c65030e25783a91e2a362c559877d148902660268c62806f187c748402f81a6063c7458e79006e10142058ea1005e397c0618ea5007639040078f0f04b2088430880990c59030e30f8112805f063c73c802f0c3e06dc32e8ea4805f25940c78065026a0aa401783071b8500de0c78e791d1601941d480370c3e3a9478a80c31cbe00ec1078e408187063c73c81350bee259417a8c61036e07343c38e410b523a8c76f8bcd08aa3334158855d08e611d4316862903023c5c7a280c30e9d00de0c780371cf10d5e0a582711d75044e0c7806507520a547728c8d1656390201bc18f00ca0ea413d8f15147a367a017c3a9001617dc5d58769005e00dc08982f48677187c6be43139cc2358470f8e570626205a000c2b700010ce61d4820e8633187c1d74313855e387a17cc61f1cc90926157824884470b4c111425798d218aa009c01304ae253a17bc00f1ad10b5e64b82d685df012c6d242d785ae0e0a176c26b0c3e0252167c61f02850ad604b8060854b3b5c14b41df862e077a150c5ef1cf50a66169835c84bb38ac5548e1e849b374c01d8dd884930acc712418f8cbe17cc0c74223862e09320f2c00f134d078e0f28df503cd06f600b82590d123c3c315829b0bc1069e1e083b2833f30c413d418f875217aa0b7c4251a450536188816e828f00542084141856e1a52098c38b14ad007606d801c819317c414c40c18bea278201dc1cf007502fe2598a3a814b0bbc05f4077852a02940c3407581ba153c2614073835e0e0a01ac3a9169a141c16884f1006a14cc040407180ee3ada019c03b0066307471c4033807603043f98e4100f238cc0648d590066013c02680711b6100ce01d8e4100f238cc03a80c10fe619740648d591ba617e40d78003056a1ed440d8f3d106a00cc6d8826b1742111410087c3089a028a019c03b1c8201e47198135000a01cc0bf8e451b1600cc52f40c9826a00ec03c8e33000a082c21b8db1019201341ee8d8a81930fb410582cb092e26fc3ab843f04ca00a405980ac818300ec720807500f238cc16980c11c7203240698d588193082c2f980f681830b4c01d80791c661384037812f07c6062c252856e80eb00ec715407182fe362a037c7f71d721e0c111405b8a86106a01dc0c100b601bc7508097007601bc02d80c11d4201c403080c9026219841d582af00ea0b241698de7020a1de4156804d1b420a840dc81471d1901d61578a3500ea081c02682a0826319844ee8e948193001406d8de705a60abc51a82071af201d40268da10a86031c06488670702091c4bc8a80820b13fc61b8119094a280203ac1af00e9025e06e898080df04c404b8071020a19840378209146a0b2427f849f02321294215406f80e22604030820903221e9475a87ab028201ba082c0c1041201c40c887a51d6a1eac03789a504ca01841a781048263025c03880c1037a08240c887a51d6a1eac09880db03de05061a782651722361a098c20903de0d3c13281059722367a04bca7500e3016c73d8097020a00ec09880dd00c210c40388a0f0eba0374104800501e205046b48b0d198e078c73541418a86031c06488670702091c55c8a7c804b04840124097812e05340a04097829a04c40c78249020a39bc0a68209012e364c2d68039002a1d745868e6a829b04c41248981087a0182082c0c1153a376c0828131049205340a0818f8cc20eac6c981471e2a35a20a6c3ab0076014c21e80610ab209f45bf4131818239e2082c0c1020a018473c8ddb033e39ba082ca9d026a39e46ed8e6f0cc217cc12e407381fa00841768707020a0e3426384c918ba06ac039823d01610306060807900b600ec0a6813105a6063c41a8f33103204bc75b83e3094a062c0d3418f829a00ec02d80c1026229d460e8e94826300240c78bc9026204d40c782af090628341a783e11b4105fe12f817e850b0abc1ed414d84920824060803b029a10c450789a50eba01840268d930a8600141428d6907da00a40598408850b150c002841a829b030460e8e6e818303040c7814d16da030402d81319af2081c15781310321092e16482a484070c9c783414d8182016c0a681a7831e3a320a6c14d034e08241f48a0f18323ccc428844f0551069e060805b0d9a348468e82af09622834101877b103229040d7414d81820a1410481a7029a2aec15784b114ea205c125414d834e0a14104803b01820abc258814d102e35ca0d3c2850182069c6ce8a750546361a0d3c1a705090a96168803519d5069e50789a5034d0a16060805b1d2a0ea415282850542379c1038478854b016c68e8d2101821b3415784b1054a080a125c24b1aa50a8e104824a829b0abc258814c850b0ea4150820704970abc2588b0917a1049615784b1102d03060608125049210c44d28061009a39ac12582848543368478a8d78850b227404b412581820494124824b9cd616bc25284af004239f2124c05b1cf508be62a82d4834f) (ReplayFast.packedGroup 6 0x9746e940a1812e01843c38e1f014201346c58423163e374a050c7871c3e19844c783ab0692374c06d81b916da0282018c0331c6638ac72380311b62039c0308a1113f61f341f180d703e21bb2073cdb10cbe263c4ae85f51c3e060405b809b8532374a018cb8f006600c404d8dd31c8e38ac03083170f0e0cc470f409b81b630dc17a8b6d01d62e22018ce2b00660f1c22e8d590062374c05e8e430f0e387c169809a8063117406e8031186d017e71382d31bad00ce019805f00f2390202fce4100be039c7158a9f078e05cc0198db102e21cec44084d70c12374c32e83ad07d2390c08685ed0bd6387c4a38ca304062af435e84d0821b390c6e9810d156e0994138826d0296150c6e98e431b1604b402582d11ab1039e02f8b8f153e04e454f80331b622e3c1d180e704d2390c70f85ed027d039e5c783a304f63ccc6e98e4311fe04b46ac4071977e01ba02fc05f1c8101ae5df814a80bf38ac019805f09c204dc030806b0e7a099419381111c3e0b4c31b89d314aa06141f183eb023e32cc0b3815f1ab20d64781406b8066017c09b806109c22e3c3478a8709c2390c72285ed0d7a01ac70f82d303f61f1c40981231d5d01ae139827701ce0e54530857d0ab5017e0e08dd30f0e00cc70f805f1946080c03881711102135c08e8119035201ac09388eb1ab105c625284af015b008472240718f0e387c651820302e201841d6843f0c6a18fc32180ad1c860fa403884d7023a04640d4806b024e3564235816280e32e040388886815b17b405684d7023a2af40d486c500d502b62f68171033a02b41918119157a0c3403540ad8cba17b40b88ca30f0e387c05683790d8a1a8c11e86e90c62109441c419d88961ec47228d8b10621b8440d40b187d6221a056c5ed1e9217e412280b1172202b4493891f12460c8c0d8868d05762324492801b014905c6651832715b63c1a02fc7871c3e00cc0ce806104f628f46c5854307f20a5c76b865d0f622e4412f831106f20a9c155805f09ae046418686a70d4a17b43748c5c80bf2a1c02f81711c8908561288240838307046e9420385920b7c1728287156907065c7803304f620640ce8bf1133d067613d8f33034232cc0ce8379048a27cc18883f6833b068416f885d022a135c093884d1ab104c660a86a280bf263472140339c5638cc019805e80df2adc2f88356806701bc0048ec3021e387c0198cde80e308ac722406f9c8204c4270819d09c20dec3c38e1f149201bc40c8070826339043f98e47010304d40048005189208547228d8b0eaa2b3c5c8843904be04c4682862c80bf38cc72083a700be020454f88990ff61d240e08ec304ba36c20e0ca9f171e04e202fc0811c660894720865d131e1e1c5b684e100be2db41018d591c3e390c31a82d307da0702112c2251c96187c3c383351c4108965c7820280bf356470f8e430416017a101cb6d1ab2080c3c38e1e84071384169846904d1039e1398277063608fc0b240819c660204073815916da19744c7818081cf020432e898f0f0e09345b683a7037202860058d591b16387c721820b07da08bc0268ca304060182040c0811ba639045b680a10183005421c8acf04be12145c840a196da2a7c5c780e717e23ca426b839916da0b9c08680c1132208ec10e82250141039e5b68b8f01ce0e661cc81819c3e35646d881811c850e662f68d8b1c3e36c4025813f05a9039e5b682e7021a0dec26b8a370232068c61785da8103374c5b681b91c82039c04080611c8e0e4e10a8d8a81030e9c1e380810306173447c836186c20772040c5371e52135c04085cb0b86156a073c3a7087e391c6c5821500c21e3c0ee80e716d617342ad8182847717d4173810d0182360411d821c871b012c168437b86f61a7c6d84383809a362a1bdcdb10096362a1b9c0dd00c10d761f4833286730fac199c2691d720f3c5aa81a6863317c43ed427d875609f4250430787d6073217ac4ff151100c625e81b90062123c04042f18fea028a168c0b5173a0b52018c0d9074e09f40d089ab03060efc2e688f90061085618b821483930b9c0e4406f85a604bc270806e85470134156424b869e018210ac5450725073625881a68383070457541c787d2069a0c0c44504d600f20a7c31b1751034e2fb8099855e0ff2017c1e5031e053c73c802f00f2034c735402f829e0ea4715818f1cf2002c0088e6b096200bc728803b1cfe026473d82f109ae187c2164099829e38ac01d83191cfd00be017809900c1053e0f2805d81a6053c02e81811c6617cc258818f00ca2e343be87cf0cea391443789a105920b4c08f8ceb1ba506060a7805d030200bc030814f00ba071c74682f10816135c2838ddf05a61d4c41f820101d23a3a0e3c3a9041229d43a98ddf05920b4406c8f9519d501760c783a91d1639040328f150016367c0e38ea105e2102c2838de505a601743a984b9040203a475141c7831e082453a8753049637920a7c14f005e018404c8e571c3e06062f98c0a829f00bc030818f0132397a047c08f00860852089c5f70e5502666358397038d00be069802f0752026473580791e2a364c2f986e110361fbc40a86751cf9030e30f8e7e813300bc089814f01320ea42f985eb0cae0ce40614099875217cc7a4809905e2141c33a818081330ea42f98f49031e019478a85eb0cae060404c82a31b41)) (q (ReplayFast.packedGroup 6 0x8c038814500de03547458d77180604660e1819c81ab07a415880d50f561f3434240d5888a0ac479987ed0f7e22640a7861f10a6061c0be8ee506a60c540ec81d704fe0bac16c81b10fa233b4678838680df035479984450f7e01bc745819d1aed01be3f68f330d9a04d444c811915f60fb46ef8e8d0a860c9c432806e823335c45f38be3023105160388e8f1af62b6c7558185033901c60f48071028a208c06a8158836304046b88be717c628fc109415985aa3ae422287bf003e187c0a7414580960cdc6a181011b3d035615881c481a7111479981af0f7e012c19b83eb1a85017606080d302b20ac4207804b00ba3692069c0c10046002c038cd7b18d63a8c6d1804b01a63a9c038844501a904061f582b1028a2bec257896d1dba08443f787eb09b21f3c3d186cf0dae254a07cce7d1cf22bec73540999cf204046ed402380c202646db80990016008c0d880f9078e35a46898e79074e013c24b8e7b1d862b5c0e48b4b1bb5008e04c8d69001628443d5804f078e11144fd8173092e0b0c73e83e31cf617c415b806d0402008c30d8c2f13a106c66b48a090ff6067473541a987762bca069c3ed01a503e602789fb01f21a7a0cec44511fd061630f81c283030a0c6e241379b5204dc6de41718c3e08d20a7cd7d07d63a4206ac1491bd1026607b809901aa372409fc04f00c103564d9800a813303542fa806101321f6c63940d580c217d4067800b013204fc6e38d4d106636f425880d5141904fe15784b3141a1dec40c845282270c042cd839e819f002c0308a111419015e222838c8017009c02b8e6f01ee015c0058e9880bb187c196405780ae36dc02b818f1cf2017406785f71771033e0898057019e07cc73540cf8226015c7358057192e0ffc4cc8a3109ae16a466680cf077d044e02b818f1cf2015c02e82d7005e015c0898d691cf6187c08fc4b1033d044e02b802f018239aa02ec00b1cfe015e005805d0bee0b3c6e4402987e61d743f6802900ae250a02ec18f0016017475285f7059d017602e800b0225034e10880d28227044c2fb82cf1d21034e025811e80bb002c02e85f701a6012c0a181338c3e03046d24125802a1c62091c86d166e119a08fc0b508e10466257829c81a339ac03c8e7880a735ac03c8d648017002c0fa8e6e8017002c0048ec28017009c0298495001500666e38dc31a9a37142598975042203446d4884718a21d4a005c05300ba002c00c83550bee063c6e38dbd1516370a00cc18f1a9a36f46e181251b89002e029805d0752034c027800b00c22b6c00c405380a604645b680c11b3904660298b6d1b7e0abc025811f0cb2115c08c411f8096103c74b41199ae60e6c74a4111809a103a086c021089612941888a5080a73a1c02986cd055e04347498cff1a0636fc2588281053a2832086c2af056a36fc6b9804f07363a5420782831d2d014e029810d02323a4c6df8a15141904361d58f151b39014e029810d1d2e3a1c088811980c21cf46358396822304d474984b1055e3bc43bd87cd0f36112a086c663058636fc086866309a204447438d9d10963c52088c5f500960262086c3ab1e2a0432035cca300d5014e029818f021b0eac04b8061090217d420785111d2d02b6270827b085a3ccc05641078a6e262a053c4b1014d01261f5804881ef187c20940ad894a1c4c0c5409b91f203da024c4b100910206063800d00810196323826880a3036c17a40398bee1c6c14d8b20804f017c3ce8026806700442e44027803a009c0c78e38804f38ac723861f004e2fc472080331a1a38ca019c02700c2391c0198081037100ce723802707260182013c027005e017a013c135003a017c0138e411c562e3c6508c9d1c8e35647198065096200cc70f803900a610b44b881a7003e14e429f83ef07e216fc3a380510fc60a642734039803200e2019ce41006638ca013ce2b015a017c0138e471ab2387c6d881071b160054410809a820f09ac025834705a2374c21f8c16804f35640868dd3024203046d88d8b009602d416a8759004e0f8c6308133020d04366d880d90372362c60b8107887e3b7c1be818501ce03de2d1855a81cf053c0b340ad9c563904056805f1ab2387c2f980351ba6048416980f718ea082c72280c51c8502b6597805f803a38e202dc5830ab500ce258842d1076069a00ec05f003a00cc0738e2b0cc221a406d8005012e04341b98dd31c3e041c6d885ed1c8629e46ac805b1b16047c25284b9015904361d58ec281cf017c00e8e2b0066044470f8661012e0eac08c8f151ab20434073824115be09946e983d502c504660308d8b0232047c2528c370692374a08fc6e10fde02f46618e428223025c03081111b622a7c02787c307d20c647214111812e198443b82731c860904073c3e900c2097c6c581190dc2260c3c5405f9c560444073878700be187c01980db01ba01846e982231c3d017e019811f0066036c02f893b1c4d047e06d80dd023e0464039411f9b1a389c6fe84491bad04661c1806081cf039c088c01d0066391c30f8a9f0746043605e8e4281cf38ac5c780e70f0e00740198e1f1ba60b4c18f8e450cb602f41ae8e4281cf00cc00e8b8f017a30dc72184a5038d028614784390063097c3d8873301e900767198033006219844c7809700c20eac7158e43014236c450889fb0f6a0fb46ac8ec3003a) (ReplayFast.packedGroup 6 0x39ac6c98035018609642ca80cf009a269c120824300c2003c132827504de0c6c6b4814b05720784100822903de39ec01487b4816309640108113073a09644fe80ff19a62eba052c259005e005c07d8b63028a0afa047c24104860d9413c828d14dd01c618481e0806b0884038808f006a39f47518da31d1e01e425880a51d2e20a416482d31bd217cc3ce813b182e141c58185b10e821152052ce7d029220a4026804b05920b4c4d380611b8e37a4007885d1af6135c058403580e2023c052803509720414159825902b50416038808f014a00d425c8e6f1b2639e407b8259020a0134121824100c20c9c13280c302c60a841ef410581ee000c0e582a1143500d67358d9b1d0e3a2c159802f096635c41fa81051bbe01840998337006a36f2052c071011e056425c8259014a0534159815b84860c4417182a70df61f344498d22829b096425c8d9302b605ac030804d020a06a415583eb029905ae12c8bb70185056e05d81e51ad1029612c84b91cf2367c15980a5020a01845db8c0282b339ac6cd8e8b056612cc33c81051bbe018412c814910522edc121833705923a441888dbd10ba0b8c5cd84d70daa10b20a4c25902660aac0f08201162e0902099c25913460f6a038c07102922dbc1ce882905920b4c6f484ff0cbe30dc4a886f680e305241598b6f04b2090c56f8241062209941538ef50f9a1f14164877b0fda1e44038813309721bec0b783b480e301c46ef414f840221840f04149844239f4047818f04b239bc6c98e6b09720524030804d166a04143f782ab12de053617b81e68293063c73789a7012e003c6b480c30175023e00b825916c6023c66b8ce5058103b61258d92814b0acc25c8295063e06ec0d380bb0eea0fa405280ec828b2c741c88b4703c5050e1468278827f0aa437080608173151403040b5816a068456480b8820b041415141359ae61cdc74a4037806e007a099c4b90cd9044e0898bae8263048c210412d8cbe13fc05c41238b8614942b084188233005c2e4411382b61332014c20b005104163bc8ef081e73c3c0f38201055603ca080c48100c103f663685d50bc2173467d8d2280b70dd40b3815f0e3e016a060c37901820902079c2d5055a3ad476b80f281f3325c0d740f7805e35a2011c445004503ce0f7814d054d038e026859481a7081c17640cf992e36da064c269052e3c2475c835080af3a5c6bd8da304d6015a060c245049e0c840a540b581b209f204cc3a70305023e00b83d880e7002c7104011839e0042005c787001501c606d810480ab06fc02a406b8636323a034c16b05460acc213405d802a10e43d8825f078a03d4318858906860f32011c04b11fe02d417840198fde1fec4fb400b80160074008c0231b6e004401180d2802317d43ed801900ba008c6db80230022018403b82971dae077c6e440118022008c00c800b1b8601a432c8071155e1c9c1b5870714b601aa038c069089600841888323063a129410f8dc507d20ecc3f787cf0fa60b246c1406980d217c455782c91b8e0ac425786cb024501a66e38dc505620a2451f4011802236f4011c08f00e601a40058019078e008c6d6807101862bb2038c31900e1023e03480111cd501ce039801900bb31ac02e407380d2002c008801900c2013c1e38dad1cd601c455782c9009e0b543c0812d013101c63e183e91cf501765df85f500b901a62fa8019001601c4027806880e3208c5cf406980c22efc635805d85ba07f420681fe8047013c64b8acb00c100460118db700460064005805d01fa03cc1d383c71b5a3c8c0398c9700d200440c5405d804604fc1d3801f1d86030a011c05d0045004600883a7011d008e01183a701ee01c2011c019004603cc07e80738872012612f8bfb0c59008e0058019019e008c6cf804b10460abc3e685f50225008e4d9804b016e361c22289af1419006600c8db7004601cc024800b00320f1c6b48e6b07d6344c0ce86091e6612945bf80c304f501ce0248019001635a403981191cd501ce0058e6b07d601cc06183c70042344c252860880e70f1c68988ff0fe23b3c07c405d8bea0f5a024c0230092006404b805c80930064011800b0092017673f80c1192e01ca024ce79078e2edc39e8adb177e31ac6b48d13048e09c464b814b0ff2052473d8ab71bb5006600c80490cb6008c06e805d001635340648dbd07d6025c03b83328193002c32d80dd16b6131426b820d0301012606480e300ba002c03b8d4d1b8601246de40e381920174011800b176e35346e18dbd048e0fac06ac2af1671034e03b84128193038c00c40778c3e372202ec019004601746358bbf0bea195c16e81ff04e2052c36081310d4d01760058023044e012c02e80c9176e091c22287f915b6368202ecadb1a85006602e80190046371c04b81711b9101be25282470e01017602e840f0096002c22280190046025c0378077030e09ec18887b101a501de30f8e91029e12e4304406f8032008c04b82b1026601da02ec0190046025c7558d7b0016008c06e861f04d2007c75c804b033a368c0dc8e8e8033002c011805d03d2370c6e38d4d020236f41d3806f1b52036400c85f10286187c038cec31b9101be0f481011b7a0e9c1588c39187a13847618dc90c3e214c0c3817d027210b47728353062a0b342218441094e12ac0ec81d704fe0e3a02ec05d0016))) (q (q (ReplayFast.packedGroup 6 0xbca03bc935122a074448e407185fe0bf4040406986d60db405440638bce086c005405f800e09a202ecee500af001c14a4047800e09ea01cc00703d500c600380e2805b001c19a401f800e099a00bc00706b9005600f8007802e00b40188e1f044209646c78007009a023c0304007805a00c400b8e1f1ca2005c12c82f9176e01840038e57021600e4731400784b2005c00380151bb20b2c3ba82d50eb226d2018c00b04b20d6c120824304e20b14046834510b2085c6c8402d802e0042014c3650285005e0078027007600546148a1f0076030a00ac031002e02d4018801700520be40168061002a08840588e631ca200e625c822100d2363a00bc00b0072002c12c89e7005a005c00a800700c2028c02b861f1d2201dc1bb80031d72067474c818f0bee2e34601403984b20e74016835b0482090c13980eb05b6018c10e4031800e003c0168061004e00ec10380311dca064406140318f5e0b2c0f785b500ad00a600a8e56802f0884005401596de002c05a80150052003c01d805e802b00540168ad4802b005c0078015087200a4074805e802f0be40058017083e00a400a842f000e006c78781bd073a2d8c0c9834b0786085c21082e1183d00a6014803105f2002c53581b7007206f412c8b630ce231b2018c02d002a00a456a843900ae003c0388b8e805300d41d38011005200c45a78e1e8063046c0054029802200541db83b9004200a400584d516c6076c0234029814a387a00ac029078a0054416802d0062030456a82f901d22e3a02bc04d014500c6014882d001500a60148689012100a600780a1001e00b40148b8f15aa015c2648071005a2b5402680310145015e05f80708053003c01680070036063c2628b8f00ba00a4061810100ee05a402b40e98146013403840bf801e0174026802d1b4a367c6c58da3017202fa038c1f7000d018e1828070808f335c0f3841f168e0b043858062805b03a412980f3000e00b4103824714261e9475a81ef04ca006c12f804700762e8403b402d805a009a079c02d012103a61208265176e00b40058027000e0be40bd80c28147187c6d2402d805a028c12c897e8147003c12c808f976e0be2016c02d05fa0c24047821907220e043b7408f81b21cfa023c78f11520c92016c0d904b22edc0f082b905f60c1439f82590146023a003c02d000e011c17c40e58fda10945788e6b087203b2016c00b04b200b407240a386b609641208243058a023442c821903c20ae407e408d84b2018e62c8d22808f003c023403d807a009a023c0070186187c005800705f2009c0238a1f1851011e0798027000e002c17c807701ca00bc07d844504d605cc046832f0f8626fc75483e3040202f40748063008e3a42046c2ef009e1ec412f841d001a01fc030815502a622bc046890080c70abc00380e5005e03ec222826b065e0a1416a83011d520c443b380bd0f62028c6018da500c62d22079c00b000e0be45c780c301e6187c7548a0d000e34a469680e5055e287c0d781051d2203fc05e8c02820b05fc5b68da5069e294a07fc8190ef6267c2588891053903ce005800705f2030c5c7820901e6099453840fb8c3e3a62079c007171e030c120824703f20912072c33b000f030407280c1134e001c76140eb863a0cf2072c00f01ab07946b040c18142024205ac0111c3d02ce16f821c814f003c00e40a18076009a04ec209040e35d204bc00f1c7600ec74f40918022009a037c38b0526219a008c06f0f0e0042037ce51007b00f40488675092a01ba048c03d005e19d40c78b73039e0ea4048810f0625024633a806f839e092417c832c807b073c04e865d1cba01bc4ae898f1cc200f472f80911cc60b0c25982af0cba1b343378a0d103621b43bd8aa314be19b4077853709ba136437d81570de2116c220864d16ce34ec59940919cbe0abc0108147094a363c04883270cde041c533403d812e2d84050803d00c101be6608cbd0d9a395c03780bd1cbe029c157866f141a206c3bd829d091603bc09e81ae80df395c73083e900de397c05380d50766091c3f787eb176e1df43e78f0909260182037ce6107d2025c03089fb1b660abc0378e630972050438087c50ced01be383802100de317204ec2f908250246086806080a3197c5bd403d9cc604446c740378686281a01ac03b0057003c0134029986e13fc02880eb086a06845c4400f801e19d401a402386d61e22007c221001e00a401a400f80463a545b78e8704b200ac74984b1134e0904007826502c635ca015c03700462dbc6ce839d04b200d432d802b009a012c4d38adf00c236fc0078de1016a30da015c023006e2dbc7438e95007a35cc09a82cb02660fcc105875701ca00aa01ec259001e03ca01bce6f00472dbc01a80b1006e03ec5b78035004600a64d380070ea9008e12c803503d2008c0a48101134e090443f826f001e0e2411c81968047096401a89a704860904007831104ca20a40a48adf0592008c04e833b18522ed423d803d0f6a02cc048843f005207746c2402384b2090413289a7001e31ac1ce8da11bce35e401186571b8a030462e81a110ba0ae4360870d025a21ac33f409d855202543e7814e806f2dbc01b80b1006900de5b780fb006e027403083371b7a00d412c839d105231ac56f82c90182377c39f82b900e100de5b7803681f72dbc01a80b116de) (ReplayFast.packedGroup 6 0x13140c7806701ba014403a85550066127c08c853709ae13ac013815d017a27a4217869100220efc081867f07c60d7c37d82ab048e02241e7809d03a61e943d38eb5110607bc13282450622005a033c0bd00361b3432d84c513d2019c5ad8ac7073a2b0403489c70d022b0c31540698e1e1052033c01b0d9a06b432d84c509ee1a4433d870d0ac205742178ae68037006c03381190015019e00d84c5031e00140c58ae900ce002c23b8a6b015e1082033c4c5031603745b085cb0245006e001800f0142063c00d8e77031e006c2628067018a025a033c18f001e38fc53a8c371bc5006e015801b098a019c6be89f51d5229d473f4067898a30dc6f5401b8056031400d800f0cb61314033806909ae01aa034c65b098a063c0c68b5b08322b1c06e857f08ee04c2033c2070036131461b82af146a0b4c6f9806907da1fec42887bf00ce18f4596406b9ade3a141068e3080d3003c0348d5f14ea3552034c7490f5a003c57582d315fe375a032c2ab00260a9a003c007075d0006003800080c7001c070405b800e0192027c0070159012e0038412808b001c0dd4043800e04e201bc00702a100d6003817c8053001c4b84023800e10b200bc0070dc5000e00180170169000e00180b4803f001c0e6400396de395c00f80031cc5007e00f80231cbd007e2418029003e3972014c007041d007e72f8d3d003d008e0c78e5d1a7a00a2010c0070191000e5b78e5704b20214001819b1cb9005e00b8bc50169004e00382a48007000c00f8e5e800700440038d611c3e000c0148e651cc6196c19c82a901ba1f3c7288061027e035c0098d8e803f007c6b040039c3e000c0148e62800701040018e5f000e19643318d61006e0ce2001c003004600d403083ad1ac201e424184b1100237640d0802100f621ac564858902c1010600382a8806f037403080350fde398c1f5822b076500d63708b688053001c05d8d60802f398400b8014804736cc0258b69000e008c70f400d801a3c5200fc007060d005e00b8e5f003e035200bc0071b1e01340308b6f1cae0eac06e8c8d1ac2063c72e8017033e263453f865b094a135c212849d1a6e1cc4691401f803e2dbc72b401f800e047a006c221001a018c1d4801e80472754728401f8022007470e400d803e008c01a80c70bd2179c0068041006e0b7c093804f00521b9c3514041818e3b543a080a8807f001c2ca402983561f9c055401f803e097c609401f804600340148041007e007c0218b28803f00a412082470556007c013404385be049c0278a96807f00a41208041004600340218045007e141427981b300b6049c12d814a80b7018c00483a70752261408a82df046500fe00485e90bce016c01f81170b8616cc04f405b800e00d41d5816d0bce018401385e9024e04a4163814b1e8a027c353834d06821f7416480690e9d01160218247008200d401183ab00c600241d385e90752179c0068045029608cc1a6834102be26f40b2855b0b9611644c28109032a1a9a022c3a7004617a41d485e7001a0b7c093804f0d4e13cc4c28201000e075401340438082008c1d385e90752179c006825b02960b7c093804f0d4e13cc038898480830e44131804101960e441c58029001a010c035822d00b60112021c5e9001a010c35f82bc80d700340658083004600241d383a907a60114100806f0852068c282811d0592001c0c4404181960e2c01a800d00820a4c14d82570105010600680290196011401180410252094402dc3a707520a7c041865307a500a601a8023074e0ea400680290716032c145828d05220104022808300fe04a41e9858d046e2f0a014c05b04ca00d401383ab029601ac12d8c8f00c205b4188833f00fa020401480768103001c01a83ab15ba061c1958dc680fb0eac0a5825b001a323c1a18087067e0d141d385e900fa1a0435f84cc80fb052c6478345067e19f2038c39107560e9c2f48303070a19f42c3886a80b7008c2f385e9001a013c16f86a709e600d4004812701660984132807d00b616042be807080fb008c0938265001a01f4014804080fb008c0938265001217a400680cd02ba05e40b2823d010e16142c58071938e0b0c18780298402001c04a402380c6008c1c083910052024a034c07d0d2d013e1d383a906160c3436386c5130900a61d585e90752179c01480710d4e09842848a7b15e900a6185830d0101008e013802900460eac03185e90752179c01d804f018e3b5405481a505d232d4327404f8046023401d802900460eac2f483a90bce00340da804f00d208540a5405b875617a42f3805a80d30eac00485e90bce05dc0af81610682021c2bf805b8ab620dc2d086aa809f0eac2f483a90bce06d401d802900460024190805a8053008c02780350051013e1d585e90752179c0638a81015201a43e5864e8053008c0308007009e17a42f383a9075605b4046824519760ca41b486a30d56149c28485a90052165465440299242256432289488047018c0068037006a023c035802304861074014812a80470eac00485e90752179c145823d02960dac1b78371004500de006837904b600dc121408f84ca097c030804f048621fc19f808e809f0eac1d3804f18e604dc6db408f877a009c03083ab02da023c5988076811f001c1d583a715da3012011c0230d56059c2938bf2811b091465d824106c6)) (q (ReplayFast.packedGroup 5 0x39f4735801d040e00446b4401f8096003600680a7000500360c780099cde000c007804b1c7100160108005005600240258e6a8013000c01d84b1009639bc2d78e7f19b2337473d8047002a007c01c8029004601441f383e51ad22b5c05c85390a7e0f246ed87470e4200240068f511f8639f407c80cf0d66066435e875503422412002c02b003639bc010802d003639e432f80048013011c79987bf07c601043d682b709720064022806d048e1ab410082410c3a09940044005800a02f473d4005800a000a016c01b1cd5001660c8004805700840178003009600e46b440218056000a00dc0750007005404882210006006c3c381008037000c12c89e7044225fc12180cf04320c44032401980ba1aa2002c0050031004e00280e6802300145b6400d800a0032004c64b00b5001600289a700d6004401e80088023006c004400b80b205d2004c01300f239ac00480050bae00cc737400980220024005802f1ce5002e008801300f200c473640098022004c03c8e6d0012001401080110026002c72a8c571c5e00b40048d6d024225cc33a8e8280170044009807900120014005841f1cda00d4010c0211ce500d6009807900220014005841f006a39b2008c067000a269c0058010806b004c24180528067002402780128063013c004402d840e1ada009c033001e009c018802d0026063c05e8e6f005a00cc00980dd001239ec1048a0f07d203943ae80ed198e012412f87bd1ad100b6019801b805a0022009c01b073a004c716401b8012015c16980350035015e1ce807300d6012c72940538016002407880df09aa086403740318096004c0e780310016393c05e80071cd900c606e81cf00a6002c001806100e200c46c94053831e39ba00eca2f00ad004e0258e78801300cc0078027009601dc06d80091cf100460088e188013006c0088013001e0024715803901ed004e004802f001e01dc00280130bae036403080270076019c6bc801d1d51004e03b80090026036c007802701b200bc03080690072014a034c02f00f2003c013803b1ae23a4400ec20706cd004e035807900220e7470d400980120044009839d00390026009800f003a012c03d801300ee01f401d8ad701b200dc01880690012001c228407d80ee036c068407b80ee0364030401380d601dc06c80131bfe380c007804b1bed004e035839d1c72000c737803b055e004c74c407780ee01ac6ec40779bb601d6007804b004d004e00980d680e3270c034406f846209541bf4035855e00d2035c39d001501a609284390f62097c6e780f480cf001c015406580ca0782028c4e1004500ce008801b873a009a00bc01b0cb6) (q (ReplayFast.packedGroup 3 0x6c015800900060e9c010803b0022382c003800b1c0e1d547044011800200ac00180210076005c008807100250046001801b0042005c008808b0056002402f8041002a3ae43ac87ad1ad233746ed82071426010c028812f004a117c22184ad0952015200bc01b0056002400b8dad0086376a00bc0b70036000c010803b1ad239fc0698db68027068400b809b11f2004a005c03f00821eb402388190ef60adc00c806d006e12cc52f82050a72011407784d90d723ce400540178002004403883610b9a17142ad8098801b0eb400240018002005c0024001801a012c006801d1cfa000400c81ed00c50076001800d003e) (ReplayFast.packedGroup 0 0xc0078027009600347358015000201340388d9280030014000801b1cf2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32102 : (runProg 6 (evenMask 217) (s32102,get4 s32102 0) p32102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h37 h50 h51 h55 h57 h67 h69 h74 h85 h89 h101 h114 h117 h118 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s32102 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3658,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z989,Z5063,Z989,Z989⟩,⟨Z1848,Z6048,Z1848,Z1848⟩,⟨Z2648,(R (R Z7415 u37 37) u101 101),Z2648,Z2648⟩⟩,⟨⟨(R Z295 u69 69),Z3868,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1215 32),Z5240,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),(R (R Z6319 u37 37) u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2997 u114 114),(R Z7712 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4224,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5508,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2232 123),(R (R Z6570 u37 37) u101 101),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3181⟩,⟨⟨Z721,Z4816,Z721,Z721⟩,⟨(R u96 Z1644 96),Z5752,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z6871,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3424⟩⟩,⟨⟨⟨Z160,Z3719,Z160,Z160⟩,⟨Z1022,Z5100,Z1022,Z1022⟩,⟨Z1869,Z6106,Z1869,Z1869⟩,⟨(R u118 Z2774 118),Z7494,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z322 u3 3),Z3977,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1255,Z5269,Z1255,Z1255⟩,⟨Z2134,(R (R Z6371 u37 37) u101 101),Z2134,Z2134⟩,⟨(R u123 Z3046 123),(R (R Z7797 u37 37) u101 101),(R u123 Z3046 123),(R u123 Z3046 123)⟩⟩,⟨⟨(R u10 Z567 10),Z4404,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u85 Z1506 85),Z5583,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2266,(R (R Z6607 u37 37) u101 101),Z2266,Z2266⟩,(R Z3261 u119 119)⟩,⟨⟨Z761,Z4910,Z761,Z761⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5837,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2428 112),(R (R Z7010 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3462⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3765,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5141,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1983 55),Z6142,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u55 Z2802 55),(R (R Z7539 u37 37) u101 101),(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z377,Z4055,Z377,Z377⟩,⟨(R (R Z1356 u74 74) u89 89),Z5337,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2167,(R (R Z6419 u37 37) u101 101),Z2167,Z2167⟩,(R u123 Z3082 123)⟩,⟨⟨Z632,Z4579,Z632,Z632⟩,⟨(R u96 Z1547 96),Z5658,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2308,Z6708,Z2308,Z2308⟩,Z3324⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4946,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1761 u114 114),(R (R Z5923 u37 37) u101 101),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2472 112),Z7138,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3528⟩⟩,⟨⟨⟨Z262,Z3830,Z262,Z262⟩,⟨(R u118 Z1140 118),Z5192,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2039 48),(R (R Z6264 u37 37) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2936 113),(R (R Z7606 u37 37) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u10 Z471 10),Z4119,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1403,Z5375,Z1403,Z1403⟩,⟨Z2204,(R Z6508 u89 89),Z2204,Z2204⟩,Z3125⟩,⟨⟨(R Z666 u69 69),Z4720,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1582 32),Z5714,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2345 u101 101),(R (R Z6810 u37 37) u101 101),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3370⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5007,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1817 u67 67),Z5996,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u49 Z2501 49),(R (R Z7362 u37 37) u101 101),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,Z5067,Z993,Z993⟩,⟨Z1853,Z6064,Z1853,Z1853⟩,⟨Z2661,(R Z7441 u89 89),Z2661,Z2661⟩⟩,⟨⟨Z299,Z3875,Z299,Z299⟩,⟨(R u32 Z1221 32),Z5250,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6328,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u123 Z3029 123),Z7734,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z544,Z4259,Z544,Z544⟩,⟨(R u96 Z1456 96),Z5520,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2237,Z6576,Z2237,Z2237⟩,Z3190⟩,⟨⟨Z736,Z4848,Z736,Z736⟩,⟨(R u96 Z1648 96),Z5784,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),(R (R Z6938 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3432⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3735,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1030,Z5116,Z1030,Z1030⟩,⟨(R Z1946 u37 37),Z6116,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7513 u89 89),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4009,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5287,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u10 Z2140 10),Z6380,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R u123 Z3050 123),(R (R Z7807 u37 37) u101 101),(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨Z600,Z4423,Z600,Z600⟩,⟨(R Z1515 u89 89),Z5601,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z6625 u37 37) u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z767,Z4921,Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5862,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2432 112),(R (R Z7060 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3493⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3774,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1116 u21 21),Z5146,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1999 u37 37),Z6160,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u55 (R Z2812 u51 51) 55),Z7549,(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩⟩,⟨⟨Z385,Z4068,Z385,Z385⟩,⟨Z1360,Z5353,Z1360,Z1360⟩,⟨Z2179,Z6426,Z2179,Z2179⟩,Z3093⟩,⟨⟨(R Z639 u9 9),Z4632,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1557 96),Z5671,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2317 u37 37),(R Z6737 u89 89),(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4971,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z5956,Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R (R Z7151 u37 37) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3557⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3847,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u55 Z1166 55),Z5200,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u48 Z2047 48),Z6284,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,(R Z7688 u89 89),Z2962,Z2962⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4139,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R Z1407 u89 89),Z5391,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2217,Z6534,Z2217,Z2217⟩,Z3135⟩,⟨⟨Z671,Z4745,Z671,Z671⟩,⟨(R u96 Z1602 96),Z5730,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3385⟩,⟨⟨Z936,Z5016,Z936,Z936⟩,⟨Z1821,Z6002,Z1821,Z1821⟩,⟨(R u113 Z2518 113),(R (R Z7374 u37 37) u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3697,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z5071,Z1005,Z1005⟩,⟨Z1858,Z6074,Z1858,Z1858⟩,⟨Z2673,(R (R Z7461 u37 37) u101 101),Z2673,Z2673⟩⟩,⟨⟨Z304,Z3879,Z304,Z304⟩,⟨(R u96 Z1236 96),Z5260,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2112,Z6350,Z2112,Z2112⟩,⟨(R u123 Z3033 123),(R (R Z7747 u37 37) u101 101),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z551,Z4283,Z551,Z551⟩,⟨Z1466,Z5547,Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z6592,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3207⟩,⟨⟨Z740,Z4862,Z740,Z740⟩,⟨(R u96 Z1652 96),Z5816,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R Z6983 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3437⟩⟩,⟨⟨⟨Z180,Z3756,Z180,Z180⟩,⟨Z1036,Z5126,Z1036,Z1036⟩,⟨Z1963,Z6130,Z1963,Z1963⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7521 u89 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4021,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1316,Z5304,Z1316,Z1316⟩,⟨(R u10 Z2145 10),Z6400,(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3067⟩,⟨⟨Z616,Z4444,Z616,Z616⟩,⟨(R u32 Z1523 32),Z5615,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z6630,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z773,Z4927,Z773,Z773⟩,⟨(R (R Z1735 u2 2) u50 50),Z5867,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2436 112),(R (R Z7087 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z3800,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨(R u85 Z1124 85),Z5167,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2025 u101 101),Z6240,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u118 Z2878 118),(R (R (R Z7580 u37 37) u89 89) u101 101),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z401,Z4087,Z401,Z401⟩,⟨Z1372,Z5362,Z1372,Z1372⟩,⟨(R Z2186 u74 74),(R Z6494 u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3108⟩,⟨⟨Z645,Z4685,Z645,Z645⟩,⟨(R u96 Z1561 96),Z5697,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2331,Z6742,Z2331,Z2331⟩,Z3337⟩,⟨⟨Z894,Z4983,Z894,Z894⟩,⟨(R (R Z1791 u3 3) u51 51),Z5968,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),(R (R Z7299 u37 37) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3572⟩⟩,⟨⟨⟨Z286,Z3858,Z286,Z286⟩,⟨(R u85 Z1185 85),Z5217,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2061 112),Z6298,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2979,(R Z7698 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,⟨(R u32 Z1425 32),Z5411,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2224,(R (R Z6539 u37 37) u101 101),Z2224,Z2224⟩,(R Z3152 u117 117)⟩,⟨⟨Z680,Z4758,Z680,Z680⟩,⟨(R u96 Z1607 96),Z5744,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),(R (R Z6840 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3397⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5042,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1833,Z6018,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z7385,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3704,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1017,Z5078,Z1017,Z1017⟩,⟨Z1865,Z6090,Z1865,Z1865⟩,⟨(R Z2677 u114 114),(R Z7490 u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z314,Z3886,Z314,Z314⟩,⟨(R u96 Z1244 96),Z5264,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2122,Z6362,Z2122,Z2122⟩,⟨(R u123 Z3042 123),(R (R Z7775 u37 37) u101 101),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R Z562 u67 67),Z4303,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1490 u21 21),Z5563,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2255 48),(R (R Z6603 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3234 u59 59)⟩,⟨⟨Z746,Z4900,Z746,Z746⟩,⟨(R u96 Z1656 96),Z5827,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),(R Z6989 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3452⟩⟩,⟨⟨⟨Z184,Z3761,Z184,Z184⟩,⟨Z1040,Z5137,Z1040,Z1040⟩,⟨(R u118 Z1969 118),(R (R Z6137 u37 37) u101 101),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u55 Z2795 55),(R (R Z7531 u37 37) u101 101),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z359,Z4035,Z359,Z359⟩,⟨Z1348,Z5312,Z1348,Z1348⟩,⟨(R u10 Z2156 10),Z6414,(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R Z3077 u59 59)⟩,⟨⟨Z621,Z4467,Z621,Z621⟩,⟨(R u32 Z1533 32),Z5638,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2301,Z6650,Z2301,Z2301⟩,Z3319⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4932,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1751,Z5871,Z1751,Z1751⟩,⟨(R u48 Z2461 48),(R Z7121 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3510⟩⟩,⟨⟨⟨Z255,Z3826,Z255,Z255⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5184,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R (R Z2029 u101 101) u119 119),(R Z6252 u89 89),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R u113 Z2924 113),Z7590,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4103,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1385 u59 59),Z5370,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2191,(R (R (R Z6501 u37 37) u89 89) u101 101),Z2191,Z2191⟩,Z3115⟩,⟨⟨Z656,Z4708,Z656,Z656⟩,⟨(R u32 Z1578 32),Z5706,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,(R (R Z6798 u37 37) u101 101),Z2340,Z2340⟩,Z3352⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4992,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1808,(R Z5986 u89 89),Z1808,Z1808⟩,⟨(R u112 Z2484 112),(R (R Z7324 u37 37) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3614⟩⟩,⟨⟨⟨Z291,Z3862,Z291,Z291⟩,⟨(R Z1199 u119 119),Z5229,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2070 112),Z6310,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,(R (R (R Z7705 u37 37) u89 89) u101 101),Z2991,Z2991⟩⟩,⟨⟨Z531,Z4172,Z531,Z531⟩,⟨(R u32 Z1432 32),Z5417,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,Z6558,Z2228,Z2228⟩,(R Z3157 u117 117)⟩,⟨⟨Z706,Z4776,Z706,Z706⟩,⟨(R u32 Z1629 32),Z5748,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),(R (R Z6857 u37 37) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3417⟩,⟨⟨Z980,Z5058,Z980,Z980⟩,⟨Z1844,Z6038,Z1844,Z1844⟩,⟨Z2628,(R (R Z7403 u37 37) u101 101),Z2628,Z2628⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3660,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z990,Z5064,Z990,Z990⟩,⟨Z1850,Z6050,Z1850,Z1850⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7435 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z296 u69 69),Z3869,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1216 32),Z5241,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,(R (R Z6320 u37 37) u101 101),Z2083,Z2083⟩,⟨(R Z2998 u114 114),(R Z7720 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z539,Z4236,Z539,Z539⟩,⟨(R u96 Z1450 96),Z5511,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2233,(R (R Z6571 u37 37) u101 101),Z2233,Z2233⟩,(R Z3182 u54 54)⟩,⟨⟨(R Z723 u74 74),Z4818,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1645 96),Z5764,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),(R Z6890 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3427⟩⟩,⟨⟨⟨Z161,Z3726,Z161,Z161⟩,⟨Z1023,Z5104,Z1023,Z1023⟩,⟨Z1870,Z6108,Z1870,Z1870⟩,⟨(R u118 Z2775 118),Z7495,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3979,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1275 u9 9),Z5272,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2135,(R (R Z6372 u37 37) u101 101),Z2135,Z2135⟩,⟨(R u123 Z3047 123),(R (R Z7800 u37 37) u101 101),(R u123 Z3047 123),(R u123 Z3047 123)⟩⟩,⟨⟨(R u10 Z580 10),Z4408,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u85 Z1507 85),Z5586,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2269 112),(R (R Z6608 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3264⟩,⟨⟨Z763,Z4911,Z763,Z763⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5849,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2429 112),(R (R Z7013 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3488⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3767,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5143,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1994 55),Z6146,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2803 55),(R (R Z7540 u37 37) u101 101),(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨Z378,Z4059,Z378,Z378⟩,⟨(R (R Z1357 u74 74) u89 89),Z5342,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2168,(R (R Z6420 u37 37) u101 101),Z2168,Z2168⟩,(R u123 Z3086 123)⟩,⟨⟨Z633,Z4589,Z633,Z633⟩,⟨(R u96 Z1548 96),Z5659,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,(R (R Z6723 u37 37) u101 101),Z2311,Z2311⟩,Z3325⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4956,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1762 u114 114),Z5943,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2473 112),(R (R Z7145 u37 37) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3531⟩⟩,⟨⟨⟨Z263,Z3831,Z263,Z263⟩,⟨(R u118 Z1141 118),Z5196,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2041 48),Z6266,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,(R (R Z7609 u37 37) u101 101),Z2946,Z2946⟩⟩,⟨⟨(R u10 Z472 10),Z4123,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u123 Z1404 123),Z5377,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2210 u59 59),(R Z6512 u89 89),(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R Z3130 u57 57)⟩,⟨⟨(R Z668 u69 69),Z4732,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1599 96),Z5720,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2346 u101 101),Z6811,(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3373⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5012,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1818,(R (R Z5997 u37 37) u101 101),Z1818,Z1818⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7369,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3677,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z999,Z5068,Z999,Z999⟩,⟨Z1854,Z6066,Z1854,Z1854⟩,⟨Z2664,(R Z7443 u89 89),Z2664,Z2664⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R u96 Z1229 96),Z5253,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6338,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u123 Z3030 123),(R (R Z7741 u37 37) u101 101),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z545,Z4263,Z545,Z545⟩,⟨(R u96 Z1457 96),Z5524,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z6578,Z2242,Z2242⟩,(R u118 Z3193 118)⟩,⟨⟨Z737,Z4854,Z737,Z737⟩,⟨(R u96 Z1649 96),Z5785,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),(R (R Z6951 u37 37) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3737,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1031,Z5117,Z1031,Z1031⟩,⟨(R (R Z1948 u37 37) u54 54),Z6118,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R (R Z7514 u37 37) u89 89) u101 101),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4011,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1307,Z5293,Z1307,Z1307⟩,⟨Z2142,Z6390,Z2142,Z2142⟩,⟨(R u123 Z3051 123),(R (R Z7816 u37 37) u101 101),(R u123 Z3051 123),(R u123 Z3051 123)⟩⟩,⟨⟨(R Z612 u74 74),Z4431,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1520 32),Z5603,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R (R Z6626 u37 37) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z768,Z4923,Z768,Z768⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5864,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2433 112),Z7062,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5147,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2010,Z6168,Z2010,Z2010⟩,⟨Z2840,Z7551,Z2840,Z2840⟩⟩,⟨⟨Z391,Z4071,Z391,Z391⟩,⟨Z1362,Z5357,Z1362,Z1362⟩,⟨Z2183,Z6428,Z2183,Z2183⟩,Z3104⟩,⟨⟨(R Z640 u9 9),Z4639,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1558 96),Z5681,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2319 u37 37),Z6739,(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3331⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4973,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1786 u51 51),Z5958,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2477 112),Z7152,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3559⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3848,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u55 Z1167 55),Z5202,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2048 48),Z6290,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7689 u37 37) u89 89) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4147,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1418 32),Z5393,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u123 Z2218 123),Z6536,(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3138⟩,⟨⟨(R u10 Z676 10),Z4746,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1603 96),Z5731,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),(R Z6832 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3392⟩,⟨⟨Z941,Z5030,Z941,Z941⟩,⟨Z1822,Z6004,Z1822,Z1822⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R Z7376 u37 37) u101 101),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3699,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1014,Z5072,Z1014,Z1014⟩,⟨Z1859,Z6076,Z1859,Z1859⟩,⟨Z2674,(R (R Z7462 u37 37) u101 101),Z2674,Z2674⟩⟩,⟨⟨Z308,Z3880,Z308,Z308⟩,⟨(R u96 Z1238 96),Z5261,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2113,Z6352,Z2113,Z2113⟩,⟨(R u123 Z3034 123),(R (R Z7769 u37 37) u101 101),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z557,Z4291,Z557,Z557⟩,⟨Z1472,Z5548,Z1472,Z1472⟩,⟨(R u48 Z2249 48),Z6600,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3211⟩,⟨⟨Z741,Z4863,Z741,Z741⟩,⟨(R u96 Z1653 96),Z5824,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3445⟩⟩,⟨⟨⟨Z181,Z3758,Z181,Z181⟩,⟨Z1037,Z5127,Z1037,Z1037⟩,⟨(R u118 Z1966 118),Z6132,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u55 Z2789 55),(R (R Z7523 u37 37) u101 101),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z353,Z4023,Z353,Z353⟩,⟨(R u10 Z1317 10),Z5305,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u10 Z2146 10),(R Z6406 u89 89),(R u10 Z2146 10),(R u10 Z2146 10)⟩,(R Z3073 u59 59)⟩,⟨⟨(R Z617 u74 74),Z4447,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1530 32),Z5628,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z6632,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z774,Z4929,Z774,Z774⟩,⟨(R (R Z1736 u2 2) u50 50),Z5868,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2437 112),(R (R Z7099 u37 37) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3503⟩⟩,⟨⟨⟨Z247,Z3820,Z247,Z247⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5173,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6242,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u118 Z2879 118),(R Z7581 u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z403,Z4091,Z403,Z403⟩,⟨Z1374,Z5363,Z1374,Z1374⟩,⟨(R Z2187 u74 74),(R Z6496 u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3109⟩,⟨⟨Z647,Z4689,Z647,Z647⟩,⟨(R u32 Z1573 32),Z5702,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,(R (R Z6771 u37 37) u101 101),Z2333,Z2333⟩,Z3339⟩,⟨⟨(R Z905 u50 50),Z4984,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨(R u112 Z2481 112),(R (R Z7312 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3579⟩⟩,⟨⟨⟨Z288,Z3859,Z288,Z288⟩,⟨(R u85 Z1186 85),Z5223,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2064 112),Z6300,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2984,(R Z7699 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z518,Z4159,Z518,Z518⟩,⟨(R u32 Z1426 32),Z5413,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 Z2225 123),Z6542,(R u123 Z2225 123),(R u123 Z2225 123)⟩,(R Z3153 u117 117)⟩,⟨⟨(R u10 Z690 10),Z4763,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u96 Z1608 96),Z5745,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),(R (R Z6848 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3399⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5053,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1834,Z6020,Z1834,Z1834⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7387,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨Z141,Z3706,Z141,Z141⟩,⟨Z1018,Z5083,Z1018,Z1018⟩,⟨Z1866,Z6092,Z1866,Z1866⟩,⟨(R Z2678 u114 114),Z7491,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z315,Z3894,Z315,Z315⟩,⟨(R u96 Z1245 96),Z5265,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2130,Z6364,Z2130,Z2130⟩,⟨(R u123 Z3043 123),Z7776,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R Z563 u67 67),Z4311,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u85 Z1500 85),Z5564,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2259 48),(R (R Z6604 u37 37) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u123 Z3249 123)⟩,⟨⟨Z747,Z4903,Z747,Z747⟩,⟨(R u96 Z1657 96),Z5830,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),(R (R Z6993 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3454⟩⟩,⟨⟨⟨Z185,Z3762,Z185,Z185⟩,⟨Z1041,Z5138,Z1041,Z1041⟩,⟨(R u118 Z1970 118),(R (R Z6138 u37 37) u101 101),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u55 Z2796 55),Z7533,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z372,Z4039,Z372,Z372⟩,⟨Z1351,Z5330,Z1351,Z1351⟩,⟨Z2157,Z6416,Z2157,Z2157⟩,Z3078⟩,⟨⟨Z622,Z4512,Z622,Z622⟩,⟨(R u32 Z1534 32),Z5647,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,Z6652,Z2302,Z2302⟩,Z3320⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4939,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1753,Z5872,Z1753,Z1753⟩,⟨(R u48 Z2462 48),(R Z7122 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3512⟩⟩,⟨⟨⟨Z256,Z3827,Z256,Z256⟩,⟨(R u85 Z1129 85),Z5185,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2030,Z6254,Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z7594,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4107,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5371,Z1394,Z1394⟩,⟨Z2193,(R (R (R Z6502 u37 37) u89 89) u101 101),Z2193,Z2193⟩,Z3119⟩,⟨⟨Z660,Z4711,Z660,Z660⟩,⟨(R u32 Z1579 32),Z5707,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2342 u101 101),Z6799,(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3353⟩,⟨⟨Z920,Z4994,Z920,Z920⟩,⟨(R Z1813 u67 67),Z5990,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2485 112),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3615⟩⟩,⟨⟨⟨Z292,Z3863,Z292,Z292⟩,⟨(R u32 Z1203 32),Z5235,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),Z6316,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2993 u114 114),(R (R (R Z7706 u37 37) u89 89) u101 101),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4187,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5436,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2229 123),Z6560,(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3158⟩,⟨⟨(R Z718 u74 74),Z4779,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1633 32),Z5749,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),(R (R Z6860 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3418⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5060,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1845,Z6040,Z1845,Z1845⟩,⟨Z2645,Z7404,Z2645,Z2645⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,Z5065,Z991,Z991⟩,⟨Z1851,(R Z6058 u89 89),Z1851,Z1851⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7436 u37 37) u89 89) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z297 u69 69),Z3873,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1218 32),Z5242,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z6322,Z2084,Z2084⟩,⟨(R u123 Z3026 123),(R Z7722 u89 89),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z541,Z4244,Z541,Z541⟩,⟨(R u96 Z1451 96),Z5516,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u123 Z2234 123),(R (R Z6572 u37 37) u101 101),(R u123 Z2234 123),(R u123 Z2234 123)⟩,(R Z3184 u54 54)⟩,⟨⟨Z724,Z4828,Z724,Z724⟩,⟨(R u96 Z1646 96),Z5765,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),(R (R Z6893 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3428⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3730,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1024,Z5105,Z1024,Z1024⟩,⟨Z1924,Z6110,Z1924,Z1924⟩,⟨(R u118 Z2776 118),Z7498,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3987,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5280,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2136,Z6374,Z2136,Z2136⟩,⟨(R u123 Z3048 123),(R (R Z7802 u37 37) u101 101),(R u123 Z3048 123),(R u123 Z3048 123)⟩⟩,⟨⟨Z590,Z4412,Z590,Z590⟩,⟨Z1508,Z5592,Z1508,Z1508⟩,⟨(R u112 Z2273 112),(R (R Z6618 u37 37) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z764,Z4915,Z764,Z764⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5852,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2430 112),(R (R Z7015 u37 37) u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3489⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3771,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5144,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u55 Z1996 55),Z6148,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2807 55),(R (R Z7543 u37 37) u101 101),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z379,Z4063,Z379,Z379⟩,⟨(R (R Z1358 u74 74) u89 89),Z5345,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2170,Z6422,Z2170,Z2170⟩,(R u123 Z3087 123)⟩,⟨⟨Z634,Z4611,Z634,Z634⟩,⟨(R u96 Z1549 96),Z5668,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,Z6732,Z2314,Z2314⟩,Z3326⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4961,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1763 u114 114),Z5951,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2474 112),(R (R Z7146 u37 37) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3553⟩⟩,⟨⟨⟨Z267,Z3832,Z267,Z267⟩,⟨Z1148,Z5197,Z1148,Z1148⟩,⟨(R u48 Z2044 48),Z6270,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,(R (R Z7611 u37 37) u101 101),Z2958,Z2958⟩⟩,⟨⟨(R u10 Z475 10),Z4124,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u123 Z1405 123),Z5378,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R Z2212 u59 59),(R Z6524 u89 89),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R Z3131 u57 57)⟩,⟨⟨(R Z669 u69 69),Z4735,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1600 96),Z5726,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2347 u101 101),(R Z6829 u89 89),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3375⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5014,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1819,(R (R Z5998 u37 37) u101 101),Z1819,Z1819⟩,⟨(R u113 Z2512 113),(R (R Z7370 u37 37) u101 101),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,Z5069,Z1001,Z1001⟩,⟨Z1856,(R (R Z6070 u37 37) u101 101),Z1856,Z1856⟩,⟨Z2671,(R (R Z7445 u37 37) u101 101),Z2671,Z2671⟩⟩,⟨⟨Z302,Z3877,Z302,Z302⟩,⟨(R u96 Z1232 96),Z5258,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6340,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u123 Z3031 123),(R (R Z7742 u37 37) u101 101),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z548,Z4275,Z548,Z548⟩,⟨(R u96 Z1458 96),Z5537,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z6580,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u118 Z3201 118)⟩,⟨⟨Z738,Z4860,Z738,Z738⟩,⟨(R u96 Z1650 96),Z5787,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),Z6958,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3434⟩⟩,⟨⟨⟨Z178,Z3739,Z178,Z178⟩,⟨Z1034,Z5120,Z1034,Z1034⟩,⟨(R Z1950 u54 54),(R Z6126 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7515 u89 89),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4015,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1312,Z5298,Z1312,Z1312⟩,⟨(R u10 Z2143 10),Z6392,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3052,Z7820,Z3052,Z3052⟩⟩,⟨⟨(R Z613 u74 74),Z4435,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1521 32),Z5606,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R (R Z6627 u37 37) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z771,Z4924,Z771,Z771⟩,⟨Z1712,Z5865,Z1712,Z1712⟩,⟨(R u112 Z2434 112),(R Z7071 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3794,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1120 u21 21) u54 54),Z5152,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨Z2021,Z6236,Z2021,Z2021⟩,⟨(R u55 Z2846 55),Z7554,(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨Z392,Z4079,Z392,Z392⟩,⟨Z1363,Z5359,Z1363,Z1363⟩,⟨(R Z2184 u74 74),Z6440,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3105⟩,⟨⟨(R Z643 u9 9),Z4644,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1559 96),Z5692,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,(R (R Z6740 u37 37) u101 101),Z2327,Z2327⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4979,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5960,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2478 112),Z7155,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3560⟩⟩,⟨⟨⟨Z284,Z3849,Z284,Z284⟩,⟨(R u85 Z1175 85),Z5203,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2050 48),Z6292,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7691 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4148,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1419 32),Z5394,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,(R (R Z6537 u37 37) u101 101),Z2219,Z2219⟩,Z3141⟩,⟨⟨(R u10 Z677 10),Z4751,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u96 Z1604 96),Z5733,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),(R Z6833 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3394⟩,⟨⟨(R Z958 u51 51),Z5031,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1828,Z6006,Z1828,Z1828⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7380,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3701,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1015,Z5075,Z1015,Z1015⟩,⟨Z1860,Z6078,Z1860,Z1860⟩,⟨(R Z2675 u114 114),(R (R Z7465 u37 37) u101 101),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z309,Z3881,Z309,Z309⟩,⟨(R u96 Z1241 96),Z5262,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2116,(R Z6358 u89 89),Z2116,Z2116⟩,⟨(R u123 Z3035 123),(R (R Z7770 u37 37) u101 101),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z559 u67 67),Z4296,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1473,Z5560,Z1473,Z1473⟩,⟨(R u48 Z2253 48),(R (R Z6601 u37 37) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u55 Z3225 55)⟩,⟨⟨Z742,Z4865,Z742,Z742⟩,⟨(R u96 Z1654 96),Z5825,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z6985 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3446⟩⟩,⟨⟨⟨Z182,Z3759,Z182,Z182⟩,⟨Z1038,Z5128,Z1038,Z1038⟩,⟨(R u118 Z1967 118),Z6134,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u55 Z2790 55),Z7524,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z354,Z4027,Z354,Z354⟩,⟨(R u10 Z1324 10),Z5306,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2150,(R Z6408 u89 89),Z2150,Z2150⟩,(R Z3074 u59 59)⟩,⟨⟨Z618,Z4452,Z618,Z618⟩,⟨(R u32 Z1531 32),Z5634,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z6642,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3317⟩,⟨⟨Z775,Z4930,Z775,Z775⟩,⟨(R (R Z1737 u2 2) u50 50),Z5869,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2456 48),(R Z7119 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3505⟩⟩,⟨⟨⟨Z250,Z3823,Z250,Z250⟩,⟨(R u85 Z1126 85),Z5178,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6244,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R Z2891 u119 119),(R Z7582 u89 89),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z404,Z4095,Z404,Z404⟩,⟨Z1377,Z5368,Z1377,Z1377⟩,⟨(R Z2188 u74 74),(R Z6498 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3113⟩,⟨⟨Z650,Z4699,Z650,Z650⟩,⟨(R u32 Z1575 32),Z5703,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,Z6778,Z2334,Z2334⟩,Z3341⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4985,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1797,Z5974,Z1797,Z1797⟩,⟨(R u112 Z2482 112),Z7313,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3589⟩⟩,⟨⟨⟨Z289,Z3860,Z289,Z289⟩,⟨(R u85 Z1188 85),Z5224,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2065 112),(R Z6306 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2985,(R Z7702 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z519,Z4167,Z519,Z519⟩,⟨(R u32 Z1430 32),Z5414,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z6546,Z2226,Z2226⟩,(R Z3155 u117 117)⟩,⟨⟨Z695,Z4773,Z695,Z695⟩,⟨Z1624,Z5746,Z1624,Z1624⟩,⟨(R u48 Z2361 48),Z6850,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3412⟩,⟨⟨Z967,Z5056,Z967,Z967⟩,⟨Z1839,Z6030,Z1839,Z1839⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7396,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨Z158,Z3710,Z158,Z158⟩,⟨Z1019,Z5091,Z1019,Z1019⟩,⟨Z1867,Z6098,Z1867,Z1867⟩,⟨(R Z2680 u114 114),Z7492,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z316,Z3973,Z316,Z316⟩,⟨(R u96 Z1247 96),Z5266,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2131,(R (R Z6369 u37 37) u101 101),Z2131,Z2131⟩,⟨(R u123 Z3044 123),Z7779,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R Z564 u67 67),Z4352,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u85 Z1501 85),Z5565,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2260 48),(R (R Z6605 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u123 Z3250 123)⟩,⟨⟨Z748,Z4904,Z748,Z748⟩,⟨(R u96 Z1658 96),Z5831,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R (R Z7001 u37 37) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3455⟩⟩,⟨⟨⟨Z186,Z3763,Z186,Z186⟩,⟨(R u85 Z1070 85),Z5139,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1972 u101 101),(R (R Z6139 u37 37) u101 101),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u55 Z2797 55),Z7536,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z374,Z4043,Z374,Z374⟩,⟨(R (R Z1354 u74 74) u89 89),Z5332,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2164,(R (R Z6417 u37 37) u101 101),Z2164,Z2164⟩,(R u123 Z3080 123)⟩,⟨⟨Z627,Z4536,Z627,Z627⟩,⟨(R u32 Z1535 32),Z5649,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,Z6664,Z2305,Z2305⟩,Z3321⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4940,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1756,Z5875,Z1756,Z1756⟩,⟨(R u48 Z2468 48),(R (R Z7129 u37 37) u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3514⟩⟩,⟨⟨⟨Z257,Z3828,Z257,Z257⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5186,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u48 Z2032 48),Z6260,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 (R u113 Z2930 113) 123),(R (R Z7597 u37 37) u101 101),(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u123 Z1395 123),Z5372,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2200,(R (R (R Z6503 u37 37) u89 89) u101 101),Z2200,Z2200⟩,Z3120⟩,⟨⟨Z663,Z4717,Z663,Z663⟩,⟨(R u32 Z1580 32),Z5712,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2343 u101 101),Z6803,(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3357⟩,⟨⟨Z921,Z5001,Z921,Z921⟩,⟨(R Z1814 u67 67),Z5992,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2487 112),(R Z7347 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3616⟩⟩,⟨⟨⟨Z293,Z3864,Z293,Z293⟩,⟨(R u32 Z1209 32),Z5236,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),(R (R Z6317 u37 37) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2994 u114 114),(R (R (R Z7709 u37 37) u89 89) u101 101),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4203,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5459,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2230,Z6566,Z2230,Z2230⟩,(R Z3179 u54 54)⟩,⟨⟨(R Z719 u74 74),Z4791,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1636 32),Z5750,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),(R (R Z6862 u37 37) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3420⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5061,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1846,Z6042,Z1846,Z1846⟩,⟨Z2646,Z7410,Z2646,Z2646⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,Z5066,Z992,Z992⟩,⟨Z1852,Z6062,Z1852,Z1852⟩,⟨Z2659,(R Z7438 u89 89),Z2659,Z2659⟩⟩,⟨⟨(R Z298 u69 69),Z3874,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1219 32),Z5247,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2105 u9 9),Z6326,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u123 Z3028 123),(R (R Z7733 u37 37) u101 101),(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z542,Z4251,Z542,Z542⟩,⟨(R u96 Z1452 96),Z5519,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2235 123),Z6574,(R u123 Z2235 123),(R u123 Z2235 123)⟩,(R u118 Z3189 118)⟩,⟨⟨Z735,Z4831,Z735,Z735⟩,⟨(R u96 Z1647 96),Z5767,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),(R (R Z6924 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3430⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3733,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1025,Z5110,Z1025,Z1025⟩,⟨(R (R Z1945 u37 37) u54 54),Z6114,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u118 Z2780 118),Z7500,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z346,Z3999,Z346,Z346⟩,⟨(R (R Z1279 u9 9) u57 57),Z5286,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2139,Z6378,Z2139,Z2139⟩,⟨(R u123 Z3049 123),(R (R Z7805 u37 37) u101 101),(R u123 Z3049 123),(R u123 Z3049 123)⟩⟩,⟨⟨Z599,Z4420,Z599,Z599⟩,⟨(R u85 Z1512 85),Z5597,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2274 112),(R (R Z6620 u37 37) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z765,Z4916,Z765,Z765⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5859,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2431 112),Z7016,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3491⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3773,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1095,Z5145,Z1095,Z1095⟩,⟨(R u55 Z1997 55),Z6158,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 (R Z2810 u51 51) 55),(R (R Z7545 u37 37) u101 101),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z380,Z4067,Z380,Z380⟩,⟨(R Z1359 u74 74),Z5350,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2176,Z6424,Z2176,Z2176⟩,(R u123 Z3088 123)⟩,⟨⟨Z638,Z4624,Z638,Z638⟩,⟨(R u96 Z1556 96),Z5669,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2316 u37 37),Z6734,(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3327⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4969,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u112 Z2475 112),(R (R Z7149 u37 37) u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3555⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3842,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u55 Z1155 55),Z5198,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u48 Z2045 48),Z6272,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,Z7615,Z2959,Z2959⟩⟩,⟨⟨(R u10 Z478 10),Z4135,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u123 Z1406 123),Z5381,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R Z2214 u59 59),(R Z6532 u89 89),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3132⟩,⟨⟨(R Z670 u69 69),Z4741,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1601 96),Z5727,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2348,(R Z6830 u89 89),Z2348,Z2348⟩,Z3384⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5015,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1820,(R (R Z5999 u37 37) u101 101),Z1820,Z1820⟩,⟨(R u113 Z2513 113),(R (R Z7371 u37 37) u101 101),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,Z5070,Z1003,Z1003⟩,⟨Z1857,(R (R Z6071 u37 37) u101 101),Z1857,Z1857⟩,⟨Z2672,(R (R Z7453 u37 37) u101 101),Z2672,Z2672⟩⟩,⟨⟨Z303,Z3878,Z303,Z303⟩,⟨(R u96 Z1235 96),Z5259,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,Z6348,Z2110,Z2110⟩,⟨(R u123 Z3032 123),(R (R Z7745 u37 37) u101 101),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z550,Z4279,Z550,Z550⟩,⟨Z1463,Z5543,Z1463,Z1463⟩,⟨(R u48 Z2247 48),Z6590,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u118 Z3202 118)⟩,⟨⟨Z739,Z4861,Z739,Z739⟩,⟨(R u96 Z1651 96),Z5788,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),(R (R Z6963 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3436⟩⟩,⟨⟨⟨Z179,Z3741,Z179,Z179⟩,⟨Z1035,Z5122,Z1035,Z1035⟩,⟨(R u118 Z1962 118),(R Z6128 u89 89),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7516 u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z350 u69 69),Z4020,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u10 Z1315 10),Z5303,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2144,Z6398,Z2144,Z2144⟩,Z3066⟩,⟨⟨(R Z614 u74 74),Z4439,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1522 32),Z5610,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R (R Z6628 u37 37) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z772,Z4926,Z772,Z772⟩,⟨(R Z1734 u2 2),Z5866,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2435 112),(R (R Z7074 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3799,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1122 85),Z5160,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6238,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R Z2866 u54 54),(R Z7578 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z400,Z4083,Z400,Z400⟩,⟨Z1371,Z5360,Z1371,Z1371⟩,⟨(R Z2185 u74 74),Z6448,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3107⟩,⟨⟨(R Z644 u9 9),Z4648,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1560 96),Z5693,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,Z6741,Z2328,Z2328⟩,Z3335⟩,⟨⟨Z883,Z4981,Z883,Z883⟩,⟨(R (R Z1789 u3 3) u51 51),Z5966,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2479 112),Z7293,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3561⟩⟩,⟨⟨⟨Z285,Z3854,Z285,Z285⟩,⟨(R u85 Z1177 85),Z5211,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2058 112),Z6294,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2978,(R (R (R Z7697 u37 37) u89 89) u101 101),Z2978,Z2978⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4149,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1420 32),Z5410,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u123 Z2223 123),(R (R Z6538 u37 37) u101 101),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3147⟩,⟨⟨(R u10 Z678 10),Z4757,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1606 96),Z5743,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),(R Z6838 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3395⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5037,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1831,Z6008,Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z7382,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3703,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,Z5077,Z1016,Z1016⟩,⟨Z1863,Z6080,Z1863,Z1863⟩,⟨(R Z2676 u114 114),(R (R Z7467 u37 37) u101 101),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z310,Z3885,Z310,Z310⟩,⟨(R u96 Z1242 96),Z5263,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2119,(R Z6360 u89 89),Z2119,Z2119⟩,⟨(R u123 Z3041 123),(R (R Z7773 u37 37) u101 101),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨(R Z560 u67 67),Z4299,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1485,Z5562,Z1485,Z1485⟩,⟨(R u48 Z2254 48),(R (R Z6602 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u55 Z3226 55)⟩,⟨⟨Z745,Z4866,Z745,Z745⟩,⟨(R u96 Z1655 96),Z5826,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R Z6986 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3447⟩⟩,⟨⟨⟨Z183,Z3760,Z183,Z183⟩,⟨Z1039,Z5133,Z1039,Z1039⟩,⟨Z1968,Z6136,Z1968,Z1968⟩,⟨(R u55 Z2791 55),Z7528,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨Z356,Z4031,Z356,Z356⟩,⟨(R u10 Z1327 10),Z5309,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u10 Z2154 10),Z6410,(R u10 Z2154 10),(R u10 Z2154 10)⟩,(R Z3075 u59 59)⟩,⟨⟨Z620,Z4455,Z620,Z620⟩,⟨(R u32 Z1532 32),Z5635,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z6644,Z2295,Z2295⟩,Z3318⟩,⟨⟨Z777,Z4931,Z777,Z777⟩,⟨Z1749,Z5870,Z1749,Z1749⟩,⟨(R u48 Z2457 48),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3506⟩⟩,⟨⟨⟨Z251,Z3824,Z251,Z251⟩,⟨(R u85 Z1127 85),Z5183,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2028 u119 119),(R Z6250 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u123 (R u113 Z2921 113) 123),(R (R Z7589 u37 37) u101 101),(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨Z405,Z4099,Z405,Z405⟩,⟨Z1381,Z5369,Z1381,Z1381⟩,⟨Z2189,(R Z6500 u89 89),Z2189,Z2189⟩,Z3114⟩,⟨⟨Z651,Z4707,Z651,Z651⟩,⟨(R u32 Z1576 32),Z5704,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,(R (R Z6785 u37 37) u101 101),Z2337,Z2337⟩,Z3351⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4986,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1799,Z5978,Z1799,Z1799⟩,⟨(R u112 Z2483 112),Z7319,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3613⟩⟩,⟨⟨⟨Z290,Z3861,Z290,Z290⟩,⟨Z1191,Z5225,Z1191,Z1191⟩,⟨(R u112 Z2067 112),(R Z6308 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,(R Z7704 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z522,Z4171,Z522,Z522⟩,⟨(R u32 Z1431 32),Z5416,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2227 123),Z6548,(R u123 Z2227 123),(R u123 Z2227 123)⟩,(R Z3156 u117 117)⟩,⟨⟨Z705,Z4774,Z705,Z705⟩,⟨(R u32 Z1628 32),Z5747,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),(R (R Z6856 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3413⟩,⟨⟨Z969,Z5057,Z969,Z969⟩,⟨Z1843,Z6032,Z1843,Z1843⟩,⟨(R u113 Z2617 113),Z7402,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨Z159,Z3716,Z159,Z159⟩,⟨Z1021,Z5097,Z1021,Z1021⟩,⟨Z1868,Z6100,Z1868,Z1868⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z7493 u37 37) u101 101),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z320,Z3975,Z320,Z320⟩,⟨Z1250,Z5267,Z1250,Z1250⟩,⟨Z2133,(R (R Z6370 u37 37) u101 101),Z2133,Z2133⟩,⟨(R u123 Z3045 123),Z7786,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z565,Z4376,Z565,Z565⟩,⟨Z1502,Z5581,Z1502,Z1502⟩,⟨(R u48 Z2261 48),(R (R Z6606 u37 37) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u123 Z3256 123)⟩,⟨⟨Z749,Z4909,Z749,Z749⟩,⟨Z1659,Z5832,Z1659,Z1659⟩,⟨(R u48 Z2411 48),(R (R Z7009 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3460⟩⟩,⟨⟨⟨Z187,Z3764,Z187,Z187⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5140,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1977,(R (R Z6140 u37 37) u101 101),Z1977,Z1977⟩,⟨(R u55 Z2801 55),Z7538,(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨Z375,Z4051,Z375,Z375⟩,⟨(R Z1355 u89 89),Z5336,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2165,(R (R Z6418 u37 37) u101 101),Z2165,Z2165⟩,(R u123 Z3081 123)⟩,⟨⟨Z628,Z4575,Z628,Z628⟩,⟨(R u96 Z1546 96),Z5652,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2307,Z6672,Z2307,Z2307⟩,Z3323⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4942,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1759 u114 114),Z5879,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2471 48),(R (R Z7137 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3515⟩⟩,⟨⟨⟨Z261,Z3829,Z261,Z261⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5189,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u48 Z2035 48),(R (R Z6262 u37 37) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 (R u113 Z2933 113) 123),(R (R Z7605 u37 37) u101 101),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4115,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u123 Z1396 123),Z5374,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2202,(R (R (R Z6504 u37 37) u89 89) u101 101),Z2202,Z2202⟩,Z3121⟩,⟨⟨(R Z665 u69 69),Z4719,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1581 32),Z5713,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2344,Z6805,Z2344,Z2344⟩,Z3359⟩,⟨⟨Z923,Z5002,Z923,Z923⟩,⟨(R Z1815 u67 67),Z5994,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u49 Z2500 49),(R (R Z7354 u37 37) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3617⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3866,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1212 32),Z5237,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2996 u114 114),(R (R (R Z7711 u37 37) u89 89) u101 101),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4212,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5505,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2231 123),(R (R Z6569 u37 37) u101 101),(R u123 Z2231 123),(R u123 Z2231 123)⟩,(R Z3180 u54 54)⟩,⟨⟨(R Z720 u74 74),Z4814,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1642 32),Z5751,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z6863,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3422⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5062,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1847,Z6046,Z1847,Z1847⟩,⟨Z2647,Z7414,Z2647,Z2647⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32102 ok32102)
