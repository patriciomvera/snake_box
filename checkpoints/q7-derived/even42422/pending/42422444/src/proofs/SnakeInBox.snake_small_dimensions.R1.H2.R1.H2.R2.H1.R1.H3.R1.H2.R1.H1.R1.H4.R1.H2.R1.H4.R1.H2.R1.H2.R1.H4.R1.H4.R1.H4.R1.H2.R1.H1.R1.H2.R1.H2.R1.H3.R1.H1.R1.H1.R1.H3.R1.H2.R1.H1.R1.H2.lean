import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s22548 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 1062934181702746132) (lf 2113542) (lf 2113542)) (lf 134702591025317) (lf 974919) (lf 734172511369134104)) (node (node (lf 7526974222789667537028) (lf 9002893895968383074326) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 4228341807) (lf 2023543) (lf 837769597188259894)) (node (node (lf 31337759301653) (lf 13153894450) (lf 31337759301653) (lf 31337759301653)) (lf 50033081294923) (lf 3326221) (lf 1056788)) (node (lf 97318121808009) (lf 64327135158341) (lf 3260747) (lf 90169349013516))) (node (node (node (lf 882795696314450053) (lf 16375513108) (lf 882795696314450053) (lf 882795696314450053)) (lf 135252682399894) (lf 1639378441600868428) (lf 954852741669879836)) (node (node (lf 927828394321764490) (lf 129752707727386) (lf 927828394321764490) (lf 927828394321764490)) (lf 1564857) (lf 113643749955258445950812216) (lf 1135019267223158860)) (node (node (lf 1270064576834289691) (lf 134153707094086) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 59928551710733) (lf 3326235) (lf 891787497707831304)) (node (lf 7315234829) (lf 103367511432038939215151126) (lf 3408225) (lf 909804095509250060))) (node (node (node (lf 9740205152083120300038) (lf 1062960569982205972) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 16711622825) (lf 16174932143) (lf 954870334661230632)) (node (node (lf 10403111059) (lf 8707809043382299934746) (lf 10403111059) (lf 10403111059)) (lf 178126521466949) (lf 8389566573) (lf 1117012565295038554)) (node (node (lf 17044242358287) (lf 1062958370958917682) (lf 17044242358287) (lf 17044242358287)) (lf 52232104534087) (lf 3522857) (lf 909801896485994504)) (node (lf 11879702671) (lf 50033349713947) (lf 3178869) (lf 82472901722126))) (node (node (node (lf 10403045515) (lf 10066739222) (lf 10403045515) (lf 10403045515)) (lf 4094074909) (lf 16577880275) (lf 963877534318641198)) (node (node (lf 47832447049751) (lf 1062939679261081636) (lf 47832447049751) (lf 47832447049751)) (lf 113263121064130) (lf 3227907) (lf 9297996769550045495326)) (node (lf 1351843) (lf 1522266157846528083) (lf 3473719) (lf 1062926485121302540)) (node (lf 16174686353) (lf 1679517) (lf 3391869) (lf 135249460641806)))) (node (node (node (node (lf 1204363) (lf 882795691481792532) (lf 1204363) (lf 1204363)) (lf 134152768102564) (lf 16174882985) (lf 954870333587488792)) (node (node (lf 25840603766799) (lf 90170288537626) (lf 25840603766799) (lf 25840603766799)) (lf 8523341871) (lf 69826975031351) (lf 981891933365026870)) (node (node (lf 84628054252200188107210760) (lf 15838576690) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 181425459019851) (lf 3490065) (lf 1056818)) (node (lf 11342749833) (lf 12544308436063486623812) (lf 3359055) (lf 7748371178268217606156))) (node (node (node (lf 1543626759) (lf 111055640870932) (lf 1543626759) (lf 1543626759)) (lf 3825639465) (lf 13429788193594314162220) (lf 1116982328255512604)) (node (node (lf 9346855575561) (lf 891797393312727066) (lf 9346855575561) (lf 9346855575561)) (lf 1515697) (lf 16712130745) (lf 981897981551394894)) (node (node (lf 8043618171440365453450) (lf 134153975529546) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12249124497688531337228) (lf 3473693) (lf 7231817306008113594376)) (node (lf 103915460010125) (lf 135804116066455) (lf 3539297) (lf 7748515293456293724172))) (node (node (node (lf 92919001391241) (lf 1098993765584617492) (lf 92919001391241) (lf 92919001391241)) (lf 3959840795) (lf 139654084772014) (lf 810742501865848876)) (node (node (lf 29139004497941) (lf 11006263332) (lf 29139004497941) (lf 29139004497941)) (lf 954873085387358340) (lf 139104597409980) (lf 1135043456478969976)) (node (node (lf 105014032031895) (lf 1098989367538040882) (lf 105014032031895) (lf 105014032031895)) (lf 113813078204559) (lf 3309867) (lf 9076707886164538376200)) (node (lf 3288719377) (lf 14698569883) (lf 3252619) (lf 9076491716680959082510))) (node (node (node (lf 24740957921293) (lf 115458787917846) (lf 24740957921293) (lf 24740957921293)) (lf 8389107741) (lf 68727597867061) (lf 900818892459933748)) (node (node (lf 118207768879251) (lf 8707745998485074772004) (lf 118207768879251) (lf 118207768879251)) (lf 44535120453701) (lf 3318163) (lf 8043699245025388494892)) (node (lf 160531650773029) (lf 120410953392339) (lf 3473729) (lf 82472767504396)) (node (lf 168229171789875) (lf 6376087583) (lf 3506557) (lf 7748515294555805351950)))) (node (node (node (node (lf 1597587) (lf 1062939679260966932) (lf 1597587) (lf 1597587)) (lf 65425170161715) (lf 16107765928) (lf 1134996726496591896)) (node (node (lf 43432789794823) (lf 7748371185964799000602) (lf 43432789794823) (lf 43432789794823)) (lf 12819292335) (lf 140204310421719) (lf 963872585778118714)) (node (node (lf 12349284488) (lf 111063828348996) (lf 12349284488) (lf 12349284488)) (lf 8043708269824413548682) (lf 3326229) (lf 13557047370)) (node (lf 19998818348) (lf 16443416773) (lf 3277139) (lf 107761535320076))) (node (node (node (lf 22541129293831) (lf 909834881834975252) (lf 22541129293831) (lf 22541129293831)) (lf 12416639157) (lf 1135039063399415980) (lf 878304192522305566)) (node (node (lf 82209907429036952849072140) (lf 1098962979258777626) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1663171) (lf 8523849787) (lf 1117009268907638868)) (node (node (lf 10478020867438799962132) (lf 135254024044626) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 15906480331) (lf 3178789) (lf 9127215112)) (node (lf 1062952877965025444) (lf 135254360244374) (lf 3309933) (lf 8707773006888699510796))) (node (node (node (lf 756688309946753156) (lf 7231817313704694988822) (lf 756688309946753156) (lf 756688309946753156)) (lf 104466222637210) (lf 1657395039200706640) (lf 954857689941966892)) (node (node (lf 1243039678521868309) (lf 115459727441956) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 43435608825863) (lf 17114775742) (lf 6641539521041959993372)) (node (node (lf 87421510402190) (lf 7748542345840383574084) (lf 87421510402190) (lf 87421510402190)) (lf 5436465169) (lf 3522863) (lf 7231763265011608305676)) (node (lf 11879702697) (lf 1794261) (lf 3506553) (lf 7748371179367729233934))) (node (node (node (lf 1207006484530069517) (lf 891795194289471510) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 16980091067) (lf 1675407238955171892) (lf 954870335466537012)) (node (node (lf 118209782210711) (lf 9002902910864219226148) (lf 118209782210711) (lf 118209782210711)) (lf 48933166964745) (lf 3482023) (lf 8043618184630142189620)) (node (lf 810742502202319010) (lf 120410953375891) (lf 3227973) (lf 6051225687487578062860)) (node (lf 33538661834773) (lf 105785658223678075989245982) (lf 3539327) (lf 891795194289242132)))) (node (node (node (node (lf 13221568645) (lf 13288128532) (lf 13221568645) (lf 13221568645)) (lf 135802102669463) (lf 1925323) (lf 819744752848519196)) (node (node (lf 113810124972175) (lf 107762474844186) (lf 113810124972175) (lf 113810124972175)) (lf 17114325167) (lf 1144050661371822262) (lf 1135009371618508858)) (node (node (lf 50031738724379) (lf 135253084520516) (lf 50031738724379) (lf 50031738724379)) (lf 1679437) (lf 3490073) (lf 7305541231908302716936)) (node (lf 3288703013) (lf 65426781003847) (lf 3359063) (lf 129751768203276))) (node (node (node (lf 40134925950983) (lf 1107993268392067092) (lf 40134925950983) (lf 40134925950983)) (lf 12416622761) (lf 17114734827) (lf 1134996726899245086)) (node (node (lf 97316510998665) (lf 9002893898167406329882) (lf 97316510998665) (lf 97316510998665)) (lf 1459212463857270853) (lf 1702429936700833850) (lf 1080981571400237142)) (node (node (lf 10537361549) (lf 909834881834975282) (lf 10537361549) (lf 10537361549)) (lf 13758931085) (lf 3326245) (lf 115457848393736)) (node (lf 1433647) (lf 8120901657) (lf 3408241) (lf 9529622542))) (node (node (node (lf 900812294652559497) (lf 90170020102166) (lf 900812294652559497) (lf 900812294652559497)) (lf 1548349) (lf 1974509) (lf 1080958479508570156)) (node (node (lf 30238650343447) (lf 882795691481907236) (lf 30238650343447) (lf 30238650343447)) (lf 5302181895) (lf 1056881) (lf 9297996768450533867548)) (node (node (lf 270367) (lf 9076897070334237114436) (lf 270367) (lf 270367)) (lf 5436416017) (lf 3309875) (lf 76969169551372)) (node (lf 11879686289) (lf 1745101) (lf 3277179) (lf 111060204470286))) (node (node (node (lf 95118293082253) (lf 1098960780235522070) (lf 95118293082253) (lf 95118293082253)) (lf 12684992669) (lf 1135043461982863540) (lf 1080962877555081268)) (node (node (lf 963870386419859607) (lf 9076707901557701165092) (lf 963870386419859607) (lf 963870386419859607)) (lf 13490512009) (lf 3211529) (lf 9298140900131284402234)) (node (lf 1384489) (lf 8929188018558074372242) (lf 3342663) (lf 7453178237092054122508)) (node (lf 31339638464533) (lf 1925283) (lf 954870333050617872) (lf 84665750994964))))) (node (node (node (node (node (lf 1138821) (lf 1098962979258581012) (lf 1138821) (lf 1138821)) (lf 134702859460773) (lf 24025940038) (lf 810737553325326360)) (node (node (lf 7527046280383705464964) (lf 7453376400973216923670) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4228341791) (lf 69827109511223) (lf 954870335600754742)) (node (node (lf 48929945346069) (lf 13288128562) (lf 48929945346069) (lf 48929945346069)) (lf 1486237360290627659) (lf 3211535) (lf 11006148641)) (node (lf 11879653541) (lf 46734814781461) (lf 3293515) (lf 738667308058443788))) (node (node (node (lf 1006706695) (lf 16509747220) (lf 1006706695) (lf 1006706695)) (lf 1515577) (lf 1639378441600868396) (lf 954870333855924252)) (node (node (lf 927837190414786698) (lf 134150754304026) (lf 927837190414786698) (lf 927837190414786698)) (lf 1564849) (lf 13872528070710259286072) (lf 1144026466477916236)) (node (node (lf 102815008792731) (lf 135253218738246) (lf 102815008792731) (lf 102815008792731)) (lf 59928820162629) (lf 3375389) (lf 82472499068936)) (node (lf 59926403915789) (lf 135804116164807) (lf 3440993) (lf 945832893065084940))) (node (node (node (lf 9740205152083657170950) (lf 1098989367538040852) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 16711622809) (lf 17114685647) (lf 981877088682983464)) (node (node (lf 14161207443) (lf 9002956948562189631514) (lf 14161207443) (lf 14161207443)) (lf 117111747289221) (lf 14020102025498824900668) (lf 1117012567442522202)) (node (node (lf 86441664369572614550798358) (lf 1098987168514752562) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 43435743043599) (lf 3162411) (lf 7748515291257270468616)) (node (lf 12819226767) (lf 6107586587) (lf 3277173) (lf 84671925010446))) (node (node (node (lf 13624270987) (lf 107762206408726) (lf 13624270987) (lf 13624270987)) (lf 8389107765) (lf 135256306770130) (lf 981880387217866798)) (node (node (lf 10256777031044749778950) (lf 1098968476816916516) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 117661167575234) (lf 3252619) (lf 7527109346167288709164)) (node (lf 1351717) (lf 185823237144659) (lf 3350935) (lf 1098955282677137420)) (node (lf 32439284441139) (lf 2072733) (lf 3416479) (lf 909805195020877838)))) (node (node (node (node (lf 1335435) (lf 891802890870751252) (lf 1335435) (lf 1335435)) (lf 134153036538020) (lf 16711753897) (lf 963877532842246168)) (node (node (lf 43432789811215) (lf 738675004639838234) (lf 43432789811215) (lf 43432789811215)) (lf 8523341855) (lf 7986667575) (lf 918836589504331834)) (node (node (lf 101715094462601) (lf 16375513138) (lf 101715094462601) (lf 101715094462601)) (lf 120410416455883) (lf 3178773) (lf 13153894433)) (node (lf 12416524425) (lf 14295916741) (lf 3162451) (lf 8707601870102859120652))) (node (node (node (lf 4764852231) (lf 115454224252948) (lf 4764852231) (lf 4764852231)) (lf 8120639541) (lf 139104396091597) (lf 1134996726765027356)) (node (node (lf 26939175837705) (lf 909811792090644506) (lf 26939175837705) (lf 26939175837705)) (lf 104466222612656) (lf 16712114361) (lf 963886881576763476)) (node (node (lf 8043618172539877081226) (lf 135253487173706) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 13758980293) (lf 3490077) (lf 7453178234893030866952)) (node (lf 130303739076749) (lf 135254360342726) (lf 3359079) (lf 8707745985290935238668))) (node (node (node (lf 110511187435657) (lf 1099008059235991572) (lf 110511187435657) (lf 110511187435657)) (lf 483379) (lf 131957100495022) (lf 837764099630121004)) (node (node (lf 46731190542357) (lf 107763145932836) (lf 46731190542357) (lf 46731190542357)) (lf 954875284410613892) (lf 2089087) (lf 1144052854756982908)) (node (node (lf 105014032031887) (lf 1062964968028782642) (lf 105014032031887) (lf 105014032031887)) (lf 13893197967) (lf 3326251) (lf 5682236762817187397644)) (node (lf 3288703017) (lf 14698504347) (lf 3424633) (lf 90169483231246))) (node (node (node (lf 42333143965709) (lf 129752439291926) (lf 42333143965709) (lf 42333143965709)) (lf 12685107381) (lf 68727329169461) (lf 918833290969448500)) (node (node (lf 100615985504407) (lf 9002893903664964468772) (lf 100615985504407) (lf 100615985504407)) (lf 48933166964805) (lf 3326211) (lf 9371864818334892130348)) (node (lf 160532187643941) (lf 133605092925651) (lf 3522881) (lf 675616913275142156)) (node (lf 168229171806259) (lf 6376054815) (lf 3539325) (lf 8707745986390446866446)))) (node (node (node (node (lf 873787397950750852) (lf 1098968476816801812) (lf 873787397950750852) (lf 873787397950750852)) (lf 65424633258007) (lf 16644636840) (lf 756694358065217564)) (node (node (lf 43433863667727) (lf 8707601877799440515098) (lf 43433863667727) (lf 43433863667727)) (lf 12819292319) (lf 140204310421687) (lf 963877535123947578)) (node (node (lf 1269787) (lf 115461874925636) (lf 1269787) (lf 1269787)) (lf 8634004080183119200394) (lf 3162391) (lf 14093533217)) (node (lf 19998916652) (lf 134154714497220) (lf 3293523) (lf 108861046964236))) (node (node (node (lf 40133315338247) (lf 945863679390810132) (lf 40133315338247) (lf 40133315338247)) (lf 12416639145) (lf 1080994218401956012) (lf 963877533244899358)) (node (node (lf 82209907429036952849072136) (lf 7453367395972985421850) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1728707) (lf 8389353531) (lf 1135023665269669972)) (node (node (lf 10478020867438799962124) (lf 134156257230956) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 13758980237) (lf 3227941) (lf 107761266884616)) (node (lf 1062946280693858444) (lf 1108003719927611542) (lf 3342701) (lf 8707809035685718540300))) (node (node (node (lf 900803498022609028) (lf 7453178242589612261398) (lf 900803498022609028) (lf 900803498022609028)) (lf 12752224443) (lf 13577380161132188794928) (lf 954870334929666092)) (node (node (lf 1243039680132481045) (lf 129753378816036) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 5839069255) (lf 1056895) (lf 6862963500321660567580)) (node (node (lf 104464276209814) (lf 8707809066472044118084) (lf 104464276209814) (lf 104464276209814)) (lf 5436448841) (lf 3162419) (lf 693631310173995020)) (node (lf 11879702673) (lf 1794253) (lf 3187075) (lf 9529868302))) (node (node (node (lf 1207006484530167821) (lf 909809593067388950) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 12685058221) (lf 136905641320629) (lf 963877534721294388)) (node (node (lf 819742003801809042) (lf 7748542328248197529636) (lf 819742003801809042) (lf 819742003801809042)) (lf 12101460473106039095304) (lf 3514795) (lf 8043618185729653817398)) (node (lf 774711505958748292) (lf 133605092909203) (lf 3260741) (lf 84671790792716)) (node (lf 29140480991253) (lf 12987084340326780502048) (lf 774708755769425936) (lf 1098960780235292692)))) (node (node (node (node (lf 11074117765) (lf 13556596756) (lf 11074117765) (lf 11074117765)) (lf 104465954168982) (lf 1941613) (lf 837759151358033948)) (node (node (lf 113811198713999) (lf 108861986488346) (lf 113811198713999) (lf 113811198713999)) (lf 17114325151) (lf 1117028513516011702) (lf 1144016570873266234)) (node (node (lf 50031738740763) (lf 111063962566726) (lf 50031738740763) (lf 50031738740763)) (lf 44535388921925) (lf 3244315) (lf 78074452492296)) (node (lf 3288702989) (lf 47834326425623) (lf 3211615) (lf 134149814779916))) (node (node (node (lf 40134926016521) (lf 909835981346619412) (lf 40134926016521) (lf 40134926016521)) (lf 12416622745) (lf 16175161551) (lf 810740302842593320)) (node (node (lf 79724123619464) (lf 7748542322750639390746) (lf 79724123619464) (lf 79724123619464)) (lf 1459212463857270853) (lf 207816019886138) (lf 1135024764781297750)) (node (node (lf 12684861595) (lf 1062957271447273522) (lf 12684861595) (lf 12684861595)) (lf 130305886822541) (lf 3424553) (lf 129751499767816)) (node (lf 3288719375) (lf 1794139) (lf 3457393) (lf 78068681179150))) (node (node (node (lf 9597722763) (lf 738672805616582678) (lf 9597722763) (lf 9597722763)) (lf 4094124085) (lf 1974449) (lf 1135001675037114412)) (node (node (lf 30238247673863) (lf 891802890870865956) (lf 30238247673863) (lf 30238247673863)) (lf 5839052807) (lf 3162371) (lf 6862963501421172195358)) (node (node (lf 270365) (lf 9002920943954426413126) (lf 270365) (lf 270365)) (lf 7583965201) (lf 3326259) (lf 882782497342128140)) (node (lf 16174686381) (lf 2072789) (lf 3309947) (lf 115458251046926))) (node (node (node (lf 112711552868493) (lf 1107967979624480790) (lf 112711552868493) (lf 112711552868493)) (lf 16980091053) (lf 1117027414004367540) (lf 1116991674574110772)) (node (node (lf 963870386419851410) (lf 8707809048879858073636) (lf 963870386419851410) (lf 963870386419851410)) (lf 13490495625) (lf 3178765) (lf 9127075848)) (node (lf 10920724719606218129416) (lf 8929206032956583854226) (lf 3457353) (lf 7748326142271943819276)) (node (lf 64325255864341) (lf 1990851) (lf 963877532305375248) (lf 882790193923571732))))) (node (node (node (node (node (lf 1204357) (lf 11006148628) (lf 1204357) (lf 1204357)) (lf 103366442524836) (lf 16712081609) (lf 837759151089598488)) (node (node (lf 7527046286980775231620) (lf 7748542320551616135190) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 4228309039) (lf 8523800663) (lf 963877534855512118)) (node (node (lf 48929945329673) (lf 13556596786) (lf 48929945329673) (lf 48929945329673)) (lf 181424653697099) (lf 3375377) (lf 11006910500)) (node (lf 101716168319113) (lf 64327135158293) (lf 3342667) (lf 7231862344203410636812))) (node (node (node (lf 1543577607) (lf 107756703334420) (lf 1543577607) (lf 1543577607)) (lf 3825655861) (lf 1639371844329504812) (lf 981874339434151964)) (node (node (lf 927837191354310794) (lf 135250265948186) (lf 927837191354310794) (lf 927837191354310794)) (lf 1548473) (lf 13872528070710125068344) (lf 954876383787122766)) (node (node (lf 6862900449933387776138) (lf 115462277578826) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 44535388872717) (lf 3391773) (lf 675614714251886600)) (node (lf 97318390243469) (lf 118211661586583) (lf 3490145) (lf 1062926485121548300))) (node (node (node (lf 110510650499205) (lf 1107996566926999572) (lf 110510650499205) (lf 110510650499205)) (lf 1531963) (lf 17114456239) (lf 981891932425502760)) (node (node (lf 14161240211) (lf 9003074042152501477402) (lf 14161240211) (lf 14161240211)) (lf 954875284611965122) (lf 16980549869) (lf 1135026963804553306)) (node (node (lf 86441664369572614550798350) (lf 945866977925742642) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12322848423588720590862) (lf 3244331) (lf 8707773004689676255240)) (node (lf 104465417232526) (lf 6107521051) (lf 3309941) (lf 7231817309306648477710))) (node (node (node (lf 13624369291) (lf 108861718052886) (lf 13624369291) (lf 13624369291)) (lf 4094009373) (lf 2007157) (lf 981891932828155950)) (node (node (lf 10256777044238889312262) (lf 7453367401470543560740) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 117661570228418) (lf 3260675) (lf 8855274919476792344620)) (node (lf 29140078370853) (lf 185823505580115) (lf 3375425) (lf 5682272791614206427148)) (node (lf 1378133375436881971) (lf 1135026967093543068) (lf 3441021) (lf 1062927584633176078)))) (node (node (node (node (lf 1597579) (lf 909817289648668692) (lf 1597579) (lf 1597579)) (lf 1499191) (lf 16644964552) (lf 981874339165716504)) (node (node (lf 43433863553039) (lf 7231862351899992031258) (lf 43433863553039) (lf 43433863553039)) (lf 12819325103) (lf 140204444672215) (lf 954865386523361338)) (node (node (lf 10268885128) (lf 16509747250) (lf 10268885128) (lf 10268885128)) (lf 120410282221707) (lf 3277077) (lf 13154394180)) (node (lf 828759099802157192) (lf 16443416787) (lf 3195219) (lf 9002749775282748817420))) (node (node (node (lf 4764917767) (lf 129749620244500) (lf 4764917767) (lf 4764917767)) (lf 3825541145) (lf 132507057627309) (lf 1144003926019784732)) (node (node (lf 82208726765350394861289480) (lf 945840589646479386) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1614019) (lf 136905708437688) (lf 981901277938794580)) (node (node (lf 1286173) (lf 129756465823826) (lf 1286173) (lf 1286173)) (lf 130305886871749) (lf 3359007) (lf 90169080578056)) (node (lf 130304812884109) (lf 118211594469526) (lf 3178861) (lf 9002893890470824935436))) (node (node (node (lf 110512261177481) (lf 84672461881366) (lf 110512261177481) (lf 110512261177481)) (lf 3959840795) (lf 139653681889454) (lf 918828892922937388)) (node (node (lf 46732801187861) (lf 108862657576996) (lf 46732801187861) (lf 46732801187861)) (lf 1630279) (lf 14093889002893308837950) (lf 6862963493724590800912)) (node (node (lf 105014031999119) (lf 1098993765584617522) (lf 105014031999119) (lf 105014031999119)) (lf 13893165199) (lf 3359023) (lf 78074720927756)) (node (lf 7583703057) (lf 120410684874907) (lf 3449251) (lf 738668407570071566))) (node (node (node (lf 42334217805837) (lf 134150485868566) (lf 42334217805837) (lf 42334217805837)) (lf 12685107373) (lf 1675407239156768820) (lf 927840490224205876)) (node (node (lf 118208171548823) (lf 7748524313849688014884) (lf 118208171548823) (lf 118208171548823)) (lf 40136939708425) (lf 3350935) (lf 8855419034664868462636)) (node (lf 160532187676709) (lf 120410819158163) (lf 3547567) (lf 7305586270103599759372)) (node (lf 1482805) (lf 8523604047) (lf 3359103) (lf 738672804676943892)))) (node (node (node (node (lf 9463472261) (lf 409620) (lf 9463472261) (lf 9463472261)) (lf 11437260579666835947542) (lf 1941739) (lf 774708756574732316)) (node (node (lf 9961593097067841052678) (lf 9002749782979330211866) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 17114325175) (lf 140204310192311) (lf 981886984287633466)) (node (node (lf 32437673631771) (lf 129755526299716) (lf 32437673631771) (lf 32437673631771)) (lf 8634058123378647646346) (lf 3277079) (lf 14093918290)) (node (lf 19998916654) (lf 1761367) (lf 3342675) (lf 111060070252556))) (node (node (node (lf 22541666164743) (lf 1062957271447273492) (lf 22541666164743) (lf 22541666164743)) (lf 12416639129) (lf 1135037413930401964) (lf 981874339568369694)) (node (node (lf 82209907429036952849055752) (lf 7748515301152875118618) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1613893) (lf 8523571259) (lf 1144030866671910996)) (node (node (lf 10478020867438799912972) (lf 135255768875116) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 130305886871693) (lf 3260709) (lf 108860778528776)) (node (lf 1062952877965025420) (lf 5973401685) (lf 3285391) (lf 9002956940865608237068))) (node (node (node (lf 900812294115631236) (lf 8707556839604143472662) (lf 900812294115631236) (lf 900812294115631236)) (lf 12617998490) (lf 1657395039200477232) (lf 981879287706239020)) (node (node (lf 1243039680132513813) (lf 134151425392676) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 4899528711) (lf 1056893) (lf 6862999529118679597084)) (node (node (lf 104464276209806) (lf 9003074065242245660740) (lf 104464276209806) (lf 104464276209806)) (lf 7583965261) (lf 3227955) (lf 738667307118788620)) (node (lf 16174686383) (lf 2072795) (lf 3219847) (lf 107761669537806))) (node (node (node (lf 95117487743115) (lf 945838390623223830) (lf 95117487743115) (lf 95117487743115)) (lf 12685058205) (lf 136905641074869) (lf 981883685752750132)) (node (node (lf 963857191877664914) (lf 8707773020082839044132) (lf 963857191877664914) (lf 963857191877664914)) (lf 13490512069) (lf 3547567) (lf 9298086856935755857978)) (node (lf 810740302977712260) (lf 8929206034056162730178) (lf 3293509) (lf 693631311784656908)) (node (lf 64324987412517) (lf 1990891) (lf 810737552788455440) (lf 738675003700232212)))) (node (node (node (node (lf 13221601413) (lf 14093533204) (lf 13221601413) (lf 13221601413)) (lf 135252682408119) (lf 68727060930637) (lf 900809546141335580)) (node (node (lf 113811198828687) (lf 111061009776666) (lf 113811198828687) (lf 113811198828687)) (lf 96718788214909369626001440) (lf 1144050111280234678) (lf 954875282128011340)) (node (node (lf 1270046982769180699) (lf 115462009143366) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 59928551710789) (lf 3277083) (lf 9002650693891923230728)) (node (lf 3020201997) (lf 65426781003799) (lf 3318163) (lf 135249326424076))) (node (node (node (lf 9740061028098951421958) (lf 1098987168514752532) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 16711622837) (lf 17114734799) (lf 918826693899681832)) (node (node (lf 96766755192972) (lf 8707773014585280905242) (lf 96766755192972) (lf 96766755192972)) (lf 178125984563269) (lf 207816154103866) (lf 1144031966183538774)) (node (node (lf 12684861581) (lf 1098986069003108402) (lf 12684861581) (lf 12684861581)) (lf 15906480269) (lf 3457321) (lf 134149546344456)) (node (lf 4228243471) (lf 6376087635) (lf 3482023) (lf 1098956382188765198))) (node (node (node (lf 10403029131) (lf 7453223278585886048278) (lf 10403029131) (lf 10403029131)) (lf 4094124061) (lf 16577896691) (lf 1144008874291871788)) (node (node (lf 47832447000599) (lf 909817289648783396) (lf 47832447000599) (lf 47832447000599)) (lf 12027664488512367419398) (lf 3187075) (lf 6862999530218191224862)) (node (node (lf 270361) (lf 9076707920249398837318) (lf 270361) (lf 270361)) (lf 1728595) (lf 3424565) (lf 891789696731086860)) (node (lf 11879653521) (lf 1745053) (lf 3342715) (lf 129751902421006))) (node (node (node (lf 112711552835717) (lf 7305793441184017317910) (lf 112711552835717) (lf 112711552835717)) (lf 1564735) (lf 1135041812513849524) (lf 1135006073083625524)) (node (node (lf 1253401) (lf 9002956954059747770404) (lf 1253401) (lf 1253401)) (lf 110514207752328) (lf 3244301) (lf 9127862280)) (node (lf 1333096279248805924) (lf 8929206034056095482002) (lf 3162443) (lf 8707556834106585333772)) (node (lf 64324987297813) (lf 1990819) (lf 981874338628845584) (lf 909811792090447892))))) (node (node (node (node (node (lf 1335429) (lf 90163309215764) (lf 1335429) (lf 1335429)) (lf 134153036562613) (lf 16712081577) (lf 878304192119652376)) (node (node (lf 1171471) (lf 9076707893861119770646) (lf 1171471) (lf 1171471)) (lf 8523341879) (lf 8523800631) (lf 981884785264377910)) (node (node (lf 84628054252200188107210772) (lf 14093533234) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 181425459003467) (lf 3408145) (lf 409633)) (node (lf 12416524453) (lf 64327135043605) (lf 3457357) (lf 7453223273088327909388))) (node (node (node (lf 4764803079) (lf 108856349179924) (lf 4764803079) (lf 4764803079)) (lf 3825655833) (lf 1639378441399271468) (lf 1080953531236483100)) (node (node (lf 1187857) (lf 882790193923768346) (lf 1187857) (lf 1187857)) (lf 1548465) (lf 16712130805) (lf 963883583041880142)) (node (node (lf 8043492070650799079562) (lf 129755928952906) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 59928551661581) (lf 3440925) (lf 84671522357256)) (node (lf 130304007577741) (lf 135804116164759) (lf 3514795) (lf 1098955282677383180))) (node (node (node (lf 110511187370117) (lf 1062964968028782612) (lf 110511187370117) (lf 110511187370117)) (lf 516155) (lf 139654084772046) (lf 1134999476013858856)) (node (node (lf 115459056910483) (lf 9076897047244492931098) (lf 115459056910483) (lf 115459056910483)) (lf 918844288368394372) (lf 16980549821) (lf 1144034163059310682)) (node (node (lf 87421577519247) (lf 1062960569982206002) (lf 87421577519247) (lf 87421577519247)) (lf 13893198023) (lf 3260715) (lf 9002920909869565952008)) (node (lf 3288719401) (lf 14698569931) (lf 3342709) (lf 8707556835206096961550))) (node (node (node (lf 1155085) (lf 111060741341206) (lf 1155085) (lf 1155085)) (lf 8389107757) (lf 68727597867093) (lf 837768497676632116)) (node (node (lf 10256777044239291965446) (lf 7748515306650433257508) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1646665) (lf 3293443) (lf 9371783753541599313964)) (node (lf 1315079681447624741) (lf 185823505596499) (lf 3440961) (lf 6051207673089068548108)) (node (lf 168228903354419) (lf 6376087639) (lf 3473789) (lf 1098956382189010958)))) (node (node (node (node (lf 1335443) (lf 945846087204503572) (lf 1335443) (lf 1335443)) (lf 31339772796951) (lf 16644964520) (lf 981891931351760920)) (node (node (lf 25840603750407) (lf 7453223280784909303834) (lf 25840603750407) (lf 25840603750407)) (lf 12819325087) (lf 140204444672183) (lf 954870335869190202)) (node (node (lf 12349284502) (lf 108864805060676) (lf 12349284502) (lf 12349284502)) (lf 8634058124478226456770) (lf 3293461) (lf 13556596769)) (node (lf 3959808045) (lf 134704470319301) (lf 3227987) (lf 9395650572))) (node (node (node (lf 1122313) (lf 134148203626516) (lf 1122313) (lf 1122313)) (lf 8120639513) (lf 1135039063399416012) (lf 837759151492251678)) (node (node (lf 82209907356971112272592904) (lf 1062934181702942746) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1630403) (lf 8523849819) (lf 981901280086278228)) (node (node (lf 15944730714125) (lf 134154512400466) (lf 15944730714125) (lf 15944730714125)) (lf 112713566560397) (lf 3473695) (lf 7453223270889304653832)) (node (lf 846773498580074636) (lf 135254360342678) (lf 3244397) (lf 8707754992490189996044))) (node (node (node (lf 110512261243017) (lf 693636809342795798) (lf 110512261243017) (lf 110512261243017)) (lf 483355) (lf 1974385) (lf 927836092177694764)) (node (node (lf 1243022086335823893) (lf 111061680865316) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 5302198343) (lf 17114783935) (lf 7896026202248525037592)) (node (node (lf 855771350710796430) (lf 1099008059235991602) (lf 855771350710796430) (lf 855771350710796430)) (lf 113813011087502) (lf 3457327) (lf 639588116256112652)) (node (lf 11879702701) (lf 120410617757850) (lf 3473785) (lf 7453223274187839537166))) (node (node (node (lf 1206988891270283277) (lf 135249997512726) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 12685107357) (lf 1675405039931916340) (lf 954862087988478004)) (node (node (lf 118208171532435) (lf 8707755005684329529380) (lf 118208171532435) (lf 118208171532435)) (lf 44535120453641) (lf 3449251) (lf 9372026947921477763116)) (node (lf 99517413531813) (lf 133605361377491) (lf 3178821) (lf 9002686724887965515788)) (node (lf 31339638579221) (lf 8523603999) (lf 3383707) (lf 10066509844)))) (node (node (node (node (lf 11074084997) (lf 13153894420) (lf 11074084997) (lf 11074084997)) (lf 11437512784544570728470) (lf 15906726091) (lf 810737553593761820)) (node (node (lf 113809185431691) (lf 10335174682) (lf 113809185431691) (lf 113809185431691)) (lf 12819226783) (lf 1144050661371822294) (lf 981891933633462330)) (node (node (lf 50029859676187) (lf 134153572876356) (lf 50029859676187) (lf 50029859676187)) (lf 8634058124478159274122) (lf 3375385) (lf 76974940848136)) (node (lf 1417261) (lf 52232641470487) (lf 3539285) (lf 115458116829196))) (node (node (node (lf 40133852209159) (lf 1098986069003108372) (lf 40133852209159) (lf 40133852209159)) (lf 16711622839) (lf 1135039063399170220) (lf 981891931754414110)) (node (node (lf 79724190736521) (lf 8707745992987516633114) (lf 79724190736521) (lf 79724190736521)) (lf 46734412161093) (lf 207816154382394) (lf 981902377450422358)) (node (node (lf 103914386186381) (lf 135256305746036) (lf 103914386186381) (lf 103914386186381)) (lf 15906480325) (lf 3309861) (lf 111059801817096)) (node (lf 1062952877763625100) (lf 8120901705) (lf 3375473) (lf 9003074034455920082956))) (node (node (node (lf 900812294652502148) (lf 9002704744784033169430) (lf 900812294652502148) (lf 900812294652502148)) (lf 12752216218) (lf 13577380161132188794928) (lf 981891932693938220)) (node (node (lf 1237015) (lf 135250937036836) (lf 1237015) (lf 1237015)) (lf 5839118407) (lf 1056889) (lf 8043591149838238384156)) (node (node (lf 104464276177038) (lf 9076861041537218084932) (lf 104464276177038) (lf 104464276177038)) (lf 5436448785) (lf 3277107) (lf 9395404812)) (node (lf 11879686313) (lf 1794205) (lf 3244411) (lf 108861181181966))) (node (node (node (lf 112711552835723) (lf 1062931982679687190) (lf 112711552835723) (lf 112711552835723)) (lf 16980091061) (lf 1135043461982863572) (lf 981891933230809140)) (node (node (lf 963870386017198226) (lf 9002920925262728740900) (lf 963870386017198226) (lf 963870386017198226)) (lf 110514274869385) (lf 3178761) (lf 9371909862027747311674)) (node (lf 810742502000967812) (lf 8043744303020015894674) (lf 3342661) (lf 7231817308207136849932)) (node (lf 64324987412501) (lf 1925315) (lf 837759150552727568) (lf 10334978068)))) (node (node (node (node (lf 13221798021) (lf 15838576660) (lf 13221798021) (lf 13221798021)) (lf 135252279746710) (lf 68726792233005) (lf 918823944650850332)) (node (node (lf 783713206245908618) (lf 115459056353306) (lf 783713206245908618) (lf 783713206245908618)) (lf 1564861) (lf 2039929) (lf 981896879892283468)) (node (node (lf 1270064576834273307) (lf 129755660517446) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 42336231399437) (lf 3293467) (lf 9126969352)) (node (lf 7315234853) (lf 65426780905495) (lf 3342687) (lf 882782497342373900))) (node (node (node (lf 9740205143287027277830) (lf 945866977925742612) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 12416524441) (lf 17114734767) (lf 954855490918711336)) (node (node (lf 96766755176584) (lf 9002920919765170602010) (lf 96766755176584) (lf 96766755176584)) (lf 178126521434181) (lf 2072701) (lf 1080983770423492698)) (node (node (lf 1302559) (lf 909835981346619442) (lf 1302559) (lf 1302559)) (lf 1695823) (lf 3506473) (lf 135249057988616)) (node (lf 1360121175547961358) (lf 6107586635) (lf 3506545) (lf 5682272792713718054926))) (node (node (node (lf 13624254603) (lf 7748371183765775745046) (lf 13624254603) (lf 13624254603)) (lf 4094074925) (lf 16443662547) (lf 954870335063883822)) (node (node (lf 30238650327047) (lf 945846087204618276) (lf 30238650327047) (lf 30238650327047)) (lf 118211393167559) (lf 3195139) (lf 8043591150937750011934)) (node (node (lf 270353) (lf 9003074072938827055186) (lf 270353) (lf 270353)) (lf 50033618231379) (lf 3359031) (lf 909804095509004300)) (node (lf 16174686377) (lf 2072781) (lf 3375485) (lf 134149948997646))) (node (node (node (lf 6346382602072256233604) (lf 8707745990788493377558) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4228341815) (lf 1135043461982617780) (lf 1144013272338382900)) (node (node (lf 13745439023113) (lf 9003074047650059616292) (lf 13745439023113) (lf 13745439023113)) (lf 1663051) (lf 3293453) (lf 270356)) (node (lf 1333096279248805896) (lf 1744981) (lf 3244363) (lf 9002704739286475030540)) (node (lf 93091568025198314593222676) (lf 133056612024482) (lf 981891930814890000) (lf 945840589646282772))))))
set_option maxRecDepth 524288 in
private def p22548 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1252ac1f51041294e011873294a307cc40b4a4f855a0ffa526c31d146225c41824a4b946229264b78000948f067c0b64a45803e164c4b98a4387820c1c1b2831906fe0b2a520c02309d528fe01184e6947b139c2ac81e6947713ac2c28304947325fc2e94a3783ee079a51ac5670aa528ce19c82ca94630c7415e4a2f815201c2516c31d07060b02515c56d14530c241ca833f05c9289e1e082e105c60cfc1ca8309134a15b2512c2e10b1e0cfc2b78308944700942734a218b2614da50fc34d05c128760f989ee94370e140fb89ec943306e40c84a0d85ce0cfc17045b5870616d24fac0230152138427e807093df079c4d5c98302d917be12485a08bc715c42b484268bab017400e89aa8ba709242e7c1e9032607b42e6c19702ed108625f844f0841172600f82ca8b87068419084268b3b0abc0b0859c8b830cfc18245bd803e05da2dac3630b5f264c16045ab855e27d22d4c3210609168e1e08249061207ac2cfc55b0b09167600d89f48adb0f041b3456382b627ba0ffc26103fd04c60ad813089b3019450644a589ae178a251c4d70949057e26b84a28267056c099413582b604d2056c15f015902be0af80ae8943135c25040b582be02d2228c4d908a1041e0ae81068213057408444c389aa130a229c4d908a515462b6855089d7158c275455b8ac6156a290c5630a4114462b185108a03158c280451f8b3a147a287c59d0a1d13fe2ce84fe8b0f16f42c3454f8b7a153a201c5ef0805166e2da85c28a3b16d428e450d8b6a14322b4c5c90b5d13f62e484fc89b7175426d44f98baa13e22b3c5d30b81100e2d5840287e716a41f9454b8b460fca1f8c59f07e1136e2cd83f0853b15a414e400189b60002275c4eb00010566156854a828705640a1414582b20512059c15f01650b2600f82c88163057c058445789b2115a163c2ad058d0c4e158831285970ab4165437985660de21bbc2b306ed0dd61598374858b0ab416242e3855e0b8a170c2af05c10dee159837a86fb0acc1be430f85620c3a18bc2b1062d0c461588310862b0ac418a417382c205ca0b8c16102e105de0b081768a770ab42e7417f82fe0a742b385cd0a7516860f58557032515ae14e83f30b4215aa50bc37f06c515962b2829c942b0a742b6856a936307ac0ca85579362155a509c147014128461a682e493b3016c05b8082934703040a389d88dc70184371454d8bde15322c1c4bd1346160a272c4e50001283e00a89f489bf137c000416783ea059a506c3cd062d17662da85d894170f141844a09897a26741b346e3828e0292369c6e30da601ac36646e9896a1ba2503c1d90179115626c8454940b07640da45cf8032173a500c415089925e6202840700a9209e0fa81fd104d169e0008979023914262df85a70a1102c60e6835b016115ee02e857a93df27bc50084c294070abc00c82f7058d04c613484c3026228062f4852b8b4e14aa4ffc45d07fd27f615783fe92c30abc061845f12c127ee126898893f3093c0c949f7855e0bd416449e980c227a229ec5bd0a7927d606089c08abf17bc2af45258a4a04ca2e8c5d10a33169c28c49f380c6004a4f8c415088d27be13481348bc711a42f1452d8bde14b24f6c363130e079a4edc3bf13b527ae4ef82be82eb05840ba45cf85f60b1a2ddc9df02d507fe0ad81fe89e313c42dd407580ea004a2bdc0c5002515062e785bd0af513d627a854093d3030400949e780be004a4f2c0650025115e0e6835b08ad178e13184c28bc3178c2f049e3858227862bb853902d9277e29b85758b3a15d24eec45f07fd276e125898893b3018409549d786ce164600085910b6a13924eac147024d274e07f80010086136c27bc5d309ed1bce1e286f293a30e9417249cf818a018400949cd83fa05b24e5c3bf06c9272612581e8938f0a7425184ef0acd271615983ac9387073c0da49c180ba004a4dfc2ad07a20f4c165430b86160d3a4dec2ad05911b3e0b0818c8b97084c36745a5849607aa2d0c4f50b5113be27785ca8a4b0fcc29285e30b4113ce27985a507e517b62f785ec93770d944dcc1210abb163c28dc5c90a3507fe09a81ff0a4e17342ae407780ee004a4dbc1211366064a4dac2af002526ce28e89b18b6a151a4d7c319060926b6182897592ea064a4d5c2ad002526a61b289a7860e26962b7858e934716742ed44cd89a60fb426649a189a613324cfc581061126762c785d78b92175a2ccc5ef0b3116262f7858885cb0abc17244238846266e2a185ad8ba616b226ec54309ba16b421345158b6a14524c2c4e9032925e64bc851a8a97016c4c244ed89da152a274c54909cf000427484e693330c244ba81948a071754281497b874a03ea2bfc97b0611138627080008adf17242bf45458ade174c2a944e38a8a05a427185328a7313b429c49978562007419782ca932b14c42a1499392de162a4b4c00112d205b2285c5d30a152646097811e931f07a44c383648b2716742c9498d8b6a16424c5c2f5081926261b381eb130f164c2ce8558930b007400949838aa614c62e98530930307d40f444fb8ba613ea4bfc5b50aad25f6183897b800215fc4bcc5c909c125de4b882bc92eb15244b9c59d0b0525c62be896f8ba615ba4b6c05b016e028a4b5c16b000225a629885d309b5259e097807292cb016c00949638b9215124b0c3a506f9) (ReplayFast.packedGroup 6 0x2fc61c08bec97df0d1c4754bed805a0e6c5384beb86320c525f4c12d032e02125f3c59106c9271e0ae89c68a9705742a5456384d2158a5d3c161174d04c626a813097ab0ee45ea4bb3882e2eca5bdc02b16f512861dc84a09677105459d4b3d882a2cf226cc2b309b103c614980f097cb0a6c2684be38536055a5f0c243021d2f7e22c840e97bb00144de4bdb839e07125ecc01b035605ca5ebc2910389145e08482170abe145a5eac22f02bd2f4e20a8bd189220ffa5e7c3a905c52f3620a89fe8daf045436b4bcb80be0c52206c45908192f2617a8a8a978f13445e2c41508b211225e1c46107460df25e0c34b17392efe20b805f066a0c525dec18902e52eee253840c938f08bc1dc89c6977313c422a454b89ae08bc1dc854b02bd23ae17082e505ce0e545bc48099012204c1c188ea90130e041c28808976f0be45134bb5833a05a2078c0f102a52ece19683149763067c0c94995932a05b25d7c27304092eb613d81cf035d26e65c383c313712eae0d0832112e910ae0d5833b086610ac21a4ba98b0a0c225d3c1b30c992756002800313a92e9615f8ba38ae626345cf4a33803a28ca5d0c477047a11f25cfc38306c92e7620c831685930ab41644b9b802a25924cec365133a12ea5ccc2f508212e5e0f98383131d2e561c08b7706c126261ce8988969f0e0c5a74b9389820e1c0fe8470972307cc4d5c9ab03d1149e0f981e887df129c23c428b8266128c293414587de0a2c0a24b8f894e104a591cb230ab12e3624c843908192e2e27c84de806f143c2ba84e701a600dc15f4b89803606ac0bb4b8787860d9a5c2c061028e268c0608b8387ae0492239c2f905c106de207823d08e6081a0d9c1b3054e06da5c0c02b068628ea537c31f14dd11560e6835b08a92dfe15982af07552df615782b1069d128611784a096f7008c39a41a987860d920d2c1a503520aaa5bcc36316ef264c15f4b7580c60d241894b7388320d2c1894b7187360d8a5b7c29b02a92db614a84d096d7007c16583d106292da643080c1112d2d9e18f82bc96cb13042384b63877e29e25b0c017030a05ca5afc017030a05d2290c5210b092d760b9827302e92d6e135817696b32b8c3d04b5784ea02125aac2ed0579010e07f8042934b0efc18489a506cd2d4e19f80a701452d461c382be969f0b045a6c99306c910ae00f842b07b60b2a5a5c43107be10ca5a4c0270e6d2d1e18e8304968b030c1d3846106f1125614a849509a12d0e12181109683078405f4b3f87520b92545c33b15152cf622c8b3b0532111a59dc45908952ce61e983d906f52cde20a833d04af116421942558496093c3fc420b84aa0a7c12b420984160a941044b3580f60152599c5930b89288651083649663156c0f445bb8b760afa597c32f0a752cb60d08190965706844d64b298b260d924e9c02513a52c56184833f162a0b92593c5d712c6064c20f84ba964b093c0ca4b238aea0afa509c06114252c8612589b093330f141278998963f16b42be49d9802a276258ec3c106c9152e277854a92eb25d41834b1b8a6205b24fdc3c313f52c662b48424962f01941e683148a4b056c132806d0a492c561ca8366962707f40b54b11857a25bc2a14b0f8ae60efc4c68364961b10541ff4b0b92de0afa584c9e105792c1e2ec854686c30e041b04b0582c20ffa271c4e30325115e4b98306808b011405f40b188ae14240584b0386320dfc2e44b01877e0d9a4d3c3bf134d2bfe20b805f066a0c4a57ec24b0b410b1e00f82c695f70a5c0aa404f809e08fc0884af983a602fa57bc17302ea2bd60cb81ed04412bce280858495e30c74160830706fe0eec1bd4aef89d2064a576c12f00e613f427045cd8b9a064a2bdc2b30af5273e15989ce95d7018409440a582a60292574c0a915892b9e0118a0c95cb0e042384ae386420c743cf4a8186420c743c842b9857215c42b78305067e2a041724ae18702208256fc00112de2aba56ec863070221b256dc18902e9128e27784a295b3065c0c94ad78ade0c1a56ac18715a708040ba4a45948a2b462a485590ba52b3e00d8964959b0e1c5574acb8b0a13b451c858085730ae417382e315030e545404ac98b1e16544b18ac78ab6174a562c1a100e12b0e0c482f908212b0615c8abf86c62af6173839505c52aee18c82ca957309244d84ab78e4e09243984a6185f6298255ac2c106fe0dea559c3bb15630c1c2be896f05812abe18e82c0955b0094506c4e114fe15bc5064aab92fe139211bc23709592a8e0418aa301012aa610981ea94af0cfc52b82e0954f14cc552c963032508860c9855703d1087e11082a1043d2a8e13c81b095430bd41634a9f87760dec1bf8a9d94920b0254dc02909d52a661c782ca952f152454ac57512e60af4506ca0d06092a4e0c584ac9523100448e4a8f950a0dea546c02909cd2a2e00e82c695130e3c543c379150b00141654a8392de0af2540c3630b1e162c2b7896f060a283415c49a7934e0d9a53fca49057929f601284e094f700942724a79861226941b24a77934a0c2253ac4ad081d29ce00c805494e316441b14a6f857a01c4536c5010aed29ae17282e314d30cfc1738a6792ee0c12532c01905ee26f2531c2f505c1298600c89bc94bf009c3914a5d867e04fc0524a5b85ea0b8a52cc9bd07b20b1a52bc2e71461285e1828319142e)) (q (ReplayFast.packedGroup 6 0x206c008800f063a29ac5068373004a0ffc687871e82030404179c011001e33f2080c0c50202225c0618101018a213408080c50022003c179837108ae0c7437982130646228c22f83ff1a1e341a379c0c51149115e062889c86e30404062888885e700140618011001e11841d183ff05c60b942218497093a12a420584a704360a7c1038175195e0c7417941018186040443081010022003c4648905063a29ac5068373004a0ffc687873082030014080837108ae030c43343718202030c42c4101818603140808a57043e340c1098d0d14d60dc410582490de5343e239843b1585343600282130492168455481970ab205cc51181890e6d340e495831d141a00a401287e10e7e33de1a6847294af09246818aa90ab215d44b98a57119d0406008800f000a11841d18cf707fe0b8c1728c0d0202110c24b84a90816129c0ba8b5d040d04061d18461059a1cbc01282490201342e2cf8aa89a130d242394b6583ee2d92683caad0e4d037e09080df03d534164bf85490ba52fee01287368203040427288f712fe129c5fd81ea9a07233c67b88d6947329f427289631471010e01280429a03080c0bb4a5794ae2d1a67fc0290fb52fd620c8bf499fb33f41b98cda99fb10641ff4457863a2a5c2e983c508ae1562535c31d14d533de18e8cf699f712fc0f6847c99f312fc23c4cf7822629ac67ac3a90746031a478c1f711e133ce1c182b899e30ea45084cef8a721502676c539148d33ae2988a4697df07d46398abe953b0e0c5f7499386ce264c15e454187062afa191c387146e151455742f3874629aa0afc37f057d04060fb8387153a139427583230a1a25fc2cd857701a6079c23782bf0202040c07f821302be15041794ce9804a30d2670c0ff19c229ea673cb4712e22aba672c3a31421338e07f80d299c314340694cdf863a2a5266ec3190579336e1a382e499b30b9c5134cd7990a07aa50cc197143129de53b84f494570f042ca8585145533561e08cd394ee2e7a06dc0d301b6079a664c383199132fe1c18cbe99970e0c6654cd180122dd2667c31d05712a0e18e8a82845302dc040417f845205fa666c02914fd332e54d8abe99930d344754cc7872a2842662c12101c207aa60dc51d02412a0e60d8a270afa0b9c54140dd8b6a0b042bb85110ab60372661c34d12d933060a089ba997f13ac55fc5950aee2afa5f5c2c117d60d9265ec113018d07fe0a080290492139c2d385490ab231840f581e90342083c0ff4cbb872a275a5f9c1a313e92dd65ba834917e532ae1c2836497530d0c6328ba890e721cc06088aa993b327406280c3109d2de65bc8caa99730e0464b4cb783ee1b7265ac31913b132ce3f780c31039322664487ee8adb15b416b830894bb06e452e4cb1903a03143fb45578aae2602657c8f3018a223a45dc54d037d2216125819490a7221406280c310a5221645d80c1110932b61248aee963b0e0c5f644f587022c721f9c4f507e532ae27585770b0a0c7418282cf057932a60d08072994f07dc0f44ca58492328e0d0819294db29b40394ca1833a2e461248b90993f06744b44c9d90ea0304456494f83fa253a64dc19d139932661c18c97982e32565bc84ea992730ac1248c7696f30b6c16a8b7899230e0c1c0884a991f07d4646c249191706744d54983930607a2644c0c10fed321e0f987628a070e145b840958a060252642c1210a3e1562641c2490db932062ac81e88fcf0e1c3f34c7f805a21623f3c1f70fcd31f60f9816a98f7009c39c4c79897e1bc2392c0270e4931de2a4819298eb00ac3ea4c7384922cc2638c1f7131d31be12481f3132931b601584e698d707f44b44a4783e6291a634c39b005a275a4dcc24d13712ec612489810aae2ec2633c0b700fd319601584ea98c7067c630c24903251fb63f680c10fe9317e12581928daf009c36b4725805a1c925a6c381169931760fb80d298b7156c2ee4035806a034a62cc2ed16a13066176838318320afa62bc02d09d531561c3895e98a70f045f34c51870a2f9a627c2dd09d615e2626c10f00a1312e1c38a9c96332c642b84c49849e2bba621c0091885311e1c08383107931160cb89d8988702dc4b680a118830a5c0a94aff86962bfa61fc38517d930f603f83e1010530ee54a8536987305b429b85750b262afe55f82be986f0e941714c35863a2832619c1db03c2020a618c3d3062530be00282f900ad30b613981b0985700b42734c29878226a24c3c4c109751bc60b684270ad214ca36fc98706c51b7655581e88daf0bb453f46d584922652368c2990931046e36a811b0da2046436f411b82361b5a36ac6d50de2045c36e4b23849207a23f3cb2303d103760f380dd01a51ef6040827901051eee3dd87bd03e61f9a4f0c19f13c1309e16a84e6984b07cc60041a7835a069c1554c2396462602610c19f1399307e26584988f7707d40fe87ba969b2d3415f4a35946a11c260ec3c10492263a60dc3c1060d30662b9898d16e1305e2ca857706c60b4c15f4c1585da0afa609c3d107b20c52608c4010fc1303e29885531301303617c82e298170f044be4c09877625f2603c4c1084d30162cd853498070efc56bcaaf063a2b5c2b84c01849626525ffc24917fb2aac4c04995833e26545d84bfb841a126a5fcc1f517ef09341e1898e97d70eec5f54bf5868e0c4c5f9c3d3062d) (q (ReplayFast.packedGroup 6 0x24419187ca85731fb454181f30706150429c82b9063232fc20a845911d605b2541c85901822222439ccaf10e523ae0cb84328abb15744c845af87060c4c18b8319077616ba3f3ccaf0fcd16be2d78b9e8fcf1f9c24888eb12560e7440d8383144f0d8c2ca855b04962aa2072c02501fe0392475ca83070612443f380d719fe2b04109839d11d60d8c19f85950ab6079c0f68b89144e33e418f80e90e2d2b0667c80e90e7d2a0e54187e6955b0c7c3cc4a8381d2345c38f4a2787060c142be858112de263456048eb875e0b923f3c873000a34642a084ed0ab61f9c2e987ed913a030443347e7867e3354074834d0fda2ab40608a828647105422c87e681d30c8c606818901d230ba439c81b1912289c43982f90e3d21ce1e08491020228a4011881f082a11643dc87e7869a2cf426884468f9f164c5804491995e341c43987cf11a223ac0f987e70022003c20a8b0d0922092c65e8c8086e311741b84d078f9e040449648738f9e1f9c22bc0d71a0e001412584568f9f23ac3f38d111a421f3c1c181f30a8203742888539063203540b6806d10e5348653c88ea9a3f10542484d17804a2d32688c7e711d6344453c80d706461cda2e6c383077e092c5cf898f0b1e07b44b185cc835706ac59b4d118fce33e44754cff820234642a084eb069a2cc267cc383000a03fc67c8a7b02f21434688817499f3009453d8001131a13dc1b18abd008532f667f84e691d71f9c06b8cbd11d5331618f8a0c91d723ac6584c738022003c5e64b3180521f72181c381060529f60128a7d09ca275c28d897f198923ae5988caf001e00441ff845d10362b84181c30311d512461a68a1108b212442234c23863e0ae25a6c3bf145313ac4eb858514512cc620a8101103d2c2e0d58b4a8fcf2d345988bcf05ce2c2c3f38011001e31cc1ff845d049a32cc4978387184531ce5a68b31167e0cfc58587e7020209344968cb3082e07cc49281e90b3e282a5a6cb0b1a052cc64348b0b8fce00440078b0b07fe11745988c73179e0b9c6688b4c96ef07cc5bb4c739662003c0088b0b07fe11743f3886d17f30e045fc4b31801e004458583ff08ba1f9c59880c1179e0b9c3fb8c7311453366125898e96631fbc0f98b3099a7156c4e44cd183e60e0c5fb4b0b99a62cfc19f8b0b19a1334e080841510d5334620a8cbf820221ac06088a098e70e0c0fb8541057e156c2b981e9131a166c5cf8ae589662b925bbcc730a812cc61258b310a812b2e66c8b7694ef13b451547e7820200440078cd1167e2f3c19f82e7197e29dc49688d11966093456589ff0fce24ba565c005082e24945658a0a94ef2cfc080834714ed2d3641083c3169929de19f8011001e334c1ff845d14ed334e19f83f514ee334c1c1824d07862fdc253899d03da33e2669c011001e2c3440f4cbf99a22cfc5e7833f0182340c64482f90e4e334c44e83490f86008c65f4cd3877e334a668c85910d20c8c65e8cd096ef0e045bb84f499a304044358c891a2e219c20b8cd10fda150268bcc890022003c1df8b9f0b2a156c20a89ff10da33d60fb89c894ef29dc1c18cd5125207dc5fb4a77903620841e18a7696170404585841512592c2e08084191616335464ec415124d2c2e20a881e95570b9c5854a7987063464181c3bf067e29e2179c1d9185904066578303120a0404179831d078a067c12789748fc72aa40148aaa85e71f8c1798c9c8fc71f8c0628303112d33ce10988a4993b32bc3f14853842624c23f1c7e3120e0c0e1818c2502011f8e42983030a82346419f8c9d069a0e0c6738a9b0fc532761818383020207cc06e8319064e0c742a0887383e6001400485110a7203540b6812d032e02143ca485390e6214c64e8303020233b65238cdf0a6d21ce181838319da333c4394ced82020c0c6768540860720546798303020233d410985ef196133d66798303020232c40898c630a92139c66f802910361ee41a4882319ea0b92679c3031965039e014814101ce13922f7c19f0bdd0c0e1818caf1035306e0fa8c0086070efc18149938052050460d84e486cf10644944303863a264c19f83030afa16044b7898d057a2af41b3499385c20b941738395132531e60f68c7881cf14540734101995e0402665c20d183d28e6012800514712e8e0118d04955b1f0c06087c09507290439347ed8f822904391410182021fb45d1831d155a2a0c6798c88950704043f68a8317472ab4002881b10ce030444e89050a822b1e2768ac6955b2e8c665831d01ae0c8c556871e9a0b13942738d048dbf0e7436f8aa89997206c5d1cd171745295e1c18a56974734641a68ccb0fb11fb60808ba31a3e203454187ec9a3f04041c18ccf119d2e8e5d188049a3b235c22e88d4974704041c18ccf0f9f34641a68ccb0f9d28b651683bf1745346e22e8d149a330e0c4754d17863a33ca68ac4a708f5344e56481a89a2307b40694d0f8996343622e84a7092d295e0fb80dc8203040452b8cb29a0f1ce4191c18905f20c8c6174cfd878a0c1a080ccaf0202295c67e8d03913e03044344cfd8202249418e8907049a0f141838ab10b0214744bf811f019a07a252bc10114ae32be0048bf494af249418e8a0d005200943ed8cf70e711bce27385590b49115e51183738a9215642e74371894e11ec1ed847886472f84209410185e604046598101100a) (ReplayFast.packedGroup 6 0x32c61908a3a992b2f7c0da4c81863225d203ec415160901de03e807693bf27341c389df05812c562c98973162931ce18f8ab0899313241ea8bee83bb077405f4c6982de11f262dc24f0496222a623c2a1185f0a7c10249e5852603dc0a8460785622792302c6050c0e004a60fc279035d18c631786310025306603c8a068947128c2f24bf984ea08125f8c41703fd2fbe1c68ada92a32fbc1e183c512a12fbe45a83bf11652fb65f68891077e223a5f6c3c5078623ca5f5c01f02e92e564938911064e1e525bacb75113e0f144924b7587860efc44e4b25819a158a58ecae11226245c1c2881695c32c74570881c963b0e1c1c1892e8be3054c04f45518aa217c258dc1e101792b6e22f837a959711641ed842e9583093454a4a898706194253ec31f060d295e1478252946f082c129828f024d27ce16583d306f511b6602846c93730584104456389aa158a4cec45f151125962768c5e92b70abc4b2494185ce3372068c50d01a124fe00b873491df018c5fa46df88021cfa27ac40111ad136e12481e90aaa258c63040df964a037c27a84db04921b7c49583c114fa2edc39f46df84920f0c4c98a7d0fc2342439f44f581be248c26dc39d042627ea25cc05f17e9037e26d80df07822b2c25c83c1049a29f45db873c89b7037c1e086df12420e0427a8c530b1e165428d855b09b51b7e1e084b989720dfc12686de907707b438ec189002e05d22c6c38117dd07fe2ca857717d5037e12683c301be07fc2c684b9894e117412683c303522fdc2c7859503da175c2ad83ef03d612fc1068c1f097116361bf86de8a97050431b41ff83fe152c1c089288a970f0c38e89290fb20d3450882e1072a0b9c5ca41ff92b60e045fb81f71075037e12683c30226037c158841913fe082c34a83d10dbd037e06f834708e61064292854b02c616341c1838111de1f7c0ff893291df116459d8b3d17b62d2a2c6c1a90e3a263453d871a8a9711cc292824d078623bc2c6814113720e542a548ef8e3a1f2c5fc87de81bf311c12683c30352163c2ca851b0ab6037c275458d8702163238ec24d0786330236fc45d1a2a2a740f684bf03d2173662d84ba8b1b09341e18a7d0e39159e15889f28a970e044908c0d14fa1cf2292c06316e9136e12680de87df11741f744d388022432248c19716350e5e4b1897f0b9d0d4e16c84ea81bb037464c8ac085d3100443740dd933a0374248810390ca030444d40dd95820e0c5f680dd05d22b041c18491082a25046018419127d0376560838317da0ba45608383092203740818c030832246a081c491000a040c20c85cd1235040e248841511dd03765608383133a07cc06e824b03d2263c2ac85530aaa0ef428785750a62175c06980d5057e05b4269810285d30ba458e8ac085d30ba4248890285d32b041c18011001e00141a98c1916e216542ad840105d2092c0f481ed03e60ffc1cb845d11ae2b6c39f43978e7a2b6c46a42e987062dc42c5896f057e0ba42ca855b0ace142c2c6839b03ee0e5c238846f03d2034c25984b10a96036416784da86a72b041c1849104960d4c36f892286a7092c2488011001e0d4c4ff892086a70e0c248800903ee295c4c7831907760efc18a891a8207040c1a98524872f0e0c0fb8a1b14ae28dc1cb85590aa6143c2ba856701a60afc23783530a952b064ce8ac11911134e26984d5096d2b065f88ac10736105420c881f10360c744d34b77833e2dda5f8cac10022003c20083ff17e2208422e882296ef0efc18e8974933b26745bb83c318e620525bbc99d07862ddc6178c6918e70e0c5cf8c950b2931a612683c3000a20145648365170e0dfc1cc882308ba2a542a385d30aaa175c25d84bf153930be6688c2f103e318c2a4859309ce0b6c5c34c2f99a21004639882297b317842614b77800a2ddc1c08bf903522fdc5648ba383ee20125bbc3c3000a20845cf8cd115922352592c3c318d11216245848501de07aa4cec99d1583124440c4a9d88ba129c23b4a9592fe17640f48cfb097526261098988933b0f0c5cf858f0922162c4b78383000a002416083c3133928e606381ea944f11642174a1d883227fa4ecc18917b1267618c89630a36093c4ce8991023e064c59384bf025a065c04287af082a10d2248c35d092123ae0dc887389962f12429c1b91649124604884911a320d1c53c89048923024440a445788b21042077cc5b0979031e24384bc812321cc0488491018e07cc0778853143a079c0cb819d0ab21e5c65789251446139c54a873900520c644ec87da81df02444398101018e07cc681824903d2154c298816d032e15644968caf082a1164492843306322a52063c091018e23440488456818f024447588d1000a024407487390226031c080892d01de2e8c3ed40ef80120d345088b3b01de070405081ab017d23ae0488d0290e723ac51388731472092455485591446084c04889b10b4206e40ce8cbd0e72330c3cb4a39812212444984a27812232c2475c09111d623424ddca230ab123ae0488cb110e6024451c80e90e7121ce0488cb28fcf08cc10e40db982611f2048c7e709220244439838311d607cc2a085110ab6036c27548eb91ae0e74513487381221244004882304260e744ed8bf510350ae612587e2812321cc54e88730fce124415c8b770706040446788d304920f0462989bb19aa)))) (q (q (ReplayFast.packedGroup 6 0x18ac35986990d8a099408c8133115a148c1de835f096a14b435d86cb091a0ebc2688be501ae09f40a1863881c322fc05e83d303c2057414180e10d1a12cc3564283917e02f41e981e104cf186c259862481c303bc13380bd07a60ff42f2815d137211dc11e816105e6081414f83a1096612c431a86c7050604542688133091a123c29186b70d0e14b41f580e102850e860b083fd0bca05744dc8477047a0bcc102829f01de099c45f80bd07a6078434a862f095e0fa408b869b026613442918481091a123c2cc86910d020d7c07083b507410bce05e83d30bca05744dc8475096612c417986c688eb22fc05e83d303c217940ae89b90d2a12bc34d82f3953a2f92077c0bd07a622fc2f282f301de196a0f0c00f00160782077c00f001603bc32581e184d628da077c4b30ca902f645f85e505e605740f6800700160fe416583e5010a10d423a80ef0c9a196c30a864b0d1601ac2f986c9083a19640f080bc8d931de418f824b128e093c1e588ae8d4724ec18f89468d170bcc2f280ef117e11d4325815d0c9a0fe421a8007001602141f282cb0eb609641e5824b16b10966127824b0ee903be23a83f905e6179421a8007001622fc042815d07ca0b2c077862b0d421a64036875b0c5a0f2c12782588c5b05840cf8785063a1e1a12cc1610c021dc2077c47507f20bcc2f28435000e002c45f808502c203bc34582590eb6092c0ce88e084b311d407788bf000e002c179808503421a2c0b088b281df107c0f6815d0bca22fc003800b05e602141fc843507ca0eec23a862d09960b2c12c861b00da1e9407781e884b31d6c12c83cb049e1b02316c62d0d1612c4351462d883e1b2431684b10c3511d613585e502ba05841fe8475137122fe1fe85e502ba26e423b823d02c22fe2459c19f04961e0a05ec64d02c201ac19383210be602f45b98939180223923bcc24b12751d6e12587a48d83058430088928c23046430883811159184608c824b1161181645f83bf118517960b0820907aa0f7c0ae83e304ee0bcc0b084c50bca0812300c19d033e1df22f2c007001602141fc831505960ff4007837b054208ec129812916ea195430686ad0d3e1894065806d0ebe1d84277c31d0eb5120e034806b0c990bce0b089b909060f7c1f184c505e5120e139815d07fa058423ac477047a0812145c3f902c211d40d9415d87f205841ec83db0c020a2c033815d036609cc23ac42f03b606ba145c28b07a21de41ee83db07b20fe40058c1302c222cc4dc843508ea2ebc13982a1047608c4241862511d218aa241c4650c0a120c12986c5001e002c250c12916e9120e2328269098617942f484ef0a5604cc30886870d821284240848309a21b1a308c11316e918160078007001618343088269098617a4295813302260464128860485170f741ec816108360a2c179c2f3036523a625982530c3522ce1ee83d90f320bce003800b02c2020417980848ef3003c0b08bef041118060b08391041105760ae83d90c9a0a2c1fc83db086a180418f89148c030fe41ed83d9086a002c609892705170f740ae861507b219341fc8007001602141e88c1303da003c0b0820908ea34a41c6828b064e0c8441888e5025e2654459824502510a2e0b0860105161e1a300c655063a0efc3d4428b98021e820aec16102ba082212cc161033a23a418f88f482bb0fe41ed83d9086a001c00583dd010a0f44609837f03da003c232838d0516057412c826b025218043bc86a10d8a1a6403681190ef91de60b084c30bd214ac60e806d0d3e18660ce8bec8c03189431582118966186a0aec28b08ea11941fc83db07b210d41ee8161040a088c11c823b04621de431586290c26180430c84d504ce130c0e5815d0bca17ac50a84ef09420844484477985160e3423283f907b60f6421a800700160f7404283d118260dfc0f682650ef2130c2f4852b183a01b4699869e8ef31a84364c06d0f310a2e23a8d2908ca0f6c1ec800700160f7404281611a62099469a86a10d9201b43bc826b040a0a84111823b04a2184408983b905151de61e883db0d8a0f64350838d07ba0fe40058c13001e04a434c895102320c743bc4d3587b20f4420f869f1a6609ac259868a9a67058410282a10966094c3454d318c56107c30f4c1d8f621ecc3d28c1d026534a61fe800707220b2c1ef847681670734059474781ea34a407d4745833a05b23a0c12704de094a397c3a51a5d1cae39587450e5e1d1c5d887409a5f0de41e8837c9a5b131423e4d2b88be0e3c4f94075855e00540b08bbd031203a403a82f985f20152456c24b11592f061c089a8885b018c5e042c7803e05cc163842d0821270600a89c09a5308d408842f785ee30da2e0c3190b81334607f8cd09a4f15645544d0389d6161468183089a4b00642b34d2386860c12690c1ed0b7934661a38a629a2f0cb420b842e9a2b0efc18342c3800a0b0a1b6c00506da0b2a688c3a314b5033e07f8a7b0a1a033a5dec01717792d3e1df8b4e9a130f144be4d07878a264a5b9c06316e5340e049898499ff065c5774c77944631da67dc19d032132ee1dd8cba8b7705e417385ba954f326c0ce8aa699f3139c2ac89c899bb0b9c1644cd58b2a009c2754cd1971600f2020cb8b0081330e0ce89ac9983139428e899085870b0c1bd49ed841a0e544f64cbf85ea2f3a65ec31f1895) (q (ReplayFast.packedGroup 6 0x10f418d84530cf104d609a8c0f162503861fc800b18260dfc1348465071a130c2f4852b1839013e099811907f2013c1ec83d1086a098403481f90266046402783d1016b19d410a867c809f04cc08c806903f202f41fe83f908fa0384337804f045602d4513806907fa003c59c83d306620842115c0690cde19f41fc8067067a10bc1aa84070455013e03481f90cde04cc08c867d017a0fe42188649009e101c0ce822b8c0619ec06584670ac502d60b081d70455013e03481f9017a013c334823f022201242fa8359005e19bc09981190cfa09a41fc84310c92101c0ce81990cf602d42338bd90a0d08ae13681ae842319d4007800b0cce04a4308895083f304cc08c80bd00d20ff4007800b07f205840fc8211085e10c41ec83d3067a0cc40eb81af08fa09b41158129062d0846003800f00d204cc08c80bd00160fe40b083bd076a304c1ec83d10722084404281d7036209b4094826703e62422108c21103e620d44208761033a0c7c5d34355847e001c00580850102075c02486ce84570ff4007800b07f20584217843107b22ce41e9833d0662075c0d7826d025209541d086990d1a1a54235860484231e940ce86a3174d07e60998119017a01a41fe840708f211641da4133817a01a430b813303f218ac20384090c5218741db822b094a11a42514133817a0fe40b081f90c5604cc217843107a60cf40eb8625035e09b4108413380d2185c0fc862b04c6189c05e800b07f20ef460983d907a2187c099862506aa0a9c15286cf0a7611442dc85e1098612cc0fa861b0d4609b40ae43bd87fa11f41da413380d2185c0fc862b07fa0ed423e83d1035a04ca0fcc0690c2e0ff4007800700160fe41ea83db07be0dec18a86250c420b2c0fc83b5098e06b4094895104ce07cc1c1894a83f3001c1ed83df0596188400783d507fa0dec2628b1c817b01a41fe800f00160fe405e83d507b60f7c1bd83150232185c309862502ca185413d81ad094104660fc811885e720d4648884683f30f540fc800f07aa002c09482f2876b0ed40f9894e876b20b40fa884a85e7001c1ed83df05960fe400583d5062a0ff4007837b05e6131418b825507421a3434a86050ff60e043ff43a184aa1a541e283c3107d0c5e0f981fd019a252445883c50d590bce13381f3019a22bc145c24f0d19099e4008841078a095434a4119800e0f6c1ef82cb00d2003c1fc800b07aa0c541fe837b0cde19d413381290cce04644a888ad0c220e0c262880084cf0f540fcc271035b003c0058a3682bb001c00583f9086a02143d2413387a2099a070c007066e0b2a05ec06901c218ec3238613017a18fc066846b03c102f603480e10c76191c131861300160fe460983d907a218f4321815d098617a429580bd03e6242c4828391071a2404483831f078204ca05ec06901c218ec0ae81ad017905760fe815c81df09b409440e180d2038407781fd0cfa185c0fc846500d219bc23380cb0cf6180c5f08b43048612b45308b45163907e6034867d07b20f4433a81f9042a0a0e1e88261801e002c1368a3683f3001c00583f9010a10d432481a7833a1e62077c0e100d20ff4007800b07f2069c0fc83d907a209840f9890b112e242423c8129024e10d4217826d051e076c077426180d219f430b867504d2130c2f4852b0266019c0ce8649051609b410ac4b30ccd07e603483fd001e11f449988a3121607cc33781f916720cdc58e41f980d20ff423e800705960f941e48b1c834f03840348113034e07cc124820b0ccd069e03483fd000e002c1fc870912162424383847d08f20e3460983d907a2241c4828435085e0f040ed86250d8a19d4130812f03f20324261878f0c1a177c2f5808117c22d0c121855f01ae02dc0d3827d142a08540e3868717ae198a070c06901c205740f081ad835a20520f0c3fd08fa20820d6c15d103e002c1fc837f18260f6421a81971042206c1c6881d18c20f04594854882bb207c1fc828302ba10d2070c069001e002c0b080e1035a07840d98283051609b417983d10252225c12581f50ccd0bce2328069000e0b2c1f287f7102a205c1e481f515c219ba141c46500d20ff400783d916720cdc58e881503ea19ba0f0c06907f21d5c0ce86490cb607d423589090ca20f6421a41ad903e001c005833d010a05760cb88150287092c098c55703250386003800b07f2207c070833d010a06b40988c33085d04c603483fd001e002c41087f708fa11e41e8812702520a3c077c4ab0555038603483fd001e002c1fc88210fee11f41ec83d1086a04a4136828a817b191c098861280d301a412780bd07a605740a1806909661ab445f862501c2002c00781e1025203bc1fe8b39137211940b088ad0506106c19b813107060674446428380ce0ed2034c8bf017a0f4c07781e101c2050c14182f300ce002c007812907fa2ce434a861b00d217dc18b83a106620ed60d086c08743058430c43178d2a003c003800b07f20f141e1812f022e18c45b78099062e20fa179c6c709661a6a141c143117e02f41e981e1096212bc34a4143917e02f41e981e10bca1a643628143096a1b2a0a1c5e502ba1acc05e83d30d8a002c00788bf03c204a41fe8b390d3218ac08c88ad06be1aec4dc8477047a05842468c2f09a10386005800f117e02f41e981e1025203bc1fe8b390bca05744dc847701c2) (ReplayFast.packedGroup 6 0x180c06588130982204209aca6102210466025800702c226fc1e480da816b01a400380cd0cde0ff423e804b02c2199c05a89bf01b60f2462d40db9012239c47e8387101d02d603480b4819b01a41e880b500d20f741ec83d10cfa0fe406682610869033603483dd0c2e0f64335804b000e002c0b080cd0c92021420f806d0f150336003800b02c206cc1368134809b003c005816102522fb2025c069000e002c0b0804d0836012c066819f0c9206cc06d83d907ba02040ec811881b70584026841b019a01a406d819f0c9206cc1fe800f08fa19bc519815d0cd62ce458e415d82c2013420d80cd00d2036c0cf86490cfa012c20e867903b604660d8826d0496199a06dc0cd009a106c034800700160fe40b083df07aa0f6c070866b062a0b2c0d98649034618b2066c04b03e607d403480cd07be0f640f040cd809a067c02581f303ea106c03483fd000e033407080db02320b2c23e8837063a05741dd824b12e90576026804b03ea0ff420d80e100d211f400382cb03e620dc18e800f07ca0dec34f813910920f04099411981b6013420d80cd01c2001c005816106fe0f441ee8085010207640d8826d03f2002c00783dd07a204a417f804b03e604641c8838d07421fea08cc00b001e0f741e8812905fe012c0f981f502320e2c1d08132823308ac45c40db809a106c066804b03e607d4003800b07f2058406d83dd1826021404081d9036209b408c800b001e0f741e8812907f2304c1c683a10ff9036e026841b019a038402581f303ea01a40f040cd809a067c02581f303ea106c03483fd000e05840d98ba701b6196c20e865902ba0334165847d0ec60c9c41b40cd82c2106c0d983dd0c2a0fe40058c13174e1d7c24185f3168214ec066415d82c2013420d81b3033e2e9c02581f301b6196c20e865903ea01a40ae831d04220f4432a83010c9e12bc21e865c84230ff400382cb08fa1eb206dc04d000e002c1fc83d507b60c5416580cd02ba13ba066c75f064e20c2025c04d0836002c1fc8161019a012c06d83df07aa0f6c1f180e1062a06cc414819f0421012e066804d083601a41fe816100960f7c1ec847d0cde067c32481b306660ce449c8829070e2522025c04d083601a40b0804b01c206cc0cf8648809701a4335804d08360ff4003800b02c219f420e841f0cf219240ed81b303620a9413c826d0c2e020405a83d1137e11f4337804b098220ba025c0690196180c088804b0cd20adc48040cd819a013420d806907f205840cf8649042a0c641e983df016a091413689ad03620cfc0e7826783b6112a10ac161083606cc03483fd000e19ac070831d0cfa107433c81db036209b405a83d1137e11f4260893c819b013420d8007042a03340ae819f174e2b8c16583910f4e098e0fe875882bb106c0d18321174d033610a804d0836003c003800b02c203840ae80cd03fa0dfc1e883dd010a02040ec81b104da04a41318391045607e44534263826608ae1e2826281c3001c005816107c60214040827b01c1033610a80070596013403483fd001e057423e81fd127a0c7434e8383019a253430f83d706f5085603483fd07be0f640ae847d03fa242a108c651019a185206dc15d03fa013420d806907fa003c0b080db07b22ce423e894d1292067c1958333127a06cc54440db82ba07f4026841b00d20ff4007800700160fe40b08211042a020404281d9036209b4115847d071a036c1e88945025222ac1e18263849e1a52115c1fd00160fe44a48c13132e0c5449e83c70796253409983830515085603483fd07f20f741eb847d17962522108c15d03fa013420d806907fa002c1fc821108fa0e4406d89390f42067c1938ba68423013420d800700160fe44a487a7033e304c5d382cb064e24f20aec06907fa057423e804d105e067c260806907fa11f4417841b001e0584359865b036628cc412838110562ce41bd86a1078e0c74414415d809a002c1fc837f18260f641e8882903f220941c5815d105613041df86c483f3067c18e8aaf0d421a7c2b884b3154905761c8882e826b0204070c1d90361013e03483fd1a59013602683e100d204b41ee83d707c60ff423e83f9009e10d40cb8161085e076c60f806700f204e407080070596003c1bd8b1d0cdd03861fc800b062a0ff4007837b000e0b2c07081fd03ea20ac41288290ff20f041c086ac81c30fe4005831507fa003c1bd8119026603844a681f3109103861e080e08267200c0f988b08233210c0f9894881c31b14356869f0bfa098c26183570bce161c1948383105e200c6308249017b152428f811e809f01341fe83dd00d20f8c23e83b5009a0f841eb83fd07ba003c1bd8007059601a41f1847d0cde013c1798c9118a9013e4a98955070a20d2026c069000e002c0b080bd026604640fc804f01c219bc09a81d7036606c451982a504da1b3c05a83d30cd602041aa804d0c0619a406582b7106904d603481f901c219bc00783fd0266046423e804f0cfa02f4324819d026a2ce40ae895f0f6e212c1c18a3312a90576337800708ce19ec20589bd05e60e1c1c28952826b001c00582cb010a1eac3db83870ec103860278133023201a40fc867d04d202f40bc800700160fe460983d907a219ac33a80b5048a09843248085033a0664070815d0f6e1ec4180866d026a14a427883bf095e1ecc33f838b0f56))) (q (ReplayFast.packedGroup 6 0x10845dd44a3946a07a21acc4eb0af216141ac8c16894300544ad448f888a07dc0fa875486fb11841be4451878615740d440bd93f2093c05e42cf944227320b0c161059e218a219c53b05f62ef438e818900f601660878058859f005c29d82fb177a062459a416182c22764435416182c2219c00d831d059e01d4432802b0f8202dc38e818900a2043e11d810e859f28ec53f82cf141a21920b0c01b02c210cc2738549177a065c62f88608867017c0b784b90026219406e802b10d21f04062834b18850d8618e8bc082df0ac4433836110d60ab443182b310d20abc432816f08a22de20b7c2af10ca0ab4431836110d6100443782b110ce05bc15988691a360dfc601436186c221b41568863056621a40b782af10ca0ac4433840110de129c68d840d06fe0b9c58782be86c30ab443182b310d20abc65c886482df0acc43482ad10c60abc432816f08a2325a0b7c2af10ca0ba41b088590fde123c43582010406129c15788650562219c1fb845917be06240b781830e4610cc155802706322cf419f8a3a891f0acc43482ad10c60e0c1588c0310cd0d861598869055a218c1578865080221bc1b083830fdd0d8625381ed055a218c1b0886b081a16ec5ef4361855a218c0f682b110ce2784557404b809605b416985370b260d82246c5a9064202a42be84fb1589120e02d80b70be10b1e0c482fb058d11d601384e688d70bd452c446981423104051446785661184586445383460c845174099855e0ac404c834e88a32b7443444458f1a321c3d341df87be2a720c6c4a71776104c0ef818c8863118420e4429871e2b6a213c31d12ee0c1a1ccc4c10731107e1eb8080883b030c397440b871e117c16282c313790b76176802705ba0c241ca83bb057e0dfc1bb43fd8a2a038a05ac05f01690fe60018bf487d701945fa43e9971600fa1f2c4f70a250f2e5ae81b4877b0ea466d43b7877e33621d0c3c112e6164c2b6439982821b82110c24b04410e3615889e686bf2bec1e78063013a30c204ac0230152025426f435985ba0d7c1844357800a0d561d18d2e86730f441bc432994c20f64501431b865e2dca18bc33b0a750c5614f82a703890c0619381a1084d0bce00f85bd02e607b40bc8ce300860dfc66e42b787c2049a145c1f5033a27ba141c10f00ad09a61968b7282af049c0ab812884c30eec55a42118422221c1d2895c84230e8c1d3888283c30a6c0a94145934215440df413b88be2a3a099c29909a1026e1c582c505ce09842e48007055a0cfc16f8a3305962a3c001801907ea117c230831507620d3c043826902661104222809b013a070c0f08145035a268c09d8252828b082c1088145050507862178bad086505160d981d90516051415b88a0828b1b9c36686db03c2051215bc25906421ba4375428b8dda1b9425a86ee82670b7c1d8834f02662d0405f844905461342099c33f013e051c5f28bc50892113c10881330507223c4558c25117904ce1418895116204cc60088c48507076414187710efa30943ba428391420c842d484c1163e10a2108c8030ffa2004108875284d30e541348c4f004e1b7a13cc585141509a648d881912061e4c097824d078a282c290811e84c32a141bb4255862208ae00182ca842b262c5cc82410959084626081a104aa170c4cd819283f306840b685370a6625cc4b18569019a0c1a059c4550a1202ca065c2410555032606480cb0ce107865dc852e83b318043b881a11125055e1478156835b27544f440b386b602ca0aec19f033a1eba08cc97f131a17640f4836508d612ea070c45913e1036e4df8bb2819b06842e184b3032502d620c832f16d501b625e8195099606e45004069828e03ca027c86510de0e64434404d86760b2a025c9eb02d9003e4f28154800f013400383f9009e0f6c1ec800f00d210d405a804b02c201b447088ff03ee2042036c00f00d20fe4005804f18260f6405a804b02c206843268321023101360278007072201340b083f9009e0f6c1ec800f00d210d402588d2809b003c03483f90016013c60983d9009605840d0864d064e0c844724007809e0f640078069000e002c1ee8085009605843c0400f809e0f44026806d0456003c02783d117de0fe40058c1302b901b6007804f07a201345f7800b07ba04a405a804b02c2222c44a81f70fe901a602783dd050501361fc800b009e304c1ee83d10096003c094804d03c21a52027c04b07fa003c003800b07f2058403483df07aa0f8c165831506f6013c06d86ad00da194413d800f00160584066406d80d20f7c0b0804b000e0b2c00783e307fa0f541bd804f01b61a74310800b032e01b404281d8809f0ff4007806907aa0dec1fc800b07be0c541f1804b02c2013c26380e1035a06cc0948bed0c4a1a7c32a869500da0962034c16100d20ff423e804b11aa02d40258161174623220f0c16118b5076e0fb88e083b31e3405a804b02c21d540fb878282bb02d402581610233237447b81f7101902d605a804b00d20ff4007800700160fe40b083df07aa0f6c1f182cb062a19d41bd866f01b6131c066cbed035a04a205ac04b00d20ff4007800702c2033423e866f016a0f841eb82cb06f6036a05ac0cd023202d209ac81103421d5208cc069001e19bc1fe847d0cfa012c0b0820b02320dec1f281ad01b60a9419b80690c2e19bc0258161026a) (q (ReplayFast.packedGroup 6 0x29623480bf15f20a8c05241b5817e07745a082a914e9054e22f8b0c808b27a403086e30142074c0224135968a0e9c1bf8ab306f9045e2c281528177093c186400b88320d1c00582e5072a02ec20c834707f2045c25c85f505c20ef412c8409036a2fd403281d90016346409a844f05ce1dcc0d988a0826b226417283950175045e25c85f5001610641a38117026a2e740328cdb072a3464187831911de02ec3e28777116e06844fa84730e510c361e18a08826b0d1c2398cdb11de14bc65d800a823b124c5b6411787d6002c66d8117072a23bc09a89d7061a04743df430d8052213209ac34708320eec1878319068e045c17082e711de213453f811d80521f0a05dc3c30175045e00583c3068e10640058cdb072a02ee1278b871412163c265896310a61132005c3470832002c18783d9022e0d1c00580bb08320c3c17082e7063223bc239852f14fd02ee1a3800b173a0b8420c830f05ce0c64032805f022e04741fc83bd04b20cc41ef844f081210140da8135061a11fc0f685f6801717d405d8bf5068e0b8402f83f90832002c20481b582e62d740da400b97ea336c1a3800b08320ac42238bd104b104d61868135033a06cc460895f049e2a9c423430d91f61e241b481a1062506ce1938312826b1ed43d9877b0982067c21189f8817704d45fa800b022e047420c82b101760ef423183fe81772fd4032820b00be17d40d98135022e04741eb8347061a0eec477839908e602ec26c87a30f6a306c3d944d9833a1b4c12788ac8733237c1258562826b2fd41ea83d1068e0b84005841911de0ac44ff825908b6101423f8c4702690da647d83270f110c4e58c82bc84b30d1c20c844b0266111a08ec3c7023904d626881c50899047608e8369068e274420c84d9195e23bc5ce830f17862b6c0a8805f06320cc417082e707be04d412c8313199a1f1a189c20b07320c4c66687c887331dd40d084c10bc60af2189c2130982092c37a86e11362168404981a10e95096646388c50efe22c410981a115f904d64778419068e136408e8369195e2b6c4e88151173a017c187831906620b8417383df026a2f0c15e8ccd0aee156c1268aa90fc104d6105813504b21e943a783990f4d04d615e85710aee258c54d89f903421f9208ec369068e274420c84d9195e0fe44778bf500be0b840a882e7078e0c3c56d833107be0c6408e82bd0ae215dc2ba89630ad2156c1898547049a07a456889f9026a18022a3c76f04b22b444c08766862721dc3b5887909820c0208ec20b10aa1efc3b2884f10ae092c26085fd0dea024c3704117823a0c4c1b48d19078e0d1c4e8841909b2214465788ef061e2b6c0a8820b0c060cc4440887f09820f841ef86e10db2045c37c43138bea0d1c20c8547061e0c4c1dd806500be34644a987a9116a068412781930a92147c4c888328a8f0cc418c834711de2fd425c8d1900ca254c3f487a9116a068412781930a9213fc57484730e8504762fa811c86d30d1c20c8cdb06d20f64187411d823a34641a384190a8e18161e3830e8a8f336c19983a301ae23bc20c834709b2054418c8caf07a60f6456d83df0a8e180e127824b114d151e2a387eb12ae1f8c49d45478c06151c3a846038416180c2a3c1a10a8d180e3bb83990f59151e0c985490a8e13fc4bf86030c0a229c4b3879e8c0b07a455481f712b1180e41c8aa9104904761a388ef0c0618145ce805f00ca346445a87e90f52050412781a10326152428f811d025e20ca302c3d30c060d1c20c88ef06260c3c02f80650776346445a87e90f52050412781a1136d180e68c895283b729b415e4135826a06840ce81da8c0306840ce88fe8bfb2c4459645f79612067c0ce87b28beb0d1c59d80e102660d1c07082b117ea336c0058bd284cf07cc64f41b59386099c0da45f384060aaa242c2f5143d075e68d8c79153905a61df824b090a092c1df89db090e282201dc5490a8613fc2ba853100e20af401d81688197075c06545f1802e05ca2f5cb7307a610b22f4c3bf1225179e3ce84010f251796075809e89c7067c27145e1955e0c742f145df88c234ba2e8c58b15562892168c2d1060917066778c7c8b7b0c7c61d8bb48b7700541c645b989c213ac2b781538aee2bc2076c0ed02a5166615789c480f701ec50345879676170412bc41504ad15b603f8081032e32022b1c85f1122264c3e8455f864204bc654455d824a0f5c0954557804e1cb22a8c0091826265a1fec14101fe0ff453d452f8a5a1f0401480230e4514b601480250e35039e10980e68a5731ac412452983e6260c63e452394ee27e228bc3bf0afd144e09f809e8a130c646144507863a2abc15e837f05ce1082278c45b081d128e0e781d318790a2612584c1094505161448144850700641414227844e145a1f4c02507d113be679884c898f105456542cf870a0b3a262c2b1143904ee1c7813a86af11841ab44c3894e117423b82771a350fa607f83e8896b001423544af8426246224ec3ad0939123e200891888db0c841df897c888b0bb4059439f849226121cec4d7138d059e0fa846d02cd098e2578943104e236a117c48f088a098c3c14107845e041a09ac135033a067c3b0404f809e0e74491839b12610e761ce839f123912be25781f303ea20f2257c8f1101512ae44d84a588022292083cbd5077217440834421953a) (ReplayFast.packedGroup 6 0xce406183c9061e0ddc41084c71836207a02ec03b05fe017408e824903761f2c6838858837709240dd852f181a11cc1d1833f037a1f0443783c513320d4c047848719ad06f601487e11a16282a0ddc24909c2146c0dd87c1078a340c09041bb8492139c2a48193032e318c1cf81b909d616142c380cd0fb9017601d805d059a1f2c42c87050e06092c014898509ce1bcc0de81bb0a9215641078213032607a412f84030ac9026e062840a80bb00ec062809b14b634bc230845f00ba076204dc09b14c611cc328409b818a0f245f7805d0746026c0ecc28b0496160c0ec802910da1da40ce813083b31ee43ef8aa70e99026e1e480c508d6026c00181d88ca314bc06283c917de01741d1828b0b07160c3b482670fdd160e50686f3063e084c3ce428b9232218c48b879104260a2a205c3c917dd00ee01d82ff081604741d28c3713a20b9c19f8a5b078a093c4cc8901084e0d4c0dc88731211102e205803a8a570f2404d440b93a20cfc61b82e7074a030c52d890107920c3c5338377063a131c484403b80761f3442d80cd111603143e6885b005201c446c83c900ba2fbc3c188e3063e312c403403b85fe00ec205811c88a70f142bf440b8fa62184066c24f1a0d00ee01d87d30052218201dc03b019a0e2c53240cd818a0acc312878f198a2402038c0c505ea11ac1c58003058a0f240ec403b8e6200ec17a84eb0b0a0b841c5833f135e0b1201dc0c500760f2402e8bef0f3e24f40ce852a8077017427084fd0076194420a8583045e1eec0ce831f145d00ee20587d30f1e24240388453063e00ec27f85b1019901c63e9878f0152067418f8a7d15e601c202ec05d018a04e41e481568b470b2c1ee8080807b03fc01e45618782092455c85a314ba335a2a7c54f0ac1195603086388c970b9c3254045828e0112328c4eb0aee25a411b896a8c9f13ac2c2831f153e29f2326cb3b1432095a2e8c5d1173d18e615686388c970dfc5ee45098a761424530464987822ea2323c01d08d5190e629837f05960c64605450986fe14220aac2a102a90dd65df833506e918fe1588c430c3118f600e832f137e2f2a31dc0270e4d18e600c80128c6b07f46704631804615fa314c0231451178618f8b808b770dfc670458388be16ea209c31904ad0d4e2c18308823b227408e85e10c5218c444d841306a5122e0c98b07130d0d4e4518353070a1fda1a9c9cb16c60d4c2ca44138826228424588888c63025c45182f5077e289465587f68c531784444811d113e18a4451862d1142306c44b462d88c213ba2f0c89d023a18b444488990bc2226c64c87f68bc3178418188a28bc30abc22e85e08c5b18b444f462f88c216e2316c11d08c20acc444862d1146225c60d862a8c5b04744448899113a118415985e18bc218ae30b88a087cb29841f2853a812f0ca417a80968c5311841c78a9d07be0f54547439988e60e64606444388ba16ec59f83a9088634320eec5911395001e00381dc808b001c0224627800e27721c6c0070719128600384a088cf001c23341ad800e06b2262c007098901de00380768c4b001c4e04621800e3492303c0070c0d187e0038ace8c3b001c4ad4567800e159a30dc007179918660038b9a8c2f001c5864615800e283a2bdc0070af5184e00389ce8c23001c52745d5800e1752306c00713d116ae00385aa8c0b001c4ff4601800e26d20acc00702b1004e003801287ff001c1ff45e1833e075e18e81d706fe17844f184bf03da0fba2efc3a70186177a2fbc00308d502fe17a838f017e0f4c16244ef800e0ab4586413388ae2a4c206411d914a047444e8169112d038607081331675047608e88a4892315d411bc179032e115c4a0825683cb0c74691411d83ca222444f8491000e0acc586811d08be0a443f3823683cb222444f81e509232284245c897184a1fda0f2c1e50bed0cce44281930372065c2c341e59112054c45188970416092c0fa841508b20ccc0f2855309222d2a199c48b090e13bc1d2833317ca1bda0a9c0070566054a2fec3a5067117de200889a823b04745e2442b882a10aa2fac1ed1391178e1258bfc8827001c1568bcc85f3065c12b4237846e2f7a0c6c14d013d025e00382ad08ba129c4ff818d082608cc5c64075802e0624239807515860be404b8b1a8b77001c4fe4547894e151c68645a594c20f6429d45a185be0f4c4ce433988be030c19c89608ac7007c235454789360a5456a821a86ab11841aa44d993761692265c0070b750dde1d280c306ed12e60f98cf8892b07cc36e44938802206223fca9509c902563ee80950f310a9e3a0812a85470a8c153825288d3092c485444f833a2bba211c5e91221107e102847a81eb03d424a80f28817067c0ce87a4801f003c07a43f988c2304c1bd41198232267a1f5c9f707cb0c641bf89a8877b296c5318399872a0cfc4d24311874a0c42086c111021a08d4199437580be107a1b4cd1707aa2eca1a3c3d5085d0cce061897a866307dc1444255878e026c12a425984b218141e3809a84b309641fa838b150d0c4e062830e8623030c3a3430f87a60f641bb430d849e092c45442e5825e02f216fc38f08be0dd212cc25906560b7c1c582c484b30cac1c583c704a9029603183c706220ccc59c80c50149077600d838c83b30f840ab41d3871628ca072c0e507ca010a05fc2f50815))))) (q (q (q (ReplayFast.packedGroup 6 0x28c05d825981ba240205dc0bb023a06d405182af0c4a240410a878e836b06d4051c0750652028a117c24b1945028e11780bb0422227400782af1222233c04886250f2a067440d80a3070630e2117c211001e2492108c329042208bc1cc800f055e02443128797063e092c03a847311a20cfc661422f817601d408e42118422205c0078913055e17a4125822f122a186c48b8b1d18e108be125800f0bd2244c61288cb002e2c541b94211817622641088919001e244c157881703e617a4125898903d2218c2aa861512c61e44114c19d032508561df831f00762af44d3421180ea232a107c02915362a3400085850a9213ec10741818a6e1d1205dc3290176060448241f98706037e1268450817702ec0c08210817707e410a858d01be0604494818103f2110c4958c0d072a27ec24380ba81bf07e406f818110cd08560c08910842301d446741f9801e24940c0c329030106ee02d83d307ae08a20c0ccf700ea06045db81b5801e241a0c0c181176e003c46881b5078a09340dd8b3f179e0ea419f82e714d60c2401d857d0b0225bc28e897f0bb20afc08f8b2313022c9425d41bb849a003c3ed800f1a0e21a20dac24d078a003c239833f061216044bf85d9147224c20c0cbb700bb244c007c05d074a2844007415795022ab202ec00f19ca01720aac12f019d04361e2824f175503a61e2824f132102960cf89f881470b84467405d81462184051805d001e24141a68a1f090a33dc17389010e6203840128a4b1211028e0078a1f05ce33dc242834d00ba028c437892b12321cfc01284eb01c215dc51889348147003c50f82e7090a0d3402e80a310ce218c12580e110d60c745188a970ae215bc0c98cfd033e0684052884c8147003c67b805d0426028c5fd86f28147084c0078cf7090a0d340868061013605540ab80e9036a028c0dc8b2082af092c37989b1004a06e43968b3b18361cea086c21304962aa44d885590aaa06e44b98b3b02ae288c393810d0e75055e44c8915078a2c9c67e415589b21cf208dc15503e60a2a086c31d19f9039e485878f102a326c46440bf832e0bca052c85901d21da2038c1810be1017600783490a4a11cc1fa80a480770c7c4bb8a7c801f002c199800f0076007c13c403b8076003c0388867186e0b9c4828075083a0fd439b802300ba244453f84e7172a15242ac801b0b56174c44e4071801e00ec48280750e6e008c15c84e712560d5c0fc400f80160ccc18980bf001e0434189803b1a2223e2007c313021a02fc189803b11ba003c42e8a5b00e20e54073811c817f0c4c08680bf062600ec1668d1106520bd452d8749186e0e54108884500e206ec08e40bf862602fc086c32b04b102fe18984b509020c4c08d82f5017e30dc13c810d14b6000c1b7836b02ae0f84162411b89020c4c01d811d04160ca417a80bf042a30dc1048279021a296c22c801d02a20e2c1b7872b058a0c641f0811b076a2fcc1174353980a2e4a189c313001600ec482433380761f62189c03b00161f64189803b0016233a189c313074a0b8c17385fd0076002c125833286270c4c01d83398016219a199c911125226042ac857516a2206a189c313018a0d5401d800b057224aa189c00b0076233c01d800b023a00a412684e70ab20b840f4431183e62c8a187c46107fd0bde0f98c8285c307cc40d428b83ee23520aaca551009043610a861105ea10ec170405d81860e9422c830f098e10bc1ea8376801f274406183a505ee0174007810d02aa044213cc38b13ed083e2d48321165a0234562406d867e01b20fcc5590a920c4a0afc5590a92092c0c981e9032e348204ac45f0c2d00ee01d809502be158c480409582be00ec03a8095063a1f4c5738730812b07e401d815f00ea1f4c39888610046274404a84eb067e09e444b41f9807601d42968c3502be24240af803b082a11640fc8b0b0f1d07e601d80750a5a33120afc03b03f2057c188833309d6083c2ee828a866701d42b18a530fa90c46688843110c50a2e1458c370bfa0bd448b89190982092c3798487096d083e0fc815f041e00ec61b89d1012a0bd419f845311310a2e2b1886282bf00ec03a815f0a5e30dc4e882e7067e293403a852f13a20cfc04a828b06661f0c12583108667008c55b872706230f144cc88eb06a50a2e39d80230fb9057e61a81f909d615dc1078c3713a20b9c19f857f0776057c1bb420f89c2258c2758585041e21aa04ac9d1067e030c1d280750b3a0f2418783770622131c09f80950e7507e601d80750a5a07e427284e112fe258c14583570627092c2e7428b8ac6095625786f283f300ec03a852d04aa30d40fc4255807601d412a425f88c2185a074c01b0af501d6074807484ab035c29784e112c613ac2c2820f84960cca0fcc03b1662092c27386f30a921564109819303d224d40cb81ed06ae05da03ac2af002e01d400941d98046178a01ec025007906f619081f88377008c1fe412186560952047c2b30c4d012e1c0804a80bb0e94189852a8077017401d82ff037604741d28c0d13a20ce419f808f0f961cb41e28630811f09241e28a0b133215fc2c0851d12fe04844c0808f0fbd06ee02e803b01860e9452d89d1067e0f241878377098e0dfc0dd88cb19ce234a0ddc3a507920ddc061830f098e303412581bb03e630940f4873b0fba28fc2ac41bb874a) (q (ReplayFast.packedGroup 6 0x28cc686849903da0dfc4f64201849616a20c3c201030e05c233fc2910da117ce00d8ad5034a0e340bb81830be519f61ef847c8cf706145694679847e05c203dc2fb03122ef429d807b14e519be159866e844320ec5de8197044119d60fb8385051119be061861e8cdb024430e443380b6319a03bc2b308662ef429d80c300ed18c60fb838705110fae26083ea871b006c1c643c983120f2431845d383da174a27cc45b030606da256c457081a061c25644df8632345205fca7b09be2bbc28684f9017d19ae1c281dc8cd3007c1ee83e10595199e00b86128cc70f145584501822e14042af465d851a01c615581a500e111c61c384708797005c0c483cb1779015616380548c63005c0c4871d021e18c202cc189177a1c7417d853b00f6016202ac01703122ef417d8b5d140a0152278c01703122ef42538b5d09e2325216fc38f1a562a6406183d305be077c1d845dd874e1d1a15cc34b057101b6273854909d6177412583bf00da145a32dc24b196d0e460608606866f0cdc1c882ca875f003c5088045075d16a636e81ed06e1000e0018b2d064216a40dc8b531589196600f8d2a869b0c7c5a74045855e287c1a6804481c30d2c0704651977a2bd438e463d8832189a2c1c31f0b0518c60b98b5d140a0142277c18909dd0c3e159830e87d70fac11746278566118458245c3832e31222cfc6dd03da33fc0bb439789ca138412583968b270dfc6894583849e0f144ba42618aea25cc130450787760dca130c31f04c229f2277c4ad17bd0e360d28172831b070c0c6438b99fa167c591437d88b22d2a153c061054d0da60fa852c8507062417d8282860f25cc2c983071606272a0abc2b502ad031e0b180c6837701941be4135802a06ea05dc2ff017504861c581208123003c0484119818604d202ec7cb06d2046402e88ed00160e3202ec119119a002c46783bf100a01744658b9f0b2a028c277405d8016233c194805d0e5913be520872c874b0e141d243e5877e0f921f5c99b0b850c261df83eb154104661b488d10232141c1a183bf061216044c684ef11962e7c40244ef8802119468e8343005613bc4698cb116c61e042bec37f1465141e08c84f5098a233a08cc36911a204644658cb911a904661b488d11192141c46a88cf04960d0c1df81188a0f232428385410f01141e125802b06ae08ac469436986d2131e00788cc86d315f420c850684570cb422c84c704560da2283c5070b0613d2312c46709e915f628388c909ea233c1a1846109de234c125862503a61e02283c00f119a189c23082b30a0e163446745078c52234c465802b03ca15f44b785ad119618a4469831d0c4e141c46a8c4b100918a62338627801e13d446643d786fe0f5a312c321165512361a1848c8b570cb42d5800307160b2a2fec4610b3917c60ce89de8b7b0b6416d89a48677007419d85bc8bd3100443d44c9894e117c23b84c30991178e01583430a2d15160f4854518b1176e01385d989ca26341df8b0105ae15fa2b2c1970ac9174e09680ce8b9f092c57745cd849e122a2e0c34305da29322dec4c7059516ae22c83688b471064302459d8562163620c83fe8b0f07d4591458388c218422bcc3c51321159619a82568a83106431e4533875a126a296c24b191514ae125819f15dd14962e689808a431064047404180460102026c01d009913ee0118c9e808302a402044e98016028a26cc3c505c912ee0028a42896f0c7436b44af878a33f418c8442890f32d41834473804e190a108c00503d2263c2ac837f12e60842229c0c10239110e0028009049e27e45f4811e887713b4631443184960ff220ec24b04510e361c688de88170c7c36b440384960d5a1fec1f319150fd60ce8c7687af07f467143c9816e005462643b5816e005402842e5833a0b921d4c12f078602f21a9c3531399011e023811086e7030c1b943a583ee33821d1c38518b90e661e28a7d0a4226421c6c03111e50ae615c86e287030f145d4437d818a0f341fc437787ea15642ed81eb199612f216ec5790b0a15dc16e4373874e0df21b7c0190676016c05b85a286d70dfc198435789d2328a1aac24d078626421a4c38516c90cce27381a10a9227e206dc0050012036a189c41900be0f1c1fc42f58776330215ccaf914250a2e00e838c836b13ac0da421195760c1a063c0c7077a00c20dac5950b0a0bd452d8a63072a0cfc50b40c7818e00c40b4824b077e2e5c41140c7923205a4018405d877e18a201ac3830b821504288803509d500e60da8bce8063003c468805d0062003c3cb819d05fe084439c8039004600943ed8869103a07cc0b6853312c6064c1228b848073099c40e403180622f2417f82110062017400e85ab0572003c4348a230a6e24b4523881c80630c4c063800f12261e5c18f819d0b7a283401c803114dd031e063828b001e20740f982208517065c59b40c7801e20744898ced1259017600788d105fe047402e828b001e0bd45458797033a031c26d428b801e09244968995018f07cc40e405d801e0bfc08e824905160c4c063805d103a07cc0f48559144600dc43484431639031e007893105fe2dd406383230fb5031e1248a3f0046176c06386f286270bfc10882b9801e1ce2145c2ff023a003c4968c630a92337c4894279863e2b9a051c0a3017624120daca69167d02ee1948075036a) (ReplayFast.packedGroup 6 0x2dc04f814d016211240a880ed01e20ed4203849881630ac408e82b3055a0abc21e83cf04162dd434b85ff0d7e180c124830d01621114213890482a302dc1fd83f7002a11244bc84968283026404e814103a22df20a0c2b10132047404e82b3055e019c01783b3043e013c3308141010e02dc0564141855e0acc02783b302de012c0a081510c65089e1588099023a0274150822709060acc158814f879e0acc158814e844f0a8404c82a504a2027415982b1005e035c08581230902086425483cf16ea1b0c33286970d12183c1dc8281044d048e07b8b7c815b0acc15783b3009e17ec34281c9015a0a1445d85048133004404c800d06c204d45be4099855e0ac419e809d002a026409c8011001a0a9c0934099801a0264147812300fe09b412942a7855e0034040809f0615027615382af056202741a742a7855e0ac4153833d816e0d3a153c2af05620d3c19e81c3026a0044153433d88820abc00683f705620054251834f067a020404187bd07c610bc0d8433d826a0acc1fd82b1002a0f8419e83d907be10cc616847d083f2dd41ed416585660ac41e78b7502c9053e5ba814e87bb0b8448243db85660ab458e83930d5d053e025816f029e152a119c2b300220abc1d580fa81ef02dc00883b516fe03dc119829304390be61fd8243083d09de15982ad07f600341c983dd07b20f6c0428baf08f108ce008810b046603da121c3fb08f609dc23b424185660fec157824105f214ca120c24104860ed21b0c13902510cb61e9808483a30acc1fd82af001a02dc241809f0526078424e40ef81de005419681c501720744626432d85660fec1578291099e1272077c011001a00540e081c3026a0aac09b80ef0865059633b864502ca195a184c0b7001a179424142f9846a08cc1da427584ea10ca149c00d05220a4c04f41dd9932206a02cca91126100a6014804b8fa6077402c87d5065a1f6402582af05f2163402e861b018d012e14587db065a1f641df87d300b21f543eb87b9173e163c2c5856f0a6229f43a6836100ba07cc2b68c7d0802012c17381790fc22e3c3ef41dd8fa61f7414587db03ba017402c87d5065a1a8c3ec41dd80b21f54196858d0fb1016619687d905161f6c02c852f003e0c2202cc05903ba0ab43eb84010c361f8202cc0590e360774232832d097a11b4297c05d03ba0cb43ec8097018e1f4a25ec56300b21c6c0ee8465065a11b63eb87d308da30420eec7df065a1f6402c852f03b90cb6196800b0fae016438d85410456009c3a687d308061f72196c28b0fb61f5400587d719321ee202cc0590bae1f4a02cc53b063229841bf83290fae0a2c3ed87c100b201742fa87d9065a2cbc3ee874d03462dc42c784bd0ad2301c3ef45f585160f943ed45d785161f6c00c8a6107ca0dfc3ec8391165e1f0c3dc80df0e9911b63ee87df0fb211b42fa85d700b917d634c87dc88db19b414587db08da1d322ebc28b0b521f6a0eec71b0cda1f6414587db0f720e1414581dd0fb514be3e9846501760be438d87d50a5e1ee40fb85d7197e33843e045d7818e168e2b1805c8a5f0a2c3ed83850f710be617c87de836b14bc0da458d85161f6c1df858d0e9a29f42c0898d173e1ee22c6c7d30f720d8614587db077e0e0c5cf8c030b2a1f742ad85f517110be614583030fb5012e14587db077e2f0418c83610fba0be402544bd880213143f043d780360e5a145c00f0fae304400787d70516001406180c50f821f4c3e187b9005a093424a839700b90a2e3dc858d097a1f0438d83d70fb2168c145874d1446175c2a4862d00b9168e2c6871b001e1f5c01387d50b461f7c5248c588b470f5c2d187d887af163438d800f0fae009c23082b309d615dc1eb87d518b216e434d43d78b1a1c6c25e87c11446152400787d7004e000428584610bae01741eb801d0e9a18b620e87d287af34ac4f983d70fbd175e00787d7004e007c1cb87d2897b1f4c5a2800f0fae163438d8027049612f43ea838f0fbe32dc3dc44bd8fa6092c1b983bb168a0dfc1d3800f0fae163438d846105660bb425e86170fb912f615f85710bae261c25e8d0f0fbd16362ef87c108ce1f7431687d508c2003c3eb82b3005a16e42c687d88c5b006469587df08c227cc1bf86b70c5a1f7235bc7b906621f4a359c2491a4d19e630d8922847703cc088823b0cf119b6013866c8d5b100448d423f847608fc0ba4069818201a234fc02d0d2a1f5a070c5fd01c104ce17d8132860f057c1df83068d3b1c8c30687268cdb008c3eb43398d3a219419c869f10c6219405d800f10d21ab418f8769003619b429783968d5b2d3c3f7469f90b2218c432800f10d205bc00588670d3e031c436861b10d61a8e1258b768d43003c432840108ce21ba34fc8650d3e1a7634e88648d3f0c0c431469d86721214194852f001e06d4434469b8fba186c3ef4699984a1ee234ac02b00522192348c00f00622492292c3c5049a1492346cc6d0fb518ee247890e890f18ec44d405b816e005402d83c5049e121a345c05d001e1214473456d87062e9228bc2fb171d121e2b6812d023e02f428e81970b02121a26fc51709d6139c26f468781661afa26fc33f0b0a152426f864c8b470acc2d1400389ce13ac27085490b0a13f400142c387760b0a340c01b0cf6069468080708c7f0d2c31f45a9894e11742f984cf06e2))) (q (ReplayFast.packedGroup 6 0xfc15a88cf0142249c0f68b890f2a03741c18abf09da156c27581f9049607ac5fd889d032608344338197028e08ea01bc00f124a028c39b89050706338401b88670ab207a40f38abf0492083428884eb113a034c01180fd00d2012a01ac0a30e6e2414007892507ba00d2050c9110836058c06e87370142246c15780a90c3e2e5466385b481530e0c025803f004613ac4948be70b8e07dc5728cb681433264488409f984a2412020cc99122216945a48403124d00fe025881b0046173c01184eb0b2a233c04f8911173e0e0c1b183e7072a15dc00084f70e221c3c0cb80a100361e54054819b015a010415d803f045a05f4192810507e502b617382ed05c6246a050c18709ca14342738ad102ee05cc44e81ed0406060c6718a3d01a60aac433820d01fa052407c409f80460276273815e81332e5436b4093903601e448883870662241203cc90500f2022e467807f85c2300203cc07912561184482881b00fe022c494824b066207a41bf8559168a29844338a230e6d022e03c892b003e0e3c0ef8a9880ff007c0f681f712520e3c33e8a9880f3003c3564071880224aa02bc46b1235014e253849b052a3432006c00d0c3101461d985ca80930054009800d802a00bc15682b300a6058c00682a10446061411f8b610cf62d7c1da8051032e01e41c98b1d046208f45ed86230cbe1a0c30486410d62056c14281c709ae0ee40bd853f0a7a146414e810904ba00a4577400d855e0ac404e807100ae00345f182970171003602982b300ae012c157809d001a013c1d9807102c20054319807f0d4e024c04586610bf60a4434280d90c160124087817480ff2df402bc071038602dc0388293010e0abc04e82b3001a013c1d98067005e02b4330400d80e202740068057016e01fc04f814b03a101fe02b81c300e3014c15982ad0d020694038807f01320c541c98b1d0cbe1a3c0c78652813b014c04e80a107ee02bc058829705362df422640b1814202bc00882af056202c407d8291052a02e61a783f7089902c60508b7e815f02dc0a68293046502860068057016e063404cc053002a0694038827502ed015e0298057013202760c4838c81330abc1fb82b1099e0d3c226407f80a600540d28b5b00e1015e02982b300220fec00682b1062a015c03882970cfe01fc0958b75094e0f6a03fc2b30022003415883cf0272049202bc053062a1972029c3f701320274029808700ae1134223831503aa07141508297051a08141598011001a0ac403f8b83079d01fe15882b3002200340958b7506e20f6a02bc09d099e01fc05c801500ae02bc15580a100a6021c04c82b300220034158813d016203240948b6f16ea1aa433280930c6d032609e808700ba0acc15683fb055e0034158826d04d609c407780848163021c02e82b3055a0fec157800d05620f4c1e883d5016203b2057c2b307f60abc08584a9046a14ca02bc09d099e014c0438011001a015c1528253015e08645f1855d05660ac40a7811c815f02742678057054a094c00a84a900fe02e41fb80990142112c0298087056600441fd82af001a126c1d680f308b22dbc0d88139065a04a202bc09d099e01fc05c82ab002a003402b820901620f642614057813a133c03f80b905560054057805707ee0264050844b00a6021c02e82b3055a0abc00682b1019203c4042827b080a0fbc13b80ea81e3021c02e82b3055a0fec15782b107be03be1ec80ed88fa03ae58e86710d4a098c1a183dc819304dc60c816481632ebc5ab40af813a133c03f80b903160aac1fb80990142112c2038481002a04f405880af043502c604e84cf00fe02e40c582ab027a0fdc04c80a10896101c24083fb002a126c2cc80af81ae0acc156827705f22c7410486230d621824064810680ff0fdc04c80a10896003400a897908b2116c55182b300220fec00682b107be0f4c1ec83e108ee01fc0d8826d0252107a050c09d099e014c043800d002a07140e780b91879014e04c82b3001a0fdc158802f009602dc4b680a1015e284c02980b106be2dd42ff4053815e026400680b701420fdc00a844701da03ac02940ed87ee026422380b7013a0fec00a8979093102c615882b307ee10fc1af8b750d0d02be04c896d0386003405b80a1013a0acc1fd82af0482086c24e80ef03c1027604c82b3055e019c017809d010e02dc4b680b10766087c02786a70d0a17ec1a880af0a0a17b42c480ed0d7a10fc05986b881db0fb414384cd08020d12058c099013a25b40e181c1016e0acc15683f70562005450980f702160aac058844712f209dc1218b1d026a2dd435740b1813a026400680b717ca028204ec0b1013a0acc00882af01da042c1d580f105360a5407d40f185660abc1d58011043a2f9407d40ed813a2f94008809d01ea02c2029c05308120142058c09d0566012c04c82af0766013c5f186a70c66024c04586610bf60a6405c81c4813b02641fb844d088e0c540ea8bd7038a0a3415082b30096017415782b1040a02741d9804f0d4e1a14349867303c60f741a18902813b0a5c119409996fa0504058809d001a02dc04f814d09a2050404c80b1024604d415782b30756027400680b7013e05341848087044e0ab41fb8015089225e413b82f9163a0f6c32f86ab0bf21ad434183e7039212240a240b18282026404e83fb001a0fdc0338b7d010e) (q (ReplayFast.packedGroup 6 0x118a02bc041125e011404540539216092c020801900162484022891700a61cf4176802700ae1e6c1ab84eb15de24cc2bb8197163a104c15d40578016248412580530e7a009c03688d50036167a029c06d0ca22352020c0531146003c4908045122e01b446a805710da030c020802b004e012c39e866f002e2ef43cd8567032e160c00c4041801e2484275804100ae21b40618045122e1184233830f1266045c1b3405780a6228c0078921008a245c03688d5005a13ac6248577032e2ef439e82ed080224dc233830f126628c41b3405380a6003c03b892080a7003c490805710da00b40628045122e014c200862f126d014e00780531241015e00789210566011448b806d11aa015c39e80170c2618541c8804b0f36178400c4057818a003c490802f00ae012c0a385dd0081015e007892100ae01de00c85fd0081015e0078921008a245c2e0805380ae24ca022c06d11aa0ab400f8071126601144518053001e0484490801900ee1cf403c879b00fe1834246804a80ff01fc03b873d00f21e6c029800f1242009c0908019008a228c0628071126601b446a886d104219a405f820f048a2bac025407f80a6048400c8071126601e43cd832100ee1cf40078921004e302203cc1d300a501de029806d11aa01dc036805511a9014e2d2873d00fe24840138071126601e4029879a80f324bc03688d5016a01e203fc92f00da2354005807980fe0062022c07100da235403c8019016a04843cd8045125e0f0c05e812f104101e603688d5003e028403c892e814301c4499810d03a61e6a038c06d11aa08ac00c8071125e01fe183890a80e301c44908057882a015a038c06d11aa007c156800f00160ca449780190e7a01c40118025009621b430688a300f329144854071801600640078b4d125d01b603f80710e7a01b448b80a1003202a4490807900da245c03f80710e7a028400c80a9124202be007892f055e185c68f804b015b008c26f40a9804e100417686d709ce24dc18c854908ce1934497833f06b101b603f806d04560062036c07f00e21cf40368921001e24bc5a68023090a012a036c027080224dc233890b00da24ba038c07100320286005892100fe105420089370bfa08ac497890b122e092c050804b0056113c57785650f350286031834b0b5e2082038c07f082a01c4497800f00ae2482038c07107ca245a038c0bb00e2248204fc00f15c2333a04cc1c70502096c0bf408b80e2245a03fc93302c6242c08d8c0080f3031c485407594560062038cc99104101a616a84ea80af0c3c0204053834211a457740458f3606844994041880224da01fc2b5080200fc0058401123a08ac20c815d123e130448181f502da1bc429a831912fe2c5c591889a807f1a2c4664035833e069a00cc019124a003c48d804508c201c200cc0351222241401b88cf007e24a40fa8041113a0064029879519062d24323891a80a700dc4678905008202e444e40418082011601f8929006e233c482803512220ab430b80ae8083241401b88cf007e24a40568867008a246c020809f0f29010601a89110226241401f8929015a1fb401b88cf10ce011448d804103ea327a020cb4900561954025403f806e233c01a80d9122100d601b88cf00fe00d440d4037806e034c4884037807e1e54026892500ea24a40348041006e246a026c099007f013401f8910809b006c02b808b0856249c03c8929124a027c482403f80ea24a40268925014201d449480dd120a006c0b1873703ba246c30e803e809b003c22f891b10360264026801b0be624440548bbd02e61cdc0bc82ed080224ac26784a700a612641ca83a7041a039443340a98132006c482800f1236065c125809316922bba049c18915ed01d60b18093103602a401bc0750e6e00dc40d4093924a003c049891a8083010440d406980ce02640348924814301d4050406981d624440ee806912350106020890481d7036406988ce81b303642a48905011610743ca40d981b2012c2d2873708ea121448d40d98b4a28fc39b40d3920a007c2d2846b12362d241cb408b803a015c4828071009a034c49389250b52022a069c2ad1792246c200861b1255013603c838f009a249a00cc89d003224a46478bb10f2a0c5c4934019913a00641ee86d5066e249a05cc3dd19190266482800f123602e44888221013103260c4824b15ed02e602a800f12362d2404e40b18046012a04fc09f119e02c40ee8910816310ac49380b103ee206a058c289070a206a04fc465013e244419d80af9836249a022c0c1103601142ea80351221011648280a30e6e1e540578045009502be0fa84fa815b02b448d80a30e6e0e9440d40ad8736206c057892b0426286c0568928815f117449481f70a06334c2ca40ad88ba01c203fc07f1235027e40d890512520e1c0fe809f0aee15cc28885390ab6166c20080d301aa05ac0b681e903ce11bc13281cb04fe0e7204fc929070e0afc17382c10632027c12b8457081a105422c819702f2127c21784bf02cd027e04f892680ff1004495890503ba2494233807f124d026603882b30e6e0ad423086170131024e46780710126327431340a99932246a050c1dd123501a615780a30e6e241430d8163064600fa01bc00f124a0e0c664804b004613ac5388577072a02b415f4035920a028c39b800f124a00d401b81f71252) (ReplayFast.packedGroup 6 0x36c03a892d0182227c4838c6f1965024e049807500e203040618907113e0064468808b00e2030c03a80c1113e12d448e8c7b0056012c02d807500e2030c25a891d017b015463d4093896a01d403880c10186058c08e891d1966241c0f9809318f600ac02586d5191a24b41b78796812701d4659807101860bdc4834075817a001423580dd01da232c03880c30142030444c80bd012601d2076c0710186028406e88170182226405e81f3049207a42ad8074817b037403880c1017a058c07688990fee2da40f980f901b6300445040f988a601c2076c0bd020203b400c80f90742152463081990492065400486490742012c2ac856103d210041128285037e153c10b40f9820203b400c8071018602840028643004e142439840ed81f2037408080bd01f6240440b80ed049212540f98915004e31d426d8335188a1cca07cc0bd0202037407c8901102e32843c840f981b600d407c89091722207a07cc0db006a03e440a83a90f1d03e60b18249195a1b54271802703e6046c20081790e3e145c41140bd81ba03e405e8a831192201402e88cb04920c6c134842d0f02234c1dd8ca51366264205ec10101ba01c406080bd020a226405a80710182037444c8005072e01542434105817a00145648b8705b60e5a05ec0710182030c0508897102a036c48483c3020a0dfc4cb80bd0f1d041612783c306ca11442c7878f0a36258c197844281f3040403880c10186001400c80f9020a028444b810b08e61cc2085c105003201c406183e5014104160808019020a037403880c1060e2262082c00507422b4207cc01901ba0014541880500ba232c1e080f90c8604bc2ab810380b61e02080c101120603740818249000a246c48788190782291410881f3119904064818103000a040456888190a3e04141aa8792820b03744878903000a164c4cb4101920603740818249119a243c05480db132a247a049c005158d01c60388863020a041c0498861000a03f40578d0481fb1c745de81ed032e136a049c07110c60374430886910b2040465981f30daa1a84435407190c201c408580c5003a03f4049811d10b2318c5d8854319d61fca049c10b018a2134085801d00820924038810b001e03f40028ad109fe147c4b9809311061fc4653855f0aaa1db44b184ae812700141248093015e167a038c07110d5042e03880fd10ce21ac4348861060e216461287ee80e301c4083c33910c101c603880af05d203f4433846707ca21a2038c0fd10ce0014174846700e221a43218c8880e303f4433801108ce186c434866b00e103f60838339080203f44374107801621c42f480fd81fa036c0838859098a218407e800908322dac18c855100a621ac3b481098982068426e822e820f03f420c84c510c2014c2a881f50a5a1da2082c0dd02032134062886881fb03f408280dd06720402082c0fd001621f2080c875001e21c2049c861000a092404940fd880203f443485fd10dd03f606e886281f710642a840f9849e03e408f40bd825e068405e40f98a3614742c78581097503de25a891281eb181448c40f380160062078c01b0f2103be007863a81db24040cf8a5109b501d600580748063003c018890681cb240c02984150356233412581f51356065c1be40d385420aa40e28bc68173131c46840a184b2241a023c1330e7d00e640280390fde011c0638814808f201400782b501421d5c0d181d7008d028618e8101014233a438f40a1894200a45064039859a0284402831d102a00e406340a1903201ae007881d02020abc18e82ff141a028c38f80230096187c10a8756808f205c40e8053163a32e46118818808b208c00784928087184411c823d0462103c21c8498806f00dc000c001001e240c20085df12190006000800f120630ac4304001902a011c007890310c2007c000837f13e6118426940018a920074022800f1206000401ec1d30f1d000601680010a1613dc27585850e0e1c24050873105e602fc670809f032e091c12d81ed03f606445f58179008600f417882ef039201ac2b583410609011e007890310c200b40628897102a13ac27085850a36258c25780e90f1d00760078521008e0c6400e80b90cb2030c0628019120621840728896817300742908905003a011c18c852108be0e3c00780d3023a0f4c1bd80c3017103960168d0881a7011c06283d3085100761c78a61008e0c64290845f071e003c00e8659018a00640ef80d10955007602383190a42117c1c780d3003a15ec08e801901a30f1406840d3808e117c06980c31671034e12580d3015e0394075c495089e1d5a072c24b008e117c1c7800f0aae0b7c161847e81a7003c466800f01a61c841fe871881a7034c3f883f50eb9034e0f98495191600943b640478b420e3c162813b07762a6400e836d0b92148422f800f01a60ec41ea809b174211dc23e811d008e10140f68205175e0a7c21b821d01e604fc0728019121204343c740e59646093464240d98e4a240a069c38f02760f5454e40d199fa2b042c040b999fa16144818c5710c102be0168a5e815320640f98902814314ec17d83d90591027e07f80d114f5022e00f8d0480ff0924013859e80fb09b452b40799972014a03bc1f31802247a036c679123d015e0d0848a80a701b446a8045122e014c02b892101761cf41578041125e027c499807d015e)))) (q (q (ReplayFast.packedGroup 6 0x3d600284c881db001418940eb800a1952071c00505b90376002863881b700142dc40cf800a0fe2065c005022d031600282b68187001431040c1800a27ca05fc0050c0d02f6002861e816f001430e40b5800a159a006c005001902ae00283788027001400940a7800a049a052c0050251028645284010016226a03cc60500f102463c98327123d020e36b873e810315043cb407f856203d2038c0050c9d001e002800680d700142654051863e15d44b984e705a22d9a027c18908ae104422d83ca80872ef438e818907fe09cc0db84f908b20f2a020c3850c6900a60028158802300140308600801301ac40f4005800a00a423580430012169439a40098052010400c8009065614ea004c0090052010400c80db0086013c029801100e21c7c39d850316660d22020c02900120f9402180410052002400883070e59010e0218005005211ac40c804f00a60014014846b0022002403880ff070a0e8c287850b0b8a162c1a489cb123e036c00c404f800a00a4235801100120d7403880d700fe00bc0408ad50222020c40c80ff0122087c027805112450246038800906ba035c014800508d60eb40504083808601fa040c041000a00a423588cd00873354021407f80820014014846b00e201fc466802d0b22010a03fc071000a00a423580d715aa0a0c39a802d072e0042021c07100120e6c014800516e22c041bf801906560b2a020c005005211ac00880410086247c03acc251031010e038802d0022092c2278043003201d424a875680eb1504014406f8a821e72020c02901b600640208043880201c4004839b005200441ae83bf04960f9458089db0422335410681f50e7a01d439f4041801200a406d8019000a11ac00880710676092c1f2879307ea1cd2014c00901ba0d74014890f0016108c038800901ba00a448784e90e6600940058a29122100a60088071000a00b41cb8071005a002406e8817002212e4465401180220014235890308022434008800508d6240c0048071005200642628053187e2052014c07100120044002846b12060e6c58083e519aa1cc2008c2590013020c03f8029014a00244028071005a02d2004c08300e201fc01480a5005a031400480110e5a0174444807101ae093402080190c7e10b417a87808083093402e83c51982040a008c0a5002201c401680051a09004606287270122006400880c50b4a2264038802d13b2228418e8adf14fe129462584e106fe0b9c02085690841004606285a5113201c401680d7002200143b98091003232f418f84e1008215bc22f867b1a46012c30b83c88013020c038807f0052029401680c50012007402981f700de020405384a519c2192c02140a7803a014c0fb807101fe00b40028a7b09c21b740678ce10a2a15bc08a837f01c6265c16582d7135e0062040cc83111101be00e805303ee0294062807100de22240aa878080df007402981f700e200b4641801d00a607dc038806f05ce16ec5ee406f818a1004452804388c20074038800513a605e40ba8b5d0086081a004c08300e201fc01480a5005a00140378081072e02941768071005a0314004888900ba1e040978249073e0fa42d381b9014e144a040c0a505da01c40628005001202044448c9307d2065c0538c3c81230314048408185da01c40168005001202ac4e98a7f02f20c640ba85d3010102ae03882ed014e0fa204fc17913a501be041807100fe00a4052802d018a001446588990e1a1c2c0378791013e02ac0b980a702f23342055c005001230f204fc197192501be041807100fe00a4052802d000a055409784e103da07dc0f781f1013e13f40bb817500820dfc0cb817908be31a403789d308f609ec05582f101960e2413e8a150b2d020e038807f0052029401680c5000a205444b88c9016e1cc4041878f02aa04bc0f6809f02ee05d41bf819702f22bb44e9831905da0b2c480408380e200b440a80b70e62031444b80831202093c05f408380e200b440a80c5112e13ac2bb800500120bb41f48b55014e0c642e18082816f01c401680c5112e170c5de40a5801e240c00788cd018a003c44d824900e200145688af71446062439a402980fe003c014890309a600a403f8071001e240c06288971856152423380a5121100a60b1807f018a003c014811d113602462fe84a4805301fc1248029012203ac014824900e202dc00c80c10096324c273819f0ab22aa457f80bc818302dc00c824900e2324c3f18993033e0eec5df80bd8bfa24d205bc02909d6139c27285850a921474257409180fe00a4124800f00b7125440c40298492003c03880050052009401687350152322c4ca8793123e02dc1ba805b003101fe483807f017a024448e40bd81ee247203fc0bd11a2207448381f300fe01c205ec071005a241c05ac005072d028622e807101ae00142a3409388ce134a045c00f120501fe0168cf880eb12d403880d708ba129c2994071811601d403880c1018632cc050889f00fe23440f980930daa24b2049c071018601d4659808b0142244c060889f00fe23440f98311049a15644d584910a5101fe03880c300ea022c050891301222474060889f01261ce4002807e812701c406180750182227c04580fd0141022e03880c300ea03b44688093016a01d403880c3120e030444f80ed11a212d448e80bd011503b603880c30126) (q (ReplayFast.packedGroup 6 0x12c0158071072e027e1a1802b0036005c6328a3b01c60412038c467091d0126070805d01c2012c01580cc808f117c2ce809a805f1004017824b005a1054047805303ea26042ac85530aea14c420a830f123226ac11b816a805f0acc12f890c805b00b4024802f003a10042338046809301c4045801d001e027a016c071003a003c024802d013f014c19d83690f2500b6024802d00e20074029804b0802105418781d90e7d0126049808a805b027c0498415000a0384014807102c600741598053009200b403081ad1346051c1f1826f054603140d78434813f01c40b1801d001e022c0148263001e14b43c94071801e01c404f82c71199027e03882c70c4901c600785ab00e2022c00c88cd10320cec39a801f0496057c3c9859f0a3e03a43368613113501c600e8019000201c4215801f000a035c00782b302be092c1cb851f18da009c07d804b0e2e15e434e40718aae02aa000c0011191012620a845907a60d1a016c163023a00640fa85870a4a09241c58555097e0c644b18ad90869004e0768048800b01c404f80050026034407b841701f200b4007824b089e0c3c2f340f981c2017207bc02d01ee1e0420188d281ef00b4125844f0f3203c6612875681a3027c002802d00e2033620c808f00a610041258cb7015d004e009806b00e1030620086271231004e0388007002502be31e88228027004c03880af009601740ec80fc815f004c038809f000a00b4057831b00e102be290842d16e6014c1e683190dae232c5ff88988027027c002802d002601c202dcc250e75004e12580070e5a125438f400580e2027c007801300be016c01280050e69016e007824b06ba02bc02d80b8815f0f5c009c00f00e2027c3c98013001e1e4c007824b09ce2bbc2ac81a11552247c4918417061d004e0078071013e0acc1ae8113004a018c39a80130496005c05c80a9191501c604f800f015e006406688cd01a201c444d80c10226009449f86128183003c3c984e70ab2092c0af8aa9121e03044914071801e1e4c078802500e103c60078735002e1e4c568851f01d22062038c249001e139c2ac8aa912461184568801f00e2243a068c0af001e033446683d7001e0acc05e8112819b003c05780cd0f260674024814300a50336057800f01a21cd4006800f013e1a7c27380cc81a3027c51180cd8ab2092c4c0804900a502be024809f003202bc01684e7080215640af839700a600b467a801b102e208c3ab80c188c201c2057c02d0157046c67c409f820e027c00c85fd05d1027e04f80ab067202bc00d80170ed2102c39140af813e0ce4060884d015e0e5a060c09f01560ce41248ad10b3e1a844b982d9168e21aa055c09f10c60074029801f06721004350886f10d61184060836b0fdd027e3f7885903e61a84600886a81370acc22f8617003a003c04d89151202243c12582210e66009c1ab80f1072d026e159845f0c2e026c00c845f056602ac14580bd019a034444b809f1211034622f800f01a22284110848701b503460ab83c5049a0e64068879906fe2b5a066c7f70eae043440f40ab801e02ac00780cd123e08845bd80da819b0d0c015857f01b60f1445040ab912e0e04481409f902a03dc3c74077801e243c3c8891518ea0d0c658406d880224d2024c049003201b403b845f003a0acc0578115009201b400c8077015e0074159809f10c613844b180ab122a0e5c11780f08157186c12a409f809201b400c807708be027c05540af801e02bc3338112813f092c1598617044202bc06d8aef0dba21ac39d819703da0bb404f8170815701b4024801900ee117c15987ef005a036c30b881e80ef003c0838903023e1cd400b83970c26044a036c01906ba01b405c806d08be003c15989031032185c03b406d803a003c03680ab015e00b4089800d10c21fbc431876903e601440c040ab80da117c00e82b30156240430b801d019903d65238816819b14ac48a40ab89ca25fc22f80db02a624241258527103d01b622f801d056631fc46580db0c2e234a024c01900da0124426802d022d012603680f501f200b4055801d049e0f14024801b072e2402055c0f902a601b406680ab06fe0f1462b8ab10aee305408040f982a60074431886b063a02ac1bf866280db033422f801d001e006444d890f10ca047c39a800d0f26022c07c800f04920acc2a48559194a2aa4036411f803a003c487845f0566009406d811e819b0064091800f0516226c066886482470a2c00c802b0702045e22f801d0566226406d862a822b240406d86171211044e34a804a81eb0d7408e845f056603d4089861b022e006405c8859022a234a08bc2b30c36117c00c8123022e218408a8908822f0acc30d845f0492045c4358c2b061e129c1e283768247003c481891f022f10ec065411388be047407a8113001e0acc00c81171206041c49182130bde047e30b891e822f117c15984010c2e21bc49a8115805a036a089c35d0172216446488d718561aca07ac01d1196007408e800f10c6243c4808c93185609240cf85591552245423389188157117c00780f5076202aa088c571057a043e16a84e0821732e440b4105863e1c5a01cc039103d040e156801f0025040618e8157001a1cea07fc24d073103f6290805281f7206423a871e80931e446608816800b001402440f9800a098207bc0050a01) (ReplayFast.packedGroup 6 0x241c48684c50a82139c029822b0f1e14dc628890906660d5c07383bb112e091400a402b8032000448385db0019008e40a8001120e3264480401580ca19a4052400d8002003439c8015004617ac007c0190b7a003a011c0010e2e1c7c166873919321ccc37d86fd00962dec636803d00ba027439840158002003438f873919321ccc2a080190052012c1a1857d16c50036000800d009600ac011881d005a00bc02e8001002a0e5c483402f8056000425c8906805b0004011881d001a012c0158797005a244c03d88d104ce241a016c001056a008c3cb87150e260034025802b006a1a34275803d0aee017402784f105ce2c7415f4023801a012c0158035005a008c007402d801a012c01685e3003100b600685a508320ac4386870b009631b40358791008600f4465400d800200b42d28817006e207438086ff001a00d465c805309e22014262803d00a20062016c001006e0034016802f1226030c07580550032227c26c88d0805f000401a802d0e2a1c4c01b800d005e006402885490b8a00f44688bbd0e3a013c278819703da0b9c0298193007612cc238403d8a9214dc5da87450452026467d402f80020ac405a841916e6005c302831911a217c4029402d806e100464c85a5005a02d42168419002e0eec03f88cb00a60674167402d8b4a00dc0178017005900be0178900806f000400687570f2e32642d28790806b100439f840110460b340028c990b4a18ea001c321034227d402583af0022004c00140338002244a017c8cb00321074007854905b61f3a016c90101921ccc013839680470ac420c8078803b2d34009c2cd004600940258cf1020d003e2ec8018800b0164000c03300320074000800f005e117c016819f000a243c481896501950016017802d000a00cc22f801d0032004c025802b01b603ba017c053005a000460d800500e100b6036800580660064009804b005a003c002891f00560d0c0178908800b118401980190026012c01a831d019604640028a9b10c100d601980190026012c00e800f121e0d0c015802f120100ce00e80010832023c0298033183624040008419011e014c0198c1b033e00741a98049000200cc0cf8035083206ec047805300be033c3fb83bb0b9900d60368419011e014c0228001033e00741a980ee805f0014283857e803b0074029800102c60d7401785fd0a8201b401f8c1b121900be00e8053000200bc01a8c1b102900d6016881e805f004c025802f0056000401680350972242201ac01d00a600040fe8019183606f401e402f803a014c000802d001e247c60d89028003004c02e8001006a0064016804b005e01dc00d8901008e00da017c01300ba00d404d8053003200dc025802d009a20540178908809b004c02e804b003200dc04f804780560e5a01ac03700260174023804d006a014c02b806d080218c40574057808e134c01b404d8832004c02e803700020302023c0130c7a017201bc00f10320004487803500a60e1c481802d001e0cc448f40358026011c02e40018026017400f812100320004025800f00f62dec1cb40338bfa01b2017c1e512e22b32009c037005e00b401988d300261e64007891f006a2454484841d00a2152201ac03705fe00b4009802f0066234c3cc803500c2047426c881e806b0074029802d002600bc01988d3006a003c48f80dd0e76009c635881e806f00bc016803311a6004c3cc8019085a0f341dd88a105ca207a019c033005e004c01b804d0f02007402983eb000101360178037001e233400c85fd09e900de019801d00a6004c0168035006e006421683cd077617f4245824f014100de0198013003a014c60d878f037a07f440a403380260124009802f006603c43c04033849600bc04381a119462bbc2a4854309fe15d429885ad006603d4465403383420c9c15e8ac5084a00cc059402f802600dc002804700a600bc026824b00d2015c08483bb064e0dcc0774069806e004c017804d008e014c3c886310ead01360238053002600dc0178005001e007c05a85df00320fac2f3402f805a003c48f8799009a0154017815e809b00b4007891f009a245201bc07100d217f401b4069805a2424009804992021e3c024808a80270acc05e802900e601a400c8013001a00b403a89350e7e12dc48c4075880201ce016800f06ba247c4818075017101b6016800f00da247a038c4d3011501a61e3842c80270acc05e800d0bbe003c002801301b2139c29b802d1192242440a8c2100a501360168049000a100449a8b4506e617f41bf83bb18e60132024c327034201240ed807309fa043a024c32700920c042d88575184e0af2024c1a1064e01c456280490366109403485b280e30c9c27e811080930c9c02482bd00e2020c6514071864e012415e80710107309c2a44071896212cc1938049057a0bac596844506b613540ad808d011211542df84f318ca0b4c1f84049839a15c42bb8963165a328c14084550b6e153463281be805f11d439d402d805e022c024807108ce003c01680e10136088417e84ac80e3119c017808b0092003c12582b30096185c069845f00a613bc5bd8cb710310126017800f00922334007802f01160acc3c9824b033a04c404a80528093003c017815301c900be049802f005a0124314801900e2119c2478467000a19bc00784010bce0c7c110808280e3))) (q (ReplayFast.packedGroup 5 0xf0c40a80f307061742001c003001e006e00389008007058c00280090036000c00580a3003e041c04b8053000e007200fc0050012006c65f8002803b205402087308037000400689068007001400480f3000a00240cf80bb018e1cc42918647112e000c3c7400f800e004c00b800f1029005e0008015800e241a005c00b00270014004c903000f00040068007001200cc00584230032028c0b487331232004c5144009800e03cc0008017002a092c004800714f200c439c801b016e02c42cf40178002005400480070016006453c87390f2e03fc44f801704f2012a00bc00b00320ebc0098cc4802b13a4003400f945a03ca004c007001e0024079400f800e03cc000881d000e0abc0b488230606186c0294009801200e2003c001000a206448e800d121e0e0c00383b7001e0062003c005002a23340f68006801f0004002800f1136019400a88cd0496206448e800d121e0e0c0f4898f0ab2156c1dd850f0aea07fc06a82c1082e04b418c8091014a029c00d807d0109005600080050496206448e800d121e0e0c0f989ab033e322c4c783b7123e1e4c1dd8bbf0031001e00080050496003c44d8819123a00344878383000e1e4c1a6801900ca02fc00b801506ae13ac5f8891e802b00040028735103224744878793069a0064012866d0572041a003c001123a2e2448f8a2d000e0062007c001000a206448e800d121e0e0c5fb80df035202a43c988cd00362b22006c001000a0034029800f103224740fb8385002a2fdc44d4015800200741dd801500320014007891d001a014c40c8065176619d448f401d80020014007891d001a014c40c838503ee336200ac001001a00140078053103207dc48e8385076d003e2b1800b0032028c348848500ba031c65f81b4801b0004002800d103a2064007800b060e0062007c001001a001440c83290e3e2074402800b00320074063400d80020014006891d001e248c0b480190a821e4c21888cd003e01541cb87350cda018c081400f8002247415684c50c36006448f8307184a2332006c2ad001a186c2b1800b06521a44007805b0e59003e005801d003100360058019018e12142d14005800200140298015001a009c007865b1039001600a800d004e0b3400782010009003e0078015001a009c20082cd0046208c0028c990c7601bc273826702be13d2011c001056210643028053002a00341258023005608ac016881d122607dc2a2402d801a014c00a802719f207dc085402b802a00340138cb7103d008e0298015001a009c0118001103a18c420180811225008e0298c1b080619d440283d70ead0056000800d004e100401188150056) (q (ReplayFast.packedGroup 2 0xc64c8a790011000e00388148003001c000804b0016006400980a3002e000c48480ad0e610006009800b0032005c00080070f1e00a440a8a791201000603380170002002c00980110032028c0b183bd004100060008015001e003400788970786004c0018909102a0b945e4878e801f001c48088970026) (ReplayFast.packedGroup 1 0x20014004800700ba121400140078006040c00180050bee0022001c01b0006002c00c4003802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22548 : (runProg 6 (evenMask 217) (s22548,get4 s22548 0) p22548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h2 h5 h9 h19 h21 h50 h51 h57 h61 h67 h74 h83 h85 h89 h110 h114 h116 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u19 := negOk (f:=f) (i:=19) (fun eq => h19 ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s22548 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R Z7197 u74 74),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,Z1348,(R u51 (R u49 Z2589 49) 51),Z4050⟩,⟨⟨Z295,Z7359,Z295,Z295⟩,(R u32 Z1574 32),Z2999,Z4470⟩,⟨⟨Z568,(R (R (R Z7578 u19 19) u83 83) u89 89),Z568,Z568⟩,Z1873,Z3380,(R (R (R Z6183 u19 19) u74 74) u83 83)⟩,⟨Z1027,Z2144,Z3666,(R (R Z6946 u19 19) u83 83)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z7224 u19 19) u74 74) u83 83),(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z1412 u83 83) u89 89),(R (R Z2755 u50 50) u53 53),Z4162⟩,⟨⟨(R Z348 u67 67),(R (R Z7418 u19 19) u83 83),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1644 96),Z3075,Z4614⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7602 u19 19) u83 83),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1934,Z3449,(R Z6755 u74 74)⟩,⟨(R u21 Z1105 21),Z2212,Z3759,(R Z6984 u89 89)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z7267 u74 74),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u96 Z1457 96),(R u119 Z2823 119),Z4288⟩,⟨⟨(R u65 Z443 65),Z7469,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u61 Z3163 61),Z4698⟩,⟨⟨Z735,(R Z7700 u89 89),Z735,Z735⟩,Z1988,Z3515,(R Z6831 u89 89)⟩,⟨(R u119 Z1184 119),Z2313,Z3842,(R (R Z7055 u19 19) u83 83)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z7321 u19 19) u83 83) u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1531 32),(R u113 Z2933 113),Z4400⟩,⟨⟨Z531,(R Z7517 u89 89),Z531,Z531⟩,(R (R Z1814 u67 67) u115 115),Z3321,Z5266⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z2105 u9 9) u33 33),Z3577,(R Z6912 u74 74)⟩,⟨(R u96 Z1247 96),(R u112 (R u110 Z2389 110) 112),Z3874,(R (R Z7105 u19 19) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7205 u74 74),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1357 u74 74) u89 89),(R u116 Z2673 116),Z4096⟩,⟨⟨Z308,(R (R Z7398 u19 19) u83 83),Z308,Z308⟩,(R u32 Z1581 32),Z3018,Z4496⟩,⟨⟨Z590,(R (R (R Z7583 u19 19) u83 83) u89 89),Z590,Z590⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3397,(R (R (R Z6407 u19 19) u83 83) u89 89)⟩,⟨(R u116 Z1031 116),(R Z2157 u46 46),Z3680,Z6952⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7240 u74 74) u89 89),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1424 32),(R Z2760 u50 50),Z4178⟩,⟨⟨Z354,(R Z7435 u89 89),Z354,Z354⟩,(R u96 Z1652 96),(R u116 Z3087 116),Z4632⟩,⟨⟨Z669,(R (R Z7609 u19 19) u83 83),Z669,Z669⟩,(R Z1950 u46 46),Z3455,Z6783⟩,⟨Z1138,Z2235,Z3764,Z6994⟩⟩,⟨⟨⟨Z184,(R Z7275 u74 74),Z184,Z184⟩,(R u21 Z1483 21),(R u119 (R Z2835 u115 115) 119),Z4318⟩,⟨⟨Z471,(R (R (R Z7490 u19 19) u83 83) u89 89),Z471,Z471⟩,(R Z1762 u114 114),(R (R Z3206 u125 125) u128 128),Z4722⟩,⟨⟨Z762,(R Z7709 u89 89),Z762,Z762⟩,Z2016,Z3524,Z6861⟩,⟨(R u32 Z1209 32),(R u110 Z2328 110),Z3854,Z7080⟩⟩,⟨⟨⟨Z261,(R (R Z7325 u19 19) u83 83),Z261,Z261⟩,(R u32 Z1535 32),Z2959,Z4430⟩,⟨⟨Z542,Z7526,Z542,Z542⟩,Z1819,Z3326,Z5476⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2110,Z3617,(R (R Z6919 u19 19) u83 83)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u48 Z2405 48),Z3878,Z7130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7210 u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1373,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4114⟩,⟨⟨Z318,Z7404,Z318,Z318⟩,(R u96 Z1603 96),Z3037,Z4530⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z7589 u19 19) u83 83),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,Z1919,Z3420,(R (R Z6419 u19 19) u83 83)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R u110 Z2179 110),Z3703,(R (R Z6961 u19 19) u83 83)⟩⟩,⟨⟨⟨Z147,(R Z7249 u74 74),Z147,Z147⟩,(R u96 Z1440 96),(R Z2782 u114 114),Z4212⟩,⟨⟨Z377,(R Z7441 u89 89),Z377,Z377⟩,(R u113 (R u65 Z1704 65) 113),(R u61 Z3109 61),Z4664⟩,⟨⟨(R Z694 u46 46),(R (R Z7616 u19 19) u83 83),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u110 Z1958 110),Z3488,(R (R (R Z6807 u19 19) u83 83) u89 89)⟩,⟨(R Z1143 u85 85),(R (R Z2240 u108 108) u111 111),Z3816,Z7011⟩⟩,⟨⟨⟨(R Z188 u67 67),Z7297,(R Z188 u67 67),(R Z188 u67 67)⟩,(R (R Z1513 u85 85) u89 89),(R (R Z2861 u52 52) u55 55),Z4342⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R (R Z7494 u19 19) u83 83),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,Z1772,(R (R (R Z3260 u111 111) u125 125) u128 128),Z5060⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7741,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u48 Z2039 48),Z3543,Z6891⟩,⟨(R u96 Z1232 96),(R u112 (R u110 Z2375 110) 112),Z3863,Z7088⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7344 u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1549 96),(R (R Z2971 u50 50) u57 57),Z4444⟩,⟨⟨Z557,Z7536,Z557,Z557⟩,Z1827,Z3335,Z5603⟩,⟨(R Z931 u114 114),Z2122,Z3635,Z6932⟩,⟨Z1313,Z2427,Z3886,(R Z7179 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R (R Z7218 u19 19) u74 74) u83 83),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1396,(R u119 (R u113 Z2719 113) 119),Z4142⟩,⟨⟨Z335,(R (R Z7413 u19 19) u83 83),Z335,Z335⟩,(R u96 Z1607 96),(R Z3047 u115 115),Z4546⟩,⟨⟨Z628,(R (R Z7595 u19 19) u83 83),Z628,Z628⟩,Z1924,Z3437,Z6722⟩,⟨(R u21 Z1096 21),Z2203,Z3716,(R (R Z6966 u19 19) u83 83)⟩⟩,⟨⟨⟨Z151,(R Z7255 u74 74),Z151,Z151⟩,(R u96 Z1450 96),(R u119 Z2815 119),Z4246⟩,⟨⟨Z391,Z7450,Z391,Z391⟩,(R (R Z1733 u33 33) u50 50),(R u61 (R Z3128 u57 57) 61),Z4680⟩,⟨⟨(R u110 Z706 110),(R Z7689 u89 89),(R u110 Z706 110),(R u110 Z706 110)⟩,(R u110 Z1968 110),Z3496,(R (R Z6811 u19 19) u83 83)⟩,⟨Z1148,(R u48 Z2261 48),Z3827,(R (R (R Z7040 u19 19) u74 74) u83 83)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7307 u19 19) u83 83),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1519,(R u119 (R u116 Z2867 116) 119),Z4354⟩,⟨⟨Z518,(R Z7512 u89 89),Z518,Z518⟩,(R u51 Z1784 51),(R u48 (R u32 Z3284 32) 48),Z5146⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7766,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2048 48),Z3560,(R (R Z6906 u74 74) u89 89)⟩,⟨(R u96 Z1241 96),(R u112 (R u110 Z2385 110) 112),Z3870,(R (R Z7099 u19 19) u83 83)⟩⟩,⟨⟨⟨Z287,(R Z7350 u89 89),Z287,Z287⟩,(R u96 Z1559 96),(R Z2994 u114 114),Z4454⟩,⟨⟨(R Z563 u67 67),Z7544,(R Z563 u67 67),(R Z563 u67 67)⟩,(R u116 Z1854 116),Z3352,Z5745⟩,⟨Z989,Z2133,Z3651,Z6938⟩,⟨Z1321,(R u113 Z2517 113),Z4024,(R (R Z7191 u74 74) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7199 u74 74),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1351,(R (R (R u51 (R Z2600 u19 19) 51) u52 52) u55 55),Z4070⟩,⟨⟨Z296,Z7362,Z296,Z296⟩,(R u32 Z1575 32),Z3006,Z4488⟩,⟨⟨Z569,(R (R (R Z7579 u19 19) u83 83) u89 89),Z569,Z569⟩,(R (R Z1892 u33 33) u53 53),Z3384,(R (R Z6349 u19 19) u83 83)⟩,⟨(R u116 Z1028 116),Z2145,Z3668,(R Z6948 u89 89)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7225 u19 19) u74 74) u83 83),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1413,(R (R Z2756 u50 50) u53 53),Z4164⟩,⟨⟨(R Z349 u67 67),(R (R Z7420 u19 19) u83 83),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1645 96),(R Z3077 u52 52),Z4618⟩,⟨⟨Z647,(R (R Z7603 u19 19) u83 83),Z647,Z647⟩,Z1936,Z3451,(R (R Z6766 u19 19) u83 83)⟩,⟨Z1114,Z2229,Z3760,(R Z6985 u89 89)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z7269 u74 74),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u96 Z1458 96),(R u119 Z2827 119),Z4294⟩,⟨⟨(R u65 Z447 65),Z7471,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1756,(R Z3184 u46 46),Z4700⟩,⟨⟨Z747,(R Z7702 u89 89),Z747,Z747⟩,Z1990,Z3517,Z6841⟩,⟨(R u119 Z1194 119),(R u61 Z2314 61),Z3847,(R (R Z7069 u19 19) u83 83)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7322 u19 19) u83 83),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1532 32),(R (R Z2942 u89 89) u125 125),Z4402⟩,⟨⟨(R Z534 u9 9),(R Z7519 u89 89),(R Z534 u9 9),(R Z534 u9 9)⟩,(R (R Z1815 u67 67) u115 115),Z3322,Z5455⟩,⟨Z883,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3613,(R Z6914 u74 74)⟩,⟨Z1255,(R u112 (R u110 Z2390 110) 112),Z3875,(R Z7120 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7206 u74 74),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1358 u74 74) u89 89),(R u116 Z2674 116),Z4100⟩,⟨⟨Z309,(R Z7400 u89 89),Z309,Z309⟩,(R u32 Z1582 32),(R u51 Z3019 51),Z4518⟩,⟨⟨Z599,(R (R (R Z7585 u19 19) u83 83) u89 89),Z599,Z599⟩,Z1899,Z3412,(R (R Z6409 u19 19) u83 83)⟩,⟨(R u116 Z1035 116),(R u110 Z2167 110),Z3697,Z6954⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7241 u74 74) u89 89),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1426 32),Z2774,Z4182⟩,⟨⟨Z365,(R Z7436 u89 89),Z365,Z365⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u116 Z3093 116),Z4652⟩,⟨⟨Z670,(R (R Z7610 u19 19) u83 83),Z670,Z670⟩,(R u110 Z1955 110),Z3456,Z6785⟩,⟨Z1140,(R (R Z2236 u108 108) u111 111),Z3784,Z6996⟩⟩,⟨⟨⟨Z185,(R Z7284 u74 74),Z185,Z185⟩,(R u61 (R u21 Z1484 21) 61),(R u119 (R Z2836 u115 115) 119),Z4326⟩,⟨⟨Z472,(R (R Z7491 u19 19) u83 83),Z472,Z472⟩,(R Z1763 u114 114),Z3211,Z4730⟩,⟨⟨Z764,(R Z7713 u89 89),Z764,Z764⟩,(R u119 Z2019 119),Z3525,Z6886⟩,⟨(R u32 Z1212 32),(R u110 Z2330 110),Z3860,(R (R Z7082 u19 19) u83 83)⟩⟩,⟨⟨⟨Z262,(R (R Z7327 u19 19) u83 83),Z262,Z262⟩,(R u96 Z1546 96),Z2965,Z4434⟩,⟨⟨Z544,Z7528,Z544,Z544⟩,Z1820,Z3327,Z5480⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2112,Z3619,(R Z6921 u89 89)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u48 Z2408 48),Z3879,Z7132⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z7212 u74 74),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,Z1376,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4126⟩,⟨⟨Z320,Z7406,Z320,Z320⟩,(R u96 Z1604 96),Z3038,Z4532⟩,⟨⟨Z618,(R (R Z7590 u19 19) u83 83),Z618,Z618⟩,Z1920,Z3422,(R (R Z6421 u19 19) u83 83)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R Z2186 u74 74) u108 108),Z3704,(R (R Z6962 u19 19) u83 83)⟩⟩,⟨⟨⟨Z148,(R Z7250 u74 74),Z148,Z148⟩,(R u96 Z1444 96),(R Z2783 u114 114),Z4232⟩,⟨⟨Z378,Z7445,Z378,Z378⟩,(R u113 (R u65 Z1705 65) 113),(R u61 Z3115 61),Z4666⟩,⟨⟨(R Z695 u46 46),(R (R Z7624 u19 19) u83 83),(R Z695 u46 46),(R Z695 u46 46)⟩,(R u110 Z1959 110),Z3491,(R (R Z6808 u19 19) u83 83)⟩,⟨(R Z1144 u85 85),(R Z2241 u111 111),Z3817,Z7017⟩⟩,⟨⟨⟨(R Z189 u67 67),Z7299,(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R (R Z1514 u85 85) u89 89) u125 125),(R Z2864 u55 55),Z4344⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z7496 u19 19) u83 83),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u51 Z1773 51),(R u48 (R u32 Z3274 32) 48),Z5091⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7749,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u48 Z2041 48),Z3553,(R Z6902 u74 74)⟩,⟨(R u96 Z1235 96),(R u112 (R u110 Z2376 110) 112),Z3866,(R (R (R Z7096 u19 19) u83 83) u89 89)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7345 u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1556 96),Z2976,Z4448⟩,⟨⟨(R Z559 u67 67),Z7539,(R Z559 u67 67),(R Z559 u67 67)⟩,(R Z1843 u52 52),Z3337,Z5658⟩,⟨(R Z932 u114 114),Z2125,Z3637,(R (R Z6933 u19 19) u83 83)⟩,⟨Z1315,(R u48 (R Z2471 u46 46) 48),Z3990,(R Z7185 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R (R Z7219 u19 19) u74 74) u83 83),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1407 u83 83) u89 89),Z2734,Z4146⟩,⟨⟨Z336,(R (R Z7414 u19 19) u83 83),Z336,Z336⟩,(R u96 Z1608 96),(R Z3049 u115 115),Z4550⟩,⟨⟨Z634,(R (R Z7597 u19 19) u83 83),Z634,Z634⟩,Z1925,Z3445,(R (R Z6735 u19 19) u83 83)⟩,⟨(R u21 Z1098 21),Z2204,Z3752,(R (R Z6968 u19 19) u83 83)⟩⟩,⟨⟨⟨Z160,(R Z7257 u74 74),Z160,Z160⟩,(R u96 Z1451 96),(R u119 Z2816 119),Z4262⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z7461,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R (R Z1734 u2 2) u33 33),(R u61 (R (R Z3130 u53 53) u57 57) 61),Z4686⟩,⟨⟨(R u110 Z707 110),(R Z7692 u89 89),(R u110 Z707 110),(R u110 Z707 110)⟩,Z1969,Z3510,(R (R Z6813 u19 19) u83 83)⟩,⟨(R u21 Z1151 21),Z2295,Z3829,(R (R Z7042 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7309 u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1520 32),(R u119 (R u116 Z2873 116) 119),Z4362⟩,⟨⟨Z520,(R Z7513 u89 89),Z520,Z520⟩,(R u51 Z1785 51),Z3317,Z5211⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7773,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2050 48),Z3561,(R Z6907 u74 74)⟩,⟨(R u96 Z1242 96),(R u112 (R u110 Z2386 110) 112),Z3871,(R (R Z7100 u19 19) u83 83)⟩⟩,⟨⟨⟨Z289,(R Z7351 u89 89),Z289,Z289⟩,(R u96 Z1560 96),(R Z2996 u114 114),Z4458⟩,⟨⟨(R Z564 u67 67),Z7547,(R Z564 u67 67),(R Z564 u67 67)⟩,(R u116 Z1860 116),Z3372,(R (R Z5977 u19 19) u83 83)⟩,⟨(R Z1010 u19 19),Z2134,Z3656,Z6939⟩,⟨Z1323,(R u113 Z2518 113),Z4028,(R Z7192 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7202 u19 19) u74 74) u83 83),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1354 u74 74) u89 89),(R u116 Z2671 116),Z4078⟩,⟨⟨Z298,Z7370,Z298,Z298⟩,(R u32 Z1577 32),(R u51 Z3016 51),Z4492⟩,⟨⟨Z580,(R (R (R Z7580 u19 19) u83 83) u89 89),Z580,Z580⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3392,(R (R Z6351 u19 19) u83 83)⟩,⟨Z1029,Z2146,Z3670,Z6949⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7238 u74 74) u89 89),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1414 32),(R (R Z2757 u50 50) u53 53),Z4170⟩,⟨⟨(R Z352 u67 67),(R (R Z7421 u19 19) u83 83),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1648 96),(R Z3078 u52 52),Z4624⟩,⟨⟨Z665,(R (R Z7605 u19 19) u83 83),Z665,Z665⟩,Z1937,Z3452,(R Z6768 u89 89)⟩,⟨Z1133,Z2230,Z3762,(R Z6987 u89 89)⟩⟩,⟨⟨⟨Z180,(R Z7270 u74 74),Z180,Z180⟩,Z1466,(R u119 Z2833 119),Z4296⟩,⟨⟨(R u65 Z450 65),Z7480,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1759 u114 114),(R u110 Z3201 110),Z4702⟩,⟨⟨Z748,(R Z7705 u89 89),Z748,Z748⟩,(R Z2002 u55 55),Z3521,Z6858⟩,⟨(R (R Z1195 u83 83) u85 85),(R u61 Z2315 61),Z3848,Z7072⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7323 u19 19) u83 83),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1533 32),Z2946,Z4404⟩,⟨⟨(R Z536 u9 9),Z7523,(R Z536 u9 9),(R Z536 u9 9)⟩,(R (R Z1817 u67 67) u115 115),Z3323,Z5460⟩,⟨Z894,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3614,Z6917⟩,⟨(R (R Z1275 u9 9) u17 17),(R u110 Z2399 110),Z3876,(R Z7123 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7207 u74 74),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1360,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4102⟩,⟨⟨Z310,Z7401,Z310,Z310⟩,(R u96 Z1600 96),Z3031,Z4526⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z7586 u19 19) u83 83) u89 89),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,Z1906,Z3417,(R (R Z6411 u19 19) u83 83)⟩,⟨(R Z1036 u83 83),(R u110 Z2168 110),Z3699,Z6956⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7243 u74 74) u89 89),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1430 32),Z2776,Z4186⟩,⟨⟨Z374,(R Z7437 u89 89),Z374,Z374⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z3101 u108 108) u128 128),Z4654⟩,⟨⟨Z671,(R (R Z7613 u19 19) u83 83),Z671,Z671⟩,Z1956,Z3460,(R (R Z6793 u19 19) u83 83)⟩,⟨Z1141,(R (R Z2237 u108 108) u111 111),Z3810,Z6998⟩⟩,⟨⟨⟨Z186,(R (R Z7294 u19 19) u83 83),Z186,Z186⟩,(R u61 Z1485 61),(R u119 (R Z2839 u115 115) 119),Z4334⟩,⟨⟨Z478,(R (R Z7492 u19 19) u83 83),Z478,Z478⟩,Z1765,(R Z3236 u55 55),Z4802⟩,⟨⟨Z767,(R Z7715 u89 89),Z767,Z767⟩,(R u119 Z2022 119),Z3536,(R (R Z6888 u19 19) u83 83)⟩,⟨(R u32 Z1221 32),Z2339,Z3861,(R Z7084 u89 89)⟩⟩,⟨⟨⟨Z267,(R (R Z7329 u19 19) u83 83),Z267,Z267⟩,(R u96 Z1547 96),(R (R Z2968 u50 50) u57 57),Z4438⟩,⟨⟨Z545,Z7532,Z545,Z545⟩,Z1822,Z3328,Z5499⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2116,Z3620,Z6923⟩,⟨Z1307,(R u48 Z2409 48),Z3880,(R Z7174 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z7216 u19 19) u74 74) u83 83) u89 89),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1381 u19 19),(R u119 (R u113 Z2708 113) 119),Z4130⟩,⟨⟨(R Z322 u5 5),Z7408,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u96 Z1605 96),Z3044,Z4534⟩,⟨⟨Z621,(R (R Z7592 u19 19) u83 83),Z621,Z621⟩,Z1922,Z3427,(R (R Z6423 u19 19) u83 83)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z2189,Z3706,(R (R Z6963 u19 19) u83 83)⟩⟩,⟨⟨⟨Z149,(R Z7252 u74 74),Z149,Z149⟩,(R u96 Z1445 96),(R Z2785 u114 114),Z4234⟩,⟨⟨Z379,Z7446,Z379,Z379⟩,Z1712,(R u61 Z3121 61),Z4672⟩,⟨⟨(R Z697 u46 46),(R (R Z7625 u19 19) u83 83),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1960,Z3493,(R (R Z6809 u19 19) u83 83)⟩,⟨(R Z1145 u85 85),(R u48 Z2243 48),Z3823,Z7019⟩⟩,⟨⟨⟨(R Z190 u67 67),Z7302,(R Z190 u67 67),(R Z190 u67 67)⟩,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R Z2865 u52 52) u55 55),Z4350⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z7498 u19 19) u83 83),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u51 Z1775 51),(R u48 (R u32 Z3280 32) 48),Z5116⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7760,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u48 Z2044 48),Z3557,(R Z6903 u74 74)⟩,⟨(R u96 Z1236 96),(R u112 (R u110 Z2377 110) 112),Z3868,(R (R Z7097 u19 19) u83 83)⟩⟩,⟨⟨⟨Z276,(R Z7346 u89 89),Z276,Z276⟩,(R u96 Z1557 96),Z2988,Z4450⟩,⟨⟨(R Z560 u67 67),Z7541,(R Z560 u67 67),(R Z560 u67 67)⟩,(R u116 Z1847 116),Z3339,Z5730⟩,⟨(R Z933 u114 114),Z2130,Z3639,(R Z6935 u89 89)⟩,⟨Z1316,(R u113 Z2515 113),Z3998,(R Z7188 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R (R Z7220 u19 19) u74 74) u83 83),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1408 u83 83) u89 89),Z2748,Z4150⟩,⟨⟨Z346,(R (R Z7415 u19 19) u83 83),Z346,Z346⟩,(R u32 Z1642 32),(R Z3051 u115 115),Z4594⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z7598 u19 19) u83 83),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z1930,Z3446,Z6745⟩,⟨(R u21 Z1101 21),Z2205,Z3756,(R (R Z6969 u19 19) u83 83)⟩⟩,⟨⟨⟨(R Z162 u2 2),(R Z7262 u74 74),(R Z162 u2 2),(R Z162 u2 2)⟩,(R u96 Z1452 96),(R u119 Z2821 119),Z4278⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z7463,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u61 (R (R Z3131 u53 53) u57 57) 61),Z4692⟩,⟨⟨(R u110 Z717 110),(R Z7694 u89 89),(R u110 Z717 110),(R u110 Z717 110)⟩,(R u110 Z1970 110),Z3512,(R (R Z6815 u19 19) u83 83)⟩,⟨(R u21 Z1162 21),(R u61 Z2307 61),Z3830,(R Z7050 u74 74)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7312,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1522 32),(R u113 Z2921 113),Z4366⟩,⟨⟨Z522,(R Z7514 u89 89),Z522,Z522⟩,(R Z1787 u33 33),Z3318,Z5236⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7774,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2083,Z3566,(R Z6908 u74 74)⟩,⟨(R u96 Z1244 96),(R u112 (R u110 Z2387 110) 112),Z3872,(R (R Z7102 u19 19) u83 83)⟩⟩,⟨⟨⟨Z292,Z7353,Z292,Z292⟩,Z1572,(R Z2997 u114 114),Z4462⟩,⟨⟨Z565,Z7549,Z565,Z565⟩,(R (R Z1866 u104 104) u108 108),Z3375,(R (R Z5979 u19 19) u83 83)⟩,⟨(R (R Z1011 u19 19) u52 52),Z2135,Z3661,Z6941⟩,⟨Z1327,(R u113 Z2519 113),Z4030,(R Z7194 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7204 u74 74) u89 89),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1356 u74 74) u89 89),(R u116 Z2672 116),Z4080⟩,⟨⟨Z300,Z7375,Z300,Z300⟩,(R u32 Z1579 32),(R u51 Z3017 51),Z4494⟩,⟨⟨Z588,(R (R (R Z7581 u19 19) u83 83) u89 89),Z588,Z588⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3393,(R (R (R Z6405 u19 19) u83 83) u89 89)⟩,⟨(R u116 Z1030 116),Z2156,Z3675,Z6951⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7239 u74 74) u89 89),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1419 32),(R (R Z2759 u50 50) u53 53),Z4174⟩,⟨⟨Z353,(R Z7434 u89 89),Z353,Z353⟩,(R u96 Z1649 96),(R u116 Z3080 116),Z4628⟩,⟨⟨Z666,(R (R Z7607 u19 19) u83 83),Z666,Z666⟩,Z1943,Z3454,(R (R Z6780 u19 19) u83 83)⟩,⟨Z1137,Z2231,Z3763,(R Z6989 u89 89)⟩⟩,⟨⟨⟨Z182,(R Z7273 u74 74),Z182,Z182⟩,(R u61 (R u21 Z1481 21) 61),(R u119 (R Z2834 u115 115) 119),Z4306⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z7486,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,(R Z1761 u114 114),(R u110 Z3203 110),Z4706⟩,⟨⟨Z761,(R Z7707 u89 89),Z761,Z761⟩,(R u119 Z2015 119),Z3522,Z6860⟩,⟨(R u32 Z1206 32),(R u110 Z2326 110),Z3849,Z7077⟩⟩,⟨⟨⟨Z247,(R (R Z7324 u19 19) u83 83),Z247,Z247⟩,(R u32 Z1534 32),Z2958,Z4426⟩,⟨⟨(R Z538 u9 9),Z7524,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1818,Z3325,Z5463⟩,⟨(R (R Z905 u17 17) u50 50),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3616,Z6918⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u48 Z2402 48),Z3877,(R Z7125 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7208 u74 74),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1363,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4104⟩,⟨⟨Z317,Z7403,Z317,Z317⟩,(R u96 Z1601 96),Z3032,Z4528⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z7588 u19 19) u83 83),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,Z1918,Z3418,(R (R Z6417 u19 19) u83 83)⟩,⟨(R u21 Z1044 21),Z2170,Z3701,(R (R (R Z6960 u19 19) u83 83) u89 89)⟩⟩,⟨⟨⟨Z141,(R (R Z7245 u74 74) u89 89),Z141,Z141⟩,(R u32 Z1432 32),(R Z2781 u114 114),Z4210⟩,⟨⟨Z375,(R Z7439 u89 89),Z375,Z375⟩,(R u113 (R u65 Z1701 65) 113),(R u61 Z3108 61),Z4656⟩,⟨⟨Z676,(R (R Z7615 u19 19) u83 83),Z676,Z676⟩,Z1957,Z3464,Z6798⟩,⟨(R Z1142 u85 85),(R (R Z2238 u108 108) u111 111),Z3813,Z7004⟩⟩,⟨⟨⟨Z187,(R Z7296 u89 89),Z187,Z187⟩,(R u61 (R u21 Z1486 21) 61),Z2840,Z4338⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z7493 u19 19) u83 83),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R u51 Z1771 51),(R u119 Z3255 119),Z4996⟩,⟨⟨(R Z771 u80 80),(R Z7724 u89 89),(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z2025 u104 104) u111 111),Z3540,(R Z6890 u89 89)⟩,⟨(R u96 Z1229 96),(R (R Z2347 u111 111) u125 125),Z3862,Z7087⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R Z7330 u19 19) u83 83),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u96 Z1548 96),(R (R Z2970 u50 50) u57 57),Z4442⟩,⟨⟨Z551,Z7534,Z551,Z551⟩,Z1825,Z3333,Z5505⟩,⟨Z920,Z2121,Z3632,Z6929⟩,⟨Z1310,(R u48 Z2411 48),Z3881,(R (R (R Z7175 u19 19) u74 74) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R (R Z7217 u19 19) u74 74) u83 83),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1385 u19 19),(R u113 Z2713 113),Z4138⟩,⟨⟨Z330,(R (R (R Z7412 u19 19) u83 83) u89 89),Z330,Z330⟩,(R u96 Z1606 96),(R Z3046 u115 115),Z4536⟩,⟨⟨Z622,(R (R Z7594 u19 19) u83 83),Z622,Z622⟩,Z1923,Z3432,(R (R Z6718 u19 19) u83 83)⟩,⟨Z1095,Z2202,Z3715,(R (R Z6964 u19 19) u83 83)⟩⟩,⟨⟨⟨Z150,(R Z7254 u74 74),Z150,Z150⟩,(R u96 Z1446 96),(R Z2786 u114 114),Z4236⟩,⟨⟨Z380,Z7448,Z380,Z380⟩,Z1723,(R u61 (R (R Z3127 u53 53) u57 57) 61),Z4674⟩,⟨⟨Z705,(R (R Z7630 u19 19) u83 83),Z705,Z705⟩,(R u110 Z1967 110),Z3495,(R (R Z6810 u19 19) u83 83)⟩,⟨(R Z1146 u85 85),(R u48 Z2259 48),Z3826,Z7028⟩⟩,⟨⟨⟨(R Z191 u67 67),Z7304,(R Z191 u67 67),(R Z191 u67 67)⟩,(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z2866 u52 52),Z4352⟩,⟨⟨Z512,(R (R Z7499 u19 19) u83 83),Z512,Z512⟩,(R u51 Z1782 51),(R u48 (R u32 Z3283 32) 48),Z5122⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7761,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u48 Z2045 48),Z3559,(R (R (R Z6904 u19 19) u74 74) u83 83)⟩,⟨(R u96 Z1238 96),(R u112 (R u110 Z2378 110) 112),Z3869,(R (R Z7098 u19 19) u83 83)⟩⟩,⟨⟨⟨Z283,(R Z7348 u89 89),Z283,Z283⟩,(R u96 Z1558 96),(R Z2993 u114 114),Z4452⟩,⟨⟨(R Z562 u67 67),Z7543,(R Z562 u67 67),(R Z562 u67 67)⟩,Z1848,Z3351,Z5742⟩,⟨(R Z934 u114 114),Z2131,Z3641,Z6936⟩,⟨Z1317,(R u113 Z2516 113),Z4006,(R (R (R Z7189 u19 19) u74 74) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R (R Z7222 u19 19) u74 74) u83 83),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1410 u83 83) u89 89),Z2754,Z4154⟩,⟨⟨(R Z347 u67 67),(R (R Z7416 u19 19) u83 83),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1643 96),Z3052,Z4602⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7600 u19 19) u83 83),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1931,Z3447,(R (R (R Z6751 u19 19) u74 74) u83 83)⟩,⟨(R u21 Z1102 21),Z2209,Z3757,(R Z6982 u89 89)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z7265 u74 74),(R Z163 u2 2),(R Z163 u2 2)⟩,(R u96 Z1456 96),(R u119 Z2822 119),Z4286⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z7465,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3158,Z4696⟩,⟨⟨Z724,(R Z7697 u89 89),Z724,Z724⟩,Z1977,Z3514,(R (R Z6816 u19 19) u83 83)⟩,⟨(R (R Z1173 u19 19) u55 55),(R u61 Z2312 61),Z3831,Z7053⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7313,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1530 32),(R u113 Z2927 113),Z4396⟩,⟨⟨Z529,(R Z7515 u89 89),Z529,Z529⟩,Z1796,Z3319,Z5242⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7824,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2084,Z3572,(R Z6909 u74 74)⟩,⟨(R u96 Z1245 96),(R u112 (R u110 Z2388 110) 112),Z3873,(R (R Z7104 u19 19) u83 83)⟩⟩,⟨⟨⟨Z294,Z7357,Z294,Z294⟩,(R u32 Z1573 32),(R Z2998 u114 114),Z4466⟩,⟨⟨Z567,Z7558,Z567,Z567⟩,Z1871,Z3378,(R (R (R Z6181 u19 19) u74 74) u83 83)⟩,⟨(R (R Z1014 u19 19) u52 52),Z2136,Z3665,Z6943⟩,⟨Z1333,(R (R (R u113 Z2521 113) u114 114) u115 115),Z4032,(R Z7195 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22548 ok22548)
