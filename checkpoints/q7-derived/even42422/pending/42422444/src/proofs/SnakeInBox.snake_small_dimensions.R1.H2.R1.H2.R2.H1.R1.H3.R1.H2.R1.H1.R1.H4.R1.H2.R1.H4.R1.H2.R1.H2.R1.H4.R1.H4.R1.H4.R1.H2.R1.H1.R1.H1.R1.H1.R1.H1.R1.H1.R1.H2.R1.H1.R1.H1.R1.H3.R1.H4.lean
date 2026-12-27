import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31024 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 1135043456478969976) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712333) (lf 141302814277652) (lf 1712333) (lf 1712333)) (node (lf 140204310192311) (lf 747687705479266340) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 96217938911371) (lf 810737553325326360) (lf 96217938911371) (lf 96217938911371)) (node (lf 134152768102564) (lf 9371720694350722990108) (lf 134152768102564) (lf 134152768102564)) (node (lf 16711885013) (lf 1062958374515998790) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 134156257230956) (lf 2089087) (lf 2089087))) (node (node (lf 17044376608779) (lf 954855490918711336) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685058205) (lf 8855364989270316662824) (lf 12685058205) (lf 12685058205)) (node (lf 1827033) (lf 639588114242846732) (lf 1827033) (lf 1827033)) (lf 3326229)) (node (node (lf 1319069) (lf 1080962877555081268) (lf 1319069) (lf 1319069)) (node (lf 1908935) (lf 9372081008709192351820) (lf 1908935) (lf 1908935)) (node (lf 69826438324303) (lf 129751902421006) (lf 69826438324303) (lf 69826438324303)) (lf 3260743))) (node (node (node (lf 11342651529) (lf 3383707) (lf 11342651529) (lf 11342651529)) (node (lf 61027123585039) (lf 6641602564839673528336) (lf 61027123585039) (lf 61027123585039)) (node (lf 1089990970954121427) (lf 747687700647411745) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905641238745) (lf 9076743930354720194596) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 82209907429036952849072136) (lf 837759151358033948) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 9297996768450533867548) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356763) (lf 1157560360003092588) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105473) (lf 1099005860212703282) (lf 2105473) (lf 2105473))) (node (node (lf 120409073885339) (lf 918828887084392492) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 9371756731943835041836) (lf 12819325111) (lf 12819325111)) (node (lf 1908841) (lf 7748371178268217606156) (lf 1908841) (lf 1908841)) (lf 3408159)) (node (node (lf 810742502202319010) (lf 981886984287633466) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15772262539) (lf 88520082333708) (lf 15772262539) (lf 15772262539)) (node (lf 132507057660081) (lf 9224317870850037137422) (lf 132507057660081) (lf 132507057660081)) (lf 3424599))) (node (node (node (lf 42333143965709) (lf 774708755769425936) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 6641539518842936737816) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 409633) (lf 1761367) (lf 1761367)) (node (lf 13946297033705294348346) (lf 7748524314949199642662) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 46732801187861) (lf 1134992876326117404) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 9371720695450234617886) (lf 16711622825) (lf 16711622825)) (node (lf 6376087639) (lf 1044909887320129544) (lf 6376087639) (lf 6376087639)) (node (lf 3293443) (lf 1099005860212752488) (lf 3293443) (lf 3293443))) (node (node (lf 85835946946058649289785356) (lf 810743601377476654) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1056825) (lf 9372026949020989390894) (lf 1056825) (lf 1056825)) (node (lf 2056427) (lf 891789699415851020) (lf 2056427) (lf 2056427)) (lf 3424553)) (node (node (lf 22542605918217) (lf 1144026463994478659) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906513101) (lf 1125988426656464904) (lf 15906513101) (lf 15906513101)) (node (lf 1675407239156768820) (lf 14093533204) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3228003))) (node (node (node (lf 918828891648401546) (lf 1080943082922598416) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1378133375302656034) (lf 6862900449926877265948) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14967038151) (lf 901153) (lf 14967038151) (lf 14967038151)) (node (lf 68727732084845) (lf 13288456262) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429905055) (lf 963859941058854942) (lf 14429905055) (lf 14429905055)) (node (lf 1548349) (lf 9297996769550045495326) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 9127706632) (lf 14967038111) (lf 14967038111)) (lf 3195149)) (node (node (lf 10551960982613844549646) (lf 1080959575597277230) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105521) (lf 9372062982216054931510) (lf 2105521) (lf 2105521)) (node (lf 130307900154029) (lf 8559982882616152113166) (lf 130307900154029) (lf 130307900154029)) (lf 3506487)) (node (node (lf 97318121808009) (lf 1080981569252753494) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966972615) (lf 9529729038) (lf 14966972615) (lf 14966972615)) (node (lf 69827109511255) (lf 91269800181786) (lf 69827109511255) (lf 69827109511255)) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 1144052854756982908) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712273) (lf 135250735710228) (lf 1712273) (lf 1712273)) (node (lf 1144050661371592886) (lf 115459727441956) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 927837190414786698) (lf 1080953530968047640) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 31339772796967) (lf 6862999529118679597084) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 1157552661676752978) (lf 16711884953) (lf 16711884953)) (node (lf 69826975227999) (lf 16509747310) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50031738724379) (lf 1116985077504344104) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 6641611587432091074604) (lf 16980091037) (lf 16980091037)) (node (lf 1777873) (lf 639588116256112652) (lf 1777873) (lf 1777873)) (lf 3490073)) (node (node (lf 303139) (lf 837769597188259894) (lf 303139) (lf 303139)) (node (lf 1712265) (lf 9372026969911710318676) (lf 1712265) (lf 1712265)) (node (lf 13503584177088541573166) (lf 137448483930126) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3457357))) (node (node (node (lf 1812045835) (lf 3506559) (lf 1812045835) (lf 1812045835)) (node (lf 104465417232550) (lf 8043618164838932889616) (lf 104465417232550) (lf 104465417232550)) (node (lf 1089990970954113170) (lf 1157552658589745188) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9445854497302812229816) (lf 1098968476817408036) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 97316510998665) (lf 927831143905607708) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639541) (lf 8043735265026314502172) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 1108019659557224564) (lf 16846119067) (lf 16846119067)) (node (lf 1056881) (lf 9224317901636362715206) (lf 1056881) (lf 1056881))) (node (node (lf 6862900449933387776138) (lf 963864889196724268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 9371864818334892130348) (lf 12819292335) (lf 12819292335)) (node (lf 197920146923560) (lf 108861046964236) (lf 197920146923560) (lf 197920146923560)) (lf 3522847)) (node (node (lf 1368103) (lf 1116994973108994106) (lf 1368103) (lf 1368103)) (node (lf 128657491869900) (lf 134151224172660) (lf 128657491869900) (lf 128657491869900)) (node (lf 9445818463007429755056) (lf 9224434964440348983310) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3490139))) (node (node (node (lf 9887797112474236461066) (lf 810737552788455440) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11879702701) (lf 6641602569237720039448) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315822150) (lf 13288128545) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204713140443) (lf 1098969576329035814) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1243039680132481045) (lf 1144000075715338268) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 34638576115739) (lf 7822230222052832739358) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376054863) (lf 7748371176069194350600) (lf 6376054863) (lf 6376054863)) (lf 3416479)) (node (node (lf 87971467575436) (lf 837765192699297838) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564857) (lf 8043618184630142189620) (lf 1564857) (lf 1564857)) (node (lf 68727060930637) (lf 9076743917160580661260) (lf 68727060930637) (lf 68727060930637)) (lf 3375405)) (node (node (lf 57727649128485) (lf 1117005968225271886) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906480269) (lf 738678858970333196) (lf 15906480269) (lf 15906480269)) (node (lf 139104664576181) (lf 16375513108) (lf 139104664576181) (lf 139104664576181)) (lf 3178857))) (node (node (node (lf 17043571204107) (lf 1116971880478695440) (lf 17043571204107) (lf 17043571204107)) (node (lf 33538661834789) (lf 7895918118056491204636) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 16375881844) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 127557442535506) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 117659959279768) (lf 1116982328389730334) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107771) (lf 8043708244528061857822) (lf 8389107771) (lf 8389107771)) (node (lf 9371950412022486253726) (lf 945830694041829384) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244303)) (node (node (lf 122606218076303) (lf 1135002771931029550) (lf 122606218076303) (lf 122606218076303)) (node (lf 680003) (lf 9298086856935755857978) (lf 680003) (lf 680003)) (node (lf 139104127393965) (lf 90169483231246) (lf 139104127393965) (lf 139104127393965)) (lf 3522875)) (node (node (lf 128104447385737) (lf 1135026963804553306) (lf 128104447385737) (lf 128104447385737)) (node (lf 999913480378695822) (lf 1157552657113350158) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1684415537923154006) (lf 127553684439066) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3539313)))) (node (node (node (node (lf 1188972293469110281) (lf 3375485) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1062952877965025444) (lf 6715299469142098378768) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1522263958689046594) (lf 10335035418) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528306077753) (lf 134151425392676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26939175854093) (lf 711654507528044572) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855654) (lf 6863008536317934354460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626072694811) (lf 1157559258746617938) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186097745982) (lf 137455463252086) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50031738707979) (lf 783720904101576748) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341791) (lf 7527082324569524437036) (lf 4228341791) (lf 4228341791)) (node (lf 1712289) (lf 9395404812) (lf 1712289) (lf 1712289)) (lf 3293467)) (node (node (lf 1368227) (lf 1080963977066709046) (lf 1368227) (lf 1368227)) (node (lf 15638077577) (lf 9372081014206750490710) (lf 15638077577) (lf 15638077577)) (node (lf 62129856946281) (lf 78072707956750) (lf 62129856946281) (lf 62129856946281)) (lf 3195219))) (node (node (node (lf 1155211) (lf 734170311808974864) (lf 1155211) (lf 1155211)) (node (lf 104465350049934) (lf 9372080975723843518480) (lf 104465350049934) (lf 104465350049934)) (node (lf 64327135158293) (lf 11140382753) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979499) (lf 115459861659686) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 7674638256168252850312) (lf 963859940924637212) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 9371927859933582409756) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 8707493781512778776584) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 1044950569653698642) (lf 2105585) (lf 2105585))) (node (node (lf 8043618171440365453450) (lf 1080958479508570156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 9372026947921477763116) (lf 17114325167) (lf 17114325167)) (node (lf 16712016041) (lf 9396142092) (lf 16712016041) (lf 16712016041)) (lf 3260709)) (node (node (lf 1324087979945549858) (lf 1144016568389754938) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 128657491869834) (lf 738665108095639560) (lf 128657491869834) (lf 128657491869834)) (node (lf 16846348531) (lf 10334978068) (lf 16846348531) (lf 16846348531)) (lf 3408225))) (node (node (node (lf 95118293049483) (lf 918823943845543952) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879686313) (lf 8043618169236979400728) (lf 11879686313) (lf 11879686313)) (node (lf 14564384967) (lf 14094180434) (lf 14564384967) (lf 14564384967)) (node (lf 139105067032763) (lf 15838576690) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12282175635) (lf 783715955963707422) (lf 12282175635) (lf 12282175635)) (node (lf 94905178124558541550665754) (lf 9371765731446508404766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6375989279) (lf 91268592222216) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 1302559) (lf 927837191689322542) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 8043618185729653817398) (lf 1548473) (lf 1548473)) (node (lf 13429788193594314407980) (lf 9529622542) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162419)) (node (node (lf 89462576903014139050622984) (lf 1144027565989544014) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1695823) (lf 17248124940) (lf 1695823) (lf 1695823)) (node (lf 136905641074869) (lf 115454224252948) (lf 136905641074869) (lf 136905641074869)) (lf 3178861))) (node (node (node (lf 43433863553039) (lf 1144003925214478352) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661720085) (lf 9297870667660967264284) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901717) (lf 16778215457) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245805) (lf 135254024044626) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345582600) (lf 774711499381112872) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094009373) (lf 9150566932148176764958) (lf 4094009373) (lf 4094009373)) (node (lf 778273) (lf 8560235080896750436360) (lf 778273) (lf 778273)) (lf 3457297)) (node (node (lf 122608365592719) (lf 837768497676632116) (lf 122608365592719) (lf 122608365592719)) (node (lf 1468220762757849154) (lf 9150566947541339553850) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1135037413930401964) (lf 738668411596603406) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3440961)) (node (node (lf 8560118005452542083208) (lf 1117024659922944112) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465169) (lf 141298250317844) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672243) (lf 135250265948186) (lf 140204444672243) (lf 140204444672243)) (lf 3342709)))) (node (node (node (node (lf 1188972293469110281) (lf 3473789) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8707709976289488437388) (lf 9371648630159615164432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118211795902611) (lf 1157552657918656538) (lf 118211795902611) (lf 118211795902611)) (node (lf 113643749955257345633878072) (lf 945846087204618276) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 44531361882121) (lf 783715955829489692) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292327) (lf 7822257242551085383708) (lf 12819292327) (lf 12819292327)) (node (lf 14967070931) (lf 1157560359734657128) (lf 14967070931) (lf 14967070931)) (node (lf 1153061709118619870) (lf 1062964968028782642) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 102814874558611) (lf 837764099630121004) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341879) (lf 8043591158634331406380) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 693631311784656908) (lf 1990891) (lf 1990891)) (lf 3473693)) (node (node (lf 1315075283132653602) (lf 927843788759089210) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 15772278989) (lf 9298276037806919712880) (lf 15772278989) (lf 15772278989)) (node (lf 111225898279995991998988336) (lf 8560235084195285319694) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3342675))) (node (node (node (lf 1155085) (lf 711647910458277904) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 7895909108658213191704) (lf 3288719377) (lf 3288719377)) (node (lf 14564368595) (lf 945847192018108454) (lf 14564368595) (lf 14564368595)) (node (lf 69827243630651) (lf 134151559610406) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 14161240211) (lf 1080949679992365084) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 8043537107742221467678) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 738665108095533064) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 1062964968163213394) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025429) (lf 1135001675037114412) (lf 33537051025429) (lf 33537051025429)) (node (lf 516129) (lf 9371783754641110941742) (lf 516129) (lf 516129)) (node (lf 8255283307) (lf 1044912086343630860) (lf 8255283307) (lf 8255283307)) (lf 3211559)) (node (node (lf 95668787273890) (lf 1117004868713644108) (lf 95668787273890) (lf 95668787273890)) (node (lf 1495245659191222284) (lf 1157552656710696968) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 68727597867093) (lf 11140382740) (lf 68727597867093) (lf 68727597867093)) (lf 3514795))) (node (node (node (lf 112711552868493) (lf 927820693310562320) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686377) (lf 6198817663272125448220) (lf 16174686377) (lf 16174686377)) (node (lf 135804116164807) (lf 17248878696) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034554964132026) (lf 16778215474) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429905049) (lf 837756396606275614) (lf 14429905049) (lf 14429905049)) (node (lf 1126004373065261210) (lf 7896044219945569435678) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 17114587355) (lf 9127215112) (lf 17114587355) (lf 17114587355)) (lf 3227913)) (node (node (lf 10551816850933027127310) (lf 963865983540813870) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1515697) (lf 9371900852629469298742) (lf 1515697) (lf 1515697)) (node (lf 132507057873101) (lf 1062927584632930318) (lf 132507057873101) (lf 132507057873101)) (lf 3326259)) (node (node (lf 101716168335525) (lf 1135023665269669972) (lf 101716168335525) (lf 101716168335525)) (node (lf 12322920488879407095822) (lf 1157559254048997388) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1117027414004367540) (lf 1098987168514752532) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3244399))) (node (node (node (lf 9961593105864873598986) (lf 756694357796782104) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134702859460773) (lf 6641602571436743295004) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777879) (lf 141303082745906) (lf 1777879) (lf 1777879)) (node (lf 9445872513900345131196) (lf 134155988795496) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14563877001) (lf 819747502097350696) (lf 14563877001) (lf 14563877001)) (node (lf 12685107373) (lf 6641602578033813061672) (lf 12685107373) (lf 12685107373)) (node (lf 729121) (lf 9224317867551502254088) (lf 729121) (lf 729121)) (lf 3195157)) (node (node (lf 270365) (lf 954862087988478004) (lf 270365) (lf 270365)) (node (lf 14430101703) (lf 9372026955618059157562) (lf 14430101703) (lf 14430101703)) (node (lf 62129856929839) (lf 9529868302) (lf 62129856929839) (lf 62129856929839)) (lf 3547567)) (node (node (lf 59926403915789) (lf 1135039055815114819) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448525) (lf 17247387668) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672183) (lf 891797395997245466) (lf 140204444672183) (lf 140204444672183)) (lf 3342711))))) (node (node (node (node (node (lf 141841429446666) (lf 3473785) (lf 141841429446666) (lf 141841429446666)) (node (lf 130304007577765) (lf 1144050655733727352) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948557) (lf 141303082745876) (lf 16174948557) (lf 16174948557)) (node (lf 1144050661371822294) (lf 9002758795676143108132) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 113811198828687) (lf 837759151089598488) (lf 113811198828687) (lf 113811198828687)) (node (lf 134153036538020) (lf 6862972507520915324956) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564368537) (lf 1157554859894734918) (lf 14564368537) (lf 14564368537)) (node (lf 69827243729007) (lf 135255768875116) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 32437673631771) (lf 981877088682983464) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 9372026945722454507560) (lf 16980091061) (lf 16980091061)) (node (lf 1827025) (lf 5682236762817187397644) (lf 1827025) (lf 1827025)) (lf 3408153)) (node (node (lf 1319065) (lf 1116991674574110772) (lf 1319065) (lf 1319065)) (node (lf 1630345) (lf 9298239990318203011150) (lf 1630345) (lf 1630345)) (node (lf 61030076637231) (lf 9530359822) (lf 61030076637231) (lf 61030076637231)) (lf 3293511))) (node (node (node (lf 92369178460297) (lf 3408255) (lf 92369178460297) (lf 92369178460297)) (node (lf 97318524477583) (lf 9297933711458680799248) (lf 97318524477583) (lf 97318524477583)) (node (lf 981902380739747986) (lf 11006148641) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905641107641) (lf 9224317882944665042980) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 82209907429036952849055752) (lf 837755297094647836) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 9371783744745506291740) (lf 8120639543) (lf 8120639543)) (node (lf 16846119123) (lf 1126029660020228204) (lf 16846119123) (lf 16846119123)) (node (lf 1056895) (lf 134148204118066) (lf 1056895) (lf 1056895))) (node (node (lf 120407194820755) (lf 927836092177694764) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 9371765739143089799212) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642281) (lf 91268860657676) (lf 66528037642281) (lf 66528037642281)) (lf 3440927)) (node (node (lf 94569275629730) (lf 981886979388497978) (lf 94569275629730) (lf 94569275629730)) (node (lf 15772377295) (lf 10805583892) (lf 15772377295) (lf 15772377295)) (node (lf 1153054011597586640) (lf 8707908115977032499214) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3359067))) (node (node (node (lf 42334217707533) (lf 774698305241579536) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 6862900447727854010392) (lf 3288670225) (lf 3288670225)) (node (lf 52232641470535) (lf 1318962) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946306040904549089338) (lf 9224317884044176670758) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1243022086335823893) (lf 1134996726765027356) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16711622809) (lf 6862972508620426952734) (lf 16711622809) (lf 16711622809)) (node (lf 6376087631) (lf 1098953083653881864) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 1126027458379628648) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280084) (lf 810743594935025710) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 401441) (lf 9372080992216517935150) (lf 401441) (lf 401441)) (node (lf 1941613) (lf 8560235083095773691916) (lf 1941613) (lf 1941613)) (lf 3457321)) (node (node (lf 57727112241189) (lf 1080977167783411747) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432077) (lf 1157503178955145228) (lf 14027432077) (lf 14027432077)) (node (lf 1675407238955171892) (lf 15570108436) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3260771))) (node (node (node (lf 918828892453707914) (lf 1080953530431176720) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1378133375436873762) (lf 7526983236581629083676) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16577716439) (lf 1319022) (lf 16577716439) (lf 16577716439)) (node (lf 68727732019293) (lf 134153707094086) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 100066162573458) (lf 981874339568369694) (lf 100066162573458) (lf 100066162573458)) (node (lf 4094124085) (lf 9371783745845017919518) (lf 4094124085) (lf 4094124085)) (node (lf 17114587343) (lf 134149546344456) (lf 17114587343) (lf 17114587343)) (lf 3244301)) (node (node (lf 10671579279) (lf 1116988376039227438) (lf 10671579279) (lf 10671579279)) (node (lf 2105505) (lf 9372080996614564446262) (lf 2105505) (lf 2105505)) (node (lf 139104396091597) (lf 8707556835206096961550) (lf 139104396091597) (lf 139104396091597)) (lf 3522871)) (node (node (lf 128104984289445) (lf 1144031964036055126) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893165199) (lf 10805690382) (lf 13893165199) (lf 13893165199)) (node (lf 69827109511223) (lf 10335174682) (lf 69827109511223) (lf 69827109511223)) (lf 3457393)))) (node (node (node (node (lf 10872832138) (lf 3219847) (lf 10872832138) (lf 10872832138)) (node (lf 130303739076749) (lf 1144052852273938499) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948497) (lf 141303753916436) (lf 16174948497) (lf 16174948497)) (node (lf 1144050111280234678) (lf 127554355527716) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 927837191354310794) (lf 1080947480969371672) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 65425170161715) (lf 7822230220953321111580) (lf 65425170161715) (lf 65425170161715)) (node (lf 1794139) (lf 1157554860700041298) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747998) (lf 16778215534) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 32437673615371) (lf 1134999476013858856) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564735) (lf 9371729710346070769708) (lf 1564735) (lf 1564735)) (node (lf 2105561) (lf 7305550241306580729868) (lf 2105561) (lf 2105561)) (lf 3522841)) (node (node (lf 319523) (lf 927841589735833654) (lf 319523) (lf 319523)) (node (lf 1908953) (lf 9372081013107238862932) (lf 1908953) (lf 1908953)) (node (lf 13503521126143666798638) (lf 945833992576712718) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3490125))) (node (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (node (lf 96768768655502) (lf 9371783738148436525072) (lf 96768768655502) (lf 96768768655502)) (node (lf 1744981) (lf 1157554857613033508) (lf 1744981) (lf 1744981)) (node (lf 9445854497302006923448) (lf 1125990074984284196) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6493974569610265067656) (lf 927827290380328988) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825541145) (lf 8855419025868775440412) (lf 3825541145) (lf 3825541145)) (node (lf 1126021967331868826) (lf 1126035157578367094) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105599) (lf 1062958371093446726) (lf 2105599) (lf 2105599))) (node (node (lf 8043492070650799079562) (lf 981879287706239020) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 9371873825534146887724) (lf 12819292319) (lf 12819292319)) (node (lf 16712081641) (lf 115458116829196) (lf 16712081641) (lf 16712081641)) (lf 3178789)) (node (node (lf 30239724216359) (lf 1135009371618508858) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860593524874) (lf 137449759055994) (lf 119860593524874) (lf 119860593524874)) (node (lf 16577896691) (lf 1098956382189502478) (lf 16577896691) (lf 16577896691)) (lf 3539291))) (node (node (node (lf 9887797121270329483274) (lf 819744752043212816) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879702697) (lf 7822194189957278826520) (lf 11879702697) (lf 11879702697)) (node (lf 12618104422856248672326) (lf 13288874054) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204713140411) (lf 13288128562) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1243039680132513813) (lf 756694358199435294) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 67624193450011) (lf 8043591150937750011934) (lf 67624193450011) (lf 67624193450011)) (node (lf 8523604055) (lf 738665113061720072) (lf 8523604055) (lf 8523604055)) (lf 3449251)) (node (node (lf 103364831715482) (lf 918829992434565166) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564849) (lf 9371864822732938641460) (lf 1564849) (lf 1564849)) (node (lf 68727060930605) (lf 9224317869750525509644) (lf 68727060930605) (lf 68727060930605)) (lf 3391789)) (node (node (lf 57728185999397) (lf 1135020366734786638) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027432077) (lf 1157515273583230988) (lf 14027432077) (lf 14027432077)) (node (lf 134706483601589) (lf 16509747220) (lf 134706483601589) (lf 134706483601589)) (lf 3211625))) (node (node (node (lf 43431850270731) (lf 1134986279256350736) (lf 43431850270731) (lf 43431850270731)) (node (lf 29140480991253) (lf 8043492070646436053020) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401685) (lf 17248977012) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 129756465823826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117659959279762) (lf 1134996726899245086) (lf 117659959279762) (lf 117659959279762)) (node (lf 4094074925) (lf 8043735266125826129950) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 1098953083654127624) (lf 778333) (lf 778333)) (lf 3375377)) (node (node (lf 122608365592731) (lf 1144009971319816227) (lf 122608365592731) (lf 122608365592731)) (node (lf 1745101) (lf 8043735281518988918842) (lf 1745101) (lf 1745101)) (node (lf 1135039063399416012) (lf 738668407570071566) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3350935)) (node (node (lf 6789194545579406164104) (lf 1135026961187029059) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712209) (lf 141296774529038) (lf 1712209) (lf 1712209)) (node (lf 1684415537923153974) (lf 129752707727386) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3178869)))) (node (node (node (node (lf 145137145610249) (lf 3391869) (lf 145137145610249) (lf 145137145610249)) (node (lf 1062946280693858444) (lf 5829873768000938803216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1522266157712302146) (lf 10805788698) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 113643749955258445950943288) (lf 135250937036836) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 44531361898509) (lf 756694358065217564) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512784544570728486) (lf 8043600157037493141532) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12765696389844770185298) (lf 1157560358258262098) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 115457138711701987074490430) (lf 945864778902454322) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10404369013426501156891) (lf 783720897659125804) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341883) (lf 7600869300864496861228) (lf 8523341883) (lf 8523341883)) (node (lf 1153043564894748832) (lf 1098955282677137420) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3375389)) (node (node (lf 1351717) (lf 1144014371850010678) (lf 1351717) (lf 1351717)) (node (lf 15638143113) (lf 9298239996915272777818) (lf 15638143113) (lf 15638143113)) (node (lf 62129722695761) (lf 1098956382189010958) (lf 62129722695761) (lf 62129722695761)) (lf 3227987))) (node (node (node (lf 10403045515) (lf 734172510832263184) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 5829873772398985314328) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429731860) (lf 11141390374) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69827377979483) (lf 127554489745446) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674638256168252833928) (lf 963856087936163868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 9372026939125384740892) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 630578722004631560) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 9003056058540317540434) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 1080958476085649452) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 9372080991117006307372) (lf 17114325151) (lf 17114325151)) (node (lf 136355549880488) (lf 134149814779916) (lf 136355549880488) (lf 136355549880488)) (lf 3309861)) (node (node (lf 1324087980348203042) (lf 927853678659469379) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1679437) (lf 747672307484598280) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 11006148628) (lf 16577880275) (lf 16577880275)) (lf 3440993))) (node (node (node (lf 112710479093899) (lf 918813493921603600) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879686289) (lf 9371864807339775852568) (lf 11879686289) (lf 11879686289)) (node (lf 16577667287) (lf 17248698450) (lf 16577667287) (lf 16577667287)) (node (lf 9372081034555501134042) (lf 901170) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14429659283) (lf 810737553727979550) (lf 14429659283) (lf 14429659283)) (node (lf 11585104751533025091610) (lf 7527109338470707314718) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8523603999) (lf 7748380183268449107976) (lf 8523603999) (lf 8523603999)) (lf 3383707)) (node (node (lf 34636696870927) (lf 927837185984978990) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 9297996782744185028662) (lf 1548465) (lf 1548465)) (node (lf 13429734148749316948012) (lf 78068681179150) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3195187)) (node (node (lf 89464347826477860678582280) (lf 981901277938794580) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197523471) (lf 1157552656979132428) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664330421) (lf 127550328553492) (lf 139104664330421) (lf 139104664330421)) (lf 3244397))) (node (node (node (lf 43433863667727) (lf 1143993478645571600) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 9371657643955939688476) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 16778535034) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245757) (lf 137453047332946) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330573028833030774804) (lf 783718705078321192) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107757) (lf 9298140884738121613342) (lf 8389107757) (lf 8389107757)) (node (lf 761945) (lf 8707809033486695284744) (lf 761945) (lf 761945)) (lf 3490065)) (node (node (lf 8191210140627843104910) (lf 837768491234181172) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179225630400578) (lf 9298140900131284402234) (lf 179225630400578) (lf 179225630400578)) (node (lf 1135039063399170220) (lf 7748380186566983991310) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3473729)) (node (node (lf 8560118009301034123400) (lf 1117024657037197379) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7583965261) (lf 270356) (lf 7583965261) (lf 7583965261)) (node (lf 136905775538391) (lf 137449289236506) (lf 136905775538391) (lf 136905775538391)) (lf 3252619)))) (node (node (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 6862900443329807499280) (lf 1433647) (lf 1433647)) (node (lf 133605361361107) (lf 141297579835418) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775554793) (lf 7748524313849688014884) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44533509398537) (lf 810737553593761820) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577454263) (lf 8043618171436002656284) (lf 16577454263) (lf 16577454263)) (node (lf 138003676356819) (lf 1126027460996972648) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099733975230) (lf 115456103563314) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120407060603027) (lf 837764093187670060) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228243487) (lf 8855247897879028072492) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 7305604284502109274124) (lf 1925283) (lf 1925283)) (lf 3490077)) (node (node (lf 1315079681179164706) (lf 927843783054745658) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 13893214347) (lf 9372063014101892137072) (lf 13893214347) (lf 13893214347)) (node (lf 111225898279995991730552880) (lf 8707809036785230168078) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3391829))) (node (node (node (lf 15944059559947) (lf 756694357259911184) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703087) (lf 8043483061248158040088) (lf 7583703087) (lf 7583703087)) (node (lf 16443416787) (lf 1044926379994693665) (lf 16443416787) (lf 16443416787)) (node (lf 69827243499579) (lf 135251071254566) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29139004497941) (lf 1080949679992627228) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 6641602572536254922782) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 747672307484491784) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 9076861049233799479378) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069845) (lf 1135001672419401772) (lf 51129237069845) (lf 51129237069845)) (node (lf 499769) (lf 9298086850338686091310) (lf 499769) (lf 499769)) (node (lf 8255299691) (lf 7748524300655548481548) (lf 8255299691) (lf 8255299691)) (lf 3227943)) (node (node (lf 100066833784994) (lf 1135019264605519907) (lf 100066833784994) (lf 100066833784994)) (node (lf 12249124504285802504204) (lf 1157554855733985288) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727597867061) (lf 1044926379994693652) (lf 68727597867061) (lf 68727597867061)) (lf 3539297))) (node (node (node (lf 112711552966797) (lf 954852740864573456) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686353) (lf 6346391615862070296604) (lf 16174686353) (lf 16174686353)) (node (lf 14430134471) (lf 15838576673) (lf 14430134471) (lf 14430134471)) (node (lf 9298289549712696230074) (lf 115462009143366) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282224787) (lf 918823944785068062) (lf 12282224787) (lf 12282224787)) (node (lf 1126004373065261210) (lf 8043618172535514284062) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967070879) (lf 108860778528776) (lf 14967070879) (lf 14967070879)) (lf 3260681)) (node (node (lf 10551960966121102983182) (lf 981880387217866798) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1515681) (lf 9371909859828724056118) (lf 1515681) (lf 1515681)) (node (lf 132507057873069) (lf 1098956382188765198) (lf 132507057873069) (lf 132507057873069)) (lf 3391797)) (node (node (lf 92919941079177) (lf 1144030864524427348) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448519) (lf 1125988426924900364) (lf 14027448519) (lf 14027448519)) (node (lf 1135041812513849524) (lf 1099005860212703252) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3285391))) (node (node (node (lf 96217938927759) (lf 774708756306296856) (lf 96217938927759) (lf 96217938927759)) (node (lf 103366442524836) (lf 6862963500321660567580) (lf 103366442524836) (lf 103366442524836)) (node (lf 16711885015) (lf 141303619682354) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975676) (lf 135255500439656) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14564139161) (lf 837761900606865448) (lf 14564139161) (lf 14564139161)) (node (lf 12685107357) (lf 9371765736944066543656) (lf 12685107357) (lf 12685107357)) (node (lf 1056849) (lf 1044909887723470856) (lf 1056849) (lf 1056849)) (lf 3227925)) (node (node (lf 270361) (lf 963869287243235380) (lf 270361) (lf 270361)) (node (lf 14362984647) (lf 9298276008120105762874) (lf 14362984647) (lf 14362984647)) (node (lf 69826572574799) (lf 108861181181966) (lf 69826572574799) (lf 69826572574799)) (lf 3162439)) (node (node (lf 11068316686594672459788) (lf 1144046255204073507) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1712335) (lf 141300532297748) (lf 1712335) (lf 1712335)) (node (lf 136905775308983) (lf 9224263834251578359834) (lf 136905775308983) (lf 136905775308983)) (lf 3375481))))) (node (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 1144050653250650179) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432081) (lf 17247879188) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371822262) (lf 11006263332) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 783713206245908618) (lf 927831143637172248) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1098981675520925860) (lf 8043564128240474112028) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 2040025) (lf 108859033698337) (lf 2040025) (lf 2040025)) (node (lf 69827243663455) (lf 137454792163436) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 50029859676187) (lf 1080956280485314600) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 9372062974519473537064) (lf 12684992669) (lf 12684992669)) (node (lf 2105567) (lf 6051171644292049518604) (lf 2105567) (lf 2105567)) (lf 3424537)) (node (node (lf 1319057) (lf 1135006073083625524) (lf 1319057) (lf 1319057)) (node (lf 15637995657) (lf 9372026966613175435342) (lf 15637995657) (lf 15637995657)) (node (lf 69826438094895) (lf 134149948997646) (lf 69826438094895) (lf 69826438094895)) (lf 3342663))) (node (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 9371720687753653223440) (lf 105015105872015) (lf 105015105872015)) (node (lf 1089988771796639890) (lf 11007172644) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9445854497302812360920) (lf 1044925280886259748) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 79724190736521) (lf 918823944650850332) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639465) (lf 8043699236229295472668) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 141303619682414) (lf 14698569883) (lf 14698569883)) (node (lf 1056893) (lf 8707809067571555745862) (lf 1056893) (lf 1056893))) (node (node (lf 102815008776331) (lf 927836086473351212) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325087) (lf 8043618180232095678508) (lf 12819325087) (lf 12819325087)) (node (lf 197920146980969) (lf 7748380185467472363532) (lf 197920146980969) (lf 197920146980969)) (lf 3473695)) (node (node (lf 98967322140834) (lf 1080966176089964602) (lf 98967322140834) (lf 98967322140834)) (node (lf 14698537099) (lf 141302814277665) (lf 14698537099) (lf 14698537099)) (node (lf 1153054011597390000) (lf 1044913186258354190) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3391835))) (node (node (node (lf 42334217805837) (lf 783715955024183312) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703081) (lf 7822131139562495524888) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003847) (lf 1056818) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140467) (lf 1044926380397887526) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1243039678521868309) (lf 1134992876326379548) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1531963) (lf 8043564129339985739806) (lf 1531963) (lf 1531963)) (node (lf 8523604059) (lf 84671522357256) (lf 8523604059) (lf 8523604059)) (lf 3326211)) (node (node (lf 85837127663781805736280076) (lf 819750800632234030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 9371765743541136310324) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 68727060930667) (lf 8707809035685718540300) (lf 68727060930667) (lf 68727060930667)) (lf 3506473)) (node (node (lf 57727112241161) (lf 1080977171206242382) (lf 57727112241161) (lf 57727112241161)) (node (lf 1941709) (lf 88520081440780) (lf 1941709) (lf 1941709)) (node (lf 139104933028083) (lf 15838576660) (lf 139104933028083) (lf 139104933028083)) (lf 3309923))) (node (node (node (lf 918828892453732493) (lf 1080943082922860560) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 7600770212876601507868) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 2105454) (lf 16577650887) (lf 16577650887)) (node (lf 68727329366077) (lf 135253218738246) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117658348617874) (lf 1080950779503992862) (lf 117658348617874) (lf 117658348617874)) (node (lf 4094124077) (lf 8043699237328807100446) (lf 4094124077) (lf 4094124077)) (node (lf 14966972575) (lf 135249057988616) (lf 14966972575) (lf 14966972575)) (lf 3293453)) (node (node (lf 12819095707) (lf 1116988373153112110) (lf 12819095707) (lf 12819095707)) (node (lf 9445588753034933305504) (lf 8043699252721969889338) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 139104396091565) (lf 693632415322816526) (lf 139104396091565) (lf 139104396091565)) (lf 3391803)) (node (node (lf 101716168319113) (lf 1080983768276009050) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966972559) (lf 9530515470) (lf 14966972559) (lf 14966972559)) (node (lf 66528440148023) (lf 108861986488346) (lf 66528440148023) (lf 66528440148023)) (lf 3482023)))) (node (node (node (node (lf 1122313) (lf 3244411) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 5756068777307456864272) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 137449758998548) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 129753378816036) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1116982327987077144) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 8043591149838238384156) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978075) (lf 115459526344786) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186634747966) (lf 135256305746036) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 50029859659787) (lf 1144006675268616232) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341815) (lf 6715425585324827770924) (lf 4228341815) (lf 4228341815)) (node (lf 1777825) (lf 639588120282644492) (lf 1777825) (lf 1777825)) (lf 3244315)) (node (node (lf 417827) (lf 963870386754863158) (lf 417827) (lf 417827)) (node (lf 1777801) (lf 9372026971011221946454) (lf 1777801) (lf 1777801)) (node (lf 13503584176538449985582) (lf 1044913185855258638) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3457359))) (node (node (node (lf 9597722763) (lf 94568939282476) (lf 9597722763) (lf 9597722763)) (node (lf 104465417232526) (lf 9371864802941729341456) (lf 104465417232526) (lf 104465417232526)) (node (lf 64327403610195) (lf 1098968479837356068) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445854496202495295672) (lf 11140481062) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7674566190327676371080) (lf 954852741669879836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639529) (lf 9150566931048665137180) (lf 8120639529) (lf 8120639529)) (node (lf 6241869909) (lf 1157562559697469558) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 1098987168515080262) (lf 2105597) (lf 2105597))) (node (node (lf 8043618172539944263826) (lf 981879282807103532) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325175) (lf 9298140892434703007788) (lf 17114325175) (lf 17114325175)) (node (lf 136905372803241) (lf 127552744914956) (lf 136905372803241) (lf 136905372803241)) (lf 3195173)) (node (node (lf 10846928735012546469922) (lf 1135009369000796218) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 128656686547082) (lf 1157502079175065608) (lf 128656686547082) (lf 128656686547082)) (node (lf 16846332147) (lf 1107963581578461198) (lf 16846332147) (lf 16846332147)) (lf 3318163))) (node (node (node (lf 9887797121271134789642) (lf 837759150552727568) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879702673) (lf 9371765728147973521432) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 17248600134) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067229403) (lf 14093533234) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10182981059645553180693) (lf 774708756708950046) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 67623924949019) (lf 6863008537417445982238) (lf 67623924949019) (lf 67623924949019)) (node (lf 6376054815) (lf 9002749773083725561864) (lf 6376054815) (lf 6376054815)) (lf 3482023)) (node (node (lf 846764701413228684) (lf 918829986596020270) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564833) (lf 9372026952319524274228) (lf 1564833) (lf 1564833)) (node (lf 62129722466349) (lf 1125976880844750860) (lf 62129722466349) (lf 62129722466349)) (lf 3457325)) (node (node (lf 57727112224777) (lf 1135020364117164099) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 9395511308) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104933028053) (lf 16778215444) (lf 139104933028053) (lf 139104933028053)) (lf 3228009))) (node (node (node (lf 25840603766799) (lf 1134996725959720976) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 8855148809891132719132) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901719) (lf 16509747233) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 14093762642) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1253401) (lf 1144003926154002462) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 8043744273325080887326) (lf 4094074909) (lf 4094074909)) (node (lf 778329) (lf 7748524298456525225992) (lf 778329) (lf 778329)) (lf 3408145)) (node (node (lf 12819095695) (lf 1144009973803499566) (lf 12819095695) (lf 12819095695)) (node (lf 1736908) (lf 8043744288718243676218) (lf 1736908) (lf 1736908)) (node (lf 1135039063399415980) (lf 7748371179367729233934) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3375425)) (node (node (lf 8560118009301034123428) (lf 1144034163059310682) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465229) (lf 1098966829294845966) (lf 5436465229) (lf 5436465229)) (node (lf 1684412239320891446) (lf 10335666202) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3277173)))) (node (node (node (node (lf 145138219352073) (lf 3416479) (lf 145138219352073) (lf 145138219352073)) (node (lf 1062952877965025420) (lf 6862891436130552741904) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1522266157846519874) (lf 17248239642) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 113643749955258445950812216) (lf 137449960325156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26939175854089) (lf 774708756574732316) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639143) (lf 9371765730346996776988) (lf 12416639143) (lf 12416639143)) (node (lf 104576584825608357357961242) (lf 1157554862176436328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578889951) (lf 1098987168514752562) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10404369013426366930954) (lf 810742501865848876) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228309039) (lf 7822230229749414133804) (lf 4228309039) (lf 4228309039)) (node (lf 876579) (lf 6051225687487578062860) (lf 876579) (lf 876579)) (lf 3391773)) (node (node (lf 29140078370853) (lf 918836589504331834) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874766020744) (lf 9372026973210245202010) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 62129722695729) (lf 7748524301755060109326) (lf 62129722695729) (lf 62129722695729)) (lf 3277139))) (node (node (node (lf 1171595) (lf 702640711203520528) (lf 1171595) (lf 1171595)) (node (lf 3288719405) (lf 6862891440528599253016) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 11141128230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827377979451) (lf 129753513033766) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1269907) (lf 981874339434151964) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 9372080982320913285148) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 78074452492296) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 9076843034835289964626) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1116987276527599660) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 8043618181331607306286) (lf 516153) (lf 516153)) (node (lf 1925227) (lf 135249326424076) (lf 1925227) (lf 1925227)) (lf 3326245)) (node (node (lf 100617059377319) (lf 1080976068271767587) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625468941) (lf 9127075848) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315731) (lf 891802890870751252) (lf 16846315731) (lf 16846315731)) (lf 3473761))) (node (node (node (lf 95118293082253) (lf 927820693310300176) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 9372026936926361485336) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631495) (lf 15570108449) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034555501134010) (lf 16375513138) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12282224793) (lf 819744752982736926) (lf 12282224793) (lf 12282224793)) (node (lf 104466222637210) (lf 7600896314765679738910) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967070935) (lf 747672312316477448) (lf 14967070935) (lf 14967070935)) (lf 3178761)) (node (node (lf 52228882915343) (lf 954858789453594670) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 9371864823832450269238) (lf 1548449) (lf 1548449)) (node (lf 13429788191944845393964) (lf 945833992576466958) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3277107)) (node (node (lf 89464347826477860678565896) (lf 1080980469741125716) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61029271330831) (lf 1157554856002420748) (lf 61029271330831) (lf 61029271330831)) (node (lf 1135043461982863572) (lf 945864778902454292) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3309933))) (node (node (node (lf 9961448981879765196810) (lf 734172511369134104) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93091568025198314593222676) (lf 6862945485923151052828) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901657) (lf 17249026170) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527037) (lf 129757942218856) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330573028833030774792) (lf 783718698635870248) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107741) (lf 9371927861033094037534) (lf 8389107741) (lf 8389107741)) (node (lf 761937) (lf 945830695921139720) (lf 761937) (lf 761937)) (lf 3522833)) (node (node (lf 1318945) (lf 918833290969448500) (lf 1318945) (lf 1318945)) (node (lf 179226167271490) (lf 9371927876426256826426) (lf 179226167271490) (lf 179226167271490)) (node (lf 69826572574827) (lf 8560036925811680657422) (lf 69826572574827) (lf 69826572574827)) (lf 3506497)) (node (node (lf 8560118009301034107016) (lf 1135039055815114787) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436448785) (lf 1318932) (lf 5436448785) (lf 5436448785)) (node (lf 136905775538359) (lf 891797393312727066) (lf 136905775538359) (lf 136905775538359)) (lf 3277175)))) (node (node (node (node (lf 10268844169) (lf 3539325) (lf 10268844169) (lf 10268844169)) (node (lf 61026184060943) (lf 7895918111459421437968) (lf 61026184060943) (lf 61026184060943)) (node (lf 120410819158163) (lf 1157560354500165658) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775554777) (lf 9002902910864219226148) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 82209907356971112272592904) (lf 810733699330375708) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16577388711) (lf 8855274910680699322396) (lf 16577388711) (lf 16577388711)) (node (lf 16846151899) (lf 141303082762348) (lf 16846151899) (lf 16846151899)) (node (lf 1153061709118423230) (lf 1098993765584617522) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 102814874558603) (lf 918828887084204067) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341871) (lf 9150395803058917769260) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 8559982881516640485388) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 1315079681447600162) (lf 954865386523361338) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 15772377293) (lf 9372081028500401651824) (lf 15772377293) (lf 15772377293)) (node (lf 111225898279994892218925104) (lf 945833994456023054) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3424597))) (node (node (node (lf 42332338626571) (lf 756683906732064784) (lf 42332338626571) (lf 42332338626571)) (node (lf 3288703017) (lf 6198817661073102192664) (lf 3288703017) (lf 3288703017)) (node (lf 16443449557) (lf 1157554857747251238) (lf 16443449557) (lf 16443449557)) (node (lf 13946306041455445885018) (lf 137450094542886) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 46731190542357) (lf 1116982328255512604) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 6862963501421172195358) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 9126969352) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 9224435001823744327762) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025421) (lf 1144008874291871788) (lf 33537051025421) (lf 33537051025421)) (node (lf 499761) (lf 9371927869829187059758) (lf 499761) (lf 499761)) (node (lf 16846266603) (lf 8560181039900245147660) (lf 16846266603) (lf 16846266603)) (lf 3309863)) (node (node (lf 100067236438178) (lf 1135019267223158860) (lf 100067236438178) (lf 100067236438178)) (node (lf 12249124504285802504204) (lf 1098966828892192776) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 66528305913909) (lf 409620) (lf 66528305913909) (lf 66528305913909)) (lf 3162467))) (node (node (node (lf 774704907479523466) (lf 963849490866397200) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 32439284441139) (lf 6641539521041959993372) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577650899) (lf 15839010924) (lf 16577650899) (lf 16577650899)) (node (lf 9372076526007534436538) (lf 127556637229126) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14429708435) (lf 927831144039825438) (lf 14429708435) (lf 14429708435)) (node (lf 137451571470490) (lf 8855274911780210950174) (lf 137451571470490) (lf 137451571470490)) (node (lf 14967038159) (lf 115457848393736) (lf 14967038159) (lf 14967038159)) (lf 3293449)) (node (node (lf 10551960982613844549658) (lf 1080959575597105187) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105529) (lf 9372026953419035902006) (lf 2105529) (lf 2105529)) (node (lf 139104127639757) (lf 6051225688587089690638) (lf 139104127639757) (lf 139104127639757)) (lf 3424565)) (node (node (lf 128104447402149) (lf 981902377450422358) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448463) (lf 141296773791758) (lf 14027448463) (lf 14027448463)) (node (lf 1135043461982617780) (lf 134148204118036) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3375473))) (node (node (node (lf 113810124972175) (lf 783715955561054232) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675520925860) (lf 8043555121041219354652) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384921) (lf 141303753916466) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606910140) (lf 137454523727976) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 972878685320454280) (lf 918826693899681832) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091067) (lf 8043618178033072422952) (lf 16980091067) (lf 16980091067)) (node (lf 663585) (lf 9224416946743304585224) (lf 663585) (lf 663585)) (lf 3277077)) (node (node (lf 270353) (lf 981883685752750132) (lf 270353) (lf 270353)) (node (lf 1712327) (lf 9372026965513663807564) (lf 1712327) (lf 1712327)) (node (lf 69826572574767) (lf 115458251046926) (lf 69826572574767) (lf 69826572574767)) (lf 3211591)) (node (node (lf 11068532865974057410572) (lf 1144046257687216240) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948559) (lf 115459526115348) (lf 16174948559) (lf 16174948559)) (node (lf 140204310421719) (lf 91270471270436) (lf 140204310421719) (lf 140204310421719)) (lf 3408249))))) (node (node (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 1144052852273938467) (lf 103915460010125) (lf 103915460010125)) (node (lf 1974481) (lf 141303619682324) (lf 1974481) (lf 1974481)) (node (lf 1117028513516011702) (lf 108862657576996) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 927828394321764490) (lf 954852741401444376) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1499191) (lf 9371729701549977747484) (lf 1499191) (lf 1499191)) (node (lf 1777817) (lf 1098987171535028294) (lf 1777817) (lf 1777817)) (node (lf 69827243663423) (lf 16375513198) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 50029725442059) (lf 1080956277062393896) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091053) (lf 9372080988917983051816) (lf 16980091053) (lf 16980091053)) (node (lf 1826977) (lf 78074720927756) (lf 1826977) (lf 1826977)) (lf 3473689)) (node (node (lf 1335331) (lf 1144013272338382900) (lf 1335331) (lf 1335331)) (node (lf 1908945) (lf 9372081009808703979598) (lf 1908945) (lf 1908945)) (node (lf 13503584177088541573198) (lf 135249460641806) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3391821))) (node (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 855780697969049742) (lf 9371765723749927010320) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1089990970819895442) (lf 17248321572) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9445854497302812360888) (lf 9003056033251550101540) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 114908697059469) (lf 918820090991370268) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639449) (lf 9371864809538799108124) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855771) (lf 137449758998638) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 945864780781600838) (lf 1056889) (lf 1056889))) (node (node (lf 120409073901723) (lf 954857689941966892) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325179) (lf 9371783753541599313964) (lf 17114325179) (lf 17114325179)) (node (lf 197919610052648) (lf 9395650572) (lf 197919610052648) (lf 197919610052648)) (lf 3490079)) (node (node (lf 98967590576290) (lf 1080966172667043898) (lf 98967590576290) (lf 98967590576290)) (node (lf 15772377227) (lf 141303082745889) (lf 15772377227) (lf 15772377227)) (node (lf 1153054011328954544) (lf 9003056021156922195982) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3440987))) (node (node (node (lf 9887652997286160605194) (lf 783705504496336912) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703057) (lf 8043492068447412797464) (lf 7583703057) (lf 7583703057)) (node (lf 12618104422856315822162) (lf 2105394) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204713140459) (lf 9003056034351061729318) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10182981059645553180693) (lf 1144003926019784732) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 67624059232307) (lf 6862999530218191224862) (lf 67624059232307) (lf 67624059232307)) (node (lf 6376087583) (lf 738665109035188232) (lf 6376087583) (lf 6376087583)) (lf 3350935)) (node (node (lf 85837127663781805736230924) (lf 837765199141748782) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564861) (lf 7822257255745224917044) (lf 1564861) (lf 1564861)) (node (lf 68726792478765) (lf 945832894944395276) (lf 68726792478765) (lf 68726792478765)) (lf 3522857)) (node (node (lf 26940786647049) (lf 1080977167783411779) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679501) (lf 141296639574028) (lf 1679501) (lf 1679501)) (node (lf 139104664576213) (lf 901140) (lf 139104664576213) (lf 139104664576213)) (lf 3342691))) (node (node (node (lf 1171471) (lf 1116982327450206224) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 7822131141761518780444) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 16375513121) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419804) (lf 137452242026566) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 117659959230610) (lf 1080953531370700830) (lf 117659959230610) (lf 117659959230610)) (node (lf 4094124061) (lf 9371864810638310735902) (lf 4094124061) (lf 4094124061)) (node (lf 17114587295) (lf 137448081276936) (lf 17114587295) (lf 17114587295)) (lf 3211535)) (node (node (lf 14966579355) (lf 1135002774548742190) (lf 14966579355) (lf 14966579355)) (node (lf 581699) (lf 8043708259921224646714) (lf 581699) (lf 581699)) (node (lf 132507057627309) (lf 6125057700878335901710) (lf 132507057627309) (lf 132507057627309)) (lf 3506491)) (node (node (lf 128105521160357) (lf 1080983764853276739) (lf 128105521160357) (lf 128105521160357)) (node (lf 122609439662223) (lf 945844441963970574) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826975031351) (lf 115459056353306) (lf 69826975031351) (lf 69826975031351)) (lf 3506545)))) (node (node (node (node (lf 22541666230281) (lf 3277179) (lf 22541666230281) (lf 22541666230281)) (node (lf 846773498580074636) (lf 5829855753602429288464) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033618231379) (lf 141304022384660) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440393833) (lf 11006754852) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9346855575561) (lf 734173611149213724) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437260579666835947558) (lf 9371756723147742019612) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 67626341195803) (lf 1098993768604794962) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634616894) (lf 137455329034356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50031738740763) (lf 1144006672785104936) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 6862999537914772619308) (lf 4228341807) (lf 4228341807)) (node (lf 2105553) (lf 693631310173995020) (lf 2105553) (lf 2105553)) (lf 3277083)) (node (node (lf 1351843) (lf 1080963973643681827) (lf 1351843) (lf 1351843)) (node (lf 1908873) (lf 9298276023513268551766) (lf 1908873) (lf 1908873)) (node (lf 1974385) (lf 1062927584633176078) (lf 1974385) (lf 1974385)) (lf 3162451))) (node (node (node (lf 10403029131) (lf 102265520676922) (lf 10403029131) (lf 10403029131)) (node (lf 855780697969049742) (lf 9372026932528314974224) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327672045651) (lf 1157559255659610148) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056315) (lf 108862791794726) (lf 2056315) (lf 2056315))) (node (node (lf 7674638256168252850316) (lf 954848888547205148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 9298140883638609985564) (lf 8120639513) (lf 8120639513)) (node (lf 6241869901) (lf 76974940848136) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 1126008766681956422) (lf 2105593) (lf 2105593))) (node (node (lf 8043618172539944263818) (lf 1080958476085461027) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 9371927868729675431980) (lf 12819226783) (lf 12819226783)) (node (lf 16175145129) (lf 129751768203276) (lf 16175145129) (lf 16175145129)) (lf 3227941)) (node (node (lf 1324083581899038754) (lf 1144016570873266234) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128657491853450) (lf 141296371138568) (lf 128657491853450) (lf 128657491853450)) (node (lf 16443662547) (lf 9224480000436622770190) (lf 16443662547) (lf 16443662547)) (lf 3375457))) (node (node (node (lf 95117487743115) (lf 837748700024881168) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686383) (lf 7822257240352062128152) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 14093533217) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067163867) (lf 15570108466) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10671562899) (lf 774706001822973982) (lf 10671562899) (lf 10671562899)) (node (lf 11585104751533025091634) (lf 8043600158137004769310) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8523604047) (lf 9076536749378697986056) (lf 8523604047) (lf 8523604047)) (lf 3514795)) (node (node (lf 103364831715468) (lf 927837185984806947) (lf 103364831715468) (lf 103364831715468)) (node (lf 2105535) (lf 9372080995515052818484) (lf 2105535) (lf 2105535)) (node (lf 68726792233005) (lf 693632409685622798) (lf 68726792233005) (lf 68726792233005)) (lf 3506477)) (node (node (lf 57727649128457) (lf 1144027563506122787) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906480269) (lf 10805673996) (lf 15906480269) (lf 15906480269)) (node (lf 139104933028021) (lf 108856349179924) (lf 139104933028021) (lf 139104933028021)) (lf 3309929))) (node (node (node (lf 43432789811215) (lf 1134986279256612880) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412501) (lf 9150296715071022415900) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401625) (lf 17248993398) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 134154512400466) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 48929945329673) (lf 774711505823563816) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107765) (lf 8855419026968287068190) (lf 8389107765) (lf 8389107765)) (node (lf 1056863) (lf 891787500392595464) (lf 1056863) (lf 1056863)) (lf 3440913)) (node (node (lf 14966579343) (lf 1144009971319988270) (lf 14966579343) (lf 14966579343)) (node (lf 1630279) (lf 8855419042361449857082) (lf 1630279) (lf 1630279)) (node (lf 1080994218401956012) (lf 8560027918612425900046) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3408193)) (node (node (lf 8560081976655523119240) (lf 1117024657037197347) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7583965263) (lf 88521021014036) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537855774774) (lf 134150754304026) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3309941)))) (node (node (node (node (lf 145138219417609) (lf 3441021) (lf 145138219417609) (lf 145138219417609)) (node (lf 1062952877763625100) (lf 8043483056850111528976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 120410953392339) (lf 945844442769276954) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445145505848) (lf 891802890870865956) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44531361898505) (lf 774704902311346204) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577405111) (lf 7527109337371195686940) (lf 16577405111) (lf 16577405111)) (node (lf 12765696389844770185242) (lf 1157559260223012968) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 140204310257855) (lf 1044950569250865202) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120407194837147) (lf 810742495423397932) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 7896017206044386557996) (lf 4228309023) (lf 4228309023)) (node (lf 194620672196642) (lf 84671790792716) (lf 194620672196642) (lf 194620672196642)) (lf 3440925)) (node (node (lf 10773132750418941878306) (lf 918836583665786938) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14698537165) (lf 9372081016405773746266) (lf 14698537165) (lf 14698537165)) (node (lf 111225898279995991999184976) (lf 891790798927478798) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3293523))) (node (node (node (lf 1269899) (lf 734173610343907344) (lf 1269899) (lf 1269899)) (node (lf 3288719401) (lf 7600761203478323494936) (lf 3288719401) (lf 3288719401)) (node (lf 12544308438262711230484) (lf 17248337958) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727731871803) (lf 11140972582) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1728659) (lf 981870486714081308) (lf 1728659) (lf 1728659)) (node (lf 16711622839) (lf 6862945487022662680606) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 7748272096877392019464) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 9224416987425234813010) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 1135001672419213347) (lf 15944730714125) (lf 15944730714125)) (node (lf 516145) (lf 9297996778346138517550) (lf 516145) (lf 516145)) (node (lf 7449976939) (lf 137448349712396) (lf 7449976939) (lf 7449976939)) (lf 3162407)) (node (node (lf 819750800968704162) (lf 1080976068271767619) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1495254456089575501) (lf 1044909887320236040) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 2007157) (lf 1098968476816801812) (lf 2007157) (lf 2007157)) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 927831143100301328) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653521) (lf 9372080980121890029592) (lf 11879653521) (lf 11879653521)) (node (lf 14967038163) (lf 15570575464) (lf 14967038163) (lf 14967038163)) (node (lf 9372081034555501002938) (lf 16509747250) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 14429708441) (lf 837759151492251678) (lf 14429708441) (lf 14429708441)) (node (lf 137451705696443) (lf 7822257243650597011486) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967070927) (lf 9002758780282980319240) (lf 14967070927) (lf 14967070927)) (lf 3211529)) (node (node (lf 52231030431771) (lf 963865988708352046) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 9371873831031705026614) (lf 2105533) (lf 2105533)) (node (lf 139104396091627) (lf 1044913185855012878) (lf 139104396091627) (lf 139104396091627)) (lf 3309875)) (node (node (lf 97318121824421) (lf 1117009266760155220) (lf 97318121824421) (lf 97318121824421)) (node (lf 12322920488879407095878) (lf 1098966829160628236) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1135043461982863540) (lf 108859033698324) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3211631))) (node (node (node (lf 9961593105863934074890) (lf 702645109250031640) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134702591025317) (lf 8043537106642709839900) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384981) (lf 141302814277682) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606975724) (lf 15570157672) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84628054252200188107194376) (lf 810740302842593320) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 9372026940224896368670) (lf 12685107381) (lf 12685107381)) (node (lf 1056857) (lf 9076743914961557405704) (lf 1056857) (lf 1056857)) (lf 3178773)) (node (node (lf 270367) (lf 927840490224205876) (lf 270367) (lf 270367)) (node (lf 1468220762757849154) (lf 9298239979323086733370) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129856929871) (lf 747675610851360782) (lf 62129856929871) (lf 62129856929871)) (lf 3522881)) (node (node (lf 1417261) (lf 1135039058432458864) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 2105364) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672215) (lf 7748524308352129875994) (lf 140204444672215) (lf 140204444672215)) (lf 3309943)))) (node (node (node (node (lf 11342585993) (lf 3359103) (lf 11342585993) (lf 11342585993)) (node (lf 61026049777679) (lf 8043492064049366286352) (lf 61026049777679) (lf 61026049777679)) (node (lf 133605361344659) (lf 1157562553523453978) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775456441) (lf 945846089083928612) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82209907429036952849072140) (lf 819740898585133084) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 9150422815860589019164) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967070875) (lf 1157559260491448428) (lf 14967070875) (lf 14967070875)) (node (lf 1153061708849987774) (lf 127550731649074) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120407060603019) (lf 918828892922937388) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341855) (lf 9297969755648862617644) (lf 8523341855) (lf 8523341855)) (node (lf 16242262178) (lf 90169349013516) (lf 16242262178) (lf 16242262178)) (lf 3359007)) (node (node (lf 99517413531813) (lf 963872585778118714) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698520715) (lf 9372081032898448162936) (lf 14698520715) (lf 14698520715)) (node (lf 132507057856689) (lf 9076743918260092289038) (lf 132507057856689) (lf 132507057856689)) (lf 3539285))) (node (node (node (lf 24740957921293) (lf 774698303698001936) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 6346391613663047041048) (lf 3288702993) (lf 3288702993)) (node (lf 134154915848402) (lf 1157560355305472038) (lf 134154915848402) (lf 134154915848402)) (node (lf 13946306041455445884986) (lf 91266847490086) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 46732801155093) (lf 1116978477548462108) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 8043555122140730982430) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 74770146295816) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 1108000964973805650) (lf 3285391) (lf 3285391))) (node (node (lf 51129237069837) (lf 1144008871808360492) (lf 51129237069837) (lf 51129237069837)) (node (lf 466993) (lf 9298239972726016966702) (lf 466993) (lf 466993)) (node (lf 1941739) (lf 8707754992490189996044) (lf 1941739) (lf 1941739)) (lf 3326247)) (node (node (lf 1384489) (lf 1144026466477916236) (lf 1384489) (lf 1384489)) (node (lf 1712333) (lf 1157559253780561928) (lf 1712333) (lf 1712333)) (node (lf 68727329169461) (lf 13288128532) (lf 68727329169461) (lf 68727329169461)) (lf 3195235))) (node (node (node (lf 918820095555379338) (lf 981863889644314640) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1378131176279400482) (lf 6715326497336932417564) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 135804653068487) (lf 17248911468) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 129755660517446) (lf 2072701) (lf 2072701))) (node (node (lf 14429905043) (lf 954852741804097566) (lf 14429905043) (lf 14429905043)) (node (lf 137451705688218) (lf 9150422816960100646942) (lf 137451705688218) (lf 137451705688218)) (node (lf 17114587351) (lf 129751499767816) (lf 17114587351) (lf 17114587351)) (lf 3178765)) (node (node (lf 86441664369572614550798350) (lf 1080959579020197934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 9298276005921082507318) (lf 1450145) (lf 1450145)) (node (lf 139104127639725) (lf 84671925010446) (lf 139104127639725) (lf 139104127639725)) (lf 3359031)) (node (node (lf 128105521160359) (lf 1080981565829988387) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858267791) (lf 1157509776159227918) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 90170288537626) (lf 2023543) (lf 2023543)) (lf 3408241))) (node (node (node (lf 113811198713999) (lf 783709902542848024) (lf 113811198713999) (lf 113811198713999)) (node (lf 134153036562613) (lf 9297933718055750565916) (lf 134153036562613) (lf 134153036562613)) (node (lf 1777877) (lf 1157552660871446598) (lf 1777877) (lf 1777877)) (node (lf 1153060609204256956) (lf 15838593132) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1269787) (lf 927833893154439208) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 9371864816135868874792) (lf 12685058221) (lf 12685058221)) (node (lf 106390194915959185433296928) (lf 1107960283043577864) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293461)) (node (node (lf 1319071) (lf 1080962874132037667) (lf 1319071) (lf 1319071)) (node (lf 1777863) (lf 9372062994310682837068) (lf 1777863) (lf 1777863)) (node (lf 62129856700463) (lf 127552879132686) (lf 62129856700463) (lf 62129856700463)) (lf 3227975)) (node (node (lf 90673421238059478307602444) (lf 1144046255204073539) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448465) (lf 141301337702420) (lf 14027448465) (lf 14027448465)) (node (lf 135805995245751) (lf 7748380198661611896868) (lf 135805995245751) (lf 135805995245751)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p31024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c43568b630b721a8430c88030d9a1d0c3ff86cb0dde1ac45ae8faf0a922d542a58b23185e0d841ab8fb318f608641c78193192e07542ee819f15f531ee01c8059144e05f463d4faf985e3eba7dac2ad055e2bec0108a4c9f6709141238afb003e289a7d8cc2f0d561ac45ae86ad16c60dac5aa85491f5f2eec1c78c949f4b091c63dc3f7014530be61786ab0d5e2d8435886ad0ad63e9463d4f8b848e0fdc2ce4f0f85de19ba63dcf8b0d621ab4617856b0ada1aac1b183571e1e31ec7d6ca9500b6053a63dcc7b0a861aac3578b610d5a2d8c350850b06c60d747d38fab855a0abc57d8a4d1f53008407e4f0f8d561abc5b086ad16c6142c2db85b91e1d3e9e17a84bd0c3219bc3fe8f9b902a204a7c5c6b10d5a30bc2b5856d18f6150c35586af16c22d745b186a106c60d5c7cd8afb055a09147d38fa90c321ff43ff86c90d96204c3f0859d09ea0fdc3378a2705ea01647c54fa98d621ab4617856b0d561abc5b08fa588e23e927d3cc2f0d621ab42b586ab0d5e2d845b185b91f4b0dac5ac4fa39f3e289c0078fa181fa29327cfc50f06c60d8402c80b29f3b3e545a24f9b8d621ab4617856d0d561abc5b08b6313260d747cd85af0a3d3e6e79d8c1f16893e5e033822c98f71ac461786ad18f615ac1b58f8f8d5a1aac5b186af1f1e2d827cac19f05091c2e368870a98f71ac43568c2f0ad615b43558b5d0d5e2d842918afb06ba0d5c1b585dd033e09ea617cc7b0a323e546174c7b86ba0d5c7cb8c7b1f3316dc13f4c0b9816183c6004c7b9f321ac43568c7a9f333e5c28c85430d561abc5b086b116ba1ab45b186a106c60d5c0a78a95097a0bd433788130d921f7c63585d506d615cc5aa819f07e62bec12285230b393e5e28c86ab0d5e2d843568b63168a175c60fc5bb18d52d5e0848637183d2b465ab84d115a131ee10583cf0ae530be35586af16c21ab45b1835d06ae0a145a285bb185e301c1358c7a9f2b1ab4357835d06ae09ec2eb4f938d9a1e241de4f9190121ef27c7cb590b7231aa7c6c36306ae053a7c5c14f15291e561ab834f0d7e0b6235ec41500061e543ed86bc9f1300547c3c7370dab202436a4f8588b60dea7c1c27303393e0635584e30a250496192812502e53dfe296862c94ff3dfc17482e514fd3dfe53d82f315413df6353846d098213fa7bdcf550ee13cd679a8146823b0d3c28281728233047408c800a9ef30c047bbc18102953dd62bd8f7389fe3cbc7a487ae9ee30c040c0811b0295207e40f882110213dbe0c082fb06420d92113c3590692089a7b6c5ad0a3d3dae1248214825f11fc21f412d825e00140964f6987f6135c28983971ecf11fc1b645a98d62101c2d44f658d6216a27b1c76f06893d862c8858a9e973d2c1a24f5f833e07d27aec18f032207aa7adc5b10c053d662368f349eaf1b443dd4b058d461a9c5824f558d961ffa79ac4ff0e2a20543d841419e6a05027a9c8150e953d460c0805b02991ede40a879a8d9f1b3c3db84fe9e9f0bcc7a6c4b90a9e07fc1de874f0f171ee43c54f4b8eda3d26410881e9e8f12143154f458f261c363f9870c9e8714f42b84bcb8a6218b25e4c25105fe067c5e58bc906c93d0612882ff033e083a79fc14704ea1c5c3aec8010eb93cf62d8851e9e77067c79cc2ff04f93cde29e851e9e6b1c6c1a286cf0ee93cce6238c4306c930de6198c3706c93cc619082d497ef2fd45fb83648dd31fcc37446938d46133c3494f2f8d461a4a796c6a5097a0d140a3876f1e57205438a4f29868a1f8c3f287729e4f1a9435485509e4b1e4c791c7f310191e5e27f87a310421eba361c7970b861b0c3f747d190121f42790c739035d1efe3df851697071ac435686ab170e15f45c14efd8b663bf23c1cf1b06e51cfe3d687828d8f1b1c39f4f1f8e7e0ddc36387849e2b0da478a46e790161b9a78ec36703163b5278dc7830f5a1cf278cc6bd00053c5e1b484451e2b0ddc20a8f138efa202c3c846bf8d5a1aac1ab834f0a821afc16a86588d671acc0014f118a6e145a787c43f16b11cd636387348d7f1afc6234f098d621ab47844f0d878e0db2209c36908253c2e0148eda9dbb000c76e819c8def202437b4115805204dc08a41b3831606ca781c5930a493c061b485bb0b720984782841296bf1eb43cb47c38a2e104c3e187558fb61e5235fcf030a823c042d685b118a631ac78581a9069e0d7414f8c6506d2062c24587550d7e1f0c28b86b10d5a3c24764475586d21abc35687550f2a097c5af84128e73145c39c880b0f7d3c2e1468c6e9e130f142b54f018a821ab43558f009e0f0da420a82631e0b1e5c3d687568367087c0d94f038a821ab435585b51e033b8c32a4eff83160a34774c5171dd2098a77ec6af0d5611743014b5f8b7a16fc5af4efb826e032a77ccecb0ea51ade12f87530d6e1ce40d84ef78f86145a77ac7511de720243954ef19dde3ba428b4eef84da098236fc8090dbd3bb61378eeb8a2e0984774c7c31dcf1f6c3aa4ee5814a00b40444ee386ae0d3c16a46b98d72000a770c6af0d5611643014ed39da61ce276fc5170f8a1b0636186c100053b7639588090d653b6e09b804c9db300b40054ed786ee3b563be8ed38d6e1ad635a80029da31efc767c80b0ef91aee35d8ecd8f82145a765c80b0e713b2629b8c5e9d8f062c0d94ec5831a097a113c191044d) (ReplayFast.packedGroup 6 0xa4c368876299431ac435589fd193f00c40054c958c5e0b6c5bc4c8390421d7a63dc36306ae02d40a54c79900a30f63dc8708985700d40054bb9862e0d125d3c2f5028d2dfe2dd8f0e96fb0d841ae8f5e86e3148c1b84b5d96521eba5aac4ff16971c1440087b28d9b1b343784b2990421c7a57fc0f716b6051a12fc18d0d5e1ab435585ab0c0618142eb8441050e09942088f0504bd2b9e017811c8d6f062c35b4a538d5e1ab428e85d6945b1ac435686ab145a294c5ce4aa78a3217520d2c18f0349294e2a68b32945b1ac435585490a9e2cc209ac13516ba1aac3588b7d0d5a2e04516854b15f62ca2516cb5d18f204d461586ab16c22d2c1358c028eb71b4437a474986c204d43558b5d0d5a2e043588b7d06ae0864594854b18bd0dc60078bb883ff0dc47688516826b1abc3558b7f0d622df409a8aff0a46316435786b10a6604d609a803903261aac3568b810d622df43a4800d003e28b40be824707ee028c37686c90e961d6c5a5819f1652152c17981fe8eb71aac3a4802114a6007c51686af16fe1ab45c085bb0eb51d2635586af16fe1ab45c0835d06ae1d242db85bb04fe2d2a3a6c50f06c60d840328063005a02c23a4c1350072064c35786ab16fe1ab45c0850f0a160d8c1b0835d187a28b4058802d0e922a9c03184bd05ea067c5a582a90e9a02ec5aa474d82f23cfa3a4c50f06c20d8c0588067026a00e40c98b5d0d561ab45c086b116fa1a841ab8055165209042a582f3174e07fc3a4874d0da61b3438f8819029619bc07f84eb02b6058c5734c3d826a0d8c1ab808d187a067c0328061005e052a61ec6ab0a160d8c1ae8b4b16aa1d6e3558135137e0d8c1ab875b01762a9c0a58b63805e2f623adc6af0d562dfc23a82a90d5a2e04177817d032609d43ad86c90e0603ca09acb5d06c20d5c10a86ab0d5e2dfc3588b7d026a148c57f8bbf145a2d743568b8106c60d5c594854b17aa00fc5b14bbf8a1e0d8c1b0801f01652d8e0a78aa6826b2efc35586af0d620d8c1ab814f154e14cc3558b6316962efc5ae86ad17021ac45be850f06c60d840cf81e9165202cc09a8a2c985f1ac435781dd0a652d8e5df8b5d0d5e1aac5bf86ad17021ac41ae834f04ca16ec5b18c9f0bae31e42d585331942077460f8c3c96c71aac3568b8116ba1ac45be836106ae2d8a60fc29f051a264a5dfc35716ba0d8435586b116fa1ab45c08c9516c7152c10a8b288f7b1ef428b4b5d8d5e1aac5bf86b116fa1ab42b98b5d16c63d042998aff0a4631625b1c6ad0d561abc5bf8b8116962eec60f4b5d8d5a1ac42b9820b16ba2d8c6358bbb8d621abc35685d70a3215aa5b1c6ad0d6215cc1058b6186ba0d5c13d4b5d8d5e1aac5bf86ad17020d741ab85b70b760a145a54b5b8e2a20543814b598d9a1f8a5aac0fd14a52d161ae8357164716dc1424afb86c20d5c1084135826a07dc2a5803f00ca2f52568c6b10d5e00842994a8f817e02f45474a9583260a12526c6d10e8d289e0cf82109327143c5a2800d0a16264c1ca85210d561ac45ae8a4d16aa0fcc3568b630a9212e43578b610d420d741ab8a9500720ef43c387890d921b343ef88190b3a0cf412082450cde2c8c57d85b70b763e724c9cc2f0d561ac45ae86ad16c629345aa8549174e0fcc25c8b45001a1abc5b089930d420d841ae834f070232542918afb03e606f454a8039077a2efc3c386c90dda1ec427f8ad1144e091c7cb809e95a31aac287836306c202c403f807b15a12a563558a4d16aa2d14006850f06c60d840598f8d144d29361b586ab0d622d745268afb168a00343568b630a160d8c1ae8a950a963e8c5914a958d5a1aac5b186af16c22d642dc86b116ba293457d8523185e32545ad8c9e949b2d140068c2f0d56264c285836306ba0d5c5dd836b16b2300c07e8a4d017a2a540a7805302962f6605a800a96b730bc35586af0d5a142c28285d50b5616bc6508c8b0702320c233844516b52efe5a2800d0d561abc5b0850b06c60d7423a8fa097771aac3588b5d0d5a2d8c2a58b231f3e2d1400686af16c21a84285836306ba0d5c1b58b590b7211c425a8bbb0a4218643fe86c90f3610dc07e8a4d017a3eb25ddc6ad0d562d8c1b58b590d5e2d842dc86b116ba2d14006854b16460d841ae81f5033e177464b859119492d1661786ab0d5e2d843588b5d0d5a2d8c1b0835d18f614842918afb17b22eec0fa854b0a922c8c5aa819f06d62d142ee85bb177d2f6635586b116ba1abc5b08c7b0a462bec3568b631f66008400f8a4d144e05ec1fb8bd916aa12e42a48f8d0072028c3768f8f8d921e1c1de4f8d8d561ac45ae86ad16c615246178bd500823e325ecc6ab0d622d743578b6118f6148c57d801f144e00845268fb51f663eac1b58bd91f1e2c8c01f8f8d9f1a2a527d7c03700153e3e35586b116ba1abc5b0852315f630bc356836106ae08647c7819f0bb92f6635686ab16c61abc5b08b590b7230bc3588b5d06c20d5c5ea8bd90a961774591819f04313eae35586b116ba0fdc3578b6108ea05ec01c86cb81461bbc365870501e931ee7cf8fb118f53e7e35586af16c2142c1b1835d1f5531ee35586af16c22d6423886ad16c616e43588b5d1f5e15245aa854b164630bc350836106ae18643ff86cb0dde3edc5dc8f9f177e289c12385dd18f608640cf85329f6f1aac3578b6116b2)) (q (ReplayFast.packedGroup 6 0x2442a18b7f0cde3e645a6409181220204364879b0d5a1aac3588b9d097a04644fe86af17360d841ab80d306d62e242dc8471086e02f452a8021042a068a069c13502320d841ab80d3024a2f52069c1190d621aac1b08357008a034a092c2151459034e10a8b30812700cc5ec40918d561ac43568b9d01021b2404986af173616ec5a686b10d5602445c4850f06c20d8c08c80b3145e1e1c3568b9d097a142c1ae80fd14aa0dac09a804107ea034c1de40938d621aac04086c901222e24287836106c604640598a2f10261c543568b9d05ea12f4350850b06ba19bc04980fd14aa02ec5a6836b026a0104069ca2d175a067c0078b0281271aac358850f06c20d8c08c80b3145e1ab45ce84bd02f22e9c020815a81231aac358879b0d5a2e7425e86af173616e423884370d621aac285836306ba02f407e8a5481031ab435586b1173a0bd40bc81190d5e2e6c287836306c21c0c3fe8091169a020452a8475055e03d4079800d017a02cc5c48a2f001e2c0c0498193033e2cc401f823f06d604d41fa8f4c81271a841b0835d06ae0a140fa85b70a421862040c1190d561ac4287836306c20204517801d0165020635586af0d622e6c04082ad0d7e2c0a040c6ab0d6202445a68093171a1dbc0bc86ad0d561ac45ce82f50d421ff40ac83450f620d7435586af0d622e6c23689fd0d420d5c040800b01a609fc2db861481031aac35786b1173611b43568b9d097a05e408c86a101022bdc26684ff07ea0fc43a4839b1709020635886ab0a0a0d8c06a8993061a0c545bc8b410102049235fc36306ba142c7d440938d561ac43b786ad173a0bd40bc86af17361a8406b80d915ee264c1518317068a142c1b1835d012603f20acc1190d621aac121823f16063d0459840938d621aac00e8021145e090c58140918ede1c8438186ad0d561ac45ce82f502f204643578b9b0d42143c1b183610552073c52a809309da11b45c680d701b22bdc4c98317068a058403380af145e056435886ab066e02440b080d715ed056635586b10d5e2e6c049846d171a13b438181cf14aa0aa43b787210d5a2e7417a817902321a8406b80d915ee264c18b834502c2090c04a8b0300422eb2049c6ab0d621abc5cd8703039e295437681790a160d8c1ae86bf018203f45c4800d0126007451786d302b2028a369c11907ea056e1b5874882b31ac4355824300422c0a049c3630d561ac43578b9b0e06073c52a86bf05521ab45ce85bb0d421ff430a876f0e420bd40bc81190a1e0d8409b8093171a035c06c8af713260c5c0ac834500ce024436940938f621c8435686ab0d622e7425e817902321abc5cd86a10a1e0d8c1b085e51326035457b84cd09fe056c03380930da702bc51740d38d561abc35880d317351afe35586af0d622e6c3568b9d0b761c0c0e78a5504ca1afc3698c0681a7034c0688b8d0bca264a369c6ad0d5e17741b1835d0a1603f41b586ab0d6204d4020801d145d1afe08c8bc6839f0aa40bc8475017603ca08cc6ad0d561ac45ce86af173600e43b18a5502f611d415781cf169a1fec35586b10d7e2bdc3b18a5502f627f41b18357029603fc017811916c2002c5bc881102360c443698b950e3e131c0ae4b618d5a1aac3588b9d0d5e2e6c0e78b4d0b760bbc4fe86a1005e04640058b7902362e5425886370cd51d7e0bd84bd01762e9a0fdcc0b180d073e35886af03f614cc0e786b10d5627f40fd850f0a1630741ca81b903762c0c5b08193039e06a435586af0d622e6c3b18a55055e11d40bd89fd0ebe28bc007824301ea074438387438fca1d0a3afc50f06c60d84058875f1db2037c1bd4c1d83f61d8c01180a503f61aac35881cf13fa0d841a7822d03712bfe0bd8afe83f71aac35886bf0ec60d8c1ae835704f6064c0cf8b3103f6038c00280b502960f1c0314bb98d5e1ab421d85af0ba907ee35686ab0d622e7417986bf15ee073c3578b9b0ec62954157817b00721a840da8b41063608d41a281fb0edd1dc61a280f50ee22b9e40087048ebf143c1b1836100fe02c235fc75f0d621aac4fe86bf151f036c00546bf93261d7c35586b113fa1afc00547fb956612f405d8ba716b603ca3cac77106891afe35586af0d622e6c35f85e501ba2e323afc363005a2b9a35fc0b5039e06a435586af0d622e6c3b18a55055e11d43568b9d0d420d8c1ab834f151e052c2db8ab30c2a12f417a87fb0ffa1b4c364875f10260a4c335830d1929073e35886ab13fa1abc5cd8031001602d40e78af701b603744c98b8d0c12179460e8c3f18fa1afc3ca8cad059a2de20e7c6ad0d561ac45ce835713fa00c400580b506c6052c55982f50ec6295454785b70d5e2e6c157847502f61a841b0835d069e328436487030ede1ff407a86190c2a003429085df03e60a7c5818993039e2ee2650c6ad0d561ac45ce835713fa00c400580b506c6052c55982f5097a1d8c52a8a8f0b6e02dc0bd80390d42141438a8813028a19ac082862f09562e52547c6ad0d561ac45ce86af1736142c1b1835d06ae02dc05a827f087e052c5a68b89151e16ec603474b9ef60d120fdc6c90e9607ea649c17b01ee028c63dc70510021bba3b1cca10d621aac4fd86ad173a1abc5cd86a1019e31ec06980d1016e02d457b8ab3171a264c304846d0bca0a8c18b8c1d192631f408281031e022de430a8795100e) (ReplayFast.packedGroup 6 0x2f1c5d7808f17b91d1e1e3803100bd165635686ab0e8e143c1b083630d4202c4518850b06ba03f452b8763001e2c1c3a685948ec71a8435586ad0a1e0d841b180b10e8e142c357835d01fa295c1ca86b1175e1d3429947478d421b2c2cacbdd17f6165460246cb823a1ab43558a0906c6142c1ae835701fa052c52b802f001602e4097827f171602fc5a746a18d5a1aac3578b9f010200343508523160e1bcc010801f14ae28c40bd82af08ea0fdc3a386ca8e9b047435686ab06ba0d5c55a80bd01762e2c5a7836b050a067c03247478d561ab404086af173e1a842918b07003e28c43a381db07711d1e01c80810d561ab43578b9f0d42148c583802114ae1c7c08e86ad0d560d741ab8c07050a2fc45a7826d17f11c7e08e86ad0d560d8c1ae8357029e0a1438dcab501762d3a350c38f0d411c1605e84b715fd1a8637980810d5a1aac35083630a1e0d845f48c7f0b2a1c142cd83f707e628c45c083c7015d1c1608e8c970de6003435686ab0d5e2e7c1ae83570fc61fa43f287790e8e1c1452b8021160e0ab40ea81930e1330041428273169d1c163838ba50d5a1aac3578b9f055e11d407a46f381021ab43558245048e2c1c00f8a308b2b1ab4355850f0a0a0f4c1f48b868773143c2828361069e0fa411786ad0d562e1c0408b430afe1ab43558b87168601c45f543718fce07a63dc86f2839f091c1fb809e823b047429085b70d5a1aac3578b9f0d621a841b18357039e0ee40a78ab50b2a295c15784750c321ffc40086ef0fc207a45df853283d305e4006852101021ab435586a106c20d5c5188023048e0fdc7c581e906e2028a2cac11d15a2073a1dcc11d039e1ab435583b915a2295a1dcc039039e003408e85210b6e1ab435586af173e0204350817b055e11d430c87ff10021bbc1dc8fa514610ee635781cf023a1ac400f853286e300fc2a182191665073e35686ab0d5e2e7c1b1835d0a1603f452b8475055e16dc08e85210d42186440287b90e1205ec07a87fd102a1e1c287836106ae0dc41b58b810772053c0598ab51462073c0078041169e2c1c7a08124877302041f986ad0d5628241b1835700722d8c0a58ab509760ee21b8c6ad0d561a842db811d0a420d8c1ae850b01fa295c3578b9f0e360d5c5c5836d017a2ad40a5814f00a61c7a08ec35706c604740a7814b005e1ab43558a0917b10b261b88b06823b1aac35682c9169e2ad42db86af173e020435083630a1e142c1ae859501fa0e5452b811d055e11d401c83c717021d341f984bb16fa2c1c29186190ffa20543c383b88b2b1ab435586af173e165415682af160e008452b4595870600345dc85b70d5a1aac3578b9f01021a843828a5708ea1d8c2918b07003e28c412383f70ede18543cd8b8106d62e2c05e8bff0b2a2fea3cdc17900821b2a3b7c08107ee091c35686ab0d5e2e7c23a81790ffe201440087b90dde1c2405180f7008202f45c0836b17151d8e35686ab0d5e2e7c3828a5708ea00340bc85b70d42186440287b90e1203d2382c383001a2ee40bc85b70d5a1aac3578b9f01021a8400e802114622c1c12383f70a46322463f85951932184c2d587ff0baa20041b586ef1702010405145958d5a1aac28585050bbe11142338b9085931ab43558ab50d5e09942ee82c914ae0dac5dd836306ba142c07e86ad0d5e17743558ab506d600740108b81146206940208afb00ca0492164c6af0d5a09942eb85ad0bba0bb43558b9f055205e45038a0b01021a8423a80bb18022fe4607836b17022eec25d8c030b2a14e407985170e121c143e087b910021fcc3ba8717101a0d140a182c90c7d1d2625e8ba70e2a19ba18ac51d0015047608e83150e3f02d438f472988b60392092c6b10d5a049409a471f80160d741ab818f04f6294a38dc17b055e11d40798c790c311c5640d86d38f721c6a2b9c5ab0a3d0476771811c877b0ef45588aa3021e29ca1dec3bd15c604145ba415997a6306409b8c00823b141408e81590d5a1aac2d685410ca905665dc84aa823b047435686ab0b5a195a08ec35706c60534355850f06c20d3c2b986c916ea1b4c057811d14562b8c0828bdf00da08b40ac46d3862a1abc35683e307560ec428c86d186d61752364cc1518ea0b3462345738d5a1aac55a8ab1154618dc63a4315806a0c521d0c6d10e510c561ab8363006e053435886ad0a1e0d841a780af062a04641cf839b074208b42b9856d18bd15ce1ab8363029a020435686ab0ae62ad42a58a808ae70d8c08e850f06c202bc04086ad0d5615cc2a58a3116862e1c01f8071178515ce04086ab16562c2c5608b2f0afe041460d41198d621ab409a8573145a046235fcf290b390ef6084810315e90c561b08357042a056e29f8f0882b31aac54386ad0d562d0c59e8b5716710466355836106ae2f5410a81191432011451241198082010c54040818d621aac1b18357023202040a78ab2824b15cc5168bd4812305e404840d388e205e415780bd012303dc5ad814281031ab435586b1173a0bd425e86af17361a841ae835701021b24409809101a6150c5bf866f16462d32069c11917a2034c35586b102320d5c1b0809104322cc40fc8c2681a71aac358809101021b2440986ad173a0bd425e86af17361a845bf866f168a2d32048c0810d92204c35686ab0d622e7417a84bd0d5e2e6c350835d06ae))) (q (q (ReplayFast.packedGroup 6 0x1a8c348468b8d461a2a346c6a30d1902760be809c8c2b1a9c30a46698d4a19a20ccc18903310dd61b38374833706240cd41978312065a051c17d0145027e0be809e8b2f1aa42cb459d8d52167207bc17b01ed03ce0bd80f281e305ec07840f582f603d2335c6a50cd519be352866e8ccf1a94333466d8d4a19b22ccc6a90b311da63bc87688e3b1de438e476b8f721ea2393c7b90e4d000e3b580028eb31dac3ac47018ed61c02388c7ad0e211bfe3d686fe8dcb1eb437246dd8f5a1b723c6c7e50f191e263f287888f4320043d0479d90021e723d2c8150f491d9640a87648f4720843d147c98fb61fb2387c7db0e1d1bf63ed86fc8f8b1fcc3e946e38fe61b8a3ddc80b0f951b5e40586d68f6b20243f547b390121f2228bc7c50a2d13fe3dd84fe8f631ed427f47af8f6613fa3bac7b109fd1dce3d784fe868b1dd41a246c58ee60d12001c6c50005294e35284c50c6612c4529441186d2104220ac369082905760bb815c82bf05dc0af40a182fa02825a5c18d1ddd09860c682608363062c0d841ad831606b20d7c18b035d0dde1b3837682c305dc0b04b2b8a762caa57bc54115ed1d8e35587628deb1ab437a4b458d5e3d1a38fc6ad0e3d1dbe0c2876e8e13061438441cf82fa073a20cc4b308312d0e3548f8a968306247c14b3d85723cea3f1c7e3170502ce0c280b2815b061405640ab830a02aa058c185016102be0c280ae829306040a4414d830205322d3c6b10b4d169635885a48b471ac42d140fd830603f20dcc191037119fe356867e8c5b1abc31641bb832206ea0dec191037906de0c881b68d3f1aac34f462b8d5e18aa314c6af0c51189e35786268c4b1abc31241a3831e068a0d0c18f0341069e0c781a682e705fc0b9469d8d561a7234dc6ab0d351a6635586988cfb1ab433e467b8d5a19ea33cc6ad0cf119de35686768e9b06143a64b33860a3d423a0c8010e811dde1a284ff1eae1dda3b6c76d06892cc61a287790eed2cb601680a500c12cae29b8e84902700cc4094231843e38ba115c22b069608c24c9c53b13252c8e0c68f0696170f4c78b46bb8a761a0c35d45ff81c617fc072411d8d5a1aac08e4b078d06020257dc5390a76327257bc6ad0d5612a42d8865295a316fc5c743739daa0dca560c6af0d5618143018ab5850e1104406472b83121caa2f6c60f0bd92ace25283b095631ab435584a30ca51fd63ed87f4833b06240ce480f8fb6203a551c6610231098e0c682628efb202c3be8a8786ce0dca395c19d0a2e3e443954a818d060ef2539c6b10d5a02045c9863516dd295e29b8ef694ab1f643bf4a5389261a3c3d487b910511f0629d86611e22190479187c0901b0d9c78f8ec68f070d9c3c18ec68fb31fcc3ec46bb8c861aec4064a31831a3ba2517c7f30fb21632516c6431e4a1052515c0b502c603aa512c3671dad286600f80868e731ce40d84a0798de0d841a7835d06ae30dc60f8f3293271a0c2c6481382c6022a3ebc80b0fad1f1e3e385168fff18ec31b81188ff72c9431a8b2c8fc716142bf80808fc3062c790479b82f202f415580f68f0f171c28f476f84a602ba3b1c4d90d3d1d36205825b01611c7e184867c8e371004289459b8d52166a384c409015d1bd62e9867a8de71ab415e85cf0c51053e0c0814e8de3094c10a46cb85ea19b2350c5b11e6d165623c84dd07f6144a287c4ff16ba058220cc17905ce04240a143b988de03ca1b1c17d008212ec0a341fb82f20bc401f814682b309b41398dce82970abc23a84ff169603ca092c031075504762d886548233049401a86ad0d5628240058119023a1ab435586af173e0d741ab8c0702962e2c2de81588233046435686ab06c6142c1ae8357071e03f452b814b171602f455a86cb029d052e08e850b016e10fa08cc12500ce047435686ab0d5e2e7c040850f0a160d741ab814b02322e2c23883b90a462c1c1ca801f004200343798a3114ae05f41fb80a1055e1bc43f2870701ee02fc0acc27f169d04661dc811902960494033811d0d5a1aac3578b9f14120204287850b0a462c1c1ca836b003e00343798b81001628c41f9817d01421bd43bc87bb087e106420e8b91172e12bc7be41198296049403386ad0d561abc5cf808106c6143c2858357005a00cc0a68ab502f205642918b07072a007c00686f3004228c452b83f7055e11d405086f10fca1c1c07b80bd01761c7c5c58b4f06d6067c08c41598d5a1aac092802d06ae0d8c019814d02b22ad20a5c1250d5a1aac5048383185602d408e86ad0d560d8c285835d06ae03f40fd814b04fe1c6c52b43b9823a325c35686ab06ba0d5c600827f18ee09bc5a7412587720e0409283b90d5a1aac3578b9f01020d841ae85950a462c1c1c181f48b2b047464b8c290d5a1aac1ae83570e110b2615681d4824b0ee435686ab06c6143c1b0812514620e0c058412587720e0c1dc812505920e040fdc11d180e1ab435586af173e142c1ae835703f609fc5a785bd171610fc2d98ee085931ab4355836306ba142c07e8a57011a0ee43578b9f01021b2c1c0874d0591049635586ad06c60d7428580fd14ae064c1ab814f0ec62ad405e80bb17162d3c092804106d62e02092c6ad0d560d741a78bad001e2c1c1b58bc902490ee635686ab06c6143c285836106ba1a840588a310b2a03f452b87630e3e0e5461783b88ec7) (ReplayFast.packedGroup 6 0x2d7c209843117ed047604085410d5a1aac1ab834f0ca6195425482d4823302042a0811c810331947a689eb06d231d40ad8afb0f8e145c39a8b5f1efa1a1c342811901021abc35685910a9606b421585dd04ca04d42d58c750d621abc5038c59184e2de429941ad8d0a020408c854b0b220d5c1a781350d0e0b5c2d589eb18ea056c3558361140e08442098b27091606b2343cc6b18ea1a1408c815b1f391a160ad8c5f0d0a04d478885ab1f1631d2342c1350d0a1b2401b851d17b11a1663a8c650d0e1a141ab834f1e220b5c35886ad06c22ddc2be857b166e2da4114822d0352019c0418ae1053a1ab43578b7b0bbe2d4c151829302c21c9c3b049eb93d604d462985b31e2127ae09a8c7502b604644f585ab0b6632443308c8a93d7314c0ad8c5f026a16bc55147ff9f3e2bca3f1c10515411f0601386c0826b056c09a8c5e84bf2cdc59c8633166906b635587ff0c6a2cba09acc6518ea06b412f86610c6604d435786ad0da231aa12fcc75035a1ffc35886ad06ae0d3c08c825f0afa0b5c5bb425f82323c441b0834f0f8208a412f83d10fc51f0608c87c11e211f8e35586af0c060d841ae8357069e08a461b825f15820de462647c198ea06b43ff85390d621abc35686ab06ae0d3c302828705ae2cdc5bb89ad036a16442998a3118ed097e3f18b3a835b31d435786ab06c20d741ab834f05ae097c33081191e223ccc3018605031a1f0436489eb0882063463a85390f8e145c363873f16be06b453984a5082a314a0d6c2870882046435886af06c20d741ab834f0b2215f42bd8c590a6606fc0d68377186e31340da8379167527ae356836913d6129462947c18cc21ab44d687c084bf0d5c63a86af0d5a0d7412f8c6b0bae31bc5838a0704f5097e6358efd04bd3ece1e88a869723149c5c885529f63076c0dd4fad863e1a427d5c7d90f993ea63df87bb17752d86143844116c12afe7a48690954b2a94572810316c92af620e836c894f02e4253812a94b7296c55f810915793e9e07f8f769f2f05140e786cd0e3114a60df8528826b3e5c09a473983161ce2583c591160d3e960e281ae9f473ddc02f4fa188ca0a7a7cfcb7302062aba373c6e700ed3e763308c5e9f333d543d74b3f9dee3b9c7624b3b82321ac43568b3f16753e5e040854902313e4601a808a8fdb1a0c3f64f8d9de606727c5c66118d53e0e01b84a5075d2b8e3198ae2954731d47888aa318d53dfe01883c7075907fe2f081fe9efb056c62f4bd397a615527bdc1b503453d7e0e181ae9eaf076c0d14f5184e6066a623c1910a3d097e35786ad0b5617542158c5304be311a782cf0504c1302e0df8c0a9e9b06346234f119e22319257bcb8b06ed04761ab834f023a2bdc16a45e98c1e17a2558c5b515613d2e39f8a869e8f1ccc0cc4f41901e190a79fc21f035d3cee01586c09e6b2414486857d11e53cb64b6857b12bd3c960c7851e9e433e6c3ba4f1f96860dc40e74f13831a145a59fc57b167d2dfe0138b7e96b7009c5ad4f1198ea1a0c6374c2f8aea145a503cc6f18b21a0c6178a069e0b3c14209472d8e5a3b2c0d84f0f96b2209a784c1db03713c1e29e880a9e0314fc01883c907593bd629f83ac8c23091c1fb82f5097a05e440d87e70cda19bc2cc859d0c221a1c1a24eef856e18aa776c2fb02993ba618282149dc7093c2d24ee1845608b412581ba9daf0cbc0b94ed580420afc07e4ed18b222f4c2a94dcf8b6a129c05c8426995b0ca4652c2b5053d32860458087193b09340594c9996be105264bc44506ed32563358c899f363d8a63fc287037531f614681b0987f0c9416a4c298492068a5c8c1f71721307e16a865c983b0d4c1ac827e98370bfc12483648b83183c2e04c1988063d9260ac46701c9303e12a85a4981709940d24c07851a2f1e0d881bf178e06923cbc797092930162228374980707740dc4c019e961a425ffc44106f52fee2d4825904aa068a0f3c1e704ef09dc0d24bf987660db25f8c4df0d3d1d8e32d8655065a1d8a5f5c65d0ca60bf433f4be9856e18a25efc42108820dd25eec1c503612f5624d851297a71f443de4bd188760db25e5c5b508512f2639f837683bf077c14a81ba978f09947624bc3880616925dfc3fd0b492eee2c88526977310c420846598856104a32bc6590a32195a5d7c1c103312eb63938344974f1e343d84ba588560db25cfc47b0c512e762458414973709b47624b97853e2e5615a80e4972728b43484b91837e068a0d0c1db03412e3e1b6842b171b0dd45c5cf1308212e263ab8ec4970f09bc7624b85880a02c2322c6450a3d2e0e184814e9703075c0dc4b7f811e012a5bec1cd03312de60df819696eb0c1c33f4b5784d62d5a5b0c43104de10445aecf051d892d6e04786b90dc6012a5abcec5169f3bd40ce4b4d837e086c0dc4ab385f20852516c6cf105120860c78b62902b3b3c1ba480b831e3db2404c59910032d643d847f3803a02c23f6c36914591fae0bc8f34828305e40a047e5831a3bb20a5c17b02951d260bc87488fb71a947d3425f86d2097a3e9c1791e591c16239870481a712dc06947cb806e2aca3cdc4730f350ee60bd83b88d971a9436547b98d4e2dfa3d6c179174d1ea63578f7e8ef31abc5e546198d4e186230bc6a70c2d184e3538612828b05e40a2414382f2050a0a3c179028d1a3e351868e8d23)) (q (ReplayFast.packedGroup 6 0x12c5fb81a500ee3cca025c98f043a06d40254855806a061c4a7808b0666139c34e869f0edf150479e45a9806a02222c5c18d0b1639441e88e530002392c543877b0efe1ecc3ec898f16ee06342d48e4f03ba300c0d181a517ee06ec1128249044116a64c7851517762d347b0458b87a20634729898f1c962ddc28a85a90b1e0ff4543877f0fb2162c10d8c031702169a2d4cb77131e000456083c506da0fec23f839503ba300c29981a5044a273c04081a284072ddc0c6821d03460694101822185623cca10ec98f16ee06340eb81d91e65074601883c700c101e636a801480ef0ac40dd4001831a392c4c78b7700f20004204876f1eae02b2000cac116ee263c2d4808d031a35e472983d300022a1c3bd877f0daa1ecc3e886e900ee087411081d104163d5c0d18cd9037e00522d4c1dd13ea068c1008409016107460c68e5116ee394c6228c410312062c28a8e4f0b222eec5c88525037e0ecc15681a303ee080402a804f0aa216a445c82f508121e541a78741001a074203cc18d131e2ddc03c8cd91eae06346bc8e4b1ca60f4c4c7807919b22ddc42a8a870efe1f6456089f51c9e145410582011ca216a44ae85911ec221841fd821b07d21394472407990aa06347258ad1043606346bc8e5307a6263c5bb8001150e1dec3bf86d50dd201e4597820b040239441168afb13f52cbe5bb898f1ef6263c0dd804b02a206fc00b80ed01c6001405a8f7700b92b460c68d791c96394c1e9898f16ee2cbc7278a870ef61ecc5bd81bf03ae07645dd85271ca2163c5688f3317b30a640de4b7b8372263a4aec18d1c9e394c7288a3112b92cbe5bb8c03131d21560c68d791c96394c1e9898f16ee00046938a870efe1ba45978cd9011e215403b83fb07d2086c2808c0307292cbe5bb898f03b6008c0d28f57057606e45608b77131e076c04089fb865206ea4fac1db180606947ab89ef83760ca4158808093bf0ad40dd49c38666139c0b9495d8b22270a0d0c1a105623ec2472c95d00da23924e7c1dd056e06ea4c7c18d031638b24b5c24d00fe02ba4a7c96b129e25742c289c2929f15f42bd894e92d7273c4fd857f12d5247632b865d0b5a19fa460c4e3065a1a6a435c36d075e11fc26b83fb02b520fe1bd876189aa2cba2a9c5910aa518262708ed68bc719842e145899e4219aa148c1a70572068a025c35316ee06340c58e2d08b233641488d7916f639442c481f7060e081c69380ab011e21ac0dd8001037e077402585a90a9221822c4c18d16ee062c716845905222dec728858906020c0c4fa8e4f06a6178c5fb81bf0c120234018805c8c13063466c80150dba1f3c293858f123a0f2c058883f0a9621aa2f1c18d1ca235e466c8d270156023c460883f0a9616a44304589834e2dda148c18d16ee062c716845918360f441a982911ca208244fa8589006a14fc1d6856d0782169a2c4c18d031638b45bb845905222f64728445983b62fda148c543031a062c7168e5318360d441a98b770a2a33645fb81bf03ba393c2d48bbb0b221f3c3e6898f0e7e1b745af87c50fb2005400b83f1037a086c2c48681099e0c6430489df06ea11e4725829104f2069c0fb8305040e154c45c80411a4d0a464ef898f054206346228c410316395431689ef0bc611d472b829108b21d8472686cf085e1042304c681031a11042f38e570c1618242d58937890a18b2460c937118200fc4354c1b831a062c7168c1b0375309e3d98bba983706345bd8e51031a2ddc0c58e2d037a086c57d8e5297ef068c17f81a496f72dec568cb7704122b445eccb7704122f5618181a696f706345bb818b1c5a27d44dd4b79837e06da4fac1dd037526ee1a9892f880e169a48ec92f136a24742a589ba925f24bc2a68549126d24be497854f13e92dde0c4818d1c092da6302860b08f618b25a9c4e30d39178e4c789fb0bc627ba59dc4871da92ce629881f4966f135c26e8428966b128c5e54b2f88f20b72596ceef0bea147a593c2fb02423dda583c37f02b52bee0c68515037e07747278f611f562eea568c53f0ad92b060c68c42956306140c181db00452a8e16b812894e70ff412785a69463101c2d14a0788ee1b8626e815a8097012c00a86d70dc127ae25183ae8ef300b40528b2d00be1c6e1828f768e2b00d42a083ae8d932fa42fa8f368d6317ec5f446af88f618aa27cc4f309ee13e431a831319291ab605b845d0b661092160c2c10ef11aae7a981fc8d0f12f4022854f028a1c54336468589be0cb4300869a8bbb0f1477a4595860e15a433e451389120b0c07e450b84b602ca282c479090e039a1b2cf6d0cfd0d861c780fc86bb11941bd4357891218b21a7c06300be094c05840818102306a16fc08117a90b76040871a850702042ca428181023da20d6c0811edd056e0408512826b02041b2411d85ba0d1c16f411985060d44140408181021504558815b0d5a1aac1b0835d06ae0d3c6298369023231bc79981350916195c16282d5006e0ec408e8c4d07c631941168ec914623bfc14381bd186d04760408541026a122c1ab834f0d5a1aac32b82d5006e0ec41e882c5023a16b4635835d06c23ccc5588c53023231bc285850506de111423381ad0f020dda0d6c6af0d5a3b9c3aa8261082216f4568413582b6020408e85ad18d615045588c53069e0d5c1ae83611e9a0da46328ec90a2e) (ReplayFast.packedGroup 6 0xb8c15380bf08e62e8c37a8a77175a2aac123879515ce1d7407b8275001a064c59c46f5801e090c37a80f6955b06041af85110d1a2abc3188aad055e11d46458f651556318c62b859118b9322e0c08aad0d4e0d5433f85b702fe29ac1888185142e05d4288835f0a4218642d288071556091c59882e505c629f45468a270a651c06283834d0c8e15cc34f468d82fe06045358311030a285c318851105d21a3455687010a42322c23a82af0d4a06041ad817506aa2cc440386190b6e16ec13f8a8c8e030abc3528181030a285c0ba851106be3d94555824716620d140f48c3d103a06040ff817f0e0219a433685b909722aa463dc36b15491c060c0835f0a223d94555881d030a285c1fb8475055e1a9445b817f14d607fc56081750a9215145528c7b0cd613fc2dc85bb02aa1f1c0e780f30e023bea63dc181096a31ea648c51106be1692645c23f048e29f46078aaa98f70dac554468d85d21a9432f817f030229ac1888185142e18c40ff850d06b605d4288835f18ee195c1de8ca318f63d94315862d19362aac2ef85b70b22091c346882310563e6c598866b054e12d45468c818ba22aa263dc1ff0302061450b838f1782003c2988a7698ef141c1a6869f02fe060c2fc85f701d11ebe3d78c758f42111a637c507069a1a725b3c18502fe286c1238adc953f05fc0c08adf020a2a7a3f1c17f03021f8a51ac17f0302060c51a8105148507fe3178507069a1a740ff4a47839e04dc0794a2d955a040c57847fb820612f4579463182fe06040c18a47020628ea12fc6a7055e11d47cc861683ff0d54317867d030a05fc0c08511077a319462f8a2904be07fc11f82470ff6303c5b741ff83022a6c1aa862f0cfa2dcc25e82f502fe2b6c269831f0d4605d4288835f145a0d14598882b100e3cbc2ef8c6f16de3d9429081ff0a562dc20ffc18115360d54317867d16e612f4318817f15b6134c0c18a51030a28a44d186a3158205d42f0847516da1b3c30c83f10cc207fc5b38379190131be0ba8b310fd2060c5288185145214341ad83f704121ddc29084750c562dc2516c17f15b6134c18f818314a2061451486a30a1a0d6c0ba82ab05420abc1538afd16a22dc45a48bad16de0fdc298862b1852177c2fd8b6b1e5e2db42358a2c975b14441af852d1ec9097e1aa862f0cfa05fc0c083bd18ca317c54d8b7305ea2b6c269831f030a28a4351851106be16945b7857d048e0fdc12f818314a20614514817f15b605d41af834d045208b40338bad16a206d457e800f05560284635c6cd0d892eb61508bad02c131960bf81810c7618d43ff4c5f82fe060431987e38fc62b8262cc3c710d63dfa629cbcb0f0a2a1a626c47f02b531160bc817d02ee00745094c3b85762ede24180fc976730ec5db81c3176530ee0e081cd187530de02d814e98530af42e8862c9837094c0594beb8056000a5f1c43d02b52f4e1e283ae9797062c0014b4187f60dea2a3c189168209cc28b85470b852eee1838249041d2e062d8853d0cb92dee1d783f907612dde29e85ad0ce2196a5a6c3fd0b4d1a6e273869a8f9702e43e584a5165f14642144afb878e0eaa568c54117d5281e1fc85b51796281c2134aa38a6e1ef24c7c6fd0e6125ae2ee84d7075d1f0e1b487c2917322e4245898f07a225ac551842b08261df43c84aa3931e27ee1cb836c93eb07e40cc497f8b56182a4b5c97f12d600944a78c4a939f0d6c0bf834d0306038c7d080e4936b14dc76847ed8a761fb24c7c97f004a06140bf808712d725ac5e7497f830a06043a3496b804e2f8a4aec17f030602d414e80e2929f06140bf88e587c6021a45cc185030231442528c1300521d1c5e7486184d63baa42ac0b9094e2a8a394c17f030602dc39447cd8cc22f4a37acae70f29162e269831f02bd154617a866a85730ffc4b54077857201da28ac20b034d085e24884148427084c1a98216843b008c23c840902b5082612383f70b35081e157847501ea31ec050420388f2119a100c06d063605820e8c2b3049606d40f940ef864a05cc22b84db0851025e2488412812b080410381348003263c00081b916ee30a4101408d865a137c300869e80970c0c37a400195822ddc000821d00960f1429f836d1e4a15ac2b7837f06fa171c104815b0cf60f8432683a880972ddc4c78001031a394c0ed8cd903ba393c0ec81d7037e08746228c4115821454728859117761f3c3e6837f06fa1b743e28017002a02340258d79011e025404b8d2703a20f1c0fb819f040e26d40ad855112fe3ccc25f82ef09720a9c1858dbd01de1dda025c18d037e263c0008b7703b6336472981dd1c9e39445dd87cf0dba0054046803507c60224112804a844300d41f183ac843b263c5bb821d03ae0774497421d931e06e41278203931e06e40dd832916ee06345fb822103490686127892e80032ddc4c7821d000206841128f08834306845bb821d131e076c22c8203037506865bb898f043a00042c581a104463c220d0cb77131e08740ed8001034208940dc41a196ee263c10e81db0002063479981a1042a02944ef80228b172ddc4c78459043b263c0008b77158208740ee8c03044a088c2c58533139e21822c5c98f00022ddc10e8c030b1621542038ee290c32fdc09a421d800208742c58855806a177210ec18d0b16394c4c7800116ee28c442a82250446)))) (q (q (q (ReplayFast.packedGroup 6 0x23640ff8ac10a0e05d41aa851106be0d342fe86cf100a206c2d2869f15ba177c30a85b70cfe1f8c36585451dbd1bbe385875b18ad17f60ab817f04be130456c817f11ae141c1a682198d3e1a742fe85410a3d074e2a5817f04be055c0c0870103a6086426084c515b22a541de454b82fe097c46b81ff03020d5435186a517560ef45568ae083a705fc12f818114c2055c51a850d06b611cc2378ad715b22a541de854b16ce1d140e9862b0c5a30a42fd85cd158e2b343f182ef01760a9c18c87d283a7152c5b3817f15ba1c040c28a1b06be0d342908531156e003c15580a30dde07a43a087e703a6166c0d4857d04522b0a3a2c17f030a286c0c08a6100820dac569454b8a220d7c2a5470182fe061450d851106be0fdc380421982ae05fc0c0825f14c212cc0ba851106be1b3c3ba881b0e8a3cac3db82190e032b742a5c52b1ec908660ab817f0302097c53084b3030a286c51a81ff0a1a0d6c1aa82470e0216dc33f862d0fc6148436585490a962b4c52d821906d62b5a10cc17f030a286c0c08a6106aa0d7c05e85bf0f5a2b1c01c82190326067c55b800f05560752380c17f030229841aa855115c219fc2e6827599162b5a12fc35504be09d433e86658a82247219bc4af095a2a5c1b58a9884eb06140c08157020a28546488a9d07ee091c0bf825f077a1a8c13a84c7146a07fc0ba87e30cae12c46518ca70b22326c19b8a9f055e11d43bb86cf0cca0d964028618866f06140c08a15071e2f04007853114e9097e0c08157020a14441af825f0b4a2a7212fc157020a141c0c0834d0d3e1a742ef8c77153e097c2588aa10c8e0cda12fc157146a11d415781850302041450a83f7048e1aa413a84c702ea0d541af825f0eee1b3c291880514ea18542db867f0fc629fc1778a2715110cde0c088a106aa12c42568aa115321e1c33f4275830a06040ab8105142a28d40bf8337063e054c18d8317077a2a0c5488c911d922a7454f83f7040e003c64a8a7482af09d4288835f02ae16945b742c989a63eb20abc18304ea29441648b7108ea0abc1b2818115360614514817f15b605d41aa835f048e0fdc2c48f9f0cfa19fc0ab813b05da0bc409c813d16922c94649800f144e2bf20abc9a102fe2b6c0c0831f0e020ef209dc15707ee091c3bb8345027630f40794157848e055a2c4c24708ea0abc17a858902af055c0aa834503d230f4523458985ea12f41fb824708ea0abc3bb84ff02a61d6c0e7813702950b261b28275030629440c08185145205fc56d81ff0a1a317416482ab05420a9c57e8b5116922eb47648b6f077a0fdc26982c1030629440c08a9b02fe2b6c0ba85b70ba2173c5b58f9f096e11cc2c4436584ea26840bf8adb03fe06041aa86a30d4a2eac1de8f9f0c8e0d92164c27518c63174164818314a2060454d8185145205fc56d81ff0a1a0d6c0ba835506be0d147b1879503d230f47cd874117462bf4007879b16d62bc433f862d1f3e148429584bd0d9607545b7819307ee152c0518b25007208625d1c27518c6317416481ff1745318e0bf8adb03020c7c18b83bd1d922d4262ec18104ea2a6c0bf8adb06aa0bb417a8b4919563e7a5d1c18314a2060454d817f15b614340ba83451ec630f47cd82c115e22dac23980bd01e52bc62db85cd1f3e12f433542c9830a28a4121824715fa2eb45b7427583fe06140bf8175030218c413a810305ce287c16484ed09ee13cc239846f08ea2bac5768af10ba62a541de8aaf16722cc41218247157231745774b398a1a05fc15582a715722b2c2e882c0955f14341ad817f1056207434785df0c5216dc2e68c62952b141c1a687438bee1a7a2e9c17f03020c341898acf1d920ef2164c17f04ea040c0c28a1f05ce18c41ad817503020d542e98ab9001e090c1558aaf077a324457786a907ee1bd41868acf1d922bc429187431926028c05d86ef15963d543a08619059216dc54a47438556090c007817f03020d541af8039007e04dc52d80f704321c1c0c9874305911bd61558243001e0d1437a81e917452abe31882ab030a05fc0818a1f0486003c17381750a220d7c35183130dea0d1409b81e901460fdc55745d382fe09d40818185143e18c40ff817503020d5459c85d3066a0a8415782a7159e2bc45658bad15de0fdc76483bd0d12177c2fd8aed09961a3c41486cf0ff632ae2e7867e8d1305fc0c081031d920ef40c28a1f07ee0b9c286835b02ea1bcc3158be90ff62bcc32b85210b6e32ac335881910362d64367868904113b26283834d0bf21a7a2e9c275020605fc2e9830f061a2b145678c95836a0d7c1a68228955b1c0433f45d384ea040c0c2817f143e14441af85d3048e2aba2e9c27502062ce40bf82e703fe14340ba8b31103a2ab456585d315e20b042db85cf0ff6318e3358af28ba709d4081817f155a2b2c318817516720b9c62e8aef16621e7c40e835518c619fc2db85d315d612dc645c0bd086d318e13a82e7020607fc0bf818106aa0d7c3fd8af30d9619ac2dd854b1596289c52d4c5d8a220d7c2978f6498af03dc5d1c13701452ce60bf86a90d4e2bbc5d68af0955b05fc13a81030a220d7c55686a9155f16945774aad84ea18c405d82e702ea1e543aecae701e51a361b58aea84eb18c41ad818502fe05d40c0835506be29ac50b83110d1a2abc33f85b7155a173c2e68a8d1552) (ReplayFast.packedGroup 6 0x4fc04f4341830629440cb87cd08ea1a9c09e8101030a28a40bf8adb1342074c0ab817503020d541a08b6f0b1204ec5b9831f0cf6172638083bc868305fc56d89a103a6055c2838181069a0d0418f83bd09ef1a74350869e8683060c52881970f9a11d409e813902020614514815702ea14441af833f867e14842d3433f8d4e150c3ed861916e6201c2b28b31047e2c920cbc13d027204040c28a2903a6055c2a1850d06b605d46318197175218b429086bf0a562dba0cbc1d318c604f409c8101030a28a40c18a5102fe2b6c0ab854302ea06045bb8c6f077a1a8c5238b6f048e04ec59884f308e620745b5866f0b9a2dca09ec13902020614514818314a205fc56d81d302ae150c0ba818106820a8415782a70f5a1f345a48ec9077a134c09e85cf0ba21ffc5b584bd08e602f43378749103600fc02086cf164a2a941fb856716dd04f60c18a51055e1f3415087ad05562bf419f89a102ae14341ad83550f521b245b7867b027a1ffa09cc18314a226840ab850d06aa16dc0cb8b730cf604e415082af0f5a1b243e6413982ae0d542db819716e619ec29e818314a226842868139017a2dac21f833b8b6a147a09cc185145204e4592823f0202060c52881d302ea0cec27b84f308ea07ec3e686d318c60d1219dc1d302fe060419d84bb096e2a941b58b6a86770614514818314a204e459281fb05db1d7438b419785da1f342dc8b6b06d6065a176c5b7030a28a409c8b25047e04f45b7850d06b60bb20cbc5b7030a28a409c8b25047e04f45b7850d06b62d940cb87cd05db14ac3164197830a28a41fa8139164a00fc11f85b706b60d542dd8b49050a064c7a741398b6e0614514850d06b60d5409c87ff032e090c1238afd16de1ea43e685bb1f2a2d220cbc1390ffe12f40c28a2902ae150c09e8b6f0ace2d941fa80411f260614514815702721ffc09e8b6f0ace2d94020818314a20d6c1aa87190ebe2d24142820b179d04f635281851452060c528817f15b6074c0ab85430a1a0d6c0ba858907ee1f343168c630a422d0c3f387e903d22a441608afc827304040c28a29030629440ab85650ad22dbc5b28041097604e438c8147027a02ec5a4413d86b60d5413f4139830a28a41fb81570a863e4a080c1d302fe2b6c08081851452060c528815706760cf4178813d05da04e417a8b2516922dcc2b28b6f0b92003c0cb8afd0b6e2cf22e4c18514520fdc0c18a5102ae150c28680a3192607a423984750fce2dac3e6859d0a4230a20cbcb2502ae157c5a481851452060c52889a113462b040078afd0d82067c39981970a3e1724616479f8cde0fd479046bf848e0fdc35f470b8ac6317a334c3f710022d0a333c3f500823e3c3ba443582fe06040e9815716ee19a42a5810518de0ef426286a3030a286c2598a350b6e05d42e685cf15ae2b1c23980bd054e10d22a5c1d30cd228d40ab8b770b6e150c0c2817f02ea060450a8a6118de131c1de86a30cce17342e78a99151212b423982a7017e10d66068491086a14fc2a5879f0f6e2f143858775013203da333c17f0302298418f84c7030a2854286835b0fc6317c2588667102220647a48b590d1e177c31585211686299e2958a9c8cd3055c5bb85b703a6150c286835b030a05fc0c08109021e284c63783bd0c7613141898a6714e20ba4334881110323d245ac868f0bbe18ac2908b43155b14ac5364a6782fe060c0c08a330b9a173c5338a5d155702fc6064aa182fe0604555810315dd291e5238a5e9523003c15580a3027a2cc252fc50d06b614ac3154a478a220d7c30d85a68f9b074c3e68b708fff074c0bf81810ffd28b6189868e944f14341ad8355017a02ec13f843f168d247677c81b090133bec37b86b28fa7040c54647cd82fe060451647ad83a605fc0c08b51159a041454846c384da1b0c20847458f6a170a3a0c031075d1c0629e86448ccb091c2cc4647848e0fdc40445ef8d0617ba308c53f0a9700c41e483ae8a8b12c431b849684bf186c29942198a721f320ffc1ff0c6e18d457a41ff95c62b6a0e9c17f030204b4609415782fe06040968c13043206040ab81d3021e06140bf81091426324453683f7048e1aa40c18a3303fe0d5412f867f14e212c41748545077a195c1898ca30a92298c2a584730bfb0dac533454b82fe060c0c08a330a1a05d43b987771e920a84157868f14be29bc2ef8be88a8b0d5433f8507069a1a7c34e85b10a82196a27cc18102fe060c519846f08ea29a454a8a6e84bf08640c0815703a6043c0c2817f0212284c6488a6d07ee091c3548183146607fc0ba85b704be29c425882e90cd6206c367847308de11d45338a6914de174454a8a5d077a0a9c27c425f86aa19f40ab81d3021e0424332818102fe0d5433e85ad111e191c28f421982ae074c087818102fe04244478507069a13042628a6904320ef20e9c18502fe14441af825f1436074c1fb85a515b9074e288835f0b4a055c51a81d3153e11d40ba817f0302097c53084b30a9615141de84c50d9e1f9c0838185143623645608add0d8217f461782088bfb05fc0c2825f1436055c51a818114c2074c54f84750a9612cc0ba8545077a131456e86cf020e23640ff8ac106aa17f433e891d0a6a3b7a2fec17f03020ef43f186570c221644653454582ae28d40e98a9f08ea0abc2a5817f0302097c53081070966)) (q (ReplayFast.packedGroup 6 0x60c0bf81051486061450d800f04862b7c46b81570a8614341ad81810c5218b409c80f1014600fc0208a5b15a6158428f85f50be603a2078c17f030a286c1ad850d0c5a04e4290824303d21f9c2ce80f082730fdc078c52b15b9013603281d302ae150c286835b030a060409f854b0c5a081c0268a35142a03c409c83f714cd04e60c28181142a29d4007824302720282078c1850302285453a800f04860aac0bf8a6106b6143431685210a8605d41aa81530a562a743548b430d7e1f9c3f48c3d149a03c40ea819304e20a145444139830a060450a8a7504860d6c286862d0a4207a43f3859d14cd01361ad850d00ca152c31685210272177c0e9817f0302043c0ff8a59155a05fc0c1818103a601940878a33030a284c00782430556224408881570a862b040ba86a907ee2d0c3ee87e70fd23d240f48a4d0146075478c86b90dfa1b8c02684f9077a18ec516404d987a0aac36780f7095e12b477d81950099081e0e98065027e14342a582c083ff01940e9817f0302131426083bd152a29a209fc17f03022a7c0878a6e82730194286835b0a9618a2032c0650272074c0c08a9b030a285c123813f154105560aa8b5501e904fe0c08185142e090c53b813d8a220d7c09f413982fe0604032813900ce29ac0c28a1700da04f454241fd88ea0abc3b8413d86be0d34116413b836a08ba09cc18100ca2a6c0e9817f14d6042c45b8ac1027218bc63783bd0c723b7a09cc18100ca2a6c0e9817f14d6042c0c18a3b030a285c45b8ac10276003c53b86c10e6604e417282e314fa0664546819f184904e60c1818100ca28ec09c8185142e04ec0078a77027a1f3415786a71536074c0bf8a6b1582042c45b86c1062222d40ab8175068a1db43ca87271e923d540fe853d0c8a06040328a9b02fe29ac18881d3077a134c0b041fd830606040328a3b14ee04f43e682af08ea1f3c54d817f14d60c4445b81d315820d5433d85b718de18641de84d30d2230bc293413d830606040328a3b02ae14341608b770b9e17345468aab155104ee09c813d0302019454d817f14d60c440c28a1702ae14341ad8175014207a409d81ff0f9a18a40fe86f316ee2a345d582e3068907fe0c0818500ca285c09e8183040e28ea09dc181030a019450b813d014207a40c18a3b0276081c3e6413b827206040328a9b02fe29ac18888b502ae05d40fe82cb068a0b941718a7d151a157c0ff813a8597060403288b503a6055c0bf86a30b922eaa0fec1830302019451d82a1054e2a4c5468ec9027504e60c080650ffe04e425a8aa902fe074c25c8c7a82731ffc0fe862f0a0e0d340bf818103a61ffc0328139153507fe2f8851e83fb06040328a9b05d21a9409e817f14d60c440c18a3b03a6055c2a1850d06b605d43368811103620747a48b3105420abc1538a930f9a2a3476483bd09a61a3c36785df08e63204314413d8302019454d817f14d60c440c18a3b030a285c45a81d302ae150c286817509f613d41fa83f7154a2a842b385590ac61ffc53f813d0cda207459882ab05420abc53b8a930f9a14b4596413d83a6141c0bf8181069a18bc09cc63502031a741de406583a6055c2a1817f020218c4081813d03fe04e419a82cb0ba61f3423a80650ffe1fec365881715ce03d40e98101020605fc0c28a1f0c6204f40ff813902ae150c16580650ff61ffc365881916b20c3c562830d159e00340078ab903a214842978b43154101960e981010c62040c09e81ff0272174c3e6817f03020c3c562830d159e061450f82e702ae150c0328aa107ee07f452d856915ca010425d83410fce1e2c1dd4341830a05fc50f83f706be0d342ce852315720cfe0da822883fb0fdc01f81fd0e9e3d4c0f487df01461674006800f0a42074455c406582fe061450f81810ac61594572806500822f3a0ffc18502fe074c0808103143e055c0c086a90d4a2a8457985630aca2b940328041174104f60c2817f03a604040818a1f02ae141c0c0834d047e091c52d8aa10ab6159409e869d0d3e065e2d8865a827b06140bf81d30202040c50f82471542055c0c0823f14b615943ff865703fe31ca09cc17f03a6040408182e70c6205d40c08355027213b4279846f08e611d45768aeb0f9a2a5459c83bd16622abc3178c650b9a19ea09cc17f03a60404081863102ae150c0c0813905420abc1538acf0f9a2b2c76483bd02761ffc3fd8c650d96206c4088f49027a132c57685fb14be1a24550413d830a05fc0e981010206287c0ba86cf07ee1a3c55085df14bd04ee0ab850d06aa1bcc2e78b810cf504e60c2817f03a604040818a1f05ce18c40ba81810d8a3d8c5ac81390dea04ec09e8777097612dc3468aa4827b074c080810302fe2ae40ab85430a220d7c09e8599154204fe29785a6827b019c0bf81d30202040c47181570a0e0604288834d07aa2ba41f4853f06f22bb426583bd0d3a1a7c2d887010cb504ee0ba810105ce3d8c09c8b31103a1b14366818502fe074c0818a1f02ae150c2838181069a04fc04f84eb007e010452d8aa50ad21ffc336862f0d3a07fa09cc18502fe074c0808103143e0b9c0ab854303020fd41fb8aa51542159c52d803f0d5504060e98157030a05fc0ba81810a220d7c0c18adb14a228a40808139027a065c3e686a708ea0d045bb8c6f077a0c7c09d833f16dd04fe36287770d9a) (ReplayFast.packedGroup 6 0x1f0a083c21f036614dc2c687d90e7504062bf859a81e3092c194813a8137136434e4065855e185a026c50702fe06041a6815703a601341de80650d3a1a7c29e819680cb05fc0c081d3009a0ef4032809b021e04240ab888f0e0231ba026c04d03a6019404d810902fe060c0c0810f14660abc23a818514261a9c0ab854302ea18ec262831301e229c425882e90cda206c40e86cf16620fd41fb823f14c629b42b38a5a81e3026c03281d3021205fc0c0810f01e212bc25685fd14c503c60ab81d300ca026c084810f01e20c4c262863b009a05fc0c18181146611d408886a702ea1dcc7a487a30d221a3c2ef85e114d204042068492820305fc0c0889115821434283846706f229942c08ede81e306040c2817f14260fd41fb8a630ac629b204dc06502fe06040e9815701e22ddc04d810518de0ef42628185143612cc0268a3508ea1a9c2a181750cce01940e9809b020a05fc0c0815701e22ddc46b8c6f077a13140c28a1b020e12cc2db804d146a0abc23a86a70a862b4c08081390ace156452d82f1007e2bfc05d8ac70e0a147c2e58ad6827305fc0c28a1b02ea2b745b383f703d104060bf8ad311b2061450d84751582003c36081390ffa0dac3db8274813701940c0833700ca074c0bf818114c22b040c28a15146a040408688a30d82003c0ab80f116ee31bc1de831f098e16dc02682af08ea1a9c2a18175013604e440288070d9e2cc41fa83f7152e2a742b3856314fd04e63e782af08ea1a9c56081750c32149c6178646813706040c28a1503a6019451a8101001e29d40bf8a6102ae03c45bb8c6f077a0c7c263804d08ea1a9c2a18175048e08fc11c809b153a29ec54187730d9e14bc2b28c8310361f8c3dc81d0820305fc0c081d302ae03c45bb8c6f077a019453084c7030a28542db804d146a0abc23a86a70a8605d4080813d153a04e419e823f14f6159c2b28a970f3e1f8a09cc18102ea28d40c28a1502fe2984263813d153a0c7c09f83f502721c2c54b413d848e0fdc09f410183a6055c0788b7700ca123463940f1809a074c0328a35055e11d43538157030a05d40c080f1098e041450a8101153a091c1fb815514f604f409f84b1095e1f8c2b48a96827b060403281d301e204140aa8a7b030a28540808a9d07ee131c0268a3508ea1a9c0ab854302ea04f43f18569152e12bc3d88789076d04f603281d301e204140c08a35030a28540078a75001a055453d8101153a0fdc12384c7009a0abc23a86a702ae150c1ad817506be12c433484ff027a148459881f505de067c544415583a601940aa80f1020a060419b4155830a060403281d301e2041450a8101153a0fdc12388a3098e04340268a35055e11d435381570a862b040ba81d50c8e19a43b984ff0d9e29d42908c830eb604f41a282eb02aa074454185791dbd05560aa80a083a3060403281d3020a228c086804d146a0abc560835b06be00340f981d10d8206a43d6875704c20a3a09ec04d03a6019451a8475030a06040788105142a040454e83f70d4e131c0ba84ff0eb6055c2a186690a420abc0ea8a75048e054c18d831701422a0c3d6800d03a1040603281d301e204140c08101027a29d2080c15703a6019408281ff030a060450a84c7009a28d415784750d4e141c0bf8175069a07541fa8a970ac61f8c103862f0c660402103c1050302061450a8175146a131c0ff81d507ea2a5c2b187e30ace29fc00785430cda205c57380f483ff060425884af0fc6158c54b41d5801e090c09fc15509fe1d6c0504139830a060450a854302ea13d41fa8a970ace158c53f87e31662207433640f183a601940ab818502fe060450d8a6101e20ef410381ff07ea0fdc5698add0ace158c52d8657007e0f3c5ed40f182fe04e455b81851436013403281d302ae141c1a680f107ea0fdc5698add0d3e1a742ac8563032d03c651a817f030a286c00782430302298425988d7055e11d4353854302ea0d54377881d09fe123c078413982fe235c0c28a1b03a6055c0c0813f16ce08fc52d856715a60fd409c8206827f01940bf818114c212cc0c28a1b009a074c51a82af08ea1a9c0ab854302ea07541de84c5027e07fc10383f507ee0fc45698add15aa159c2b18a7314b61f8c56182f10cda0c74644420783a601940bf8181077a07fc2628a610966013451a84750d4e055c2a1817506aa1b3c40d86cb0fc619ec29e865d0b6a289c0a541ff86aa18bc33d8c5e827f05fc0c28a1b02ea1484297813e83d31bbc27f41d582fe235c09c8156827f19a456e41398a0e0d3427b40f18d961f8c380867a809b01940e9850d02fe0134082810915be03c416080f100ca074c026810502fe042456f851106be04e45b3852d0b4d04e62db804d03a60194084810502fe2b7c21a87e305ea12cc0ab85430cde20645ac88111e9206045bb8c6f077a317c26280f1030a286c286835b027e0cd434785df0c56148429681390b3a2b7209fc5b7009a074c0328109020a05fc56f84350fc60bd425981570a8619bc40e818116ee31bc1de86a301e205d4598813f06321eb209fc6a302fe05d41af834d16620c7419f8ac281e301940e9804d020a05fc0848adf0306290c0c28a1b0966055c2a18181156e003c07885b716ee31bc21a83bd0fc6317c17a866f102e2b9c3cd8ad70ba22b1c05d8c0c81e3074c032804d0212))) (q (q (ReplayFast.packedGroup 6 0x2d2c1628b318c6e196c71e4b0783222cb47188751088210ac1b58411160e1e3a596c1910ea230cc28e8009000e146c57e836b082e0eba57ec36d0ec2109a3a8c1911c5a063c6fe8e3904da14740048751084a38c408c8db9086225e23a8c47f15f60644619815b06d6064471c8b070ea22bf41438009000e146c07584e509b60ec2583c42b0322063c6fe8e391c5a09b428d8ef30f6a06742e181f70cbe15c471a854f023225d257ec1911c5a063c5cd8dfc95f7001c28d83fb15eb10041d64af38322002a578c21f1ca52b865708d1095df00dc6ef448d9d8a09ac6a841898312123250ac3fb14292bb61b386c087770da41dd4aeb86ce314a574c1911e792b960c8857289ef150427b47ef8ec20db2080c3ef02010b2e29f82ca8fbf00dc3ef470b806e1c2a2a3c7ef0a8d2b8e0138d8495c3009c6a84adf84d636fa56ec49f07611ade0d386b703452b6e17c82d495b319c43294ad78a6e360256ac407181d2b4e1e883a8959f0644566c5411ed92b2e0c88c2a958f0f8c1bd4221806a0882562c6711e85077e2a081de90173d8452a8a868417001410541df907e07740ef8355034a202c13f4ac38f021e147738ac18d8e301a55ccdc70a6e37123efc5410fbd1c2e2a0870a956f05e40bd80c4955f02d46f24aad8a7e3942555c1a5034e076404a4aa5837a18143038aa189be083254fc2590b492a7629b8d4c8fdb11143f64a998a7e15ca54bcb2902c12a5621588119dce203c13088110c812a4e29c8e5e95230b3408a463d9cce14ec73045d38ce215aa28ac6830c79082e30883c90416174c28a4a8989be1a6235bc265037e1ada542c0b51be12a0e159829e943714ec50d4a7f8a7a3db253ecf4502292076338881d16ed29ee33885da94ef0f841bd4a75851a06ca538c541101529be05a8de894db38f429d8e3694d714ec673418d831a1cea3b8c7711d8929a6739853b1cd906360c686c094cf2d7c04b4a65859a3a12531c3db07c2056a523c18d148d124e1a6835505b2124a530c26f091d297e1f1835c8e971d2c30a4a5b856e1aba52cc4df0d39293629b8dec948f157c3e347cd8f9a180a521c5d5145b0c0c13d4a278d462e4a4f7c53713dd286e77b87f50bdd285e2a083b0942b140c20084ab0755281e05a8de080ef2ac403b49ef8b222e424f5c0b51bbd25ae05a8dec929f14e474548e59e5e0584415c3a1105522d630d860290d7186c0d3813f0bad01de22c8f0903b63d5c0dd81a504920ca403b8134907f300c0ee81a513de068a2f1c26f0bc5020603b8080903b194c193869e9037176c2ea86e1857a1aba0c5c18b0dc1206635785d89023197c4084817859a385219dc5410675204613285da901309bc70e43e78312070c1f3480786622d4a400c0b71cd11ffe16282628ffb0bdc13f47fb84de0ef23f4c5371ec10f361e6815a8f2b1e540ce43e79da63cfa1efc3e707be056a3f3c45f07ce0dea3f1c34b04211f7e25483ae87ab12ec1ea47dd8e7a06c2110c1ff04411f6e29b8e3687af2e9c1eb47d3859a399a3e6c607065a2d4a246c1f916b5088611083e3091a0dea3e2c0b71c311ee615b862c8f6f02d46f547b1816e37023d6c0b71cdd1ea61e8808a8f3f05e40bd80c28f37019463c80f48f2b1b94399478b804e35723c4c029031209cc4044777816a378a3b8c6f70ea11d7e3b5881a8ebb02d4687474f84da09ac6e4474988623bea39dc75704c11cb639686f48e5f14dc76f470b89520ec2380c3d31bd91bd6135819a8ddf0ac413d46e180563b7a365cdf30a7237aa364c3671e751b1613585508d7f06f415981b88d7b39d429b8e768d6302d46d846ab837e31f2350c48b16451a6e3c2879909f11a3607680c88d13394429b8e528d0f0a740dd466f859a14e41db4669839a149e11d85268ccf14dc73546658386073466946578cfe196a323c24d0269191672f86318a6e398230cc253042117f612a825b00c117d61d884d5095517ce02e8b8500c5172e18082ff0b960d4c18082ff016201722f8c2f704f915560ce85550f8a1cba2e9cf7100c517463c283748b97018c202805c8b930c8409a459d8e3601822c6c58d0b3a29740848aca8b3b043c3e9458d95122d240828ac68b130bec7bb458187622dec37045679e620b5419181bc8ac314dc29d8da88ab7156c6ad826b1b250836198869c840b083410281348abf1cd43ac854a8ab709b41398d528ab309b42a545518e661d5c2a5c19b037e31fc76245278e66066a285c3b1107e0eb227dc6d50ef60dd227cc37707a22e741d844f7894609c450383b089e70bc43e344bd850e182a258c2870d02182a249c4ab0099123e16684911e0912363b083b0886b362429c8d8087ab05f433343bd831a2cfa0fec17b03f90eee0c686bc876f0624778436189060d821abc5371f510d060188c58867b06345f5433786fa2c1a19ac86b07590bd60c48a5684770624360414b8d4e052a09dc2470275040611d810085e30d9c5e542cb878a25aa160c2f30d0d019623a8064851f12f42a841f18a7e2f4a0f7c1f106b207ba142c03511c909d60188afa84e315044f5423f897a1b2a117c305186d081e2408c2883ff00d44a741e986661a6a0eac4850581074e161835683a311ec35841978816142a0abcc0502ab11145c5413f860e19f209ec3d3043e203209dc3f7013e0dc433241398862) (ReplayFast.packedGroup 6 0x36c06881491465031e3e087dc80a3014461182870ee23102028c17b02f20a1c620805104ca3b140638bf280a3013c0c78bcd02f205f40d381f7001600945f98ab7008e1b8c37d404f988205d4143804f052a0a640288c230ee31dc45f9405183b602540d1404f82f205f40bb828718622a3c06880d517e61dc4611818f00161adc027805114252a3e59e8c3102f605e40bb8287168e2fcc3b88c23031e1adc02a804f151e28ca5a3c17b02fa05dc507802306562a0a59ec287053a31046188b3d17e52d0e1288ee8967b1dc46118ab70df21bfc7658757178d1dc61358771156d031e3ab86ff018d006e59e8c41016e2fcc1358c23031e002c01b8b3d18822fcc1358c23016e063c0058b4304de319c0d381a502f605e40be8177168e2d24509801b14652d26182805102992d1e05b80e1030d2cf61438b3d18812d0e620828704ca2cf65f9817b02f21dc40614b398602053a596c6f7156d2c1e18d815e8b930ac42e44a6186d21b02516cecf1809286e2188a6090c30f442ee46c385c61b0a3a9c40b0b4d1b0e152876c8cbf0d4c7bb457784b602ba150c5af084d0a4e194824f0269072e2428624839315bc2b583070cf5061e2d7843b0849032e23b8580819315dc284850303961b0c21d865f06fa119c0e586c3087615dc21581911c5a21840c3848b1c623c146dc84130f321d64762830d031e37f43c786f701960b9c06482a11de630c461a85df0526320c3b681c9070e38ca0e4c1c90335197e43081911c5a072c361843b1c6236e40c3848b0856104c3cc87591d8a0a1c3c786f701921886076860d8012039a2bbc1cb085621840c3848b0d8606446198009058e15dc26d843b1b7238c4209878f0dee032407680e48aef072c361819118662f8a163c47709aa056a0e5c187032230cc310857709aa056c1c3819100121474619857703962bf471841cb8322063c6fe8e33030e15dc26a844110c2122c3618c330a3a10543c78ef3039617642ea8303033606fc0e68cd1168e08720e5c861032238b40c3848b0aee110420a87990eb23b14130830d0f1e3bcc0c78dfd1c66188436182c70b9e197c161862b0bbe06740cd82e503950b1e18682c50322063c6fe8e330aee188443086c31c5a147428d85db057a18ac2ef85f70caa38f4163819b039706446188c35031e37f40e481cb0eda320c14945778aee06443108c33145915de0c88e2d001214742128e3110c2061c24584d709b60dec71785771c76111458380ea8aef06440c384d706f6136c26c8503143638b4004851d084a38c41b4862110c21b0c00386030c16183430d82871c663b143a983bd0f760e54292801d010e38dc11585770af22542583c415050e2d7250dc1910c4230cc50d8a2d85ba0db250dc18700121bbe26d80e48cbf188443081870d860644619851d0bb625e44408db9017a226c1b68309029e0b747bb83cf094219f2310c6c30a3a00240c786210baa1764181827b05620aec23c80e68c4711e421246218d8600240c8847b0c3a188a0c3c0070a360ebc36181870cbe1884516465f800e146c1d88b7b160e064428e8009085238c432f8e3b18661d440ad84e507c203ac0728e2f1c6e0ad4222829f13c60c843418b2c830f001c28d83b116f62c1c0c8851d001210a4718865f1c760da43618c33030e1bbc516875102b613941f080eb01ca38bc71b8287056a111414f8a1b06422cb632e8e3c945b002428286c30a3a063c59685d50bb20ac45164b2d887a1b0a377c6ef0c47188c24480e701ca26ae195829e8ddf056c77784e501d5197e0c8851d00122c1c2148e3106d20ecc361818f1bfa061c32f86030c3638cc71b83c5078e38d469181f91369197e0c88c33000e146c3a88501160e1474361861d0c0e0cb40c88009085238c41b48e2d0cbe0a1c4308ec51dce1bbc34e4861832238b40c78b2d1bf91bbe3618191031e37f43388e3505ea38da32fc65f0322147458386c31866063c59c89ab10c238f434a840102b618742eb860705ee1bba59cc1910a3a2c1c3618c33000e146c0c782c50cb638f459e8b490c3a1d465bd8f810761197e58386c3032230cc716851d0012001c28d818f0cbe2ce416287510cb638f459e82cd0c6a37844f6813303d2139c5a18b498bae181c18086ee9673197c0c8851d00122c1c2148e310d8630cc003851b1672267c32d89a1081e38f4319899d135e2dec1d8843d1f012d0e30e82dc9673197c0c888611c7a147428d8653064e2c1c3618b3916860a7c15882b70bad2d0e361851d0012063c07580e709ce2d0c2eb82f7168f0aec13d4b43832230cc24482dc9673197c0c888611c7a147428d8653160e1b0c61980070d2a2ce4303861d16f6056a59cc6c3031e147414b85f91672175a430c009160e001c317811d10c204ac17d8b3f85ae0c8407548618c5e04740c8851d0d8630cc28d832505ae0bdc17c85db0bae12044308e350ada100c0b3815a90c30644716851d00122c1c2148e3106d2063c6fe81870a7221846dc4b3d832238b40048007058a0b340988de096730bdc13d4b2d84d636e2583c191000e146c6198b068d87064471c8b2d1c621b0c2188db896631d84583c2830761274e26f865c8ea30b1428e81910a36197c59846c3832230cc3a88b0706da1d847168b2d1c62110471c818f1bfa147428d84110d86274c3cc865f0eb2)) (q (ReplayFast.packedGroup 6 0x207e0268c4c8fbb01343ee480b809a2aaa1e6c04d07991fbe026883e8f9f0134531450b809a142a1efc04d07bd13de02684f6840b01341024761809a2f8a1a0c04d068102560268094843b013410e45eb809a1d822bac04d0fdd0cde0268336866b013419a42df809a0b7a16ec04d05b90a0e0268282850301341404529809a3e020adc04d02b504d602681348a4b1f3c30785290aea1492294c60f0fee1f3c2f582870a5206ea3ffc3c506d91ca61f185dc80b3016460d46a1806a0b2a2ffc0e50ba30ad407e45678a7a2ba2288c3c50a7e15aa286c5370a2d141e29c851689271cd43e3404980921b8c35c43bb8a6e202a1afcecb0f7d0d6e01481de86ab00a4360434d8daa1aca0ffc1c11f1206c20c6c6c10e7906061b4818083073b3c3df404d809a310a0c0c1ff0829043608a870d0d7101360868729009a312a0bfc6c11711013608680b702fe060c0c0804d082e0392026c10d06aa0d34026818d05a9077e1b385d0831b00dc42a418186ce043405b817f03060604001878506ea1104072418182fe06041aa834d004a22e4026812b084e16d416c410d821a31420c2c1c10a4d04f65a88b4a821b06140868009016a1dbc249410d821a077c0c6818502fe060c071835f092603943008287088217fc09e836717de0d6c45c802915a218445e2435f82fe060c071828701ca1104350802506ce0d6e1dd86c109161d5c3ff804c83bf04f46344185827a04341b7850d0a0e05fc0c1846701d20a1c4e780b5030a3144286843f03be098c16289fb0099077e1aa834d0eae2d7c40f835a830b04f4286810d06de060c0bf850708ce03a44e780b5000a0a1c0c2808703be305c5f38c8f17fa2e1c364875683bf04341b78a330a22060c0bf850d0a0e119c07489cf016a124c0028287027a077c2a083b109160d7a288c10d06de273c05a8355069a283c086836f030605fc286850708ce03a41438a33027a122c286836f0a220e545588c5106bf0d6c3cc87591d8a1d3c612435b882a104c2228ca90862302209ec10d06de0d6c05a89cf06b6257408685671872060c0bf80b501ca11040718287030a0d7c1a68c8d045204f45518be68acf05fc0c180b501c603942208287006e1a821adc493146a060c0bf835b1042038a1adca35053a0d6c0c2835f030628dc011838f03da063c2b34a37946e28d424985ad02fe0d54288835f069a060c56688210a36039416a86010caa19c42d24a37946a28dc249835b06be097c7ae8acc946f14345a3810c946b04341b78a330322159a519c50d0a0e0d6c0bf834d0306119c14f80e8904300243b7410d904202d408680090acd273e286850702fe060c60a482198960434628817f0306273c07180e5050e110441046a182fe06043504821832205fc0c0856710421a86094812b058a1a82410c191006e159e5668492821b2fd4628817f0306043405a856704d609bc6168c871042273c5eb80e301ca2ac41438441177a28cc20887990eb2098c162804d091622e41dd4a33831e06140c08183017e0304506808f01262fb22b3c0b518a20da40bf81810306038c072828708823b143ab8b5f082a122c09580250d8106360bf818301c62d84072410d9826143421f8c5102fe0d541a68183021a09bc643818d01760304522810305aa293a0c6c26f04d630b4286843f06aa0d340c68567103f122c507456783020da45548413117207fe0018798831b0d541ad827f0a1a10fc0c2817f03020d7c0c180bf141a28cc1b681a5103e063451d839703fe28dc0378bec831b060c0c0817f14660d540878567146904361aa835b04fe143421f836902fe06045458431190e2b2452e836d151a043c086818c951b060454688b9072e2ffc1dd4ac9830a060409b874717ad2a2e0bf818115162b2408281031e092d4636087568927141c24945d1800617425a4c5b1018d2d1e288836f07292cf609582d495db10fc1b64aa38066021242ac17f03020d541a68854818f14f479240018002031a3e0c0010f8129860008a6086e700041b944f3800213ca397c0010e5d2a3e0008edc8d9300043644a5780022bb209cc0010271086600082189483000476f47c380021f0a51fc001154528f60008a5686af00041ab49b5800226d235dc0010d751ad600086b48d67000435946b980021ae251cc0011e311f1e00087c6944b000477b47bd80021ef250fc0011d99145e00085168f7f00043df40038002000a50ec0011449284e1e983768d8300043604a0f85aa013240fc383070207ca3eec6fb037a0cbc09a47a583ae068a3b8c48108491bee0dd824b03791a4623e84830849191e12b80b289fb11dc0ad44f18656039a257c4cb0c6a1a3c40f866a868712bc3ba87a5092d0ce627e8343067213c42bd859b1e1e1a422bbc88300150a56194864682eb094c107411f823e046c005405391ae002a028c40b0aed013e180827a803705f40bb801b189e013c215805102ea036406a836d003a311441b8a1d0016103c0298a1f023e05220bac01b189e013c215805102f605e40ba836d07120e3414a80e10df628e42078a3b09b60b7237dc17b02ea05f40ad81670292015c4188c9e852b05ec0bc817d02ee28cc5078057045e007c59c81a3147e28f45208195184501460bd817902fa05dc05a80db01a228cc507836d00ae0522027c17b02f205dc0278051016a) (ReplayFast.packedGroup 6 0x73c58d802f8a5e24ba016c309060e0c0c53c82fd161e0b841a98347180629240168469090a11e46098b1d162e0abc017800d016600e40a380918e2e2b9c1dc402f855e1a9c0488aff01fe040c01c8c0d157602cc03d801f16122be4187823703f900b61818307180629241848a7905fa0b841a9815b005a1c240598067001a007c57c82ab06ca00bc0604365961e29e40528091028611bc3898b1716521632052c10302122aec26d8b18805f0c1c1818353005a02cc00f8af90e12056c6018a4906a200bc21d836b071e2c443168b1d0d4e11d4350840d097e0c24183830314f205e417e8b0f06a619dc7b2862f09362c6c58c83f302121e5a017c2ab02b612fc183830306a604bc1b5838f0b6e19d42e68b111eca2c7458d86a70a4611d41f986cf06c900b60ad8303060e300c524830914f20b8401c802d001a007c0528af905561c1458a8437005e0dac0314437860e0c0c170830914f20bf45878347181a0514389871716522b9c21b8abb09c22c5c23780f4886f12fc18382fd06062c3c219c31102b900b660183530162056c0168067007212fc181830714920c2453c82fd161e0b84031836b162a030423981470e261c5c594879d0b1a2c5c1e78437086616dc20786771632192426d8b2115760c4c081815e8b1b12fc58784e109aa2aec2c68c198622057a60ac69d16412ffe0a28143008203045ff8a20982711fc24380c08d270c1c18183ed01a62c4c1848a79096e12cc58a8b1909ae207a326c64f0c9a147a287c6490d390fb618382fd06062c3c1848a79020610046098b1081a70c1c17e8303161e0c441848a7902060b841a983ed162e1a4c287871316521e8c0af806700de2884058800d182a2c54069801d1491305618382fd06062c3c1848a7902060b1c27e8b1909be3026590863b092d143e181830705fa2c3c188830914f2040c35382e10286305458a84711812143c5104c1586060c1c1f68b1705fa2c3c188830914f2040c1a882e108ee30525c0cb1b1497158c2d243ed860e0bf41818b0f06220c2453c81030d4e05e4170835308da05743908b291e561a4c0a2877300720fc41f783ed14422c6c5888b8101651a4e1818307061229e425b8b1508fe0c1c181830914f212cc58c815b060e0bf41818b0f06220c2453c810309aa136458b8b2108da1784525869310521c9c0ae4a4b860e0bf4181830914f21a9c0bc83530af62c6c2d28563162212ec1f687731652292a60bc5e10d1d30560ae87211e562ca43538179028a30543b9847514920dac07e8b11003a01045104c1587da0dac58846298b9a18a2609c30705fa0c0c587831102ba1c84795830914f20b8425d81450082303e2048a20981b040c0848abb1632136c0b94c09860e0c0c21580c118070d442438bff803a03f25c0c563071e3062525cb0f0622040c0ae40c18182292405e8b148183030405d8a4a8f5f11c45c0450f82ee0fc4037850e8983103c26087ae97fb03f40ad82b509ba03aa287c4d10a1d0166202805897eb12241618628973f179c34746cf82f611d436745f78bee2e7a5f8c5f717e1293e1fb8a4e97df381c72f81f91a512fb672e8e5f0b2239825f5c21f1b112f9e0dc81bb034a068c19480808503177414081f097c73c34163827497b70f1c19a418386ce060c6024bd787fe191a3c5c0290f152f4e7a08a24979f12145d44bc7978e070c760826d1d3d2f1e724826d1c7d2f161ac85a69263091411e8930978325444e2857d13a12ef622f837a97670d241144bb18812008a5d6ce45039a38025c5cafb17152eae003851b15e92e2e16182b70012039c24282c3056e056c0048b8a97530fec0ad4ba788c2056a5d1c1c319752e861668ce6973b137c3294b9391e6065448848ad817e02ec4564b918012039c5c5c4e101c52a0e0c88a8290570574415868e97131aa4122876c970b133426989e2970316f4154861496e7063c13d4b678642329251bc009000e04741918a3696cb0dfc0ad4b618322021c045824d064608a25aec45702b5188e28e80090c452d6e1358dca96ab04644bb462388fe188a5a8c3cf06d92d1e004819101ca32b4075466d87ea12e404f866d1f361bb2521c0c1017e21d21e1c0070a360f0c1d683ff00bd276650089d90b7a261215dc51d031e046415d8a42966309447ae44f189e205ca57ec9af0b0a251a30cc007031e084c17c861895932bc46c846198c32017a558c18f05f2083a555caab04d609cc7504aab9bb609b46e94565860e063c2b2825504212aa60c88aa3849208a2546ca8b1bbd013e0c7804e8da70d1436981429517345c0fc8dea804300847ae4a63807e010448f49278a36063c109856b04aa083a1a1c4c307da0d0a477c18f032207bc477887b126a249c28e89150bb216f405f89fb1b6e07346ed4a5d8a4206440c7801b176630840e28bb0949f091c0504a35946a0dea2e8c0e501d6120c2e84a4582c6039251dc0090a3d28de09582fb05ad28d626b8a339682056a507c3091eed27ee4fd8cc7199a09bc65c49fb93f633ac1398cbe93f709b41358cc2939f16bc21d804c92bb16d479b48b988ee119a42ac541044101360268424907f06bc78d8376809b013457e4081809a020214ac04d052913f602684fc8527013414940cb809a032a3a8c04d0ea116060268580858f013416345c9809a1722410c04d1661))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31b462086db0dfa05ec0bc81770c0e2fcc28980c50f3e039c207825d016a044c60844cf870631045f9817b02f205f45da84ef0db61bf43cf8ab704ca09ac2158c23034a0db40d38b3b045e133a277c17b02fa0e0400c8c55037e07140e68c3117ce308a276cf87003113ae15a837f01f9134627d8012899f016450644c9844a2f621ddc3d3077512ce3a680b1080a15ba24dca5506ed125e1bd837d17c511ce0148367021911c629d8516868b08f4175834488df0bdc2e4446789ae0fe40ad443786d61de2213c0b7025e10cc05b8e6b087a109c72880b51b8a1edc002842b1d0a025c24782cd09221e4c132826b0e1a383408a81a5034e34bc38d813f078e1d1c19a8a15003e14641ca85310bad109e05b8e6b1ca202d46e287b7085639fc21384331d0a2cac04b848f059a12443c9826504d61c347918e0d022a190c0d281a71a5e1a0c128871b0e8e3a0c1c1837d14be02c2219c0091599109e05b812e88330df40ad43f38a821d841b5849d075d0fb621884130f1e2d7c779854687af001414043c9894a0f1c1df80370872056c1dc84e109ca1f2a1dcc13302560bec0a743a18c223c0426b83c907f60dc640f836c86cb0ac414f834704f90d8e12b80aa862f0a345ee430d8f422092176cb8b052e181a168ced701d50aae0188d1a841302145eb808a83930d4c1ac827c8197032c213415f893e059c09541478946109a0a2c4cb182d050e12c82b30269031e10a80c7041d050626980730b0a2392069c31709a20582060c34706a608b2052cf6b04920d1c11640a38ad62eec2b7409d851a1cb204cc2fd026902461048371149d00be12c802e80771734316402d860e0c0c0168c0f007600b41818307061229e417e8b0f06a20b841a38091013a13bc20083fb080e2c445898b1b00820d8c26784c90986091c38c8b21162e2c64366864917e2073c3428b1d00ce2c341518099061a050204eca79014a2c5425b80a30d520272051c3eb01461faa048ca79013a03041a8850901fa00341a382e1161e029404880a3808210045884091848e1aa458a84b707d605e404880a309fe1bb479581450206026455d80d7162e13241ee8b12814b2c5425b850909da11c4239846b163a292458b840107f610242038bf116222c4c5108b1b16420c4c2bd80a517fe040c06b8aba814b1c4c38c8f4916b23cbc10485df0a4218aa01dc307060600b401d809d880e2c6a048c71d0eb6051404e8067013100ee0168401060e0c0c01d8b19005a02942618090814b0c1c1818b1105fa2c3c1848a7900762c6408484b30d5200b41f5817905c2029458e83ed1576050c510804101a605147ac8b168287102401640d38d5205e402081451e561dd406b847514910296016850906a217341c3862c807700b42848309060e0c0c53c803b163a034c33986491642100458884bb014a2c5c20b843e81a700b42008307060600ec58e802d0a0624541848a79068e2c4425d80d30286105c25580370d3a2c840a384ed08ea0fb45248abb019e002a0a3c41706120c1c1818a79162212ec354802d0a12140c1f58179028e119c1b783db1626133c2bd83d6828f0c1c17e8303161e0c4c1848a79162212ec354802d07d605e42ef814707462c4c2678f74828f0c1c18189150f0d050e1838303163a00b42818347162e3054052c46d0d5200b41f58309060e0c0c53c817905fa2c3c18985e1099602947b940d3860e163c069867681ef14fc0e4403b8b1e00b418385cd007619dc1e080d38a7e15ba052c57b01230fec589403b860e0c0c48a864c805b0c0c1838915061229e417e8b0f06a20d4c01684eb09ea12dc25d84b3162a2c4458c803b16420c4c0488b1d090217340ad86290c5a135c2ef85211626292c58d857b1e5e209c5ac85970a8619dc3278f3c81230c1c181830914f200b42598b19096e2c5427586931576136c40f403b860e0c0c1848a79005a12cc58c834709b2143a016c309060e0c0c53c82fd161e0d44170802d144202440ad80a501ee050c0a28041162200ec00680fd06d6030201dc2e106060c1c17e8b0f061229e40168a210122056c05280f7028a00ec0208b11028e12fc1a980d31642139c55d831102be1c9436682aa81a70b84181830705fa2c3c1848a7902f200b4510809102b6029407b8145007601045888147097e1a8c16884db09ae17ac55d8b13162e162c06983f10e4a2ca458e87730d9a11ac2378a4f162a292458d85cd0a56074a168c2e106060c1c17e8b0f061229e40168a210122056c05280f7028a00ec0208b11028e12fc58c863b092e0c1c18183530f561d6c155ca4f1701051e0ad84bf122e0aac55d84db09ce138458c8b21162e0c4c31d81470f561dac3b4882905a22e7c0bf42ab82b612fc188806f16260a0c29484d7162e2c8458c863b028e1eac1d0815c828f1254207836b162903de5878a7902b6029425f871316521e8c07b8433157503de25f84db09ce302458c409186060c1c0168a21061229e417e8b0f05c20d4c1a38469090a121c6098b1d14920abc0a3806701222bfc07b80410e0e2c443668a4f1636158c1c58f64828f02641768142813303fc606409186060c1c2438a49090a2c741578479162e0c2453c8c1305fa2c3c170835300ce051c02080991622024420c8b19029613241cb8b12828f121c524800f15f2304c0a387190d9a) (ReplayFast.packedGroup 6 0x81611986a306261b0c0be8a5d067220dc12d88e6814300247ad80e5040219442ef80070c5e0b9c10284cb048602842ef81910c5e0c7c277810310522664393814102c2251c033822a848718bc2ef8205099600240728f5b000e0be4050c05306261a3c41386cd11ba064400385131676003400e88cb106e021c1f882430456028403888d085cf08044768651135e040c188862f05ce278c26682c182ba1c843b282d2840b23844cf810305f108067ad851d0012146c32980e509120814100412182421b5a102c49d05b9080628e860b1eb62e2c28d86550642194c2ef862f040a08041a982d501fe04841b0861905f224f446382c114110d8646d89bf05f32e1418f882a8403080428d8f5b1716147432a86530c160c841028571032208a417c82e105e7135c5e742e197820a3e79685850afe27f2100cf5b17160024072848904021ab414783610c590a3e21d86ac84033d6c00480e509120db421f862f1eb6146c28e86550c160c845c58653040a0a3c2b8800901ca12242ef8191000e16dc45a8a310a262c9c1c4801d0972056c25f84d70942021c16a822b05c208047cd866b118624e44fb886d1396259c022854d00e204ea147cb8b031e236c48f89bd170a0bcc14785b703aa17c43674619919a23ac160888e85f3001c28d8bbf0759081656d82f90242249c1028618851f26fc4de831f0592208c4148f9b0e4e0a3c0ae88a501fe1b5e17d82d4897312e425d88c28d9f236c4df88fd12ea247c0bb8b85063e0a9411e85568d271aa435389f08d170aec2ec461d8cb6136432a45c986420a7a199c3330115107e0398160857b0af420f82ff0d25167e4638899028222a22c7c2550b4d157626a815a85ef15742e48db2857b2b1429e86710ada100c2d685d5083e0af434582a116ee0c9c17b81350b3e163c0ad861d1039163e280858e8d1716b429e86710baa107c15e868b0b5a14f456286710ada100c2ea84d90d4312140ad468b8caa0bdc34546938b5a19c42ea82bd0d173c1c13d406580ca11d463c80f28d0f09b40fc8675969e2d2a2a9c5370aa5193e2a084a3075119361e28f668c8716cc214462b892229f404b420b8062063c105800a867f092c194833e8c4f127c13a449b8936264a2e7c005139d17260e081cd1b7517160e68aaa8b2f0ea41d680370955163e34a8bc50c5513d618184f48403208c390868b11da25b410088708b17261c4bb88d3028225020e5cb93032a233449e892302830c6c0a0403b839612145c5803b0b1502ee05d80bd12f116365c5851d17222da430e815a8b17168c2b1836c8abb33045d18cb88aaf1a8c60042c389120b0c31545479c06335c0e68e468a5f143c5d68cd48a1f07040e18cfa8397072c28785b10b4e0d4c29785470cfd143e0e5850f0b5619ec1a889368a8f155c28f41cb8396189c297c5c50a1f147c2ab85a283970d647b285570a3e17140e544ff8d460c4c55f86c289f7157433e44f5857a173c13e44ef863e1a3a276c3ad093a2f3a268c40302b5133e2a083a887e715047bf8f0d07f60fca20fc5ad14f50f2626b84db01150cde1b487bc854316b429e8ad8845f0ea4163837a83ff10ec15041df86ce145a0d8c6a1006a1d841ee85dc835f29ac670419b88aa056a086c029021905ee1f083368227107c28f40cd8b3a017a062cdcf01720f243ef40c387f6102404340498a1a0f4c5e4401987ba0eb2008c01906ce030c5e6801117c2009c1b683b302f205f4024401181862f3400c836702f205f41b683b300220024276804880230044627804d0a3a30aa061c0191e19006e1b383728033006c611818f17e610ac1b380c300320044627802509da002c5e680b918220dac015877917c1030e59686b280370044627843b18ce2fcc215801902f605e413980cd0dfa1cc47a8801b071e315200dc1bf0036070c0dd8c3080332ed40bd817902fa00642158bf309de031200cc011189e02dc00c8441084a16d4638836702f605f400986d70dba1b5435a85070ef6009462d805990c22a1a00cc17b02fa1342008c011099e31246208019031e308c5f9817b02f209ac06188150df100662678c490022016405a8b8f18220f1c5e680290031016600580250033133c62481df0023133c624844518da006434381bf17e600440cd8c22802300642678c49088a31b43438bf3037e0a740bd817d03b62ed4620801109ea1b6436d826504de1c3437e81a718ce2adc2d58b3b0856044c1b68059142100666188019050e006c0d88bb48033133c6248c3106d200641c781af03fe1be437e86ff1d9e2a1c1e88a39004a177462d850d18c106be5f9819b184606bc0bd817902fa1e7c0628265085606940d3836d1676007c1178a0c835f063c2678c4906d21be437e8ecf1d962a1c0d78bcd09da28e20cdc17b02f213ec0cd898f018513ee1358c4089db0094014800b016a30420d7c1af04360f447728be11e7e31820ffcbf318aa05ec0bc81bf0386308c0d28265018500665da8c3102f605f40d880190db2004a0d8c17d03fe308c0d881bf09f506c60bd817d09da06c200cc70d186200645da81bf0382308c27dc1a504ca2fcc27ac17b02fa1e7c277c0130dae1be200cc4cf189205ec5da817d00321b543bd8a8707a2133c624844518da1b7436b8369022616c4638850718b61ad401285dc822711042678c49088a)) (q (ReplayFast.packedGroup 6 0x35bc0e08d7481e303245788d78814303c409489e3063e042c0c38b85014200240c8862f01920a344c680e5056a081414f899f068e05744bd82e3058203fc0818f77116105760c882b5053e0d1c5b941298216061c0788b850142147400481910a36063c317823d168e039415a8205053e195432e830b068e0d2c0ae829302522fd427a867104220b3c1698235128e250417182c101fe040c7bb8898846b08d44b8891505ca0b0407f8103048b3ddc44d4235819208d41348919058203fc0818f77112908d613386a302ee0bac11a82450eda087c54b42d3831e381c2228e08859f2e144d7893d130e0bac16080ff02063ddc4634129801203940ae8b85046e04a45b9829505c63e9c16042a992da17844b14129846e00240038129041e040c46385e1117908de4d785e11351083e6f284451bcd0806100826b04da3762100c8091b69061e08580a1001206440c78201041e111407580e5056a081411b818706ca0a4c70c8e9d1ba209cc14ac9870bc2260a149c009014203ac07282b50a361474102865d0d220b7c28e8009084a0e242e84187821608041078009088a061c72642378a36147432a84450012122431484251c99083e050851d0012146c107420181421474004851b0402083e07580e5056a081432e815d1c95080607889e3063e042c5c280a10a3a00240c8851b031e18bc59a8201168e03ac0728957056a081414f86550cba267c1a3834b091612740ad823712521594108820f13c23c042be83dd159238fa11bc2e5059e39343b38f170e4e107a100c009090e0392085c0a11cae028400481cb021505864f189db081e27b20a2c36914c23c4a085c009028a042a0aec4871469042e28d851d0cba00240ae842501e22e1405081910c5e39c41b484a91be203ac07282b5053e042c185899f135e267413184ef08d61d5c41288290f421c9c22486c902c1042e2548df10216063c7098b5b02fd057600480eb0a361474100865d0916195411b842b01e2028400481910c5e039415a8483053e18a451a830b02ba39941b38b351ce2104c3cc875904c6042c001415d970a0be40ae89e3135e280c390872308da1d943d0844708261e643ac8ec505c60b4a100c0a10401091613382690aad08de0048145850e03aa078c0f111be23b447084cb01421474004851b0c5e2d1c07580e511a20a1c15a8483063a081432a865d0c52122c47485e108da05144128f550f42111c72b818f08261e643ac8ec5055218541368e1281e3028428e80090a3608dc07881cb0cb908f600480ea846f028428e851b04021952102c1910b91080600481cb832204045b380ea8203002407240f18012238447680070c5e1944029831301e223a42f08145104a3d543d788d301ca10ac15d40f18012028407282c3071e144a050c51d0bbe182c7ad8201014203c4470810111be0bcc23588ed0996147428d862f0cba238c17e832105aa12b420780ff092a31d43d34101814208047ad80090b9a12041798643087d03c60508f5b001203c407284890396177c28e860b1eb62e2c10080a101e2002419480e5091208dc102851b0c5e197432182fd05aa03fc17c8100846f0ca428e851b0c5e0fac0ad84d70cba0bf416a8295052603fc17c89fd07ee21c2102c51d0c163d6c5c580f1065205dc10085df0a3618bc102865d05fa0b5414980ff05f2278c4f689fd08d612b435484c0840b00247ad80f101ca122405081cb89ae056c0a1c19107ba08aa078c0a11eb6080428e851b01e20bf40e540f1970a08047ad8b8b0a3a182c2ef8009000e18bc07882050ca20c8416a813501fe04ac11982f912da243418d814304ae05744fe88710e4a01b41fb86cd013e00e45c142059eb6028428e851b03970bcc32e41418c9a056a080c9db0b9a10fa078cf5b0402028407880070a36040427683ae82032e140bb80a1031e3d6c10084f50a3a182c2ef8009000e146c31783970cba0c8416a80ff02560be44c3896d13fa0a9418d86a902ba1c9c1a2893d0ad2016c10940f187fa00ee295803a8143001c28d83b106f6063c7ad820109ea147430585df0012001c317865101420c2c1a58329011603c402988e111da237446988d109961a3c2c2882716b20404465823709fe00446424101971606440c781ed0a4214b408088e681e32e2c0c8818f01e214c40f640f1970a05dc0c784f501e226bc4e88987121a25b411b807317ca1b0c5948c1901fe040c50788c681e305dc35184ef1e9203c40a0894111e60b9c122823d12be1594488414180e616146c140f1933225dc47f8951046e1b0a050c2010ca2063c7ad84f51716147430585df032218bc050820502ee2e1407881cb0d460c7c27788291e921c9c0b080670456167c2c58309026a08cc173814113321b0c47f42e7928e1b0c47941cb8bbe001c0c789af13a2261c463890d06220b8c18482a505ce1594149896d0116072c0398d6885cf27440bb819113fa2e24594816100ce01cc115896c81e308141008f5b1716147430580070c5e03c44e888c7061204d40a1824b05c225b4045824380e6360a078cb850a3a182c2ef82f9063e13bc07f88290e4e058403380f1141e167a102c18f1eb6080427a8b8b0a3a182c2ef8009000e18bc02988e111da223c46e88d30626132c184868f026a3d2410288cb0286092c12b808b05c2234441b80711b05) (ReplayFast.packedGroup 6 0x15242918da2864b0e4c2918867064a28021c9c18f1b1a35bc1368da6868725044af8967108a0c944a5406f8a3a175c03782af05060b92157c53305060aba19cc8cb107623cc48588fd120a23dc036832585de152433642e38a360f342b540a38146063c109856903a7019423c81d2854b113c0ad425580ca147428d84d51739074e032851d0a3610042f58b9d02b5028e0c7821300ca147428d80a30aca09544938ab1068e196c55481d308160936163836c83a7146c28e86550c3a03d40328007010a0eb4126815b07d2113c34f40c7880e056a051c18f042603d4032851d0012001c28d856b060e031c1a580a309aa137c32e82d5170604aa0bac06f11ba215c036895081470194051814d88f2056a051c18f04260d0c28e851b0ad60c1c06381c904a208cc1a580f50146001c0ba80850a8601941f581d315b605341c4832506720e4c1718837108a218c424817706220f6435482a485c703d4037806505c601b4141895085c703d4032828311b90a9615282e31e5216621c9c8d7109a01b44a34339831e084c28d80a31ad209441ac8191196a042c0e081291aee17dc14182e0864b232c41d88f311fa241447b88fb112601b41718103097601047cb42e580de0f644a841d387d6063c10983430a3a146c2b58307018e072412880f50146001c0ba808500ca064431782eb05060b841728325043a0e440e982af05a701bc6d282d31aed0abe0c8818f12ee0abc5e38e24864b0e1c18f42e585c2232c47f88f3121a134c164807305ca209a18fc191031e0ce2175c0f50012001c325864902650af623c806482eb063c1838174854f10240ad429790923c7c4c042458a3a063c2ea811884030ff420183ac83f711ac47b41cf80ca146c33882bd158a15b423b84d082b30a343cd40fb882e04ba07ac0650a36001c14184e108f22bd40ad40f387e20c9444d40bb83220cbc11440b391fe2c1418f40a184023a540ac8e1680cb028417584810a3a02cc07d8afb02b60a5c00484950c0e03544e185df01760194446826500ce147423f88870bb21ebc2de8803088e1b34079833f005e21f4444857f110a01f44188a4f039e003401c8b310292107a079c88d08fe221c2de82650a3a17640c8818f10f20e2c1c689fb0a8e17140e28e2680cb03ec57d815b071a02cc57d80fb02b6120405082970bbe270c0338009092a147430380d5103e019413285d9000e146c0c789fb01e60fc405f8149079e015c03e83ac81e70a9c2348191031e03cc61e880501ea1ebc30b89010a420bda07ac191031e24241c582f680cb0a9c2348191031e00bc07a8f5d03de2cc41a982570a423ddc1f880f300ca1c0c79581fa81eb0a9c2348191031e003400f839301ea07b43818707187a0d4c1288f2b0d9a20147bb83f103f61ebc4ea8a4f10b507ee4eb88bd10ce24d425b81fa8177028417580b301f62bec0ad82970012125405d847f089225e205dc0a105d6120428e80b301f62bec0ad82970012125430380d50bbe06440c7842b0892260c44084a101760e340f740bb8322063c290839300ca07ac05d8353048912860598009014203ec57d815b052e0bac24a84490a3a181c06a888111ee0e341c584810322063c17b836d0176226c1e38148892b12242fc80e6890303ec050816315f61c2c1f48afb01f62d92224c51d031e046413d86730ba9107e43a887b007e20c21ecc21f01910bae57d80fb02b60bac2428f5a864b0fc405d888085d7028457d80fb02b602cc14bc127028300242824127832226aa07dc0a10a3a146c26d84e7083e194c19282fd02ce0b52059cafb014202cc07d848702ce056a07dc0b306a22bec0508c3f083e03ec0ad40b3814202cc1a88c3f083e0a5c57d814081670a5c57d80a1016619c415e82eb024d02ce0c7811907b20a5c57d80a102ce056c22480b2879f221c480800f10b502ce23f8b8b06a20d640c8818f07160db41c688ef079e02cc0a7846b110223dc44d80bb05ed11ae0c8818f07e20bdc48489011076224c2de803f1a25112657d80a102ce056c23f829706a20d6428e8b51018d111e0c78ddd1d4609ac71442eb89ce207a14bc60d05620d445c58afb0142147414b8c3f05d617643b0841f8a3a146c26d84e70cb90bae0508351052e30fc306851d0a3619fc175876287e3290c4568886852f183414b80a102ce0d2434f8afb01422e2c306816702b60ac41a8851d024e19fc23f85d887b3002415980e6824f0d441a4851d0a361954329812705a90d860c78e0e867314bc19c8e01038a38921a2ccef1a82023c6cb42f9831e0d1c3f142ed85f20bb448f43438a36174a157c9c90a462712038c191065e01c2032c2af00c90ce60c8818f1996143c66a431f921220ec43c88fd120611d418f42ed85f20bb444a42f9867200fc17c43399066010c452431f82fa0d0a189c40900bd0be6176885085e7001c28d83ac85db298c022884085d7147417642e78322093c11442e58f1a0f6216fc1c1012101c6125822880df01bc4688071106d01be039806f10890b4e0e18d70859f064411542c1800e02141ff808a8527001c28d8b7a81432bec050424d8a360fe41fe856a846b0e2c0ad41878322001c114822b049a021a050c23d00122e54050832d0012064414f80e50d2a0576243815a8253101c299410b8322063c08581c5039a359a085c191031e))) (q (q (ReplayFast.packedGroup 6 0xaf4028810b00aa019c02780b3007203d403281910c5e015c0ad84df045623cc468895112be05d4170896d12620fbc164882716b2166c2908523063e258c00e8b8b0d5e17ec2c640578216140c02b405580ca0a0c07a8065000e014402b84df00aa2d840c8822b03a5015e5d5815a80a3031c03280070a3613542c0404f800e03d410d810b0116013c032817702b6135426f805700da074c03284df00a213541508057000e16941a585fd029e01ba036c0510542001c07a821b011614740c7836b1b060b845e185a306b214ac02dc27b0bb1013e09083d90166014401c80f5000e013c0ad81cf00b60ffc1fc806100da0844698405b843610240ba404f819204841ec821b00a200e407a806509ba135426f80550542013c0d581c100b6338404f88cd00e6248a04fc175042234c40ca809f015211ba059c05101ea019400380b304360a5c28184dd09aa137c04582a1153e0b846c181750253095c00f80b082430f641b040fb83f23602059c05100720194003851b0166160424e815b039e03ec100895e81f7056c003851b0b02244407d895108ce0ffc4a5884500c215340218d2e81f7056c003851b07a22bd2059c0f50322001c115824b04520c8c02a80c302b5023604689d90b72260a046c5bf13b101be07a80650012001c26a808c80af095417e805480a30194090805104aa0532028c12101f60d640c883490452014415a82b306a2019401c80f5000e146c33f806f00ae15bc2d3828301160e3c25940af92ee16144a04057832208a401c80f500ca0024003851b0506022c25980af043a015c2f5808d967a0152037c0fb06a219fc1ac8191069208a402882b505660194046825303a200e407a80230166158c2998283000e02140c7817505c201bc09d8d711b5609b447b40b381ea03ec1ac8191069208a4003808500a20acc15a802302420d44032808d03a218bc141847902ea056c26a805505aa03fc0598cb503da0704064412181f60d4401c851b024219fc20082a6824303d407d835903220d2411482c100ca01440e882b302520ad45d8850906a2023412980390a3a001c28d818f024219542f982d50156129c21f80f311de0bdc0fd40fb80ca01440468253050e00e4220851d0322146c07d834b06a60a7c23180d908a611740ad82ad058a0abc33f81210ca6122c21f80f31b822c8c6de42af8a361684200856e855b06440288065011a03ec1a5829f08c6114c0ad83530072147428d86550cba19fc2f582a7880e15ba07dc2a70a36147402881350642197403280fb0ae90a9e0c88051068e0a7c032846308a60a5e0ad8177880205da129c0650a3a064428d818f03920ac41b2846f04fa1804181865480a30194141805084930f6468342478322063c1258bb303d508460fc8e7e80db2334036884080a303d40328191000e01441158187010e0c8c02a80a283db063c6b4413b831e35ac0788b931281014638580f500ca014402a813b000e03d40458d7900a2001c07a808b1b0607b410888d1128a09744a08d5f02063de444c4211831e36146b4826d048e08442c18b54848f0024003836909ee35f2108c0c9031e35a41de87bd03563bcc37a8d5083db063c41789471332160c6c283b71ad1074e1708d82827705d4051c479054d0156032851d0a3613544e94051800e03d4045803900aa028c02882e1064e0b541a982fb00c61c240038063011604ea028c007011616240318051027705d41768d068147015403280a309be095417082fd0ac619fa051c0650802053204fc94112ee01cc4694055807203d404f835305fa0bec0e98054813f019407a803905aa0d2c23c80070a363ddc02a85eb0b010156003808b00c61c240ba82ed1a1900e607a80650a3a0024003851b014600e41298055050611e4204815b09aa137c12a865d02560c1c16a8f310646022c058801d0012038a02dc8d5131601cc4a2404f91fe01cc465403980ca11e4032828300b6148402783070aca03d40c88007031e021c1158175013e0b846b88d771b2200e417c821116ea0d64128825f053e36b4146884b13220b7c47c403981ea06440038087045605d40278565013e0b846c8818f1ae2016c29080a30072150c3388dab04da046414b409f800e146c032804f0c92160202dc0f5001206440c7805b04a207b415982bf01c5016e02783070aca028c032818f013e016c1a482f90ce218b479c828301ea01940c88007031e021c115813b05c20b4c157405b809e0c1c05180f500ca147400480070a3604ec0bb805b0bd604ac60f417782160bca09dc065000e137c175815b08023e8a085c28300c9027e02783070aca028c01c818f1076027c124810b0421027e48283f7048e03d4465862f11e601b404f86eb1e922ca409d864b0c9223ec48184c7021e2c1a09dcf3505922432085c04f0aca03d446580a3007201940c880070a86042c479822b0506021a085c905107601b409d857f050623fa027c25502b6101c027406f8322001c043822b063e0b940858cb4809f074c051825505c60be40ad83eb007203d40328007031e18bc02f8305042208cc1ac8251049204843a1804f00dd048628e851b0ca6048432a406f8672001c042851d0a66175c037834302ee0c944dc89750a460e4a0bbc69311ce27c4431898113ee05dc18d82ad013e0bbc63543258a3a175c19289851306) (ReplayFast.packedGroup 6 0xdac2118421000a14641d840bf878e0e6c1a282cb07ca13942718501097e05ec1cc8397025a0da41b3844b0772052422a83151a7636546ea8df7026e224446488b3116e054c08788a305de18bc20182fd0cfe0c342ef82410bce1bcc2e6889f113a22bc77782b7017e0e3c07e8876861b0da41b3830c85df04dc44888b7021e228c464836906ce3aa434182ef07d50c5609683970736112c18a445582920da41b38ea71a82375c6fc83d5166a04dc33b81471189112e0bd836906ce02dc72d430d88960c343474403826e22cc464865307d616c42d682410bce2fa444f43eb826e0da444888c9116e23140a98a5287ab10ec2d78420862b0c5421443cd86ce002c0c78bef042620b21a2c17b06d20d9c096839705ba396c21c80b708450bce0d382910ff9090645988c90bc222fa096c03f07260d9c1e383bf025a0e0412081f703462fba120c3bf0bd611e416e84e104820bcc0968381089e04741b38de51c961f4c48d89a311b22ccc08288a285e70f1c01b80b9077109061df845f025b0da41b3812d1cb611e412042e38fa637920cdc81b09f60d441818818825b11e40cd82a506d239a4171839308f20b7427084df0bd60f1c227812d068a0da47368e731ce20f34737412d86d21c7c33e82fd025a0bca1a2c47905ba138426f83690bd60dac2278aa7104200dc0a4811d05e739b47398e711502379a171c47905ba0da41e38383007e0e4c3708eef034a06ec1098e691cd60b8c1a6866511e10bbe17e867c827f0d9c1098bef125a233c49d893f080618cc6fd403f850611e409f803f0483115c16e417386ce39820a3ceaf1d56198475640458c66399a01fc13f089e0e4c2328bd1024a0eac01b867702922cec5ae813f17a2075401783ab006a01bc092841907260fac2818389070e119c0c9814708aa05cc120803f10a621bc41a80451e9d00fe1b3803f068a34fc2c88d3c82e70bcc4e389e7136e27e4432888b13e622ec261854f08ea0f520a3c13f083204941d58035006e113c1c9836704a208541b180a5068e29640b98147138e258443289ff0b0a0d120a3c2ef1072213c429885910de20d442f810f028d0bbe1b3834508a6266c45582ef1365114e2bd845288ab0d9c22a446787260d9c1098bef08ab2494421893308aa0d12232c13f082e15d2226c44d0335117e1c0829688ab113c2bd857f127e1146550891286c70944559413f827e00d414b845108c20f8c16e824d86fa09341d5413f852e0b541c9844f08a2119423082dd06d20e04544845508be351c1c9844f08a2119423082dd005e0e04544845508be119c235838306d23ae41b1848110a615342a48843027e21ba22fc46706d200bc22f868308dd11ae1b4838306c611ac4328683090336740478cf488cf0da40178d9f08920b546a4838308ce33da237c3691d6e164416a838308d70da46a58da119f2119e1b1808f10c9117e75d86831d7911561b4802f138227fc22a8d9b070633cc16a83631a8a023c43944558a9a152449f813f1415114e2bf896e883311542268418889f080c1be8479174d0a9622f82a488933aec75f85911d69080e14b85b504060fc41c98ad109460a5a223c38902b5080e26f840104060cee01c833a883f0b745d4864e8807043c082891b1dda225a200c0390edd00b6016867e87e7173c4108bd087e300e456643ef80723db21f6c48b15a50f3e01c895c879b1a0c290860f0c4a28121c9c379072500fe1e6803f008224821e6c8a70086225a1bcc53f0ffe0f141be82c706f20ea21c9c393052f0d9c14b43c189aa13741d443b7932e213c02088a2803300d400c43a389ba056a1c9c3c506da105c141853f078a0ea21b2c37d06fe056c1ef846102de0154072436182460f4c7a5435f804e32ba1a6c1f91a550d0e73986611cdd0ce673585391ce50cb624c815a864b0f040ad431b804e00ac68740fb9a0e03ec6b4431786f6118416e43079c9e33647d28e2c860b001409a85cb10150be60eb81d902690bde13c813483630f14326836d036210fa179c6a90d4a1a9c5cc42ef80820742176c44503be2d7c10b42eb8d0a23041bd42e9888a1a6a172c1f91a6108fe23e855c81330c8c04c41478a92051c31b875f047d00ce019808a839f0acc0e742e3999237fc0e2852103de387c28185430a6e16442d182eb05c60b941748e2085d71484280850307290ba60e2890706be07ec5ee83171ada0a1c3e2816f01d50b960e287e71ada07ec613873685c7241c26e84df16022c0c2c287e085ab0f1c78682d5024a0b7e23f87ce85ab0d041d1849685a73c347bf847f05930f940ad42bd89221f0a157c44109790ab60168678802f0d3400b42a78a6e14e476142a1857e277a100c02904010a5e1b48e5a84af0f1c3ef4229851a08a2129c1c304a61bd212ac4930de9094e11d8732845324745cd420183f22a3a0fdc1c51e7d026e30d810b0c0e0cb404d41eb89ca13c20e8cd171a4e0b3469b403b880e00ea0e7c24b036a07aa0d0c2e9095d05de01883f280930d9c024414d86d20fb20a3c4c30a8904ee1b38a24811b10ac04641298a761452091c3670a19042e2d588b481eb16d40a340c7816a2912059c0350e5102a623f82dc813f0d9c2794073816a0392037c409025101b60d081b880cb048c13a4057881202b202ac00501863282028c4051939013e0fc8bae8073)) (q (ReplayFast.packedGroup 6 0xeb409f84db030e0ca411e403b807e00e40b980070a360eb40a4812d020a06440c7895112da06d431c863512ce165401d84f512220a3c4a081950fc238fa0b9c15302e506d60a989570292147430182a91cad05ce01c80cb09ae002428e84ab028f051c2124153819600e4026c51d0012135402684aa8293032c01c851d001213642558149009b105c0264149819600e426c84ab0a3a0024003851b084a04fc1d6814787f6207a09fc039019612ac004851d01521092065c105007204740c880070a360ebc065813f02a6051c0a489a113ba04b47268e2d088a395c0b9803f007214740c789ed0c06182c31c8635050e27a42ca84f5125625f40ca873882e7146c00383b10ea2138c0b94149819604140a48de282e704fc28d8007076200e428e8699090a1f320a9c51b000e0ec401c851d032208841f080f104562f3c4ad89470f9a18ec34c896c827f001c28d8b7b020a00e408e819102a6051c11082a5027d054e28d80070762110406583d1020a378c0a48f151c9905262488e4c828f032c0828039023a37d41208e9309222682065c51d0012001c28d80cb085104fe54480f1045604de4b6895b0c76251a096c18f1c09042627880e4820b00e472c40d99ca229946f540cd807e290205fc03f06ad015e30187b90c15012e1c1837f08b6012c7c284e51465012e22d80b705f9011629f8570808710f4786403f808a0d9c1b48e5b007e0f8c01a80bf049a2b1a01fc10500ae010c01f837a80870e0c0218369008a04b40dd804b0456211c47a82d507020362056c1f506923b8202bc3e1017e0df41b8404385aa0e0c0668369008a015c67c8da106fa04b46a580ad011e211c08481b5008504261c180cd06d2011402b8cf91b42352c047837d015a20f41c08eb7038a07347218be71c45015e0a380cd008a04fc1be82d505d602b402b81b517ce05241c98ee30702042452d813682130da4084886510e620f422486831d62073470f4149836a2f9c175836906f60e041bf8a731dde04dc084885d10d22194439883d0a46178475a413786d20524678890f13fe148c502410986d2054c0478d99026e04246b6415386d235246a38d431a421a0c084c1cd121d015e09f837d05aa02b40a380cd05d60da4022812d0d7e015c4b788470702256409b8149011e2d146a485e112c9036617f8109011e34940e28d4280af051c0668369008a04b401f82d50d0a036447a896f10fe05240078057108d052667a868319ed051e14e813f845604140968847008623d4025838306d201141c08109001e13ac43f410999a633c40e18cc880970e0c1b48045025a02fc1b681a306fa06941c0822b0b1e081c61d88f5108e25844b2887f0a46003c6784043819a04b405f833f05660e0c4a6884707ea0e040f981ef046609440c9836d034e244c02580431e9e25a2082c2d50706015a066c2ef017e150406682df0759033622780cd074a0dea066c0bf01430b7c2674045817e0c3417780450226129405f80a1006a041405380cc820b011408984a502e6041421d86770292101c20481088143011420d80a1031e04fc1d3851e827f01142528105022602fc20480ef083a0f32084c0bf06ce090408e8997135a0edc4d385491a7d03be01880cc81430114252843b02e60d9c12080a0808b05cc082843b0cee02fc1b38045075609d41d48005006e00d40a48519085203bc09f8213021104fe01f812d06ce06940d18ad502a602941a5896912c2254c52c8453028d03be214803f087619dc077813f034a068c5fb815306960b6a09fc12d06ce084c5f78451027d011614b8439017e05cc082843b0cee0d9c14183fb0a52030408e89ad134601144d840c181722cbc7c140a1825a0d9c08c80a112e6250c19180c105ad0a5e05f817306ce090405c8f830a320a0c2144105817e0db40b980bf0a7e3e0c14b8367048204745e8843901ee101c089815b03e218441d489a309ca052415c88d9076e228c08282aa852f04b41b3811d048225220a7c2cd04c104b605f829717a20b640a7817301ee04b2164c3dd059104b614b80bf17a20db416c81730cee11fc0a7812d06ce398c72f8e670cc227e42bf857d17da273450583870a510dae1b680770fde0d1623f8394852f0a5c16cc21b017e0c341b582d907c63e441a284e101450b6605f830d05b10dae56382d985b2086c0dc812d06d208c21a2c21b05b206e409683690b5208c217fcd73196e07146cc42d9807e2d041bf82fe829f00bc1a2814f070228c409680bf06d20c3405982319c62087c6be414f817e04b41b68407068a0d9c118814f103d08c601a82311af5053e05f836d080e0d141b382cb14622b542d2838f03460d2c1a985fd079a0dac05c841d02e6053c16c867d02132fbc084436b86d20d9c7208ea51a7633b470d81f9038223c21a2c21b005e06e218ac40b0111080e280843e82e702fc1018271000a2cd2096c173025a0e0c1be80bf06fe11341b6815b016e17442728f84861b10641b6843906fa0bfe53b815a85fb17fc07542ef817e0db2096c3691cd901ee03d8ed6822710e419640bf825a02fc1bd811285c716545ea867c826f36746d086831b3d044e09680bf052e044c09b424185c6392a084c367125a225c48d893b021218dc6fd4113852e0e74120800902250ade60e815284830e7c1e383c50799054e17f8214826f) (ReplayFast.packedGroup 6 0x184a029c00f007600e4029401f809a0104003801f049e0b9c05d8329010e028c11e401f809a01040038071010e01f400f824680fb010403e800f0152032a038c04100fa003c065804d00e202a603d80c9001e00ec01c8091038607040348533090a056c1c8805280f72414486857b11fd01a6007803b007237a41668e7c809b003c020800700f6013404580a9019601f4170404d801e010401c851b01ae010406a804d00720414255895b059211a4048800f00d20f44064803b01e2255c406883f08fa11ec14481c3038221f40ac896281e3103c23f8954809b003c06a8069009a00e428e80cb0afa15e4078810509560fec5e7815b0f9a11fc09681608123003c01d8039031e0242082c3e5008103c61e88441007e003c02080390a361efc767822106ee090206ac0f10081013602080d5009a03c631182c8809b003c02080390a36013406bc2210481013602680d580f6003c02080070116271405480cb00fa0a3a026c07b001e01a4020803b007214741e88283150e27843bf84450fb201341668e910f9a0f945e7404d801e032c14183d100f6010401c851d1be237cc3e6853b179e161c026863b13c9024640b8dde80f701ec00380410112096c04880d502b60e2c3a940af86060912042c0af130d01ee04280410122035403d828302b6121c01c851d0f9a056c00480e7024e0d641c58b4c810b010404880d5000e022c042828302b6147400480d70d22039206bc0390956096c0ad80090b4a18440cb80f901c9035602080910012001c28080a90116021407880e5003a2ff2054c16f008101ee020807b02de01043508091800e0ff418a407b8082001c042825b0a561d4a029cba11989003e02080090152014c00780d701d5003e01c811d001e01ec34c89af0152267c04882370bce2e2c09389888123003c01c807b0d32014c08e8999008205b474489af15fa15ec17389a480f701040b780a900a601ec11e400f80a602a4020851d000e003c03d860b09ce1a5c0c3808a80f701040b780d6801f00e408e8053133202a402080670a3a00240c88007031e01f44d7860b0c06035c19580d50aee041403d833f05ce213447d8023134a003c2bd8cd51996070c04841058082014c003808908121a8203ec039000e1a74106833280a702a428e810500fa182c271805280fb00e408e81051312048403e8041059202a4004848901cd04b62718698824300e4185831916a626ba03ec039023a04144d48121110602a44cf89890bca0a8c236804100760024075808300fa251c426817d026e08e409682c912e2120c15d4137831e384a096c6a704da09a43a5412181521882082c039023a02a44cf8041007600240c88007031e0414041807d0656251c4268b5301aa08e44d785770d460c74090829f15062e2c15888fb004626a411b8971001e07f41348cce824300e4054810509ca14745e787cc821f00240c88b96820b02a400480e5090e0b2402040d7800e022c1948186815302a400384d50a02146c2c040a988f2056c2048039023a0a0c4cc80a9128e08344d7804100ce00240038087109a05b403880d705ce087447d8577134a003c2bd80910a420c7a054c0a90082086c00380e10506022a054c21b008200e408e80a9110611f406b80f1800e022c16083a28153086c02080ed172211e40ad80070a3600641ee8405011101a601d80391bce0b3473940538a3a2f3c30340418082014c00480690506014a034c1eb01c9010603489c30a3a014c27280d701aa182c76b8041007603246af8df1051a03c44a24069807e01040298039059e03246af8df301520ffc1ed8ded1bca14ec10f88d1108a145c0348a56815300e46f980c9023a001c28d810f090e1d446f6821f026d0106020803b00a602a40878121059a057401c8d8900a60644272822b01960f6408288d08243014c02080a9021e032401c811d032226841158947024212445f58e8a824306441188e6c821f135c08740a98072001c28d850309562dea020c053007600e408e851d0012063c34880a902b60ff409f848b02860f6c0a389a5128e010409681211ad104b6135812d1b8e00fc29d857d17a50106029814307f20ffc01c811d109a26544b889471ef222841e18041049234c20a3c03f0076014c1e88039059a09046c4802b06e504fe029851d00121a44054829302b504b601c8dcc815314740048b3680a7146c00383b1075a014c054851d03222eac11f810f09b2136c11e82b5059e032c170812d0a56180c14f834b05022f0a096c007050228c2029c0a9000e146c1d880531756043a029c039023a2664003851b07620b3c4a3800909b2136c57e824300a5043e01c851d001212ac348815a820b032401c8df317d6043c4ad40f187b237b2065c03b007237b41668e8a815300e4003851b015217d400483b10dde12aa054c51b000e0ec41d684990c460b7201dc03b01e2054c06580390076086c02684ab0152002428e81468153054c004851d019600e401d821b009a12ac212851b000e02a41d6404d800e0f2201dc0390196013401c811d0076251c065851d0012041409684d7028612ac3b8815a825b00e408e803b000e146c1d6818f078e0f1410989191c0a39440fc8d26820b00e408e803b128e032c08284d90419041601c811d0076267c28e8603046e395a01dc15302e600ec06580070a36)))) (q (q (q (ReplayFast.packedGroup 6 0x18c401c42199cc208641188233013a10340d841a18342104a119c2331af6065c1c78cda846700a40158d0a8463056472f416182c235ea115c02b02c5089e1f983d4843b1a7c1a383270cad08660148d28813b027419d83811cb5027610c833b1cb62154200821d1b32367c6c581c3013a355210ec4010a82016c2d6821f043a3d7c39e802b0121087675a8e971d660a3453a8ef91735065e0e081971e7d086619d8e6c841b16ac30d8aa4840f32640ef42058e7e048a100c0b7139d07f613681f5824215420f9cde303da36c20f7c0f30e6a03c4773855883db09ac02641eb84e605220f4c26b0291074e01280cc839f1cd407941cb81221cea0dac535019906ce3aa8659102106863aa80f8832f024439e419583f2052201fc77d01c1005e01f8016832300fc129418f807e149a0c6c03f04a9062e01f8200831300fc334410d807e04320c3c03f0cdd061601f8470830300fc286417f807e2f4a0bec03f02fd05d601f8506827b00fc09e4173807e0d52000c03f0001047e01f87c0800f001c08f4169800e3eba0b3c007185505960038f3c82c700fc1f34161807e062a0aec03f0311056601f872e82a700fc3fd4149807e2a3a0a3c03f0f11050e01f833c828300fc51f413f807e0bd209bc03f147904b601f89b4824f00fc35d4121807e08ea08bc03f1795024e0038092821f00fc35a4105807e1aca080c03f0d7103e601f8a3881e700fc3e340f1807e2892075c03f0f79039601f8a1e81c700fc28b40e1807e1efa001c03f0005035e01f872a81ab001c3c340d3800e15ca065c00716c5032601f87e48177001c76c400b800e002a057c1c500d102a62228180814700fc0c24099800e3cda048c03f0d810236071860901cd02160038a7e810700fc10c866107662e942e1407d95863012039c03f051a05fc36082650e7a1aac0d24069807e1ce202dc0070a3d014e26d85d0809b00fc523403b807e070412a4039807e0ef2019c03f031a06ca010c0071531007e10f83ba803b001c64f400f871a111a004c5b5087610e42a0875115a1001e57d804d000e03e40414007800e0024026800f090e056c0b382fc800f013423e815b09aa138401c8009001e001c0998a3700a60074010801f0fe605d200fc04d08fa056c26a84e10012003c0038133003e03f400e804d08fa056c26a84e10012003c003813303da115c019801f02560bec5b9805b0a3a00ec21f85d7071e0b0a01dc009001e013423e815b09c2001c26a8133003e04ac17d8b730042137c01c8a37003a016c28e85db17ea156c03480851b5500ce026847d08c6056a00ec04d0042003c01c8009000e007423e815b09c213540198a3702650076026800f0012121c0ad81690076007417e40538072014a026c08d00fa01cc070851d00720cac0078167009a1a74301404d801e01cc0b3815b00fa03840b1805b007207a409382cf003e0ac423f804c80fb01cc02d8021001e0024003851b02ce039c0ad847700fa045c1d8407d831e14742ea811900d203cc6e44073801e00e4004800700e604ac09982fb05ae0c84071407382020b1c2ba40719526399a02dc03900b601c434e84e709b201ca038c07d00e2003c0b3814102b501f6038805b011a003c048807d02ce207a048c51d03220a7c070860280fb00e428e83510562176433d407180b60234038815b08f214740048603021e03aa039c00f00720024003812b02660c2416b405b80fa024402d815b001e00240038b91064204cc26a807280b711fc01c83470cf60d24046851d031e016a048c039068e19ec1a4808d001e14740c7816b02b611fc02d407d80720d1c33d808d001e01f40b580a302b501f601c83470cf60d2c0468021001e002400380910146056c04c813309aa13640758329071e022c00e892f00f902661a480a908560d2c0108009000e02641908327011603ac220845708c20e3c00e892f02ea0b846ce8b8d1b2d02a601c83470cf6147434540a38a3a028a048c51d0122056c051c4830d1502461a4850101f90236242808380e2056a03ec17503a501ee1358dc680e3008400780070a362b7201dc021001e001c0b48086804300841418bcf007601c417d800f0012001c0b384d7025501c600780390012059c59f803a80d30234034897880a70d2c1a982d68043003c28e800905060fec010852902b6180c0b381cb00750086004850508fe063c02982b10041014e14180090a0a003c24380c700e6059403880390a3a014c00f820516a6180a038c0390a3a064440382270c060a7a029c47f0a3a17640078283090e01cc0b280090a0a00e45a98603024e0d4433d804d809a014c034c08d13b216ec4eb40538a3a17640c78dc91caa09ac708404d92f625c44bc8941052a261c4c2808d061e12d40d04041807e1f8201dc00f0012001c26b84e502650086057827a803f00e41a4835105ad003e0268041003e020c1e8821b0192003c01c8009050603ac0728287090e1e0c1ef8240803f0244064801f03860704034838f00a5007e00f804d0082001c0c7803b0042073c0b78a18804300ec026824b00422e4400f4021857e008201dc03b003e013400780cb030e0b9c273807a807723fc00f804d0192003c02080670076063c1a3834906960ca40b88331019623e4465807b04ba0a3414480d3125e23dc39185210a5609f47aa89090b6e) (ReplayFast.packedGroup 6 0x385470680391c22045c70481ff1c26087c0498d68843f16ac1e9821f150e042c3bf8681145d07fe146844505a617bc6b487f70ff21cfc36383771d8e0f4410d8812822f002421d85af1e1a347c0648ddf102e0434014848b022e1e145ef40c9817212940ff40398cc209bc09b80390f920a342e182a31c2610ac3568e08818f382c0048e151b66032470482cf0742347c0638ddf102e0b0a063c0370bba07c416582bf07a20f742458f1502b6110424380c6859f03247048db31c16002470a8e0d0276007c07087550f9235a45168e13054638442d5816713d6205c2488a95012d0a8e21885e2819336cc0048e15054614fc1e281911f0638440648dde854736cc70580091c2a383409d81810f921cfc1518e110b5e10ec5ef8f0d094a0b3a151c2a30cc209bc70985c308561ab216ccdfd1bbe384c7048009088a385410b8a2d0f210b5e1f2862685a70f4c10f849a859f347c14b8dde83230f145e8415586da10ac0aa8374815338247068e1301520642163ce150a76383a161c491021902a601280091c2a384c577849101510b061e8801a857f35a400f82811c190aee29f803505920c941d642b983da32f215ac20903710ace6e082b184d607d2155c1ed1a210a562af87f080030004605817c84ff1d6456041d58e1a039202bc48500ae075413f405780ae0a5431642a981221ccc5be42a581ca1c3408a42a38cc209bc2e041e183c2068a14fc1bf017d0a5e01480cc830b39640c28e52852b0d2434e4293804e345a13fc1a517ee187c13f428f804e0332096c1f902590a260248b348083087c29d804084fb14ec6c4427b84d6053a139c14301e502b637d80ad0375097e146806980d2302c01c40c9859a032212ec28d0d6d041e341828d020d08ae1158c0b18f9096e0d28b43034d095e2d9805a84ab1b7c08242538872107a128c5ab10d5093e1e280f6849b0efc1b640c1894a0302022c3c50089064e0c9800882f305e4369424b83da35420c2c0910309039e22e86ad01ce10ac3464243816e3932103c445040d08a656a825e838b09b433a4147828e14f4728403f87a600fa0a8cee7027d05363da80ea8217186c0858ab50c090276015824280130cec00440498b6a128c2a0800504e20ec411482830841002600480491c1101e603c81048013058c00480490676379a024c04904ae0272058c1c5017d027604e8ddf013a01242a083c70e820e841f7848b1bd637bc0a68db08093012404980b08093012468f804902a202c46b480270e160f442a08a1d088a05947094151809202c4385817b1c0d02c604e8ddf00930124049809d009210340d88db11bc637ac546826b033a3bcc52680ea809302c40a8824b0fbe0f146838d2f0a82059469a8445009234c2125c09d1a2e054605881510fbe00dc1e2824b004e36042a081651b0e08dc0918d8284971c2c1e8809d143a111401b854102ca2a140054151816202746af802700061e143808a86816302740a880b102c700dc05a800a82a305443ef83b3078a392c0b18d26847305ec385421d843a2b420b1cd790472394c013838502c6393a0a8c09d1bc502c66af8d17023e1cf46f68a75080237c204ec0b1013a054405880350012347c01482f101221e1402c8e0d0302383a0a8c15101610926097836c816302c40cb80091c1e00241238a610e7a35a453a84011c25091e014802b1a09077e0ef823796be1cfc22284f8840b0ecc76d415190aa002470340b18012381204ec54100310026004854100320024018854101fe0f1c7bf83fb01de0274051c34f0cbe02c204ec541078e1d0424e800e809f05440744009814602740278237006a34ac25181f11a6234bc1028008846f0274051804f006a08dc69342458a6e34c211bc54102ca34d4174828d0eb23b141358d10832307c42ee848b07a23c5a027c09d0146013c01480350a8205940c882f10f0a00247268e7104d608ae146817c8323370478e8008809f028c04e804f00522984399840d036208ac11b81c3032227d472842379c9e39d41358194809f00a42a0803505e20ba45308733081a05941c78ce5009e06c4741422b9b8608fc6e2414782ca395a004c4a30b6a09c40048bde8147028c0a382311af235fc0c88d50828f028c04e823704620914118811f05e21cf43c281471ebe08ac1188af10322371a0a3c5411cd2128c2da82271b8639e40a3842b17bd08de04e80a3046d09166938d2d0322344211fc1c313e908de118823f046e39dc121c3d3003508fe17887990a8208f61e2836d0856006c11dc3ed082508ce3c28c048147150405182311af205940488d870eae0a3424640a3871e15040b282310146349c6578d350382048411940a3871e15040b28231023e1cf402d85ad014508e6728815d19b1028e051823a845316d4004c3bf078a128c1148005001108a625181ff166a13f410cc4df15a1027610c82d50139065e2a08340813b086442a8231013a150411c8a610e7a0fc411d805b0b62028c65a82291af1028e11e8197014609b4729423d99c2339453a8cd88477338c6c281971d0d08e61c18218846f070c1158a611a6208447a342338e7a31f2118c0290056341a00cc3c700320b4a114c26d0145086610c8e5d1c96070c2a0805b080216b473282291cc502662d88098843315040b282190a820fbc1d08e631c96399472f826d051a)) (q (ReplayFast.packedGroup 6 0xaac056c5391539011e01381f9015a0ac4154808f02ba04840808149054e0ed439987570faa1b8c374826704d206647938047037e071c0dd81b9050e086c13180750622040c0bc40ad83f202b41438b571979050629e837d078a1ffc23f814082670e24338804480f3023c03c4111878a1f7a056c0ad037903960728e4b01ca35e40258e4d05aa0e041f88e531a4e393c72a8027022205640a3411194c2149406640e581ca04446bd8005050204cc72f4151800a2f6a099c63104e62aba088c0050221039616980e51af600746948027159e07f473140e585aa08e40998d5f01ca3542099c23905aa15041f78133063607f46e441418f9e08ba099c111004a0ac2088c54102f6142a072c231056100be00c80e5005e07fc693402f822200bc00c85b302ce28ec05c80e500322ab46de8de303f200a40f581011caa1b8c1028bd0825303246f141119c0a039601780190b66059c51d8535007207fc07281ed052e3442072c0b903e501460e78b7c805f014400c833b003200d4017405180a216dc00c80350282006403281670266394402580e51e46038c05c8e591c96395c7298de30cc21a0c52b8129022218fa099c04b05d602e4136806501e61d640f68dcd029e36c2028c051003200d409981418b6a150425183b107ca0872099c019009604cc72a806503da3722099c0391c390146028833b00310196595813280a3006402885af0876016c5e8839d03360f52028c03508760e2c786838f059201941d5805107aa138416e4065870e0cb200cc06510aa0544726815115960bbc0328e6d0a8210cc737826d07ae0064735834d1f1a05020a8cacb00ca05441eb8e4b0d12150457481831cad054617580650a82054473081b10032397c5f781411de62b7c0ce4151959601942a08ae905d606c41038ab90a82006412c826b057614dc7448d3105ca1114014819d0e661b945af81511db50aee2a080191d0634bc138c44506b5081e2a08ae9000a038c39f81ed040e372a12cc2590f6e14dc4b54259800a038c39f8a85040f081c64b848b07a2285a122c49d04e10116022858f0a21061e3338e6c82ff09146974151882a0ecc24587148257337c29b8ce0824f37b429b8dea81bb29a406640d79cda39cc6e08de71cd6054413d406581ae019409540d79c120196565805500c9026604c8e2a80ab2b1c06e805480cb035c1758acb00323c34032853508560964061c53501860af46f140c38a6a1f0c0f684910d610196786847f087e0b5c786847f000a1d8416480650185035e17580d705ea06c417e81271ca2378c69381f9092200a407287c31b7a1b8c15d412795960bac06b81b105fa0bd40938d171a6234a469782c71a6a061c17f412785d6035c0d882fd04260bd408e82fb1bca2fbc72f8e61048212445928687024e12ac7318e6509aa16ac0bf42fb85d62b2c06b81b105fa084c17a811d05f60c0c6f68e7f042212441668b250d0e12ac743846309b20a744bf430395960bac06b81b105fa0bd40f782ff1bd603642138e81092216ac40880f085ff04fc0f687550d62372410b84910b5611040bf42fd8a7604ca17dc2fb1bda0bb474442fb85f637ac1638e8285f707e40798735033a09ac35882c71b95035e7458d371cb206c45958e851b9a07e406b42f5816a2b2a177c0391c35035e13580d685a7026470742bb88562fe476d417f81e23b9c1668263096205fa12ccdcd03da39620d6c02914ad04ae534812a8267253c73f412b9b8207b47264087826606b40954051806a022c04380510755091e01a850307ca328202ac3e307060b5402a41d5816e0aea036c06d04b224ba04cc2d305d6075417a82ef07e20b5411c8247019a14dc0488e0d1c22382c29280991c250bd61c082ea85df00246fe42d383aa215417541d5807207540258e0683ab381470482d31c2a0bac16a8ddf1b660b34248853b03aa045468f42d3812600dc01c8e0705020b5468f8d6905a63832175c0391c0d0b9e16681730e750b8605b8166828b009c0a24247848e1e2c68a42db87d20b6628084dd09ca0bf2169c537051d0b3e2ee82cb049e101c1f440c7804e031a163c491059a1fb2161c3d314390afe2208b8c8577117432140c7811e1b9c08740399c1e3814063853f078a0aec7c18039079e377c0178035013a35a2017c1910bba07c41278407065a0e2c0178a7303710aee6d980c70a7e00e470481551c262b9470885671c2a0dbc2188a1b1bbe2bbc2ee82cb049e0f442038af707d2110414e8a2a82ab11141e2815484e300d41648a16846b3ecc13a421f9e1a10ac04b41ff878e2b2c55e8f0d04ea11fc16440c79c1a14dc7028db3018e0f1c0ff8e1102ee2f447868e151c1210ac06582bd1bbd07fe1e380310a6e09bc09b87c903fe38241388e150cc2170c2158f0c83ff04e4151848b1c2a15043a04117859a0b0a063cd1f1c1a06040488173004a27ac579803881530a7410640399bfa00e42a180c70042064405440c79c2238147078009058e031c70a8db304de045c7048a1b15de0b2c12784070469045e1e2853f1f06377c0a7875701221b240128d6905960e2c15d40399c1a38146fe8e0f00120b1c0638e151b6600e470881171c1207fc6ef82d9102e12442d58473070e347c04e8031078e3c346b48b8f0ec211041f2809b075507fe7028dfd1c1e002416380c71b66) (ReplayFast.packedGroup 6 0x3ee25182890432094a06ec02b027d032e0018232805b00fc01680ff0eee05a2061c0cd004e349a016c0cb007e00b41c780470206030a00dc00300361e6411d40cb807e011c065804d01ca3932065c03f008e030e34480e30d9203ea01fc03f01fa00b41c7803f020600b401f80c3008e0e3c06e8bd107660444071806d019608c452b40dd81860374088cad71b05043e1c78102818700b41c7803f0186040e1c483cf0322011433d89bb049d030e023803f018603f605c81688187030c07180f3028603ee3808f4a8187049c0618ab881bb07bc6c2403f82c600fc06e801d02a214d412540dd807e35f401f8d5f0462011c52b812f0e661d5c2ac8d8481af08c46af40cb9ac2340c6b2812d1ac500fe01f80cb007e0e84023803f01ba00740a8854101ad03761e3836d085603740158deb06c237b206ec0030f32104c24582c104e900fe0b18047005a00fc026838f01ca01ac06e40e580061e640668535047903161c7806b878a04cc124404d804a0a0201fc03f04620a4a01fc0cd05622ae201ec037050100b60168d79007a00b402680ff0252011c026803d007e0dbc01b853f059617741f4824d080e14442e38c46807f00f40168047007e01aa054ce590a723942035c0c515ca14d466c806b01510316726868901c900fe567803d809a011c1b7803d022200dc167403d805a3944023802d06c2394a016c02d018a00fc6a8802d007e011c01e8d8303da14d4572853b0ac236840aa8dae807f00b401f80c58192013202cc03700b102a60da8ae4807f00f4016804d007e011a046c0d31ce100fe04680c5015200fc73640a9811a0ae4072802100d702a4071873f0dba01ac73b83611ce90396071873f03063a241e98a86818b0334046c037011a009c0628339074234aa062c0270a6a034c1a080c4818f3a4429c8e82818b34dc69a853902aa34ba055cd370a7634c2046c2b3021e3b3c001853505d2034c748853900b23a0a035c1cd002a01ac543403d959e00b60268037008e0dbc01680c501820b3c08c8213007a156c07d82ad163e361403dcd810cc2362201ec04d005a011c1b78037018a0b3c01e80c100f634bc01381fc80f709b406080c501fa34dc29c81ee807b03043a78d3301fa3a02016c07b008e0dbc0268037028e00b41678d81008e01340a3836f006e00b4167807b1b0a09b421a8d890cc2040c1098d0701f605241568555163e00f40e480ab144501ee023836f009a00dc0a3802d059e01ec7358047009a051c016836f006e0b3c03d8e6f04da0d0c08182131a560d3404782ad14462c7c0e480aa80f7011c1b7804d006e051c01682cf00f609b404680c7020634ba063c02703e9023603d8047009a051c081804704da03f40168d3701ca344203dc04706de013401b8147005a0b3c740807b020634ca03dc02703f21d3c0a4402d806e150425487df03e20f1c03d8d851afa360468380fb04da1a1c016819d058a1cd432d82e90b62361a03dc037095207c43ef83c7076601ec7358d2b1cde0d345bf826d0f2901ee01b84a903e21f7c1e383b30e160f440bc826d00f634bc01380c702fa063c10d828716f101ee01b84a903e21f7c1d983c70a8218bc0ae807b024608dc04641799a6605747404147996a051c66e803702f20e8465e8ce319be0394673417982f205ec1af80cc82f7339c29c817b0006009c659417b8f0a016466f417982f229ac06680e3004e1cfc02c8cb082f3048c1af8a56828f00dc25487df03e20f1c6718cb519be32bc13680fd804e0652026c04d01fa378a09fc0271a3103f60268d79009a03f209ec42b0ffd03f6023809d1ca5028e051859d069d01360268d5f009a03f409e813f1b12051c29d8d82828f03cc3ac827b1aa104fe2a084a3044d04f607e804d008e35f4097c12f1b1204f46c0853f02aa2b946c3413d89220b3429c82ed1b0e16ac6c181b3027d04be09781771b063604118815881fb011c02681471b0a09b407e8d89059a04f40e28025046207dc1e380610812028a07ec541079e03f20a3cd7d1b0a09b40a38d89059a123c09e842b1e1a08c20a3c26d0a8204bc07ec0fd1b0104be0aa85671b0d03f60c583411a0d030e36486c4809b030c02680fd00da06446d88293151607a207ec0c3008e37bc6f683d304da3d2c2a840c3809a011c07e802b00da064404e8dc71a6209ac1088148811b34dc0b28d3480f739fc0ae8d30809b011c046807b009a379c0238db104d637b40978293003a3c340bb81510856030c6f9412f86de06240be82c31bd20a1c1078acf041a37c2026c07b1bce01ec6f683d306de36c46f7843115ee083c6f8829d03e601341eb812680f703f404e807b0d921d5c0a78acf1d1503f636487570e661d3c2a5408d998a00ac1588cbc809b06f404682a101fa140423e82d0808f0b4c0238e4b008e01346bd40e584d60a54151406d88763c32026c06d008e03946df83a11cce09ac549804c81830f1c25280c1050609d2081c12f1e1901b602380e500da34a207bc487072901b631e828e808f011c6bc8381008e039416a806d01ee349c01380519ca60564728404781ca011c6c1810307020b5403680f70ac235fc07d805082070e0c65a4079804e01e2023c38101ca011c081412180ca0332081c06d01ee0b546978065051d03de29f83c50ffe144406a80f6808f03941c1804705aa))) (q (q (ReplayFast.packedGroup 6 0x394c009819704163944091873f00e639641058e511caa01ac0208d7880270004009833b1a4e03140284013809a004c000404d9a4e3934725808d009a0392009cd270026043c6f180a9052d015e02b87cc80e700c41e38335009208d2035c06b1e1901c61c3838f014501ae21c80c1078e0b2413a8113014e03ba02ccdf1005234d2024c39d049100fe59c825a807b399c72f86610a721d140754037826a02540f0403380020e0c0008163071e00cc29a80370676040c36580ad0052095c03980c6806f058c0198001007a00dc0628401021500de29a806505020f14012836d006e10ac00d8de6807b00cc000838f02c634a401e833b020601c201ecdbf1cb600f40358644807b37941208e670c5604f4549403382c600cc01e809f05c2023a01ec03302c6379417081608067058c0008033007a023c097800e807b027c69482971bc900ce0b18001006600fc012808f050200f402480291a56026c0e88d37027616ac02ac49103650126140838f001637a46f58ded01c201a43eb80bf037e06ac0d18bf700461fa47b580cf0f5100fe0b1809f006500de07c870f05e21e641e2836d08562bac1e883a90916104c6e08d2b152239ca019cdbf1a52379472d82411cce12441524013806e00fa000c01319b2004c019833b195e0124200885519ca000465a404999ba336c03e840119c900ce0098caf006601240128029198a00fe14080c9017200fa024ccbd020a024437b873d0eae02dc11589cf19ca338c1378b87050e01d2019c013195e337465e8ce7022e058c662402180aa059a009c013006600846de8d271caa01246bc811f0e7a0e0404140498096393442a80b302ce019472c813909221dda019c013004200cc0a280910e7a08ac0248401070204fa024c015024100ce42a80b300ca00f40664013804200cc00980490126349c028c0cb00a1004e0108033010a01242a084010112026c0098025004e0162009c09b000602443cc873d0eae08ac6e58e711b0e2e1c0098bb8809316d41e7804901f603d2049c3c50c9a2bb2042c02100660cec2a0808502ca026c0148092813734a4695807d1a69024e19d8133012604a46f840899cc63a3403e8e6e810b0cec08280910dee1cf411584011d1a372c69a8e7104de024c2188efb1be100fe01b84a501ce0adc59c82f3026100ce0198e591a4e00fc0548e5102ea030c0b9809a807f392c1408035006e394c6bc809d1bc500ce0108033004a0a0401e8085011200fc57040899a6e009c6c4403f811e0094140803f004e34bc0208d30807f360421a803f02a635f414684a503aa361a042cae31a6500f601e80851a2200a40bc408584de0b8404981690862055401f8d37005237ca01fc539029a0a8a01ece8f1b9200fc69940338042000c08280910f0a1bdc3ab80331d1e399c6e68d371d162e1c137803d010a362201ec2e1012639cc3a48df2806702443ab80030f0a02240ba80af007a34446df8dc70066354201ec0910eae2e1c13781cb029e04dc01e8d5f048237b41e98aea826f000c3c28e7f1b0234bc0428e5e815f00d41408dc504de059c0a787b68113000c3c28e871cc63724699803f1b0a00ce01980858026284a01fc16701261eb408b8dee80430fc4010803f1a4e032c0c2403f807e00941408065010a02bc69a828d011102be52f8144811302bc09b4085807e00941be81a9010a097460d814507c60a14044832f154502160148085028b058c047408587c6059c1ae8a84807f0244039873d007e021209bc3811a5900fe1be804b036219343ff838102b60b7c5de813e80430fc401f80211a4e023604680cb804e00a404dcd790126378a046c0a9019900fe1f8803e80b304dc6bd403f8402008404d802500b202346948d2b00fa34d42d58d31016234b430d815d171e110401f408d80b2032c0148025011e37946f3807d011a16ac6f680b11bd2186c50a815d06da1d840b78246819700a401380590196057c03e814482bf009c01280931b0e02d42d58d83016235fc128861b070e05741b687611672057a0aec2e30da105160998d7a8197024c6be409b804201cc042c085019902367488dcb022e37c2042c53501a6031a02ccd2f1cd63a146e281171bd6019404981451b0100fe04d87cd075500860c8803f1c96393402680cb0042395a01fc085007e013405580cc807f064402685b70006033403987850a6a023401f80d31cca3a4408b805902b905e60498db082bb05746f741699a5639cc72682e71bcd05760698df082ab03646f58d2f0c563a1209bcd7d1af204dc6c3402383462fdc378802282a30ca40744149811e03320a3c095034504fe73d8ce51b0e07ec7444001851a000209bc27f05d1000601380008267024c6f2412f8a020912096c54117b504a603e8de682330dd4543844107a213a2085c187008a01f434441018052027a073c1a7034a096c1b1813081af3a44733807d1ce5020e0d48af1060d010609b80410f9206fc0d281a304ca07dc041409b8b56026a047c0d7005700ac149402f805e00b200cc019005901d605b80e6809f0e0c1b240478b56042a00ac24f070224bc01c83530cf5004e2208287020a1b5408086e9011e005400981ab01da013c03a40459d0614dc74440398a22101c022402d808e00b401c40ad815a34ba07ec27d1b0500fe6e580d31b9100b6016803f1af1) (ReplayFast.packedGroup 6 0x1eec3e889ef1bd9004605b801907ae00341b7803b002200a43f7802300820ecc0168031006a005400d8ee70fa2053c13281a703ee154c0d68d30806302dc006836f0076004401680190fde39a46e181171a5900b605b800d06de00ec05a802d004a0742016c011016e00643f7800d06de00ec014824309220f5c0118041077e00fc05a811d009200d40188755101e085c01684430cc62fec07b83950a0212142558a9b16de29445b885930099012669c810d1ba500a605b80190fde0dbc00683d7007600440118041077e02d406c803f023a00a40fb81a317f6191c02480f7072a140424284790956012c2488b6d15362dbc5148a5116e22dac22184b707ee013605e814a809702dc1eb8e6a80930f5c2134029816e00643f7836f001a0f5c01d802300820ecc0144041816a02dc002836d142a0d12014cdc5008234ba008c00d016a37cc05b800d06de00ec0128d36801b10040148005025a150405a8005001a01640084029816e02d46f38005002200a40968d2a804702dc00c81db1eae11640118f6b01a206da023c1c3006d011614f8be680870d641a88215052100ee00c8005078e0dac01d8a1507f6046c13a403d868e0cac3ee403b87960c4a006c00d03bd00e6006803a806f00340c64035801a04ea019c00d066d00c600687c2805f0034078402d801a1902013c00d01e500960148010803f00340a4401d801a038200dc00d01d5005e00681d2802b00340714013801a0402008c00d0199003e0078e2e801b0044009800d0a6a005c00e8005006a0f141b6864d002a007c00d805b05b60ea420d843e8037005c008801d078a0db400f80050026003429a876105b20f0400d401f80220f1429a8503080e0fec12781910b2d005600883c5003a0db400280170026003429a837d06f2005416f87610037014c1d4401780220f3c00e801b002200d401687ef169200940028163002600341e281410c9a0db41ca8503117204240768c3b034a06fc00b801280370074012800900220f141b6842b1c62006c0d0848b0141006e29a801b1c5d007614080118022019400f833b0fde0062008c0110c8a007c03288550039007e03280090fb638d200ec1110096004c29a801917ce0d040df807902fd004603286bd00220cec0b181870a6a2ba40cb8127008a09c40bf40118676002431780110a6a38d4718853707de38e42008e2d1c761114602860f0ef61e043d987550fea3c0c20884150bda17a4217842d051613145134013803a002400f81af00ca29a40d883a1070603f405580130c79007e032810f035d007600e801f005a009c03b812a803f009c00e812b0a6a088400f8644804f00740138019021e0cec0d74027803a01dc0d78b490a6a009c0ee802f078a0f3c1b681410c9a10ac1ca83fb0752122c0188ce5196a33745858cda806333fc67a815719dd00be01a8280804f2f9c00e401f80ee00ba00eccd11c6e29b429b8e35079e0312004c0010011001e0038381070600746e6801f031a396200fc5350702019400a87ff01aa00e200ec1c3038233f2009c02701c9003e0008e070326399a003c0990003000416a801d007a00040288013000e015c1a381e70062082c0078177078e3c341c3838f01ae0d3c5db8f770ec2189c27183d10506007c7328e5f1cc2041c6bd401f893e00f4000800700ae05ac07f834b03ce00c408c87810f0a3b9c3638c07150a021c074400f807a000400980070416034c035854104a2067c007401d80a2004c7258e4d007a00046bc800700620f1c78683870856394c578876100e2055c1e9862709c6011c72b4013807a000400381e700ae00c47868043070e0e3c5db8761059205c45f181510115003e01883c700de0182003c001001e082c72780071cf60a3435e8068801f0004007819704160192007c00105aa00f4000800f02ee004c12f80070002082c7418e651d12007c6c34013801e097c000800700a239947488e711e1a04ec21580bb0eaa025c542400f8002082c728800f05aa394c6bc83611c95003e000803d1e1a010c1648275091601b4019842b04161a243e18012800f001c1c180491cba0074734803d0002001c2d583c7006e2e3c00784410d2e0a6c305401d80021034400801c809300040cb80510092001c01e8001006e003c34b820b00ca16ac07880551cce396c00e804d155d01560708ecf007a16ac1ba82af00d101260038001041639447258e530092007c6bc4049800200ce786800f05ae10da003c00105aa00f4538803d00a2000401883c700860e541fd8a1508120494003805e8027000410580491d3100060008033002501361668054806f013404a803704f2069a035c2290345015e0f38095028e069c0f182f680a3080401e404d83ca09da024ce9b19d202c474b404180520954785403d807a0b5401e80018706000201ec03d1b7a36fc019820b1b8a371c091873f00e600f46de8033006210340208dcd0f6213da020c03d1b7a37240198dc70416371403580411aa100f60268033032e014402680330416019401883c71e1a0cd421582030a32012413a803d011239bc73182bf00ad00f6786842b041609bc01e80e30e7e01ca028c04d0066082c01880c100d60f1c7868071085601447408e631d0e361400f8e7880a3019407587b501e61d64137803d04c2170c06c807b0cc20d84745404d9c96)) (q (ReplayFast.packedGroup 4 0x602009c0251a45003e00082d3001e00440048013005e00646938755043e396200cc009002600bc3aa80191b9a087c6884019804e1d6401b803904f6070c73e838f19cd004605a80110002378c6d889eb006e00e40e18cc5071e29ba008c00d140d003e557800d0022381c725800d001e12446df82cd04d609ec247875708561c4478681151a5100460008e2e801b0f5c00c8011001a397a008c00d0022398400cc0b700320e0c5f3837d06fe2cec0ec81d7003600a426480310059006e05b801917ce2cec02780b5003d00462a180b700321fbc00280110036008c0158347069608540d1801d044a05b4104402b8056004400d8543004602dc00c87ef000a06f406d82b5003900ae05b80190a86006c01a802b17ce2cec0274035845a02943d2402b816e00642a1801b0086088c09a80b700322fdc0df80b700321fbc00680bf1cb9006e008802b099200b400d8031816e0064405800517ce02041bf82f90602018c02e807f062d00b600d81bd01be2b1a015c0b700321fbc00ec0451afd004605b801900ee004403380b7003200745f3837d06fe07640eb8b3b00530c1414c803d174e03a200ec011003702dc002812d0075004605a802b02b1003605b80190fde0dbc00683d70076008c02083b3002229bc05b801907ae02d46f5801d0036) (ReplayFast.packedGroup 3 0x2e002c00180b5016e379c00180b71b82000c05b8e4d000a000400180b71c1200140178ee7000602dc0c9827b1ce5001605b8003001a38c2001c003001a0012001c0030002003c004802105a6001c1eb82d5070202d401980271de61d64008801304f6355c6ac823f1a01004e00082d31a9e011c6b04011801e0054013800300020b4c16a8381016a050c08f8d1d008e1d72001c00f00420f5c16a8381016a00cc0138ef300220374001401180020b4c6c68d09047e363a007c00d001e001600883d71c6a0014009812d1e1a38dc71e842b14ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31024 : (runProg 6 (evenMask 217) (s31024,get4 s31024 0) p31024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h75 h85 h89 h98 h100 h101 h110 h114 h115 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31024 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1133,Z4722,Z1133,Z1133⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z6212 u74 74),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3044,(R Z7497 u119 119),Z3044,Z3044⟩⟩,⟨⟨Z340,Z4070,Z340,Z340⟩,⟨(R (R Z1357 u74 74) u89 89),Z5101,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2280 112),Z6582,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,(R (R Z7679 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z620,Z4286,Z620,Z620⟩,⟨(R u96 Z1557 96),Z5393,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2473 112),(R Z6884 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3420⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4454,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z5816,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2801,(R (R Z7113 u21 21) u85 85),Z2801,Z2801⟩,Z3647⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3881,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1168,Z4800,Z1168,Z1168⟩,⟨(R Z2130 u97 97),Z6349,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3092,Z7550,Z3092,Z3092⟩⟩,⟨⟨Z378,Z4146,Z378,Z378⟩,⟨(R u32 Z1419 32),Z5146,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2337,Z6684,Z2337,Z2337⟩,⟨Z3264,(R Z7720 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z654,Z4335,Z654,Z654⟩,⟨(R u96 Z1599 96),Z5442,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2628,Z6952,Z2628,Z2628⟩,Z3462⟩,⟨⟨(R Z931 u114 114),Z4534,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u101 Z1907 101),Z5879,(R u101 Z1907 101),(R u101 Z1907 101)⟩,⟨Z2882,Z7157,Z2882,Z2882⟩,Z3719⟩⟩,⟨⟨⟨Z262,Z3990,Z262,Z262⟩,⟨(R u32 Z1216 32),Z4924,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2189,(R (R (R Z6449 u21 21) u85 85) u89 89),Z2189,Z2189⟩,⟨(R Z3130 u57 57),Z7598,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z478,Z4181,Z478,Z478⟩,⟨(R u96 Z1457 96),Z5221,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2402 48),(R Z6758 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3325,(R Z7837 u119 119),Z3325,Z3325⟩⟩,⟨⟨Z692,Z4370,Z692,Z692⟩,⟨(R u32 Z1638 32),Z5583,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z7005 u119 119),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3510⟩,⟨⟨Z992,Z4619,Z992,Z992⟩,⟨(R u101 Z1953 101),Z6026,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7231 u21 21) u74 74) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3769⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4033,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5062,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u75 Z2233 75),(R (R (R Z6477 u21 21) u85 85) u119 119),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3163,(R (R (R Z7656 u21 21) u85 85) u119 119),Z3163,Z3163⟩⟩,⟨⟨(R u75 Z557 75),Z4230,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1519,Z5266,Z1519,Z1519⟩,⟨(R u112 Z2434 112),(R (R (R Z6825 u21 21) u85 85) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3373⟩,⟨⟨(R Z749 u11 11),Z4407,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1656 96),Z5706,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2770,Z7076,Z2770,Z2770⟩,Z3578⟩,⟨⟨Z1027,Z4678,Z1027,Z1027⟩,⟨(R u101 Z2014 101),(R (R Z6121 u21 21) u85 85),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3005,(R (R Z7411 u21 21) u85 85),Z3005,Z3005⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1139,Z4730,Z1139,Z1139⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z6226 u74 74),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R Z3050 u115 115),(R (R Z7505 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z4106,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1362,Z5116,Z1362,Z1362⟩,⟨(R u112 Z2287 112),Z6632,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3228,(R (R (R Z7683 u21 21) u85 85) u119 119),Z3228,Z3228⟩⟩,⟨⟨Z628,Z4302,Z628,Z628⟩,⟨(R u96 Z1561 96),Z5418,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2481 112),(R Z6890 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4470,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z5849,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R Z2809 u51 51),(R (R Z7117 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3885,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4854,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2135 u97 97),Z6380,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3101,(R Z7561 u119 119),Z3101,Z3101⟩⟩,⟨⟨Z391,Z4158,Z391,Z391⟩,⟨(R u32 Z1426 32),Z5173,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u101 Z2341 101),Z6702,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7781,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z665,Z4346,Z665,Z665⟩,⟨(R u96 Z1603 96),Z5480,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R Z6973 u21 21) u85 85),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3467⟩,⟨⟨Z936,Z4542,Z936,Z936⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5943,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2892,Z7166,Z2892,Z2892⟩,Z3739⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3998,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1229 96),Z4953,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2214 u11 11),(R (R Z6457 u21 21) u85 85),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3134,(R Z7627 u119 119),Z3134,Z3134⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4187,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1478,Z5240,Z1478,Z1478⟩,⟨(R u48 Z2406 48),Z6799,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3331⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4379,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1644 96),Z5603,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2748,Z7020,Z2748,Z2748⟩,Z3527⟩,⟨⟨Z1002,Z4638,Z1002,Z1002⟩,⟨(R u101 Z1960 101),Z6046,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨Z2979,(R (R (R Z7235 u21 21) u74 74) u85 85),Z2979,Z2979⟩,Z3793⟩⟩,⟨⟨⟨Z302,Z4039,Z302,Z302⟩,⟨Z1312,Z5067,Z1312,Z1312⟩,⟨Z2242,(R (R Z6482 u21 21) u85 85),Z2242,Z2242⟩,⟨Z3180,(R (R Z7667 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4242,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1523 32),Z5287,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2453,(R Z6832 u89 89),Z2453,Z2453⟩,Z3385⟩,⟨⟨Z765,Z4415,Z765,Z765⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5730,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2780,(R (R Z7083 u21 21) u85 85),Z2780,Z2780⟩,Z3596⟩,⟨⟨Z1031,Z4702,Z1031,Z1031⟩,⟨(R Z2028 u119 119),Z6148,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7428 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3873,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1143 u85 85),Z4739,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6301 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3067,(R (R Z7509 u21 21) u85 85),Z3067,Z3067⟩⟩,⟨⟨Z356,Z4123,Z356,Z356⟩,⟨Z1382,Z5127,Z1382,Z1382⟩,⟨Z2314,Z6644,Z2314,Z2314⟩,⟨Z3235,(R (R Z7687 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z638,Z4314,Z638,Z638⟩,⟨(R u32 Z1575 32),Z5434,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2485 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3447⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4498,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1863 100),Z5862,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2841,(R (R Z7124 u89 89) u119 119),Z2841,Z2841⟩,Z3699⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3974,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4903,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2146,(R (R Z6401 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3107,(R (R Z7571 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨Z404,Z4166,Z404,Z404⟩,⟨(R u96 Z1440 96),Z5186,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2351 48),Z6726,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7819 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z669,Z4354,Z669,Z669⟩,⟨(R u96 Z1607 96),Z5505,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u100 Z2674 100),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3493⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4551,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z5973,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨(R u113 Z2930 113),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3759⟩⟩,⟨⟨⟨Z281,Z4014,Z281,Z281⟩,⟨(R u96 Z1238 96),Z5007,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u75 Z2224 75),(R (R Z6466 u21 21) u85 85),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3141,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3141,Z3141⟩⟩,⟨⟨(R u75 Z541 75),Z4198,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1489,Z5257,Z1489,Z1489⟩,⟨(R u48 Z2410 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3339⟩,⟨⟨Z724,Z4390,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5658,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2756 u50 50),(R (R (R Z7041 u21 21) u74 74) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3553⟩,⟨⟨Z1010,Z4646,Z1010,Z1010⟩,⟨Z1977,(R (R Z6056 u21 21) u85 85),Z1977,Z1977⟩,⟨Z2988,(R (R Z7241 u74 74) u89 89),Z2988,Z2988⟩,Z3810⟩⟩,⟨⟨⟨Z310,Z4046,Z310,Z310⟩,⟨Z1324,Z5071,Z1324,Z1324⟩,⟨(R u48 Z2254 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3189,(R (R Z7671 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R Z586 u11 11),Z4255,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u32 Z1533 32),Z5304,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2460 48),Z6863,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3395⟩,⟨⟨Z770,Z4426,Z770,Z770⟩,⟨(R (R Z1786 u36 36) u51 51),Z5744,(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨(R Z2785 u114 114),(R Z7091 u119 119),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3616⟩,⟨⟨Z1039,Z4710,Z1039,Z1039⟩,⟨(R u48 Z2039 48),(R Z6180 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3026,(R (R Z7432 u21 21) u85 85),Z3026,Z3026⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3877,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z1147,Z4767,Z1147,Z1147⟩,⟨Z2113,Z6328,Z2113,Z2113⟩,⟨Z3078,(R Z7515 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z366,Z4134,Z366,Z366⟩,⟨(R u75 Z1403 75),Z5141,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u101 Z2332 101),Z6668,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R Z3258 u119 119),(R Z7713 u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z650,Z4326,Z650,Z650⟩,⟨(R u32 Z1579 32),Z5438,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2515 113),(R Z6935 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3455⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4522,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u101 Z1900 101),Z5869,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2864,Z7152,Z2864,Z2864⟩,Z3706⟩⟩,⟨⟨⟨Z247,Z3983,Z247,Z247⟩,⟨(R u32 Z1209 32),Z4915,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u98 Z2164 98),Z6422,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3120,(R (R Z7575 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z450 65),Z4173,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1450 96),Z5203,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2362 48),(R Z6750 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,(R Z7823 u119 119),Z3321,Z3321⟩⟩,⟨⟨Z677,Z4362,Z677,Z677⟩,⟨(R u32 Z1630 32),Z5541,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u49 Z2686 49),(R Z6986 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3500⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4610,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1946 u34 34) u37 37),Z6008,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z2958,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2958,Z2958⟩,Z3763⟩⟩,⟨⟨⟨Z289,Z4019,Z289,Z289⟩,⟨(R u96 Z1245 96),Z5057,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2229,(R (R Z6472 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3155,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3155,Z3155⟩⟩,⟨⟨(R u75 Z548 75),Z4211,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R Z1515 u89 89),Z5262,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2430 112),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3353⟩,⟨⟨(R Z745 u11 11),Z4399,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1652 96),Z5692,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2763,(R Z7048 u74 74),Z2763,Z2763⟩,Z3561⟩,⟨⟨Z1017,Z4666,Z1017,Z1017⟩,⟨(R Z2001 u37 37),Z6092,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R Z2996 u114 114),(R Z7262 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3821⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4058,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1351,Z5089,Z1351,Z1351⟩,⟨(R u112 (R u100 Z2273 100) 112),(R Z6516 u89 89),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3206,(R (R Z7675 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u75 Z600 75),Z4266,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1547 96),Z5314,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2467 48),Z6868,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3413⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4442,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1796 100),Z5749,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2791,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2791,Z2791⟩,Z3620⟩,⟨⟨Z1114,Z4715,Z1114,Z1114⟩,⟨(R u112 Z2058 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3032,(R Z7457 u119 119),Z3032,Z3032⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3862,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1134,Z4726,Z1134,Z1134⟩,⟨(R u112 Z2070 112),(R Z6216 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3046 u115 115),Z7498,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z346,Z4078,Z346,Z346⟩,⟨(R (R Z1358 u74 74) u89 89),Z5104,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2281 112),Z6584,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3222,(R (R Z7680 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨Z621,Z4294,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5414,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2474 112),Z6886,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4458,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 (R u98 Z1848 98) 100),Z5833,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2803,(R (R (R Z7114 u21 21) u85 85) u119 119),Z2803,Z2803⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3882,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1180,Z4811,Z1180,Z1180⟩,⟨(R Z2131 u97 97),(R (R Z6353 u21 21) u85 85),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3094,Z7551,Z3094,Z3094⟩⟩,⟨⟨Z379,Z4147,Z379,Z379⟩,⟨(R u32 Z1420 32),Z5147,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u101 Z2338 101),Z6686,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7727 u89 89) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z657,Z4338,Z657,Z657⟩,⟨(R u96 Z1600 96),Z5453,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2646,(R (R Z6959 u21 21) u85 85),Z2646,Z2646⟩,Z3463⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4535,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u101 Z1911 101),(R Z5887 u74 74),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨(R Z2887 u119 119),Z7158,(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3733⟩⟩,⟨⟨⟨Z263,Z3991,Z263,Z263⟩,⟨(R u32 Z1218 32),Z4926,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2200,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2200,Z2200⟩,⟨(R Z3131 u57 57),Z7617,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4182,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z5224,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2403 48),(R Z6761 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3326,(R Z7839 u119 119),Z3326,Z3326⟩⟩,⟨⟨Z694,Z4371,Z694,Z694⟩,⟨(R u32 Z1639 32),Z5586,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2734,Z7016,Z2734,Z2734⟩,Z3512⟩,⟨⟨Z993,Z4633,Z993,Z993⟩,⟨(R u101 Z1954 101),Z6032,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7232 u21 21) u74 74) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3771⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4034,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5064,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u75 Z2234 75),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3166,(R (R Z7657 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4234,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1520 32),Z5267,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2435 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3375⟩,⟨⟨(R u75 Z761 75),Z4410,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1657 96),Z5707,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2774,Z7077,Z2774,Z2774⟩,Z3579⟩,⟨⟨Z1028,Z4690,Z1028,Z1028⟩,⟨(R u101 Z2016 101),(R (R Z6122 u21 21) u85 85),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3006,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3006,Z3006⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3868,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1140,Z4731,Z1140,Z1140⟩,⟨(R u112 Z2076 112),(R Z6228 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3051 u115 115),(R (R Z7506 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z4107,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1373,Z5120,Z1373,Z1373⟩,⟨Z2295,Z6636,Z2295,Z2295⟩,⟨Z3232,(R (R (R Z7684 u21 21) u85 85) u119 119),Z3232,Z3232⟩⟩,⟨⟨Z632,Z4306,Z632,Z632⟩,⟨Z1572,Z5430,Z1572,Z1572⟩,⟨(R u112 Z2482 112),Z6892,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4482,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 (R u98 Z1858 98) 100),Z5852,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨(R Z2810 u51 51),(R Z7121 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3886,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4858,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2136,Z6384,Z2136,Z2136⟩,⟨Z3103,(R Z7563 u119 119),Z3103,Z3103⟩⟩,⟨⟨Z400,Z4159,Z400,Z400⟩,⟨(R u32 Z1430 32),Z5183,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2344 u110 110),Z6710,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7787 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z666,Z4350,Z666,Z666⟩,⟨(R u96 Z1604 96),Z5487,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u100 Z2671 100),(R (R Z6975 u21 21) u85 85),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3488⟩,⟨⟨Z941,Z4546,Z941,Z941⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5951,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨(R u113 Z2921 113),(R Z7167 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3741⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4002,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1232 96),Z4959,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2215 u11 11),(R (R Z6458 u21 21) u85 85),(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z3135,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3135,Z3135⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4190,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1482,Z5242,Z1482,Z1482⟩,⟨(R u48 Z2407 48),(R Z6802 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3333⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4386,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1645 96),Z5624,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2749,Z7021,Z2749,Z2749⟩,Z3528⟩,⟨⟨Z1004,Z4642,Z1004,Z1004⟩,⟨(R u98 Z1963 98),Z6048,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2982,(R (R (R Z7236 u21 21) u74 74) u85 85),Z2982,Z2982⟩,Z3794⟩⟩,⟨⟨⟨Z304,Z4041,Z304,Z304⟩,⟨Z1315,Z5068,Z1315,Z1315⟩,⟨(R u48 Z2243 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R (R Z7668 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4246,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1530 32),Z5293,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2456 48),(R Z6836 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3392⟩,⟨⟨Z766,Z4417,Z766,Z766⟩,⟨(R u100 (R u98 Z1749 98) 100),Z5733,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨(R Z2781 u114 114),(R Z7084 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3613⟩,⟨⟨Z1036,Z4703,Z1036,Z1036⟩,⟨Z2030,(R Z6156 u119 119),Z2030,Z2030⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7429 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3874,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨(R Z1144 u85 85),Z4751,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6302 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3074,(R (R Z7510 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨Z357,Z4126,Z357,Z357⟩,⟨(R Z1385 u11 11),Z5133,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2316 u37 37),Z6648,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3236,(R Z7698 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R Z641 u9 9),Z4315,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1576 32),Z5435,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6914 u74 74),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3451⟩,⟨⟨Z883,Z4510,Z883,Z883⟩,⟨(R u100 Z1864 100),Z5864,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2852,(R Z7125 u89 89),Z2852,Z2852⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3978,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,Z4904,Z1201,Z1201⟩,⟨(R Z2158 u34 34),(R (R Z6402 u21 21) u85 85),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3108,(R (R Z7572 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z405,Z4167,Z405,Z405⟩,⟨(R u96 Z1444 96),Z5189,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2352 48),(R Z6727 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3317,Z7820,Z3317,Z3317⟩⟩,⟨⟨Z670,Z4355,Z670,Z670⟩,⟨(R u96 Z1608 96),Z5508,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6979 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3495⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4591,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1924,Z5977,Z1924,Z1924⟩,⟨(R u113 Z2933 113),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3760⟩⟩,⟨⟨⟨Z282,Z4015,Z282,Z282⟩,⟨(R u96 Z1241 96),Z5028,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u75 Z2225 75),(R (R Z6468 u21 21) u85 85),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3152,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),Z3152,Z3152⟩⟩,⟨⟨(R u75 Z542 75),Z4202,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R Z1490 u21 21),Z5259,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2411 48),Z6811,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3341⟩,⟨⟨Z738,Z4391,Z738,Z738⟩,⟨(R u96 Z1649 96),Z5661,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2757 u50 50),(R (R Z7042 u74 74) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3555⟩,⟨⟨Z1014,Z4654,Z1014,Z1014⟩,⟨Z1996,Z6080,Z1996,Z1996⟩,⟨Z2991,(R (R Z7242 u74 74) u89 89),Z2991,Z2991⟩,Z3813⟩⟩,⟨⟨⟨Z320,Z4047,Z320,Z320⟩,⟨Z1327,Z5072,Z1327,Z1327⟩,⟨(R u48 Z2255 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3191,(R (R Z7672 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R Z588 u11 11),Z4258,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1534 32),Z5305,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2461 48),Z6864,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3397⟩,⟨⟨Z774,Z4427,Z774,Z774⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z5745,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨(R Z2786 u114 114),Z7100,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3617⟩,⟨⟨Z1040,Z4711,Z1040,Z1040⟩,⟨(R u48 Z2044 48),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3028,(R (R Z7433 u21 21) u85 85),Z3028,Z3028⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨Z184,Z3878,Z184,Z184⟩,⟨Z1148,Z4773,Z1148,Z1148⟩,⟨Z2115,(R Z6336 u119 119),Z2115,Z2115⟩,⟨Z3080,Z7532,Z3080,Z3080⟩⟩,⟨⟨Z372,Z4138,Z372,Z372⟩,⟨(R u75 Z1405 75),Z5143,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2333,Z6670,Z2333,Z2333⟩,⟨Z3260,(R (R Z7714 u89 89) u119 119),Z3260,Z3260⟩⟩,⟨⟨Z651,Z4327,Z651,Z651⟩,⟨(R u32 Z1580 32),Z5439,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2517 113),Z6937,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3456⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4523,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u101 Z1901 101),Z5870,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2865,Z7153,Z2865,Z2865⟩,Z3708⟩⟩,⟨⟨⟨Z249,Z3986,Z249,Z249⟩,⟨(R u32 Z1210 32),Z4916,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u98 Z2170 98),Z6425,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3121,(R (R Z7576 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z471,Z4175,Z471,Z471⟩,⟨(R u96 Z1451 96),Z5209,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2363 48),(R Z6751 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3322,Z7825,Z3322,Z3322⟩⟩,⟨⟨Z678,Z4363,Z678,Z678⟩,⟨(R u32 Z1632 32),Z5564,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u49 Z2692 49),Z7002,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3501⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4613,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1948 u37 37),Z6012,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2959,(R Z7221 u74 74),Z2959,Z2959⟩,Z3764⟩⟩,⟨⟨⟨Z293,Z4022,Z293,Z293⟩,⟨(R u96 Z1247 96),Z5058,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u75 Z2230 75),(R (R Z6473 u21 21) u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3156,(R (R Z7653 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨(R u75 Z550 75),Z4218,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R Z1516 u85 85),Z5263,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2431 112),(R (R Z6820 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3355⟩,⟨⟨(R Z746 u11 11),Z4402,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1653 96),Z5697,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2764,(R Z7050 u74 74),Z2764,Z2764⟩,Z3564⟩,⟨⟨Z1018,Z4670,Z1018,Z1018⟩,⟨(R u101 Z2004 101),Z6098,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z2997 u114 114),(R Z7280 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3823⟩⟩,⟨⟨⟨Z334,Z4062,Z334,Z334⟩,⟨(R (R Z1354 u74 74) u89 89),Z5091,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),(R Z6524 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3207 u110 110),(R (R Z7676 u21 21) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u75 Z601 75),Z4270,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1548 96),Z5362,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2468 48),(R Z6870 u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3415⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4446,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5750,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2795,(R (R Z7109 u21 21) u85 85),Z2795,Z2795⟩,Z3642⟩,⟨⟨(R Z1116 u21 21),Z4717,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z6200 u74 74),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3035,Z7460,Z3035,Z3035⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,Z4727,Z1137,Z1137⟩,⟨(R u112 Z2071 112),(R (R Z6220 u74 74) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3047 u115 115),(R (R (R Z7501 u21 21) u85 85) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z4090,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1359 u74 74),Z5110,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z6585 u119 119),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3225,(R (R Z7681 u21 21) u85 85),Z3225,Z3225⟩⟩,⟨⟨Z622,Z4298,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5416,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2475 112),Z6887,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4462,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1854 100),Z5834,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2807,(R (R Z7115 u21 21) u85 85),Z2807,Z2807⟩,Z3651⟩⟩,⟨⟨⟨Z194,Z3883,Z194,Z194⟩,⟨Z1191,Z4812,Z1191,Z1191⟩,⟨(R Z2133 u97 97),(R (R Z6354 u21 21) u85 85),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3099,(R Z7553 u119 119),Z3099,Z3099⟩⟩,⟨⟨Z380,Z4154,Z380,Z380⟩,⟨(R u32 Z1424 32),Z5160,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u101 Z2339 101),(R Z6692 u119 119),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7777,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z658,Z4339,Z658,Z658⟩,⟨(R u96 Z1601 96),Z5459,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),Z6964,(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,Z3464⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4538,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u101 Z1912 101),Z5930,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R Z2890 u119 119),(R Z7159 u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3735⟩⟩,⟨⟨⟨Z267,Z3994,Z267,Z267⟩,⟨(R u32 Z1219 32),Z4930,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2203,(R (R (R Z6451 u21 21) u85 85) u89 89),Z2203,Z2203⟩,⟨Z3132,(R Z7619 u119 119),Z3132,Z3132⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4183,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1466,Z5230,Z1466,Z1466⟩,⟨(R u48 Z2404 48),(R (R Z6781 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3327⟩,⟨⟨Z695,Z4374,Z695,Z695⟩,⟨(R u32 Z1642 32),Z5597,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2736,Z7017,Z2736,Z2736⟩,Z3514⟩,⟨⟨Z999,Z4634,Z999,Z999⟩,⟨(R u101 (R u98 Z1956 98) 101),(R Z6034 u74 74),(R u101 (R u98 Z1956 98) 101),(R u101 (R u98 Z1956 98) 101)⟩,⟨Z2973,(R (R (R Z7233 u21 21) u74 74) u85 85),Z2973,Z2973⟩,Z3773⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4035,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1307,Z5065,Z1307,Z1307⟩,⟨(R u75 Z2235 75),(R (R (R Z6480 u21 21) u85 85) u119 119),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3176,(R (R Z7658 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4237,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1521 32),Z5280,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2436 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3378⟩,⟨⟨(R u75 Z762 75),Z4411,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1658 96),Z5720,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2775,(R Z7078 u119 119),Z2775,Z2775⟩,Z3591⟩,⟨⟨Z1029,Z4694,Z1029,Z1029⟩,⟨(R u101 Z2018 101),(R (R Z6123 u21 21) u85 85),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3009,(R (R Z7425 u21 21) u85 85),Z3009,Z3009⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z141,Z3869,Z141,Z141⟩,⟨Z1141,Z4733,Z1141,Z1141⟩,⟨Z2083,(R Z6230 u74 74),Z2083,Z2083⟩,⟨Z3052,(R (R Z7507 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z353,Z4110,Z353,Z353⟩,⟨Z1375,Z5122,Z1375,Z1375⟩,⟨Z2305,(R Z6638 u119 119),Z2305,Z2305⟩,⟨Z3233,(R (R Z7685 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z633,Z4310,Z633,Z633⟩,⟨(R u32 Z1573 32),Z5431,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2483 112),(R Z6897 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3445⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4490,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z5859,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨(R Z2813 u51 51),(R Z7122 u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3915,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4875,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2139,Z6390,Z2139,Z2139⟩,⟨Z3104,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3104,Z3104⟩⟩,⟨⟨Z401,Z4162,Z401,Z401⟩,⟨(R u32 Z1431 32),Z5184,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2349 48),Z6712,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7791 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z667,Z4351,Z667,Z667⟩,⟨(R u96 Z1605 96),Z5501,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2672,(R (R Z6976 u21 21) u85 85),Z2672,Z2672⟩,Z3489⟩,⟨⟨(R Z958 u51 51),Z4547,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u101 (R Z1920 u97 97) 101),Z5956,(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨(R u113 Z2924 113),(R Z7168 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3756⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4006,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1235 96),Z5001,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2217,(R (R Z6460 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3137,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3137,Z3137⟩⟩,⟨⟨(R Z485 u2 2),Z4194,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1485,Z5247,Z1485,Z1485⟩,⟨(R u48 Z2408 48),Z6803,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3335⟩,⟨⟨(R Z721 u110 110),Z4387,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1646 96),Z5649,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2750,(R Z7033 u119 119),Z2750,Z2750⟩,Z3531⟩,⟨⟨Z1005,Z4643,Z1005,Z1005⟩,⟨Z1966,(R (R Z6053 u21 21) u85 85),Z1966,Z1966⟩,⟨Z2984,(R (R (R Z7237 u21 21) u74 74) u85 85),Z2984,Z2984⟩,Z3795⟩⟩,⟨⟨⟨Z308,Z4042,Z308,Z308⟩,⟨Z1316,Z5069,Z1316,Z1316⟩,⟨(R u48 Z2248 48),(R (R Z6485 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3182,(R (R (R Z7669 u21 21) u85 85) u119 119),Z3182,Z3182⟩⟩,⟨⟨Z565,Z4250,Z565,Z565⟩,⟨(R u32 Z1531 32),Z5298,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2457 48),Z6849,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3393⟩,⟨⟨(R u75 Z767 75),Z4418,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5738,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R Z2782 u114 114),Z7088,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3614⟩,⟨⟨Z1037,Z4706,Z1037,Z1037⟩,⟨(R u48 Z2032 48),Z6158,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7430 u21 21) u85 85) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3875,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R Z1145 u85 85),Z4757,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6304 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3075,(R (R Z7511 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z359,Z4130,Z359,Z359⟩,⟨(R u75 Z1394 75),Z5137,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2318,Z6656,Z2318,Z2318⟩,⟨Z3249,(R Z7702 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R Z643 u9 9),Z4318,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1577 32),Z5436,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u49 Z2501 49),Z6932,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3452⟩,⟨⟨Z894,Z4518,Z894,Z894⟩,⟨(R u100 Z1869 100),Z5865,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2853,Z7138,Z2853,Z2853⟩,Z3703⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3979,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u32 Z1203 32),Z4910,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2159,(R (R Z6403 u21 21) u85 85),Z2159,Z2159⟩,⟨Z3109,(R (R Z7573 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4170,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1445 96),Z5192,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2360 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,Z7821,Z3319,Z3319⟩⟩,⟨⟨Z671,Z4358,Z671,Z671⟩,⟨(R u32 Z1628 32),Z5537,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2681,(R (R Z6980 u21 21) u85 85),Z2681,Z2681⟩,Z3496⟩,⟨⟨Z967,Z4605,Z967,Z967⟩,⟨Z1944,(R (R Z5981 u21 21) u85 85),Z1944,Z1944⟩,⟨(R u113 Z2936 113),(R Z7206 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3761⟩⟩,⟨⟨⟨Z287,Z4017,Z287,Z287⟩,⟨(R u96 Z1242 96),Z5053,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2226,(R (R Z6469 u21 21) u85 85),Z2226,Z2226⟩,⟨Z3153,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3153,Z3153⟩⟩,⟨⟨(R u75 Z544 75),Z4206,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5260,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2428 112),(R Z6814 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3351⟩,⟨⟨Z739,Z4394,Z739,Z739⟩,⟨(R u96 Z1650 96),Z5679,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2759 u50 50),(R Z7046 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3559⟩,⟨⟨Z1015,Z4658,Z1015,Z1015⟩,⟨Z1997,Z6084,Z1997,Z1997⟩,⟨(R Z2993 u114 114),(R Z7258 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3816⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4050,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1333,Z5077,Z1333,Z1333⟩,⟨(R u48 Z2261 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3202,(R (R Z7673 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R Z590 u11 11),Z4259,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1535 32),Z5306,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2462 48),(R Z6865 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3399⟩,⟨⟨Z777,Z4434,Z777,Z777⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5746,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2789,Z7101,Z2789,Z2789⟩,Z3618⟩,⟨⟨Z1041,Z4713,Z1041,Z1041⟩,⟨(R u48 Z2045 48),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3029,(R Z7435 u89 89),Z3029,Z3029⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z3879,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1158,Z4778,Z1158,Z1158⟩,⟨Z2116,Z6344,Z2116,Z2116⟩,⟨Z3081,Z7536,Z3081,Z3081⟩⟩,⟨⟨Z375,Z4139,Z375,Z375⟩,⟨(R u75 Z1406 75),Z5144,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u101 Z2335 101),(R Z6676 u119 119),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R Z3261 u119 119),(R Z7715 u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z652,Z4333,Z652,Z652⟩,⟨(R u32 Z1581 32),Z5440,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2519 113),Z6940,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3458⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4526,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u101 Z1905 101),Z5871,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2866,(R Z7154 u119 119),Z2866,Z2866⟩,Z3710⟩⟩,⟨⟨⟨Z251,Z3987,Z251,Z251⟩,⟨(R u32 Z1212 32),Z4921,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u98 Z2176 98),Z6432,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3126 u57 57),(R (R Z7577 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z472,Z4178,Z472,Z472⟩,⟨(R u96 Z1452 96),Z5211,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3323,Z7826,Z3323,Z3323⟩⟩,⟨⟨Z679,Z4366,Z679,Z679⟩,⟨(R u32 Z1633 32),Z5580,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2712 113),Z7003,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3505⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4614,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1950 u34 34),Z6018,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2962,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z2962,Z2962⟩,Z3765⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4027,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1255,Z5060,Z1255,Z1255⟩,⟨(R u75 Z2231 75),(R (R Z6474 u21 21) u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3157,(R (R Z7654 u21 21) u85 85),Z3157,Z3157⟩⟩,⟨⟨(R u75 Z551 75),Z4222,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5264,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2432 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3357⟩,⟨⟨(R Z747 u11 11),Z4405,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1654 96),Z5704,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2768,Z7068,Z2768,Z2768⟩,Z3566⟩,⟨⟨Z1019,Z4674,Z1019,Z1019⟩,⟨(R u101 Z2007 101),(R Z6104 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2998 u114 114),(R (R Z7287 u74 74) u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3826⟩⟩,⟨⟨⟨Z335,Z4066,Z335,Z335⟩,⟨(R Z1355 u89 89),Z5097,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2275 112),(R Z6528 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3208 u110 110),(R (R Z7677 u21 21) u85 85),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z617 u74 74),Z4278,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1549 96),Z5368,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2469 48),Z6873,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3417⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4450,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5813,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2796,(R (R Z7111 u21 21) u85 85),Z2796,Z2796⟩,Z3644⟩,⟨⟨(R Z1119 u21 21),Z4718,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2064 112),(R Z6206 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3037,(R (R Z7489 u21 21) u85 85),Z3037,Z3037⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1138,Z4729,Z1138,Z1138⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z6224 u74 74),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R Z3049 u115 115),(R (R Z7503 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z4094,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1360,Z5114,Z1360,Z1360⟩,⟨(R u112 (R u100 Z2286 100) 112),Z6590,(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3226,(R (R (R Z7682 u21 21) u85 85) u119 119),Z3226,Z3226⟩⟩,⟨⟨Z627,Z4299,Z627,Z627⟩,⟨(R u96 Z1560 96),Z5417,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2476 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3436⟩,⟨⟨Z830,Z4466,Z830,Z830⟩,⟨(R u100 (R u98 Z1856 98) 100),Z5837,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨(R Z2808 u51 51),(R (R Z7116 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3884,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u85 85),Z4848,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2134 u97 97),(R (R Z6356 u21 21) u85 85),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3100,Z7554,Z3100,Z3100⟩⟩,⟨⟨Z383,Z4155,Z383,Z383⟩,⟨(R u32 Z1425 32),Z5164,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2340,(R Z6698 u119 119),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7778 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z660,Z4342,Z660,Z660⟩,⟨(R u96 Z1602 96),Z5463,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,Z3465⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4539,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u101 Z1917 101),Z5934,(R u101 Z1917 101),(R u101 Z1917 101)⟩,⟨(R Z2891 u119 119),Z7160,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3737⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3995,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1221 32),Z4932,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2212 u11 11),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3133,Z7620,Z3133,Z3133⟩⟩,⟨⟨(R Z482 u9 9),Z4186,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1473,Z5236,Z1473,Z1473⟩,⟨(R u48 Z2405 48),(R Z6795 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3328⟩,⟨⟨Z697,Z4378,Z697,Z697⟩,⟨(R u96 Z1643 96),Z5601,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2743,(R Z7018 u119 119),Z2743,Z2743⟩,Z3515⟩,⟨⟨Z1001,Z4635,Z1001,Z1001⟩,⟨(R u101 (R u98 Z1957 98) 101),(R Z6036 u74 74),(R u101 (R u98 Z1957 98) 101),(R u101 (R u98 Z1957 98) 101)⟩,⟨Z2978,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z2978,Z2978⟩,Z3774⟩⟩,⟨⟨⟨Z300,Z4038,Z300,Z300⟩,⟨Z1309,Z5066,Z1309,Z1309⟩,⟨Z2236,(R (R Z6481 u21 21) u85 85),Z2236,Z2236⟩,⟨Z3179,(R (R Z7659 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4238,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1522 32),Z5284,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2437 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3384⟩,⟨⟨(R u75 Z763 75),Z4414,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5727,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2776,Z7082,Z2776,Z2776⟩,Z3595⟩,⟨⟨Z1030,Z4695,Z1030,Z1030⟩,⟨Z2021,Z6142,Z2021,Z2021⟩,⟨Z3018,(R (R Z7427 u21 21) u85 85),Z3018,Z3018⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨Z158,Z3870,Z158,Z158⟩,⟨(R Z1142 u85 85),Z4734,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2084,(R Z6232 u74 74),Z2084,Z2084⟩,⟨Z3054,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3054,Z3054⟩⟩,⟨⟨Z354,Z4122,Z354,Z354⟩,⟨(R Z1381 u11 11),Z5126,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2311,Z6642,Z2311,Z2311⟩,⟨Z3234,(R (R Z7686 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z634,Z4311,Z634,Z634⟩,⟨(R u32 Z1574 32),Z5432,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2484 112),(R Z6902 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3446⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4497,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 (R u98 Z1860 98) 100),Z5860,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2840,(R Z7123 u89 89),Z2840,Z2840⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3931,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1199 u119 119),Z4900,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2142,Z6392,Z2142,Z2142⟩,⟨Z3105,(R (R Z7569 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z403,Z4163,Z403,Z403⟩,⟨(R u32 Z1432 32),Z5185,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2350 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7793 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z668,Z4353,Z668,Z668⟩,⟨(R u96 Z1606 96),Z5502,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u100 Z2673 100),(R (R Z6977 u21 21) u85 85),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3491⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4550,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u101 (R Z1922 u97 97) 101),(R Z5964 u74 74),(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨(R u113 Z2927 113),Z7172,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3758⟩⟩,⟨⟨⟨Z276,Z4007,Z276,Z276⟩,⟨(R u96 Z1236 96),Z5005,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2223,(R (R Z6465 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3139,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3139,Z3139⟩⟩,⟨⟨(R u75 Z539 75),Z4195,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R Z1488 u21 21),Z5253,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2409 48),Z6804,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3337⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4389,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1647 96),Z5652,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2754,(R Z7038 u74 74),Z2754,Z2754⟩,Z3533⟩,⟨⟨Z1008,Z4645,Z1008,Z1008⟩,⟨(R u98 Z1969 98),(R (R Z6054 u21 21) u85 85),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2985,(R (R Z7239 u74 74) u89 89),Z2985,Z2985⟩,Z3799⟩⟩,⟨⟨⟨Z309,Z4043,Z309,Z309⟩,⟨Z1317,Z5070,Z1317,Z1317⟩,⟨(R u48 Z2249 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3184,(R (R Z7670 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z580,Z4254,Z580,Z580⟩,⟨(R u32 Z1532 32),Z5303,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2459 48),(R Z6852 u119 119),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3394⟩,⟨⟨(R u75 Z768 75),Z4419,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R Z2783 u114 114),Z7089,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3615⟩,⟨⟨Z1038,Z4709,Z1038,Z1038⟩,⟨(R u48 Z2038 48),(R Z6174 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7431 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z3876,(R (R (R Z165 u2 2) u3 3) u36 36),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R Z1146 u85 85),Z4763,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2110,Z6322,Z2110,Z2110⟩,⟨Z3077,(R Z7513 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z360,Z4131,Z360,Z360⟩,⟨(R u75 Z1396 75),Z5139,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2319 u37 37),Z6664,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3256,(R Z7712 u89 89),Z3256,Z3256⟩⟩,⟨⟨Z648,Z4319,Z648,Z648⟩,⟨(R u32 Z1578 32),Z5437,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6934 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3454⟩,⟨⟨(R Z905 u50 50),Z4519,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u101 Z1899 101),Z5868,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2861,(R Z7141 u119 119),Z2861,Z2861⟩,Z3704⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3982,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u32 Z1206 32),Z4913,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2162 u34 34),(R (R Z6404 u21 21) u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3115,(R (R (R Z7574 u21 21) u85 85) u119 119),Z3115,Z3115⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4171,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1446 96),Z5197,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2361 48),Z6741,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,Z7822,Z3320,Z3320⟩⟩,⟨⟨Z676,Z4361,Z676,Z676⟩,⟨(R u32 Z1629 32),Z5540,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2682 49),(R (R Z6981 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3498⟩,⟨⟨(R Z984 u115 115),Z4607,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R Z1945 u34 34) u37 37),Z6005,(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨Z2946,(R Z7212 u74 74),Z2946,Z2946⟩,Z3762⟩⟩,⟨⟨⟨Z288,Z4018,Z288,Z288⟩,⟨(R u96 Z1244 96),Z5056,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u75 Z2228 75),(R (R Z6470 u21 21) u85 85),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3154,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3154,Z3154⟩⟩,⟨⟨(R u75 Z545 75),Z4210,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5261,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2429 112),Z6815,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3352⟩,⟨⟨Z740,Z4398,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5686,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2762,(R Z7047 u74 74),Z2762,Z2762⟩,Z3560⟩,⟨⟨Z1016,Z4662,Z1016,Z1016⟩,⟨(R Z1998 u37 37),Z6090,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R Z2994 u114 114),(R (R Z7261 u74 74) u119 119),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3820⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4051,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1348,Z5083,Z1348,Z1348⟩,⟨(R u112 Z2269 112),(R Z6512 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3205 u110 110),(R (R (R Z7674 u21 21) u85 85) u119 119),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z591,Z4262,Z591,Z591⟩,⟨(R u96 Z1546 96),Z5309,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2466 48),Z6867,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3412⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4438,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5748,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2790,(R Z7103 u119 119),Z2790,Z2790⟩,Z3619⟩,⟨⟨Z1095,Z4714,Z1095,Z1095⟩,⟨(R u48 Z2050 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3031,Z7454,Z3031,Z3031⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u100 Z186 100),Z3880,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1167,Z4779,Z1167,Z1167⟩,⟨Z2128,Z6348,Z2128,Z2128⟩,⟨Z3087,(R Z7548 u119 119),Z3087,Z3087⟩⟩,⟨⟨Z377,Z4143,Z377,Z377⟩,⟨(R Z1408 u89 89),Z5145,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u101 Z2336 101),Z6680,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R Z3262 u119 119),(R (R Z7719 u89 89) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z653,Z4334,Z653,Z653⟩,⟨(R u32 Z1582 32),Z5441,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R Z6947 u21 21) u85 85),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,Z3460⟩,⟨⟨Z920,Z4530,Z920,Z920⟩,⟨(R u101 Z1906 101),Z5872,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2879,Z7156,Z2879,Z2879⟩,Z3715⟩⟩,⟨⟨⟨Z261,Z3989,Z261,Z261⟩,⟨(R u32 Z1215 32),Z4922,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6444,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R Z3127 u57 57),(R (R Z7584 u89 89) u119 119),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z475,Z4179,Z475,Z475⟩,⟨(R u96 Z1456 96),Z5217,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2401,(R (R Z6753 u74 74) u89 89),Z2401,Z2401⟩,⟨Z3324,(R Z7828 u119 119),Z3324,Z3324⟩⟩,⟨⟨Z680,Z4367,Z680,Z680⟩,⟨(R u32 Z1636 32),Z5582,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 (R u101 Z2713 101) 113),Z7004,(R u113 (R u101 Z2713 101) 113),(R u113 (R u101 Z2713 101) 113)⟩,Z3506⟩,⟨⟨Z989,Z4618,Z989,Z989⟩,⟨(R u101 (R u98 Z1951 98) 101),Z6020,(R u101 (R u98 Z1951 98) 101),(R u101 (R u98 Z1951 98) 101)⟩,⟨Z2965,(R (R (R Z7229 u21 21) u74 74) u85 85),Z2965,Z2965⟩,Z3767⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4031,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5061,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2232,(R (R Z6476 u21 21) u85 85),Z2232,Z2232⟩,⟨Z3158,(R (R Z7655 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R u75 Z554 75),Z4226,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5265,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2433 112),(R (R Z6824 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3372⟩,⟨⟨Z748,Z4406,Z748,Z748⟩,⟨(R u96 Z1655 96),Z5705,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2769,(R (R Z7070 u21 21) u85 85),Z2769,Z2769⟩,Z3572⟩,⟨⟨Z1024,Z4677,Z1024,Z1024⟩,⟨Z2010,Z6112,Z2010,Z2010⟩,⟨Z2999,(R (R Z7399 u21 21) u85 85),Z2999,Z2999⟩,Z3827⟩⟩,⟨⟨⟨Z336,Z4067,Z336,Z336⟩,⟨(R (R Z1356 u74 74) u89 89),Z5100,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 (R u100 Z2279 100) 112),Z6580,(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨(R Z3210 u110 110),(R (R (R Z7678 u21 21) u85 85) u119 119),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z618,Z4282,Z618,Z618⟩,⟨(R u96 Z1556 96),Z5389,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2471 48),(R Z6879 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3418⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4453,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u100 (R u98 Z1846 98) 100),Z5815,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2797,(R (R Z7112 u21 21) u85 85),Z2797,Z2797⟩,Z3645⟩,⟨⟨Z1121,Z4719,Z1121,Z1121⟩,⟨(R u112 Z2065 112),(R Z6208 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3041,Z7494,Z3041,Z3041⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31024 ok31024)
