import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s27922 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1135006073083625524) (lf 548875) (lf 548875)) (node (lf 7583703081) (lf 9371909862027747311674) (lf 7583703081) (lf 7583703081)) (node (lf 1761481) (lf 891790796242960398) (lf 1761481) (lf 1761481)) (node (lf 3260715) (lf 1108013059601662002) (lf 3260715) (lf 3260715))) (node (node (lf 95668115996815) (lf 6198790635077291409424) (lf 95668115996815) (lf 95668115996815)) (node (lf 16711622839) (lf 738665108095533064) (lf 16711622839) (lf 16711622839)) (node (lf 16980517037) (lf 108856349179924) (lf 16980517037) (lf 16980517037)) (lf 3342691)) (node (node (lf 102815008792731) (lf 7379472334386467536924) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564849) (lf 9076897037348888281096) (lf 1564849) (lf 1564849)) (node (lf 136905775308983) (lf 8560181045397803286550) (lf 136905775308983) (lf 136905775308983)) (lf 900809545336029200)) (node (node (lf 57727112241161) (lf 7379535393577343860780) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758931085) (lf 7748515293456293724172) (lf 13758931085) (lf 13758931085)) (node (lf 3285391) (lf 1098968476816916516) (lf 3285391) (lf 3285391)) (lf 1080953531370700830))) (node (node (node (lf 40134926016521) (lf 918836583665786938) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482805) (lf 127550328414228) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 8560235084195285319694) (lf 14698569883) (lf 14698569883)) (node (lf 3408193) (lf 9076897070334237114436) (lf 3408193) (lf 3408193))) (node (node (lf 10403111059) (lf 7527055287578597376016) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 9002686722688942260232) (lf 1548349) (lf 1548349)) (node (lf 140203907735759) (lf 1044950569250865172) (lf 140203907735759) (lf 140203907735759)) (lf 3178869)) (node (node (lf 85837127663781805736280076) (lf 7895981175048344272936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561924391109) (lf 738667307118788620) (lf 116561924391109) (lf 116561924391109)) (node (lf 16712130745) (lf 7748371185964799000602) (lf 16712130745) (lf 16712130745)) (lf 783715955561054232)) (node (node (lf 7181033517) (lf 8043744281021662281772) (lf 7181033517) (lf 7181033517)) (node (lf 7583965257) (lf 9076870017950147264524) (lf 7583965257) (lf 7583965257)) (node (lf 3293455) (lf 9076843009546522525732) (lf 3293455) (lf 3293455)) (lf 981877088682983464))) (node (node (node (lf 1155085) (lf 1135017068199903304) (lf 1155085) (lf 1155085)) (node (lf 134153036538020) (lf 945863682545041476) (lf 134153036538020) (lf 134153036538020)) (node (lf 6376087583) (lf 945838390622994452) (lf 6376087583) (lf 6376087583)) (node (lf 3424585) (lf 9003083092232709718120) (lf 3424585) (lf 3424585))) (node (node (lf 1252047977422454807) (lf 6641602569237720039448) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685058205) (lf 8781388844198808289288) (lf 12685058205) (lf 12685058205)) (node (lf 132507124957360) (lf 9076491721079005593622) (lf 132507124957360) (lf 132507124957360)) (lf 3375485)) (node (node (lf 105014032031887) (lf 7527172394363048755240) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259987013) (lf 6051225687487578062860) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654890143930) (lf 1071941381091901466) (lf 139654890143930) (lf 139654890143930)) (lf 774708756574732316)) (node (node (lf 4094009381) (lf 9297996781644673400884) (lf 4094009381) (lf 4094009381)) (node (lf 46734814781461) (lf 675618012786769934) (lf 46734814781461) (lf 46734814781461)) (node (lf 3473689) (lf 1107993268392067110) (lf 3473689) (lf 3473689)) (lf 1080958479508570156))) (node (node (node (lf 918828891648401540) (lf 981902377450422358) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135252279746710) (lf 7748263089678137262088) (lf 135252279746710) (lf 135252279746710)) (node (lf 66528037642281) (lf 882795691481792532) (lf 66528037642281) (lf 66528037642281)) (lf 3391835)) (node (node (lf 10330428900450345582600) (lf 7379517368183718068248) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8523341855) (lf 1107960283043086344) (lf 8523341855) (lf 8523341855)) (node (lf 139104933028053) (lf 1098960780235423766) (lf 139104933028053) (lf 139104933028053)) (lf 117658683621443)) (node (node (lf 99517413531813) (lf 9372062974519473537064) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012041) (lf 9076536751577721241612) (lf 15638012041) (lf 15638012041)) (node (lf 14093889002892771967038) (lf 9076843004048964386842) (lf 14093889002892771967038) (lf 14093889002892771967038)) (lf 1144003926019784732)) (node (node (lf 61026049777679) (lf 7822320307239519846454) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426781003799) (lf 738668407570071566) (lf 65426781003799) (lf 65426781003799)) (node (lf 3178789) (lf 945863679390810162) (lf 3178789) (lf 3178789)) (lf 981880382318731310)))) (node (node (node (node (lf 1335443) (lf 918834390481076278) (lf 1335443) (lf 1335443)) (node (lf 11879702673) (lf 8043735291414593568844) (lf 11879702673) (lf 11879702673)) (node (lf 2040021) (lf 1098956382189010958) (lf 2040021) (lf 2040021)) (node (lf 3195187) (lf 7748524331441874059332) (lf 3195187) (lf 3195187))) (node (node (lf 1187857) (lf 6715299469142098378768) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 891787497707831304) (lf 12416524441) (lf 12416524441)) (node (lf 16913399980) (lf 134148203626516) (lf 16913399980) (lf 16913399980)) (lf 3342697)) (node (node (lf 120409073885339) (lf 9371720694350722990108) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466222612656) (lf 6051171644292049518604) (lf 104466222612656) (lf 104466222612656)) (node (lf 1117028513516011702) (lf 8560235088593331830806) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 927831143100301328)) (node (node (lf 97318121808009) (lf 7822320301741961707564) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929432590) (lf 9076680866765797359628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 3350935) (lf 9002893903664964468772) (lf 3350935) (lf 3350935)) (lf 1134993975838007326))) (node (node (node (lf 110512261177481) (lf 963872585778118714) (lf 110512261177481) (lf 110512261177481)) (node (lf 29140480991253) (lf 84664945745946) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869901) (lf 8781695092272004923406) (lf 6241869901) (lf 6241869901)) (node (lf 3522881) (lf 9076743949046417866822) (lf 3522881) (lf 3522881))) (node (node (lf 29139004497941) (lf 7822320286348798918672) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107771) (lf 693629112761401352) (lf 8389107771) (lf 8389107771)) (node (lf 139654084813006) (lf 1071984262045827092) (lf 139654084813006) (lf 139654084813006)) (lf 3211639)) (node (node (lf 103364630364300) (lf 7379508369780556333096) (lf 103364630364300) (lf 103364630364300)) (node (lf 116561924366468) (lf 1044912086343385100) (lf 116561924366468) (lf 116561924366468)) (node (lf 1121531563521933496) (lf 9076536759274302636058) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 837759151089598488)) (node (node (lf 3959808011) (lf 7527082325669036064814) (lf 3959808011) (lf 3959808011)) (node (lf 50033618231379) (lf 78067875872782) (lf 50033618231379) (lf 50033618231379)) (node (lf 3457297) (lf 107756703334438) (lf 3457297) (lf 3457297)) (lf 1144006675268616232))) (node (node (node (lf 42334217805837) (lf 1144026466477916236) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 945864778902454305) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523604047) (lf 738675003700232212) (lf 8523604047) (lf 8523604047)) (lf 3457359)) (node (node (lf 118209782210711) (lf 7895981166252251250712) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 891787497707978760) (lf 16980091037) (lf 16980091037)) (node (lf 2023667) (lf 7305649325995941199894) (lf 2023667) (lf 2023667)) (lf 3506557)) (node (node (lf 104464276177038) (lf 9371846801737359360040) (lf 104464276177038) (lf 104464276177038)) (node (lf 57729796874249) (lf 7305604284502109274124) (lf 57729796874249) (lf 57729796874249)) (node (lf 2072701) (lf 7748515301152875118618) (lf 2072701) (lf 2072701)) (lf 810737553593761820)) (node (node (lf 11879686285) (lf 7896125296833490157620) (lf 11879686285) (lf 11879686285)) (node (lf 12544200348022960848916) (lf 8781325797102559870990) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3277083) (lf 1098987168514752550) (lf 3277083) (lf 3277083)) (lf 810743601377476654))) (node (node (node (lf 43432789811215) (lf 1135024764781297750) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655849) (lf 9076428662987640897544) (lf 3825655849) (lf 3825655849)) (node (lf 1621361844068098088) (lf 1071946878649925652) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3375457)) (node (node (lf 101165338640520) (lf 8043600154838469885976) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325179) (lf 8781532959386884407304) (lf 17114325179) (lf 17114325179)) (node (lf 1135043461982863572) (lf 945838390623223830) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 734172510832263184)) (node (node (lf 810742502000967812) (lf 6862999537914772619308) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1687756) (lf 945832893064986636) (lf 1687756) (lf 1687756)) (node (lf 17114718399) (lf 882795691481808932) (lf 17114718399) (lf 17114718399)) (lf 783715955963707422)) (node (node (lf 130854635831471) (lf 9371864823832450269238) (lf 130854635831471) (lf 130854635831471)) (node (lf 12618104422856248573974) (lf 8560027918612425900046) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326245) (lf 1107993268392067122) (lf 3326245) (lf 3326245)) (lf 1144009973803499566)))) (node (node (node (node (lf 13221568645) (lf 963870386754863158) (lf 13221568645) (lf 13221568645)) (node (lf 16174686381) (lf 1044909887320236040) (lf 16174686381) (lf 16174686381)) (node (lf 2039961) (lf 8560172033800502018062) (lf 2039961) (lf 2039961)) (node (lf 3326259) (lf 9076689904751377694788) (lf 3326259) (lf 3326259))) (node (node (lf 82209907429036952849055752) (lf 6641584550441164013584) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 1107960283042840584) (lf 1531963) (lf 1531963)) (node (lf 69826572574799) (lf 1044942872669356052) (lf 69826572574799) (lf 69826572574799)) (lf 3309935)) (node (node (lf 981886983952629915) (lf 8043735265026314502172) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1613893) (lf 7305550241306580729868) (lf 1613893) (lf 1613893)) (node (lf 66528440393833) (lf 9076843001849941131286) (lf 66528440393833) (lf 66528440393833)) (lf 981863889644314640)) (node (node (lf 128104984289417) (lf 7822338316140471222316) (lf 128104984289417) (lf 128104984289417)) (node (lf 131405532684431) (lf 9002902897670079692812) (lf 131405532684431) (lf 131405532684431)) (node (lf 3547567) (lf 8781541981979301953572) (lf 3547567) (lf 3547567)) (lf 810740302842593320))) (node (node (node (lf 900812294652502148) (lf 1135009371618508858) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64324987297813) (lf 90163309215777) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369941) (lf 9076870019049658892302) (lf 8389369941) (lf 8389369941)) (node (lf 3293509) (lf 9076870049835984470086) (lf 3293509) (lf 3293509))) (node (node (lf 1243039678521868309) (lf 6346436649659320827928) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094009373) (lf 8559982879317617229832) (lf 4094009373) (lf 4094009373)) (node (lf 1974385) (lf 1108016358136594452) (lf 1974385) (lf 1974385)) (lf 3408249)) (node (node (lf 34636696870927) (lf 8043591156435308150824) (lf 34636696870927) (lf 34636696870927)) (node (lf 1468220762355195970) (lf 5682272791614206427148) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16980533467) (lf 945840589646381082) (lf 16980533467) (lf 16980533467)) (lf 963859940656201752)) (node (node (lf 1342104577880981514) (lf 9371846805035894243374) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1089990970954121427) (lf 945833992576466958) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 3293461) (lf 130849266090022) (lf 3293461) (lf 3293461)) (lf 819749701120606252))) (node (node (node (lf 9887797121271134789642) (lf 1144027565989544014) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 65424633258007) (lf 1108000965712068690) (lf 65424633258007) (lf 65424633258007)) (node (lf 663585) (lf 891797393312530452) (lf 663585) (lf 663585)) (lf 3293523)) (node (node (lf 963870386419859607) (lf 6715425574329711493144) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341807) (lf 1098953083654029320) (lf 4228341807) (lf 4228341807)) (node (lf 68727597867093) (lf 9002749780780306956310) (lf 68727597867093) (lf 68727597867093)) (lf 3408255)) (node (node (lf 270353) (lf 8043699242826365239336) (lf 270353) (lf 270353)) (node (lf 128106595147973) (lf 9076491715581447454732) (lf 128106595147973) (lf 128106595147973)) (node (lf 1711438235534327868) (lf 9076680874462378754074) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 918823944650850332)) (node (node (lf 846773498580074636) (lf 8043744285419708792884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443416787) (lf 693632411296284686) (lf 16443416787) (lf 16443416787)) (node (lf 3473693) (lf 1098993765584617510) (lf 3473693) (lf 3473693)) (lf 900815587818102830))) (node (node (node (lf 43433863667727) (lf 1144034163059310682) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 7231763262812585050120) (lf 3825639449) (lf 3825639449)) (node (lf 132506789159081) (lf 107756703236116) (lf 132506789159081) (lf 132506789159081)) (lf 3490145)) (node (node (lf 50031738724379) (lf 7527172385566955733016) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 9076689871766028861448) (lf 12819226783) (lf 12819226783)) (node (lf 2023543) (lf 1107967979624480790) (lf 2023543) (lf 2023543)) (lf 756694357259911184)) (node (node (lf 161631833538599) (lf 7896017206044386557996) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535388872717) (lf 882782497342373900) (lf 44535388872717) (lf 44535388872717)) (node (lf 1056889) (lf 1071946878649942052) (lf 1056889) (lf 1056889)) (lf 918821190502998046)) (node (node (lf 1450033) (lf 9371909859828724056118) (lf 1450033) (lf 1450033)) (node (lf 16577650887) (lf 882783596853903374) (lf 16577650887) (lf 16577650887)) (node (lf 3260711) (lf 1098987168514752562) (lf 3260711) (lf 3260711)) (lf 918833290969448500)))) (node (node (node (node (lf 882795696314450053) (lf 1116992771199623222) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 32439284441139) (lf 1071934784021995534) (lf 32439284441139) (lf 32439284441139)) (node (lf 12765570287955625000986) (lf 7748524301755060109326) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3424567) (lf 9076743947946906239044) (lf 3424567) (lf 3424567))) (node (node (lf 79724123619464) (lf 9371702673355143708688) (lf 79724123619464) (lf 79724123619464)) (node (lf 11584834534455804051482) (lf 7231799291609604079624) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 69826438094895) (lf 945864778902454292) (lf 69826438094895) (lf 69826438094895)) (lf 3457393)) (node (node (lf 15944730714125) (lf 7896107270340352737310) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459212463588810818) (lf 9002650696090946486284) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 13872528070710125199416) (lf 738675003834531866) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 702645109250031640)) (node (node (lf 1044931881915941000) (lf 7896161321232462676012) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7583965263) (lf 9002956940865608237068) (lf 7583965263) (lf 7583965263)) (node (lf 3244301) (lf 9002956954059747770404) (lf 3244301) (lf 3244301)) (lf 918826693899681832))) (node (node (node (lf 106507) (lf 954873083104755784) (lf 106507) (lf 106507)) (node (lf 103366442524836) (lf 127550328455201) (lf 103366442524836) (lf 103366442524836)) (node (lf 8389369885) (lf 82465922400276) (lf 8389369885) (lf 8389369885)) (node (lf 3227975) (lf 9076843034835289964626) (lf 3227975) (lf 3227975))) (node (node (lf 30238650343447) (lf 7527028270378879615000) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 738665109035188232) (lf 12685107373) (lf 12685107373)) (node (lf 13577380161131920359472) (lf 693636809342795798) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506553)) (node (node (lf 86441664369572614550798350) (lf 7527091329569755938856) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14362935495) (lf 7231799293808627335180) (lf 14362935495) (lf 14362935495)) (node (lf 17114751163) (lf 882790193923768346) (lf 17114751163) (lf 17114751163)) (lf 1134996726496591896)) (node (node (lf 1342130966965370890) (lf 7822239241346715402292) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 1744981) (lf 1107963581577723918) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 945863679390810150) (lf 3326231) (lf 3326231)) (lf 918828887084392492))) (node (node (node (lf 112710479093893) (lf 1117009266760155220) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669463) (lf 6051162634893771505672) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990819) (lf 1098962979258581012) (lf 1990819) (lf 1990819)) (lf 3359063)) (node (node (lf 31337759301653) (lf 7822230218754297856024) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 945830694041829384) (lf 4228309023) (lf 4228309023)) (node (lf 1675407239156768852) (lf 891795194289373206) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3539327)) (node (node (lf 1315079681447624741) (lf 9371900844932887904296) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128106595147913) (lf 7305649320498383061004) (lf 128106595147913) (lf 128106595147913)) (node (lf 2072765) (lf 8560235090792355086362) (lf 2072765) (lf 2072765)) (lf 963856087936163868)) (node (node (lf 3154436111) (lf 7527109351664846848054) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 8781343811501069385742) (lf 1761367) (lf 1761367)) (node (lf 3440927) (lf 1099009158747635750) (lf 3440927) (lf 3440927)) (lf 954858789453594670))) (node (node (node (lf 96217938927759) (lf 1144046257687216240) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639513) (lf 8781289765007005958152) (lf 8120639513) (lf 8120639513)) (node (lf 131957033337000) (lf 130849265991700) (lf 131957033337000) (lf 131957033337000)) (lf 3195235)) (node (node (lf 50031738707979) (lf 9371846792941266337816) (lf 50031738707979) (lf 50031738707979)) (node (lf 1056831) (lf 8781695088973470040072) (lf 1056831) (lf 1056831)) (node (lf 69826975031351) (lf 8781532967083465801750) (lf 69826975031351) (lf 69826975031351)) (lf 783705504496336912)) (node (node (lf 22542605918217) (lf 7527091331768779194412) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493409292) (lf 1071933684510507020) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 3195139) (lf 891802890870865956) (lf 3195139) (lf 3195139)) (lf 963859941058854942)) (node (node (lf 3288703017) (lf 7896125300132025040954) (lf 3288703017) (lf 3288703017)) (node (lf 135804116164759) (lf 1071934784022036494) (lf 135804116164759) (lf 135804116164759)) (node (lf 3424553) (lf 1098993765584617522) (lf 3424553) (lf 3424553)) (lf 963869287243235380))))) (node (node (node (node (node (lf 17314627594) (lf 1144013272338382900) (lf 17314627594) (lf 17314627594)) (node (lf 7583703057) (lf 9371927876426256826426) (lf 7583703057) (lf 7583703057)) (node (lf 2040023) (lf 945833992576712718) (lf 2040023) (lf 2040023)) (node (lf 3309867) (lf 1099009158747635762) (lf 3309867) (lf 3309867))) (node (node (lf 113260302041231) (lf 6346364587667236257808) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416622761) (lf 74769340989448) (lf 12416622761) (lf 12416622761)) (node (lf 16174915757) (lf 115454224252948) (lf 16174915757) (lf 16174915757)) (lf 3178857)) (node (node (lf 120407194837147) (lf 7527046286976412385308) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548473) (lf 639588114242846732) (lf 1548473) (lf 1548473)) (node (lf 140204310192311) (lf 8781541974282720559126) (lf 140204310192311) (lf 140204310192311)) (lf 900799095143686160)) (node (node (lf 57727112224777) (lf 7527109346167288709164) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 8560172032700990390284) (lf 1695823) (lf 1695823)) (node (lf 3293443) (lf 1107975676205875236) (lf 3293443) (lf 3293443)) (lf 1116982328389730334))) (node (node (node (lf 40134926082057) (lf 927843788759089210) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638579237) (lf 134148203487252) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569883) (lf 8781596013080202592270) (lf 14698569883) (lf 14698569883)) (node (lf 3440961) (lf 8560235114981610897478) (lf 3440961) (lf 3440961))) (node (node (lf 14161207443) (lf 6715425569931664982032) (lf 14161207443) (lf 14161207443)) (node (lf 4094124085) (lf 9076473698983914684424) (lf 4094124085) (lf 4094124085)) (node (lf 140203907735727) (lf 1071972167417741332) (lf 140203907735727) (lf 140203907735727)) (lf 3277173)) (node (node (lf 85837127663781805736230924) (lf 9371720700947792756776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 954875284611965060) (lf 76968364245004) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16712114409) (lf 8560027925209495666714) (lf 16712114409) (lf 16712114409)) (lf 810737553325326360)) (node (node (lf 3959791627) (lf 9371909854331165917228) (lf 3959791627) (lf 3959791627)) (node (lf 5436416017) (lf 675618010907705358) (lf 5436416017) (lf 5436416017)) (node (lf 3326223) (lf 9003083054849314373668) (lf 3326223) (lf 3326223)) (lf 1080956280485314600))) (node (node (node (lf 24740957921293) (lf 1144024267454660680) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 1098986069003108385) (lf 1499191) (lf 1499191)) (node (lf 6376054863) (lf 1071939182068416532) (lf 6376054863) (lf 6376054863)) (node (lf 3457353) (lf 9076870068527682142312) (lf 3457353) (lf 3457353))) (node (node (lf 1252047979033067543) (lf 6715389545532692463640) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091061) (lf 9002749773083725561864) (lf 16980091061) (lf 16980091061)) (node (lf 16577896691) (lf 738672804811276310) (lf 16577896691) (lf 16577896691)) (lf 3391869)) (node (node (lf 87421510402190) (lf 7822320299542938452008) (lf 87421510402190) (lf 87421510402190)) (node (lf 40136939708425) (lf 693631310979350540) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654889947322) (lf 1098962979258777626) (lf 139654889947322) (lf 139654889947322)) (lf 774704902311346204)) (node (node (lf 3020201997) (lf 9371783757939645825076) (lf 3020201997) (lf 3020201997)) (node (lf 64327135158293) (lf 7231799294908138962958) (lf 64327135158293) (lf 64327135158293)) (node (lf 3490073) (lf 945864778902454310) (lf 3490073) (lf 3490073)) (lf 1116987276527599660))) (node (node (node (lf 918828892453707908) (lf 981902372551442499) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135252682399894) (lf 8559919828922833928200) (lf 135252682399894) (lf 135252682399894)) (node (lf 62129453998121) (lf 891802890870751252) (lf 62129453998121) (lf 62129453998121)) (lf 3440987)) (node (node (lf 10268893321) (lf 7527091320773662916632) (lf 10268893321) (lf 10268893321)) (node (lf 12819325111) (lf 7305793433487435923464) (lf 12819325111) (lf 12819325111)) (node (lf 139104933028021) (lf 1107967979624382486) (lf 139104933028021) (lf 139104933028021)) (lf 139648916504643)) (node (node (lf 810742502202319010) (lf 7379481350381815316524) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1044945627757707400) (lf 76969169698828) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 115457138711701987074490430) (lf 9076870025646728658970) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1144000075715338268)) (node (node (lf 131403519221903) (lf 7896107283534492270646) (lf 131403519221903) (lf 131403519221903)) (node (lf 65426780905495) (lf 7231862345302922264590) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195173) (lf 1044942872669356082) (lf 3195173) (lf 3195173)) (lf 1080959579020197934)))) (node (node (node (node (lf 10872832132) (lf 927841589735833654) (lf 10872832132) (lf 10872832132)) (node (lf 16174686383) (lf 9298113888429124780108) (lf 16174686383) (lf 16174686383)) (node (lf 1745049) (lf 1107963581577969678) (lf 1745049) (lf 1745049)) (node (lf 3227955) (lf 8560181070686570725444) (lf 3227955) (lf 3227955))) (node (node (lf 9346855575561) (lf 7379382255796850196496) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622825) (lf 1044909887320129544) (lf 16711622825) (lf 16711622825)) (node (lf 16107798700) (lf 135247849472020) (lf 16107798700) (lf 16107798700)) (lf 3211631)) (node (node (lf 120409073901723) (lf 7822338307344378200092) (lf 120409073901723) (lf 120409073901723)) (node (lf 565315) (lf 639588115450806284) (lf 565315) (lf 565315)) (node (lf 1144050661371592886) (lf 8781596017478249103382) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 954852740864573456)) (node (node (lf 101716168319113) (lf 7896107278036934131756) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714439) (lf 7748524300655548481548) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 9076680879959936892964) (lf 3449251) (lf 3449251)) (lf 1144003926154002462))) (node (node (node (lf 756688309946753156) (lf 963872580610580538) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 64324987412517) (lf 84671052693530) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369947) (lf 9003056021156922195982) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 9003056051943247773766) (lf 3547567) (lf 3547567))) (node (node (lf 46731190542357) (lf 7896107262643771342864) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074925) (lf 7231817306008113594376) (lf 4094074925) (lf 4094074925)) (node (lf 139654084812974) (lf 1099005860212703252) (lf 139654084812974) (lf 139654084812974)) (lf 3252619)) (node (node (lf 12617752716) (lf 7527082322370501181480) (lf 12617752716) (lf 12617752716)) (node (lf 1630279) (lf 1071933684510261260) (lf 1630279) (lf 1630279)) (node (lf 17114833139) (lf 84665751093274) (lf 17114833139) (lf 17114833139)) (lf 900809545872900120)) (node (node (lf 7181131823) (lf 7822230230848925761582) (lf 7181131823) (lf 7181131823)) (node (lf 1522263958689046594) (lf 78068681179150) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 3490065) (lf 108856349179942) (lf 3490065) (lf 3490065)) (lf 783720904101576748))) (node (node (node (lf 9887652997286160605194) (lf 963883580894396494) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 34638307680295) (lf 945864782056669254) (lf 34638307680295) (lf 34638307680295)) (node (lf 6375989279) (lf 84664945688596) (lf 6375989279) (lf 6375989279)) (lf 3162451)) (node (node (lf 819742003801809042) (lf 6715398552731947221016) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9298010295745849426076) (lf 945830694041731080) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16577880275) (lf 7748371183765775745046) (lf 16577880275) (lf 16577880275)) (lf 3539325)) (node (node (lf 270367) (lf 7600977385056530694184) (lf 270367) (lf 270367)) (node (lf 12101532530700077023300) (lf 7748326142271943819276) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1711438235534524508) (lf 8560172040397571784730) (lf 1711438235534524508) (lf 1711438235534524508)) (lf 810733699330375708)) (node (node (lf 12684992677) (lf 9371864822732938641460) (lf 12684992677) (lf 12684992677)) (node (lf 12544308438262509879316) (lf 9076473702282449567758) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3293467) (lf 1107994367903711270) (lf 3293467) (lf 3293467)) (lf 819750800632234030))) (node (node (node (lf 43433863553039) (lf 1144031964036055126) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655833) (lf 5682236760618164142088) (lf 3825655833) (lf 3825655833)) (node (lf 1621357445551554600) (lf 1098968476816801812) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3408225)) (node (node (lf 1269787) (lf 9371765728147973521432) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 9076680864566774104072) (lf 12819292335) (lf 12819292335)) (node (lf 1135043461982863540) (lf 1044917583901769750) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 702640711203520528)) (node (node (lf 30239724216359) (lf 7379508371979579588652) (lf 30239724216359) (lf 30239724216359)) (node (lf 1786060) (lf 1071933684510408716) (lf 1786060) (lf 1786060)) (node (lf 140204243271870) (lf 891802890870767652) (lf 140204243271870) (lf 140204243271870)) (lf 810737553727979550)) (node (node (lf 130853696299150) (lf 9371900852629469298742) (lf 130853696299150) (lf 130853696299150)) (node (lf 14430134471) (lf 8781388847497343172622) (lf 14430134471) (lf 14430134471)) (node (lf 3162407) (lf 945864778902454322) (lf 3162407) (lf 3162407)) (lf 819754099167117364)))) (node (node (node (node (lf 11074117765) (lf 981884785264377910) (lf 11074117765) (lf 11074117765)) (node (lf 11879653521) (lf 693632416597884942) (lf 11879653521) (lf 11879653521)) (node (lf 1117010369560772760) (lf 8781532962685419290638) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3391797) (lf 8560235113882099269700) (lf 3391797) (lf 3391797))) (node (node (lf 79724190736521) (lf 7379454313390888255504) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124083) (lf 6051207670890045292552) (lf 4094124083) (lf 4094124083)) (node (lf 69826572574767) (lf 1071964470836232212) (lf 69826572574767) (lf 69826572574767)) (lf 3342703)) (node (node (lf 981886983818403986) (lf 9298113862040845713436) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 46734412161093) (lf 7748272099076415275020) (lf 46734412161093) (lf 46734412161093)) (node (lf 13872528070710259515496) (lf 9003083047152732979222) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1116982327450206224)) (node (node (lf 128105521160329) (lf 7896125292435443646508) (lf 128105521160329) (lf 128105521160329)) (node (lf 130855776862350) (lf 9076689873965052117004) (lf 130855776862350) (lf 130855776862350)) (node (lf 3211529) (lf 9002902910864219226148) (lf 3211529) (lf 3211529)) (lf 819747502097350696))) (node (node (node (lf 900812294652559497) (lf 1144016570873266234) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93089501971846011145191444) (lf 90168610930724) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241820701) (lf 9076897040647423164430) (lf 6241820701) (lf 6241820701)) (node (lf 3342661) (lf 9076897071433748742214) (lf 3342661) (lf 3342661))) (node (node (lf 1243039680132481045) (lf 6641584554839210524696) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107757) (lf 8781343808202534502408) (lf 8389107757) (lf 8389107757)) (node (lf 62129856913489) (lf 1108019656671526932) (lf 62129856913489) (lf 62129856913489)) (lf 3424633)) (node (node (lf 52228882915343) (lf 9371756729744811786280) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762757849154) (lf 6051207673089068548108) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16980533435) (lf 1071941381091803162) (lf 16980533435) (lf 16980533435)) (lf 981874339165716504)) (node (node (lf 1342130966965370924) (lf 6863008549512073887796) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1089988771796639890) (lf 1044913185855012878) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 3326229) (lf 134148203626534) (lf 3326229) (lf 3326229)) (lf 837764099630121004))) (node (node (node (lf 95118293082253) (lf 963886879429279828) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633159703) (lf 1108019656671526945) (lf 65424633159703) (lf 65424633159703)) (node (lf 12987084340327048937504) (lf 945840589646282772) (lf 12987084340327048937504) (lf 12987084340327048937504)) (lf 3342675)) (node (node (lf 963870386419851410) (lf 6862999526919656341528) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341791) (lf 1107960283042988040) (lf 4228341791) (lf 4228341791)) (node (lf 68727597867061) (lf 9076536757075279380502) (lf 68727597867061) (lf 68727597867061)) (lf 3441023)) (node (node (lf 1351843) (lf 9371864816135868874792) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 738667307253137420) (lf 110514274869385) (lf 110514274869385)) (node (lf 14020102025498824769596) (lf 7748524308352129875994) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 918820090991370268)) (node (node (lf 1433647) (lf 9371909858729212428340) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 7231817309306648477710) (lf 134704470319301) (lf 134704470319301)) (node (lf 3490077) (lf 1108000964973576230) (lf 3490077) (lf 3490077)) (lf 918829992434565166))) (node (node (node (lf 9961448981879765196810) (lf 1144034160575987779) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8120639541) (lf 7305550239107557474312) (lf 8120639541) (lf 8120639541)) (node (lf 136904835670185) (lf 108856349081620) (lf 136904835670185) (lf 136904835670185)) (lf 3514795)) (node (node (lf 32437673615371) (lf 7822320290746845429784) (lf 32437673615371) (lf 32437673615371)) (node (lf 17114325167) (lf 8560235080896750436360) (lf 17114325167) (lf 17114325167)) (node (lf 69827109511255) (lf 7305793441184017317910) (lf 69827109511255) (lf 69827109511255)) (lf 774708755769425936)) (node (node (lf 1384489) (lf 9297969755648862617644) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 891789696731332620) (lf 51132458639373) (lf 51132458639373)) (node (lf 1056881) (lf 1098968476816818212) (lf 1056881) (lf 1056881)) (lf 927831144039825438)) (node (node (lf 3288719405) (lf 9371927874227233570870) (lf 3288719405) (lf 3288719405)) (node (lf 14430036119) (lf 891790796242862094) (lf 14430036119) (lf 14430036119)) (node (lf 3309863) (lf 1107994367903711282) (lf 3309863) (lf 3309863)) (lf 927840490224205876)))) (node (node (node (node (lf 1122313) (lf 1135007172595253302) (lf 1122313) (lf 1122313)) (node (lf 168228903354419) (lf 1071934785297694734) (lf 168228903354419) (lf 168228903354419)) (node (lf 1558297154291458074) (lf 8781541969884674048014) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3391803) (lf 8781695121958818873412) (lf 3391803) (lf 3391803))) (node (node (lf 96766755192972) (lf 6715389541134645952528) (lf 96766755192972) (lf 96766755192972)) (node (lf 12685107355) (lf 7305586267904576503816) (lf 12685107355) (lf 12685107355)) (node (lf 13503521126143666798638) (lf 1071965570347876372) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3482023)) (node (node (lf 85835946946058649289785356) (lf 6715389554328785485864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459212463857246274) (lf 9076437672385918910476) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 136905775554793) (lf 738675004639838234) (lf 136905775554793) (lf 136905775554793)) (lf 734173610880778264)) (node (node (lf 1044936279962452104) (lf 8043735273822407524396) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436448841) (lf 9076743917160580661260) (lf 5436448841) (lf 5436448841)) (node (lf 3293453) (lf 9076743930354720194596) (lf 3293453) (lf 3293453)) (lf 927833893154439208))) (node (node (node (lf 1812062219) (lf 963880282359513160) (lf 1812062219) (lf 1812062219)) (node (lf 1098981675520925860) (lf 130849265991713) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6376087639) (lf 82466727706644) (lf 6376087639) (lf 6376087639)) (node (lf 3260743) (lf 9003083080138081812562) (lf 3260743) (lf 3260743))) (node (node (lf 47830836387863) (lf 7822176175558769311768) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 7231862342004387381256) (lf 12685107357) (lf 12685107357)) (node (lf 16175194345) (lf 7231817313704694988822) (lf 16175194345) (lf 16175194345)) (lf 3539321)) (node (node (lf 86441664369572614550765582) (lf 7822239234749645635624) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14362984647) (lf 7305586270103599759372) (lf 14362984647) (lf 14362984647)) (node (lf 17114554555) (lf 891797393312727066) (lf 17114554555) (lf 17114554555)) (lf 1144003925751349272)) (node (node (lf 1417261) (lf 9371765743541136310324) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 5682272792713718054926) (lf 51132995625029) (lf 51132995625029)) (node (lf 3375385) (lf 1044942872669356070) (lf 3375385) (lf 3375385)) (lf 927836092177694764))) (node (node (node (lf 112711552966797) (lf 1117009263874179139) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322647) (lf 630578717172793352) (lf 135802505322647) (lf 135802505322647)) (node (lf 1982626) (lf 1107970178647539732) (lf 1982626) (lf 1982626)) (lf 3424599)) (node (node (lf 10330320810210796666888) (lf 7896017195049270280216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8523341879) (lf 1044909887320375304) (lf 8523341879) (lf 8523341879)) (node (lf 1675405039931916340) (lf 945838390623125526) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 89620801413150)) (node (node (lf 160531650773029) (lf 8043744278822639026216) (lf 160531650773029) (lf 160531650773029)) (node (lf 15638012101) (lf 7748371178268217606156) (lf 15638012101) (lf 15638012101)) (node (lf 2089087) (lf 8781596019677272358938) (lf 2089087) (lf 2089087)) (lf 1116982328255512604)) (node (node (lf 7449468967) (lf 7822257256844736544822) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470535) (lf 9002704740385986658318) (lf 52232641470535) (lf 52232641470535)) (node (lf 3473695) (lf 1108016358136594470) (lf 3473695) (lf 3473695)) (lf 954858784151855150))) (node (node (node (lf 113810124972175) (lf 1135043456478969976) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639157) (lf 9002650693891923230728) (lf 12416639157) (lf 12416639157)) (node (lf 136355079848104) (lf 134148203528212) (lf 136355079848104) (lf 136355079848104)) (lf 3228003)) (node (node (lf 10404368998033204142090) (lf 9371864807339775852568) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 96718788214909369626001440) (lf 9003056017858387312648) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1684412239320891446) (lf 9002893895968383074326) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 810737552788455440)) (node (node (lf 57727112241189) (lf 7822239236948668891180) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679557) (lf 1098955282677383180) (lf 1679557) (lf 1679557)) (node (lf 3219847) (lf 945846087204618276) (lf 3219847) (lf 3219847)) (lf 963857187447791646)) (node (node (lf 3288702993) (lf 9371864826031473524794) (lf 3288702993) (lf 3288702993)) (node (lf 135804116066455) (lf 1098956382188912654) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522857) (lf 1108000964973576242) (lf 3522857) (lf 3522857)) (lf 981883685752750132))))) (node (node (node (node (node (lf 1204357) (lf 837769597188259894) (lf 1204357) (lf 1204357)) (node (lf 11879702701) (lf 7896161336625625464904) (lf 11879702701) (lf 11879702701)) (node (lf 1761433) (lf 1044913185855258638) (lf 1761433) (lf 1761433)) (node (lf 3326251) (lf 1108016358136594482) (lf 3326251) (lf 3326251))) (node (node (lf 113261375783055) (lf 6420151563962208682000) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416622745) (lf 74770146295816) (lf 12416622745) (lf 12416622745)) (node (lf 16980222125) (lf 127550328553492) (lf 16980222125) (lf 16980222125)) (lf 3211625)) (node (node (lf 102814874558611) (lf 7822194192156302082076) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548465) (lf 5534662810227242549260) (lf 1548465) (lf 1548465)) (node (lf 1144050661371822294) (lf 9002902903167637831702) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 918823943845543952)) (node (node (lf 89464347826477860678582280) (lf 7896044227642150830124) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197523471) (lf 8781532961585907662860) (lf 61028197523471) (lf 61028197523471)) (node (lf 3318163) (lf 7748515306650433257508) (lf 3318163) (lf 3318163)) (lf 1116979577060089886))) (node (node (node (lf 1188989886728896521) (lf 954865386523361338) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 33538661834789) (lf 135247849332756) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794203) (lf 9002956941965119864846) (lf 1794203) (lf 1794203)) (node (lf 3473729) (lf 8781596043866528170054) (lf 3473729) (lf 3473729))) (node (node (lf 14161240211) (lf 7379508356586416799760) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 6051225685288554807304) (lf 4094124077) (lf 4094124077)) (node (lf 132507191861423) (lf 1098993765584617492) (lf 132507191861423) (lf 132507191861423)) (lf 3309941)) (node (node (lf 10537353356) (lf 7527055300772736909352) (lf 10537353356) (lf 10537353356)) (node (lf 112163609419908) (lf 76969169551372) (lf 112163609419908) (lf 112163609419908)) (node (lf 16712114361) (lf 8781388854094412939290) (lf 16712114361) (lf 16712114361)) (lf 810731500307120152)) (node (node (lf 7181131821) (lf 9371927868729675431980) (lf 7181131821) (lf 7181131821)) (node (lf 7583965201) (lf 693632409685622798) (lf 7583965201) (lf 7583965201)) (node (lf 3408145) (lf 9076870031144286797860) (lf 3408145) (lf 3408145)) (lf 1116985077504344104))) (node (node (node (lf 42333143965709) (lf 954875282128011340) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 1107993268392067105) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523604055) (lf 1098960780235292692) (lf 8523604055) (lf 8523604055)) (node (lf 3457357) (lf 9076897093423981297774) (lf 3457357) (lf 3457357))) (node (node (lf 1252047979033116695) (lf 7379472332187444281368) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12684992669) (lf 74770146443272) (lf 12684992669) (lf 12684992669)) (node (lf 2007283) (lf 738672805616582678) (lf 2007283) (lf 2007283)) (lf 3416479)) (node (node (lf 104464276209814) (lf 7896107275837910876200) (lf 104464276209814) (lf 104464276209814)) (node (lf 57729259986953) (lf 693631311784656908) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554707230906) (lf 1107970178647736346) (lf 138554707230906) (lf 138554707230906)) (lf 783715955829489692)) (node (node (lf 4094009357) (lf 7896107282434980642868) (lf 4094009357) (lf 4094009357)) (node (lf 64327672045637) (lf 7305586271203111387150) (lf 64327672045637) (lf 64327672045637)) (node (lf 3522841) (lf 1044943972181000230) (lf 3522841) (lf 3522841)) (lf 1135001675037114412))) (node (node (node (lf 1171471) (lf 1080981569252753494) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 8781280757807751200776) (lf 1515577) (lf 1515577)) (node (lf 66527500509225) (lf 945846087204503572) (lf 66527500509225) (lf 66527500509225)) (lf 3539291)) (node (node (lf 12416393367) (lf 7822239225953552613400) (lf 12416393367) (lf 12416393367)) (node (lf 12819325103) (lf 7748515291257270468616) (lf 12819325103) (lf 12819325103)) (node (lf 136905641074869) (lf 882787994900512790) (lf 136905641074869) (lf 136905641074869)) (lf 734170311808974864)) (node (node (lf 774711505958748292) (lf 7527055302971760164908) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14698537165) (lf 882782497342275596) (lf 14698537165) (lf 14698537165)) (node (lf 17114783983) (lf 9076897047244492931098) (lf 17114783983) (lf 17114783983)) (lf 756694358199435294)) (node (node (lf 131404458745999) (lf 8043681236124437119030) (lf 131404458745999) (lf 131404458745999)) (node (lf 12617996332616565440534) (lf 7305649321597894688782) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3260709) (lf 1071964470836232242) (lf 3260709) (lf 3260709)) (lf 1116988376039227438)))) (node (node (node (node (lf 9463472261) (lf 954863187500105782) (lf 9463472261) (lf 9463472261)) (node (lf 11879686313) (lf 630578723279699976) (lf 11879686313) (lf 11879686313)) (node (lf 2040009) (lf 7305793436785970806798) (lf 2040009) (lf 2040009)) (node (lf 3277107) (lf 8781541999571487998020) (lf 3277107) (lf 3277107))) (node (node (lf 82209907429036952849072140) (lf 7526956208386795044880) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 1071931485487005704) (lf 16711622809) (lf 16711622809)) (node (lf 16913105068) (lf 891820483057057812) (lf 16913105068) (lf 16913105068)) (lf 3244399)) (node (node (lf 837756402579759250) (lf 8043699236229295472668) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 581699) (lf 639588116256112652) (lf 581699) (lf 581699)) (node (lf 1144050111280234678) (lf 9002956946363166375958) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 954842291477438480)) (node (node (lf 128105521160357) (lf 8043681230626878980140) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165199) (lf 8560181039900245147660) (lf 13893165199) (lf 13893165199)) (node (lf 3482023) (lf 7748524313849688014884) (lf 3482023) (lf 3482023)) (lf 774711505823563816))) (node (node (node (lf 900803498022609028) (lf 1080966176089964602) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64324987412501) (lf 84665751052314) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869853) (lf 9076842997451894620174) (lf 6241869853) (lf 6241869853)) (node (lf 3178821) (lf 9076843028238220197958) (lf 3178821) (lf 3178821))) (node (node (lf 46732801155093) (lf 9371846788543219826704) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 7305604282303086018568) (lf 4094074909) (lf 4094074909)) (node (lf 131957436039342) (lf 1108013059601661972) (lf 131957436039342) (lf 131957436039342)) (lf 3277175)) (node (node (lf 1302559) (lf 7822230227550390878248) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 1098955282677137420) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114833115) (lf 882790193923670042) (lf 17114833115) (lf 17114833115)) (lf 927831143637172248)) (node (node (lf 7181033483) (lf 7379517380278345973806) (lf 7181033483) (lf 7181033483)) (node (lf 1522266157712302146) (lf 882783596853755918) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 3178773) (lf 115454224252966) (lf 3178773) (lf 3178773)) (lf 783720897659125804))) (node (node (node (lf 9887797112474236461066) (lf 1080977171206242382) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 30239992635415) (lf 1071972168693039186) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523603999) (lf 84665750994964) (lf 8523603999) (lf 8523603999)) (lf 3195219)) (node (node (lf 963857191877664914) (lf 7379481339386699038744) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564735) (lf 1044909887320277000) (lf 1564735) (lf 1564735)) (node (lf 1990867) (lf 8560027923010472411158) (lf 1990867) (lf 1990867)) (lf 3359103)) (node (node (lf 270365) (lf 7822338313941447966760) (lf 270365) (lf 270365)) (node (lf 12101532530700077023240) (lf 8559982881516640485388) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1711438235534524476) (lf 8781532969282489057306) (lf 1711438235534524476) (lf 1711438235534524476)) (lf 819744752848519196)) (node (node (lf 11611185293) (lf 9298113875234985246772) (lf 11611185293) (lf 11611185293)) (node (lf 12544308438262509764628) (lf 6051225688587089690638) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3391773) (lf 1044950569250865190) (lf 3391773) (lf 3391773)) (lf 837765199141748782))) (node (node (node (lf 25840603750411) (lf 1117012565295038554) (lf 25840603750411) (lf 25840603750411)) (node (lf 8120639543) (lf 639585916427550728) (lf 8120639543) (lf 8120639543)) (node (lf 1621361843598065704) (lf 1107975676205760532) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3440993)) (node (node (lf 32437673631771) (lf 7896044216647034552344) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 7748524298456525225992) (lf 12819292319) (lf 12819292319)) (node (lf 1117027414004367540) (lf 1071939182068645910) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 734173610343907344)) (node (node (lf 161631296618535) (lf 7527082324569524437036) (lf 161631296618535) (lf 161631296618535)) (node (lf 1786062) (lf 1098955282677284876) (lf 1786062) (lf 1786062)) (node (lf 1056895) (lf 945846087204519972) (lf 1056895) (lf 1056895)) (lf 819744752982736926)) (node (node (lf 1071961176731410574) (lf 8043744286519220420662) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16577650899) (lf 9076536752677232869390) (lf 16577650899) (lf 16577650899)) (node (lf 3211559) (lf 1044943972181000242) (lf 3211559) (lf 3211559)) (lf 837768497676632116)))) (node (node (node (node (lf 13221601413) (lf 1080963977066709046) (lf 13221601413) (lf 13221601413)) (node (lf 16174686377) (lf 738668412871671822) (lf 16174686377) (lf 16174686377)) (node (lf 1794139) (lf 9002893891570336563214) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 8781596042767016542276) (lf 3424565) (lf 3424565))) (node (node (lf 97316511015049) (lf 7527028265980833103888) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228341811) (lf 675614713446580232) (lf 4228341811) (lf 4228341811)) (node (lf 62129856700463) (lf 1098986069003108372) (lf 62129856700463) (lf 62129856700463)) (lf 3375473)) (node (node (lf 981886983952621714) (lf 9371900838335818137628) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11953868503918762827842) (lf 8559928838321111941132) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 13872528070710259515448) (lf 9076870023447705403414) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1144003925214478352)) (node (node (lf 828759099802157192) (lf 8043699245025388494892) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436465229) (lf 8560235083095773691916) (lf 5436465229) (lf 5436465229)) (node (lf 3293449) (lf 9076689887159191650340) (lf 3293449) (lf 3293449)) (lf 837761900606865448))) (node (node (node (lf 1006739467) (lf 918844286085726280) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 945846087204503585) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369933) (lf 693636807732150292) (lf 8389369933) (lf 8389369933)) (node (lf 3162439) (lf 8781695129655400267858) (lf 3162439) (lf 3162439))) (node (node (lf 1243039680132513813) (lf 6715371531134182948888) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107741) (lf 9002704737087451774984) (lf 8389107741) (lf 8389107741)) (node (lf 13577380161132323209264) (lf 6051225692985136201750) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3449251)) (node (node (lf 52228882882575) (lf 6863008542915004121128) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661570236615) (lf 675616912469835788) (lf 117661570236615) (lf 117661570236615)) (node (lf 16980336827) (lf 1098962979258679322) (lf 16980336827) (lf 16980336827)) (lf 1080953530968047640)) (node (node (lf 1342130966160048138) (lf 7379517383576880857140) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 1089990970819895442) (lf 1071934784021889038) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 3211543) (lf 135247849472038) (lf 3211543) (lf 3211543)) (lf 900814494413422636))) (node (node (node (lf 112710479126669) (lf 981901277938794580) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407855638) (lf 630578715964833800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876611) (lf 1044919782924828692) (lf 876611) (lf 876611)) (lf 3391829)) (node (node (lf 1253401) (lf 7379508360984463310872) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 882780298319118344) (lf 8523341883) (lf 8523341883)) (node (lf 66528305913909) (lf 82466727837718) (lf 66528305913909) (lf 66528305913909)) (lf 3473791)) (node (node (lf 1351717) (lf 7896161319033439420456) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 738667308058443788) (lf 15638012103) (lf 15638012103)) (node (lf 2072821) (lf 8781541976481743814682) (lf 2072821) (lf 2072821)) (lf 954852741669879836)) (node (node (lf 3288719399) (lf 9371927873127721943092) (lf 3288719399) (lf 3288719399)) (node (lf 16443416773) (lf 7305604285601620901902) (lf 16443416773) (lf 16443416773)) (node (lf 3359007) (lf 1071984262045827110) (lf 3359007) (lf 3359007)) (lf 918829986596020270))) (node (node (node (lf 9961593105863934074890) (lf 1117024659922944112) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825541145) (lf 7748272096877392019464) (lf 3825541145) (lf 3825541145)) (node (lf 136355549880520) (lf 115454224154644) (lf 136355549880520) (lf 136355549880520)) (lf 3539297)) (node (node (lf 50029859659787) (lf 7896107267041817853976) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325151) (lf 9002956938666584981512) (lf 17114325151) (lf 17114325151)) (node (lf 69827109511223) (lf 7748515298953851863062) (lf 69827109511223) (lf 69827109511223)) (lf 774698305241579536)) (node (node (lf 26940786663461) (lf 9371756731943835041836) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495245659191222340) (lf 945832893065084940) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 3162371) (lf 1107975676205776932) (lf 3162371) (lf 3162371)) (lf 954852741804097566)) (node (node (lf 3288719401) (lf 7896107285733515526202) (lf 3288719401) (lf 3288719401)) (node (lf 16577650839) (lf 945833992576614414) (lf 16577650839) (lf 16577650839)) (node (lf 3326247) (lf 1044950569250865202) (lf 3326247) (lf 3326247)) (lf 954862087988478004)))) (node (node (node (node (lf 22541666230281) (lf 1135007169977540662) (lf 22541666230281) (lf 22541666230281)) (node (lf 168229171789875) (lf 107756703195156) (lf 168229171789875) (lf 168229171789875)) (node (lf 1558297154224275482) (lf 9002902898769591320590) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 9003083072441500418116) (lf 3350935) (lf 3350935))) (node (node (lf 96766755192968) (lf 7379472327789397770256) (lf 96766755192968) (lf 96766755192968)) (node (lf 12819325083) (lf 7748308125674411048968) (lf 12819325083) (lf 12819325083)) (node (lf 13503584177088541343790) (lf 1098987168514752532) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3506545)) (node (node (lf 85837127537679366701088780) (lf 7379472340983537303592) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 117111478853765) (lf 675616911396077580) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712130805) (lf 7231862351899992031258) (lf 16712130805) (lf 16712130805)) (lf 756694357796782104)) (node (node (lf 3959808045) (lf 9298113870836938735660) (lf 3959808045) (lf 3959808045)) (node (lf 7583965261) (lf 9003056020057410568204) (lf 7583965261) (lf 7583965261)) (node (lf 3211535) (lf 8781695104366632828964) (lf 3211535) (lf 3211535)) (lf 954855490918711336))) (node (node (node (lf 122891) (lf 1080973872671359048) (lf 122891) (lf 122891)) (node (lf 134153036562613) (lf 135247849472033) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376087631) (lf 882787994900283412) (lf 6376087631) (lf 6376087631)) (node (lf 3293511) (lf 9076870056433054236754) (lf 3293511) (lf 3293511))) (node (node (lf 47832447000599) (lf 7895963151853741735960) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 7305649318299359805448) (lf 16980091067) (lf 16980091067)) (node (lf 16175194289) (lf 7305604289999667413014) (lf 16175194289) (lf 16175194289)) (lf 3187075)) (node (node (lf 87421577519247) (lf 7896026211044618059816) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 7748308127873434304524) (lf 1646665) (lf 1646665)) (node (lf 16309248187) (lf 945840589646479386) (lf 16309248187) (lf 16309248187)) (lf 711654507528044572)) (node (node (lf 3288703013) (lf 7379535397975390371892) (lf 3288703013) (lf 3288703013)) (node (lf 64327672045651) (lf 6051207674188580175886) (lf 64327672045651) (lf 64327672045651)) (node (lf 3408153) (lf 1071964470836232230) (lf 3408153) (lf 3408153)) (lf 954857689941966892))) (node (node (node (lf 774704907479523460) (lf 1135023665269669972) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 104465954168982) (lf 630578717978099720) (lf 104465954168982) (lf 104465954168982)) (node (lf 1908841) (lf 90162503909396) (lf 1908841) (lf 1908841)) (lf 3539287)) (node (node (lf 10330428900450345598996) (lf 9371756720948718764056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4228243487) (lf 1071931485487251464) (lf 4228243487) (lf 4228243487)) (node (lf 1675407238955171892) (lf 1044917583901671446) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 100066497421366)) (node (node (lf 160532187643941) (lf 9371909852132142661672) (lf 160532187643941) (lf 160532187643941)) (node (lf 13490495625) (lf 8781388846397831544844) (lf 13490495625) (lf 13490495625)) (node (lf 14093889002893308969022) (lf 9002956948562189631514) (lf 14093889002893308969022) (lf 14093889002893308969022)) (lf 1116978477548462108)) (node (node (lf 7449600047) (lf 7896044233139708969014) (lf 7449600047) (lf 7449600047)) (node (lf 65426781003847) (lf 9076491716680959082510) (lf 65426781003847) (lf 65426781003847)) (node (lf 3490079) (lf 1108019656671526950) (lf 3490079) (lf 3490079)) (lf 963865988708352046))) (node (node (node (lf 113811198713999) (lf 1144050655733727352) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639145) (lf 675614712372822024) (lf 12416639145) (lf 12416639145)) (node (lf 909419) (lf 135247849373716) (lf 909419) (lf 909419)) (lf 3260771)) (node (node (lf 10404369013426366930954) (lf 9371900836136794882072) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564861) (lf 9076842994153359736840) (lf 1564861) (lf 1564861)) (node (lf 1684415537855774774) (lf 9076680872263355498518) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 810727102260609040)) (node (node (lf 26940786663433) (lf 8043600165833586163756) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 1107962482066341900) (lf 13758931085) (lf 13758931085)) (node (lf 3227907) (lf 1044925280483164196) (lf 3227907) (lf 3227907)) (lf 981874339568369694)) (node (node (lf 7583703085) (lf 9371900854828492554298) (lf 7583703085) (lf 7583703085)) (node (lf 1108003719927611542) (lf 1107963581577871374) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195179) (lf 1071984262045827122) (lf 3195179) (lf 3195179)) (lf 1080962877555081268))))) (node (node (node (node (node (lf 1335429) (lf 900819991971561526) (lf 1335429) (lf 1335429)) (node (lf 11879702697) (lf 9371900862525073948744) (lf 11879702697) (lf 11879702697)) (node (lf 1745097) (lf 1071934784022134798) (lf 1745097) (lf 1745097)) (node (lf 3162419) (lf 1108019656671526962) (lf 3162419) (lf 3162419))) (node (node (lf 113261375897743) (lf 6641512492847125954576) (lf 113261375897743) (lf 113261375897743)) (node (lf 16711622837) (lf 882780298318872584) (lf 16711622837) (lf 16711622837)) (node (lf 16913400012) (lf 130849266090004) (lf 16913400012) (lf 16913400012)) (lf 3309929)) (node (node (lf 120407060603027) (lf 7895981168451274506268) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515697) (lf 5682236762817187397644) (lf 1515697) (lf 1515697)) (node (lf 1144050661371822262) (lf 9076689879462610255894) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 918813493921603600)) (node (node (lf 89464347826477860678565896) (lf 9371783753541599313964) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12322920488879407095822) (lf 9002893890470824935436) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 3326211) (lf 8560172045895129923620) (lf 3326211) (lf 3326211)) (lf 1134996726899245086))) (node (node (node (lf 1188989886728962057) (lf 954865381221621818) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 33538661834773) (lf 1107967980363235350) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241869909) (lf 9076743918260092289038) (lf 6241869909) (lf 6241869909)) (node (lf 3506497) (lf 9002956972751445442630) (lf 3506497) (lf 3506497))) (node (node (lf 115459056910483) (lf 7379517363785671557136) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094124061) (lf 693629111956094984) (lf 4094124061) (lf 4094124061)) (node (lf 140203773255855) (lf 1108000964973576212) (lf 140203773255855) (lf 140203773255855)) (lf 3342709)) (node (node (lf 12617752730) (lf 6715425583125804515368) (lf 12617752730) (lf 12617752730)) (node (lf 116561655931012) (lf 882782497342128140) (lf 116561655931012) (lf 116561655931012)) (node (lf 16712016057) (lf 9002749782979330211866) (lf 16712016057) (lf 16712016057)) (lf 819744752580083736)) (node (node (lf 7181017099) (lf 7379508373079091216430) (lf 7181017099) (lf 7181017099)) (node (lf 1728595) (lf 738668406630416398) (lf 1728595) (lf 1728595)) (node (lf 3440913) (lf 9076897052742051069988) (lf 3440913) (lf 3440913)) (lf 1134999476013858856))) (node (node (node (lf 42334217707533) (lf 1117004868713644108) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772698647) (lf 1107993269130674244) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376054815) (lf 1107967979624251412) (lf 6376054815) (lf 6376054815)) (lf 3359055)) (node (node (lf 100615985504407) (lf 7822194189957278826520) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091053) (lf 882780298319020040) (lf 16980091053) (lf 16980091053)) (node (lf 16443662547) (lf 7231862349700968775702) (lf 16443662547) (lf 16443662547)) (lf 3441021)) (node (node (lf 104464276209806) (lf 8043681228427855724584) (lf 104464276209806) (lf 104464276209806)) (node (lf 57729259970569) (lf 7231817308207136849932) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654218858682) (lf 7305793443383040573466) (lf 139654218858682) (lf 139654218858682)) (lf 783712101566103580)) (node (node (lf 11879686309) (lf 9371846808334429126708) (lf 11879686309) (lf 11879686309)) (node (lf 64327135043605) (lf 7748308128972945932302) (lf 64327135043605) (lf 64327135043605)) (node (lf 3244315) (lf 1071965570347876390) (lf 3244315) (lf 3244315)) (lf 1144008874291871788))) (node (node (node (lf 25840603766799) (lf 1117010366271782998) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655861) (lf 9002641686692668473352) (lf 3825655861) (lf 3825655861)) (node (lf 1621361844068098120) (lf 1044925280483049492) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3318163)) (node (node (lf 12416393353) (lf 7896026202248525037592) (lf 12416393353) (lf 12416393353)) (node (lf 12819325087) (lf 8560172030501967134728) (lf 12819325087) (lf 12819325087)) (node (lf 139104664330421) (lf 891795194289471510) (lf 139104664330421) (lf 139104664330421)) (lf 684626312694005776)) (node (node (lf 810740302977712260) (lf 7822203208151649861676) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14631420108) (lf 891789696731234316) (lf 14631420108) (lf 14631420108)) (node (lf 17114783935) (lf 90163309232164) (lf 17114783935) (lf 17114783935)) (lf 774708756708950046)) (node (node (lf 104465417232526) (lf 9371846809433940754486) (lf 104465417232526) (lf 104465417232526)) (node (lf 12618104422856248672278) (lf 7748371179367729233934) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3309861) (lf 1098986069003108402) (lf 3309861) (lf 3309861)) (lf 1135002774548742190)))) (node (node (node (node (lf 11074084997) (lf 954863182198366262) (lf 11074084997) (lf 11074084997)) (node (lf 11879686289) (lf 74769341095944) (lf 11879686289) (lf 11879686289)) (node (lf 1646745) (lf 7748515294555805351950) (lf 1646745) (lf 1646745)) (node (lf 3309875) (lf 9002902928456405270596) (lf 3309875) (lf 3309875))) (node (node (lf 82209907429036952849072136) (lf 7822104113566684741648) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9150418326558640242840) (lf 1098953083653881864) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1957999) (lf 945863679390810132) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 981871590655615122) (lf 9298077833243826683932) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 680003) (lf 7231763265011608305676) (lf 680003) (lf 680003)) (node (lf 2039929) (lf 9076743922658138800150) (lf 2039929) (lf 2039929)) (lf 963859940119330832)) (node (node (lf 128104447385737) (lf 9371846803936382615596) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040714383) (lf 8781541968785162420236) (lf 16040714383) (lf 16040714383)) (node (lf 3514795) (lf 8560181053094384680996) (lf 3514795) (lf 3514795)) (lf 783718705078321192))) (node (node (node (lf 900812294115631236) (lf 1116994973108994106) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64325255864357) (lf 84671052791834) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241820749) (lf 9003083042754686468110) (lf 6241820749) (lf 6241820749)) (node (lf 3195205) (lf 9003083073541012045894) (lf 3195205) (lf 3195205))) (node (node (lf 46732801187861) (lf 7822131139562495524888) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 7748326140072920563720) (lf 8389107765) (lf 8389107765)) (node (lf 139654017433774) (lf 1099009158747635732) (lf 139654017433774) (lf 139654017433774)) (lf 3375481)) (node (node (lf 17044242358287) (lf 7896017203845363302440) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468216364308684866) (lf 1107962482066096140) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 17114833083) (lf 891797393312628762) (lf 17114833083) (lf 17114833083)) (lf 954852741401444376)) (node (node (lf 7181131787) (lf 7822320302841473335342) (lf 7181131787) (lf 7181131787)) (node (lf 1522266157846519874) (lf 891790796242714638) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 3277077) (lf 127550328553510) (lf 3277077) (lf 3277077)) (lf 810742501865848876))) (node (node (node (lf 9887797121270329483274) (lf 1117005968225271886) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 65424633258023) (lf 1098993765584617505) (lf 65424633258023) (lf 65424633258023)) (node (lf 761889) (lf 882790193923571732) (lf 761889) (lf 761889)) (lf 3277139)) (node (node (lf 963870386017198226) (lf 7527055291976643887128) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341815) (lf 1071931485487153160) (lf 4228341815) (lf 4228341815)) (node (lf 2007157) (lf 8781388851895389683734) (lf 2007157) (lf 2007157)) (lf 3383707)) (node (node (lf 270361) (lf 7896125290236420390952) (lf 270361) (lf 270361)) (node (lf 13490512069) (lf 8781343810401557757964) (lf 13490512069) (lf 13490512069)) (node (lf 14020102025498824769596) (lf 9002893898167406329882) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 900809546141335580)) (node (node (lf 12684992653) (lf 9371900851529957670964) (lf 12684992653) (lf 12684992653)) (node (lf 14295916741) (lf 693632410490978318) (lf 14295916741) (lf 14295916741)) (node (lf 3440925) (lf 1071972167417741350) (lf 3440925) (lf 3440925)) (lf 900815593925050414))) (node (node (node (lf 43432789794827) (lf 1117012562409111619) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825639465) (lf 639585917232857096) (lf 3825639465) (lf 3825639465)) (node (lf 136905372803241) (lf 3355754516) (lf 136905372803241) (lf 136905372803241)) (lf 3473761)) (node (node (lf 50029859676187) (lf 9371783742546483036184) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 8560181037701221892104) (lf 17114325175) (lf 17114325175)) (node (lf 1135041812513849524) (lf 1098960780235522070) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 711647910458277904)) (node (node (lf 161631833489447) (lf 7822230229749414133804) (lf 161631833489447) (lf 161631833489447)) (node (lf 1679437) (lf 1107962482066243596) (lf 1679437) (lf 1679437)) (node (lf 1056893) (lf 1044925280483065892) (lf 1056893) (lf 1056893)) (lf 837759151492251678)) (node (node (lf 130854635823246) (lf 9298122883533751631926) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430134423) (lf 78068681326606) (lf 14430134423) (lf 14430134423)) (node (lf 3227943) (lf 1071965570347876402) (lf 3227943) (lf 3227943)) (lf 900818892459933748)))) (node (node (node (node (lf 13221798021) (lf 1116992774085738550) (lf 13221798021) (lf 13221798021)) (node (lf 16174686353) (lf 78073982926862) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154291458130) (lf 9076680867865308987406) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 3359031) (lf 9002956971651933814852) (lf 3359031) (lf 3359031))) (node (node (lf 97316510998665) (lf 7822176171160722800656) (lf 97316510998665) (lf 97316510998665)) (node (lf 3959840795) (lf 675614714251886600) (lf 3959840795) (lf 3959840795)) (node (lf 61030076637231) (lf 1107993268392067092) (lf 61030076637231) (lf 61030076637231)) (lf 3441009)) (node (node (lf 1286173) (lf 7379517371482252951582) (lf 1286173) (lf 1286173)) (node (lf 1459208065542299714) (lf 8781289767206029213708) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 13872528070710259417144) (lf 9076897045045469675542) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 734172511369134104)) (node (node (lf 1044936280432255140) (lf 9371864818334892130348) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5436465225) (lf 8781596011980690964492) (lf 5436465225) (lf 5436465225)) (node (lf 3326217) (lf 8781596025174830497828) (lf 3326217) (lf 3326217)) (lf 900812295390167080))) (node (node (node (lf 1812045835) (lf 927851485340483656) (lf 1812045835) (lf 1812045835)) (node (lf 93091568025198314593222676) (lf 1107975676205760545) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241755165) (lf 738672804676943892) (lf 6241755165) (lf 6241755165)) (node (lf 3211591) (lf 9003056058540317540434) (lf 3211591) (lf 3211591))) (node (node (lf 1237015) (lf 7379454317788934766616) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 738665108229881864) (lf 12685107381) (lf 12685107381)) (node (lf 111225898279995991730552880) (lf 693636808537489430) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3473785)) (node (node (lf 86441664369572614550798358) (lf 7379517376979811090472) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13826064583) (lf 675616913275142156) (lf 13826064583) (lf 13826064583)) (node (lf 17114751195) (lf 1107970178647638042) (lf 17114751195) (lf 17114751195)) (lf 1116982327987077144)) (node (node (lf 1342130966965354506) (lf 7527091336166825705524) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 1089990970954113170) (lf 1098956382188765198) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 3277079) (lf 891820483057057830) (lf 3277079) (lf 3277079)) (lf 918828892922937388))) (node (node (node (lf 112711552868493) (lf 1080980469741125716) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407757334) (lf 5682227753418909384712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 23757406274) (lf 1071941381091704852) (lf 23757406274) (lf 23757406274)) (lf 3424597)) (node (node (lf 13745439023113) (lf 7527082313574408159256) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 891787497708077064) (lf 4228309039) (lf 4228309039)) (node (lf 68727329169461) (lf 882787994900414486) (lf 68727329169461) (lf 68727329169461)) (lf 3506559)) (node (node (lf 29140078370853) (lf 8043735271623384268840) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512009) (lf 7231862344203410636812) (lf 13490512009) (lf 13490512009)) (node (lf 16980549821) (lf 9076689881661633511450) (lf 16980549821) (lf 16980549821)) (lf 963859940924637212)) (node (node (lf 3288719375) (lf 7379535399074901999670) (lf 3288719375) (lf 3288719375)) (node (lf 134154714497220) (lf 7748326143371455447054) (lf 134154714497220) (lf 134154714497220)) (node (lf 3408159) (lf 1099005860212703270) (lf 3408159) (lf 3408159)) (lf 927837191689322542))) (node (node (node (lf 9961593105864873598986) (lf 1135039058432458864) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639529) (lf 8559928836122088685576) (lf 8120639529) (lf 8120639529)) (node (lf 136355549880488) (lf 127550328455188) (lf 136355549880488) (lf 136355549880488)) (lf 3162467)) (node (node (lf 50031738740763) (lf 8043681219631762702360) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371806279240076607646) (lf 9076743914961557405704) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 66528440148023) (lf 8560172038198548529174) (lf 66528440148023) (lf 66528440148023)) (lf 783715955024183312)) (node (node (lf 31338833174565) (lf 7379517379178834346028) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249052440094493409292) (lf 1044912086343630860) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 3187075) (lf 882795691481907236) (lf 3187075) (lf 3187075)) (lf 954849988058832926)) (node (node (lf 7583703087) (lf 9371846811632964010042) (lf 7583703087) (lf 7583703087)) (node (lf 118211661586583) (lf 1044913185855160334) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375401) (lf 1071972167417741362) (lf 3375401) (lf 3375401)) (lf 954862082686738484)))) (node (node (node (node (lf 40133852274697) (lf 1144014371850010678) (lf 40133852274697) (lf 40133852274697)) (node (lf 168229171806259) (lf 115454224113684) (lf 168229171806259) (lf 168229171806259)) (node (lf 1794259) (lf 9076689875064563744782) (lf 1794259) (lf 1794259)) (node (lf 3375425) (lf 9076870048736472842308) (lf 3375425) (lf 3375425))) (node (node (lf 96766755176584) (lf 7379481334988652527632) (lf 96766755176584) (lf 96766755176584)) (node (lf 104466222637210) (lf 8559964864919107715080) (lf 104466222637210) (lf 104466222637210)) (node (lf 13503584176538449985582) (lf 1107994367903711252) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539313)) (node (node (lf 85837127663781805736280084) (lf 7822194198753371848744) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747289221) (lf 693631310173995020) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712130793) (lf 7305649328194964455450) (lf 16712130793) (lf 16712130793)) (lf 774708756306296856)) (node (node (lf 3154485259) (lf 9371900847131911159852) (lf 3154485259) (lf 3154485259)) (node (lf 5436448785) (lf 9076842996352382992396) (lf 5436448785) (lf 5436448785)) (node (lf 3244303) (lf 9003056033251550101540) (lf 3244303) (lf 3244303)) (lf 963862690173468712))) (node (node (node (lf 221195) (lf 1117002669690388552) (lf 221195) (lf 221195)) (node (lf 134152768102564) (lf 945863679390810145) (lf 134152768102564) (lf 134152768102564)) (node (lf 8523604059) (lf 891795194289242132) (lf 8523604059) (lf 8523604059)) (node (lf 3342663) (lf 9076897078030818508882) (lf 3342663) (lf 3342663))) (node (node (lf 47832447049751) (lf 9371702677753190219800) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 8560027915313891016712) (lf 12685058221) (lf 12685058221)) (node (lf 16175145137) (lf 8781343815899115896854) (lf 16175145137) (lf 16175145137)) (lf 3219847)) (node (node (lf 105014032031895) (lf 7379535391378320605224) (lf 105014032031895) (lf 105014032031895)) (node (lf 44535120453701) (lf 9076473701182937939980) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654890143962) (lf 1044919782925025306) (lf 139654890143962) (lf 139654890143962)) (lf 756694358065217564)) (node (node (lf 3288702989) (lf 7896044232040197341236) (lf 3288702989) (lf 3288702989)) (node (lf 64327135158341) (lf 675618011981463566) (lf 64327135158341) (lf 64327135158341)) (node (lf 3424537) (lf 1098986069003108390) (lf 3424537) (lf 3424537)) (lf 963864889196724268))) (node (node (node (lf 918820095555379332) (lf 1144030864524427348) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135252682408119) (lf 7231754255613330292744) (lf 135252682408119) (lf 135252682408119)) (node (lf 66528037642313) (lf 90163309215764) (lf 66528037642313) (lf 66528037642313)) (lf 3359067)) (node (node (lf 10330428900450345598984) (lf 6863008534118911098904) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8523341871) (lf 1098953083654127624) (lf 8523341871) (lf 8523341871)) (node (lf 139104933028083) (lf 1071939182068547606) (lf 139104933028083) (lf 139104933028083)) (lf 102265520676922)) (node (node (lf 160532187676709) (lf 9371927866530652176424) (lf 160532187676709) (lf 160532187676709)) (node (lf 128106595131529) (lf 9002749775282748817420) (lf 128106595131529) (lf 128106595131529)) (node (lf 14093889002893308837950) (lf 9076743924857162055706) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 1134996726765027356)) (node (node (lf 7449468943) (lf 8043618185729653817398) (lf 7449468943) (lf 7449468943)) (node (lf 47834326425623) (lf 738668406764765198) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522847) (lf 891820483057057842) (lf 3522847) (lf 3522847)) (lf 981880387217866798))) (node (node (node (lf 113811198828687) (lf 1144052854756982908) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639129) (lf 693629111150739464) (lf 12416639129) (lf 12416639129)) (node (lf 16980517069) (lf 107756703334420) (lf 16980517069) (lf 16980517069)) (lf 3309923)) (node (node (lf 10404369013426501148682) (lf 6715389547731715719196) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564857) (lf 9003083039456151584776) (lf 1564857) (lf 1564857)) (node (lf 140204444672183) (lf 7748524306153106620438) (lf 140204444672183) (lf 140204444672183)) (lf 819744752043212816)) (node (node (lf 31338833174537) (lf 9371765739143089799212) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679501) (lf 7305793435686459179020) (lf 1679501) (lf 1679501)) (node (lf 3260675) (lf 1071946878650040356) (lf 3260675) (lf 3260675)) (lf 981871586225709086)) (node (node (lf 3288670225) (lf 8043744288718243676218) (lf 3288670225) (lf 3288670225)) (node (lf 1761493) (lf 882783596854001678) (lf 1761493) (lf 1761493)) (node (lf 3244331) (lf 1099005860212703282) (lf 3244331) (lf 3244331)) (lf 1116991674574110772))))))
set_option maxRecDepth 524288 in
private def p27922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152a2a8c56f0aa1177633985dc8007187400146118c3a18422dcc61d0b7116ce30e85b28b2f18742cb45cb8cce172a2d8c6670b61166e333859a8b2b199c2ca46498d361922322c69b0c89196e35a865a8c831ad432046198d6a1862330c6c50cc1186e362861a8cbf1b3c32f467f8d1e1a8a2e4c68f0b9116be34785ae8b331aac2cc466f8d7e1a122c9c6bf0b2519b635e86a08cd71af434144578cfe115a229c66f08a519a633684528c4f19ac22946258cd2114a17dc62705f5161e31282fa8007161c00143ab861e0eaa1d7c30f075d04de0a581368273052c09c408f82a2023a199c30d066504ee0a5813a9e2f0e847964553855e154a779c1511e2d19d62b98ef282c30a0c0b0416582a605920b1c15302c505a60a9816880b70b1402d45f98d6a17e2314c2fb08a619d4314461f8c3e0bea315c2fb0c5618a2306c21f03721806300860c9e8f04f40414f4587220cea7a1c09300c13d06050813d022907be049808083d707ac18081ee8beb0c342fa4f3f9caa1822761cec302e10cbe72d832e8b4718742d145a18cce168279ec3e3066515f601d857c9e77144427d4eb7861a0ccc27d863b0d5b1a3c3564e519ca23ada79cc30d065d3cde186833309361a3431c4681861a1a02346c6ab0d19178635e85e102b518be724862e9e6b0f7c72e4f33814204f40694e5d861a397233ec30d07ba19f41d74eb1827a021a345c6bf0d151a0675881708b3f1a0422b457d825e01dc001857d0b3d3cc600f81fb0086169a797c2c502553cb62b9820108c612e2795c2c102553ca6107809a9e4f085c04e44b78ae612da792c2b50aa13c8e2ea85ba9e030044780437986260e6c1bc4f21829a0ac402181229e3f0c1402a809e8aa715bc21884d70aa53c761158231190117d62fa816e9e3702ac2198f049e331a742d5c6730b553c5e10183a501190d4e008835306493c560a7827901ba3bc428c46c988720ad42a9811f0ba71b2433985d29e27130c22d45df871a0db22c8c5910bbd3c4623082770d2b1a5425c4f0d829a3c32787c14d04f202ac786c0e10b9a047a785c2b50872153c7768514846f134c13982369e13053405480dc9e0b053c782462385f6037c31185bf8d6a16fa783c62305f5195632a82fa8b4f053c07080910b7e1ad42d346178d9e185a778c6b90b8719cc2e146c789a63bc22d4c4530b7e1ad4336458d8b1a16a22eac6cf0ba9195e36386569e0b03842e681228d531afc3544f039d1e086a0b3c15302cd3c061af83249dff0c6c77ecee902b9395e72b84569df718b418d46778cee115a2e6c5cd0d8a16f234cc58d0d31190e35b869b0c853be6006800a8bf716442fd4ef78142002a77ace6b0c693bce10183a509713bc615785529ddf0ad421c85190aa63bb635886c38d8a1b0a775c6330bd2057a774c5e70c63199c3184ee7898e116a363c6b50d8d17162c885c49dcb0c5c316c4570c5a1af433b464f875e15fe001864f0d1e15fa31bc13d021d17d62fa863706613b8e052800a9dc308c40af4161841a05840ca4edf85f6145c32ac58b0c450416082800a879b114c32a83cc9dbb114c2b186cd0cd1041e1608107024d3b6e17183089db30c1c17f81e69daf131422d4ed586ca3b4e20383288c43188417d4e4f88ae393c0da4ecb9d960bea768c15303293b3e1268c7c92c3132428246758b2219d2359c56d0ae225822c5c58b0d6519c6213843b0ce108ce167823280b7016c094467187520f2622983c90cab19ac36286548b1f163c33884529d9b099c27c82fb0ac63b2e30f86cd8d9e1b322dac6bf0b6908ce151826704320bec76582328c271b143094ecb8c261b1431045c78d56171a30ac6b50c293b26264845a9d8f0afc11d4ec585c60a7a300c68f0c013b0e03b85ef8bde3b06355859e9d7f159428645638ada158a75ec6c50b991a5617d86990d36189232cc6cf0cb1191e34a86cf0c8d3aee2f6816c8cf319e422b4eb98be216de34785b68c7b199c31e4eb7807a07640dc46059cf217aa2c4c5890c093ad62c186029d6716242fa4eb18bea0ccc31bc5890c7d15ee2bd830d0c6e0cca2cec6bf0b393a2674481709d5f18f433385f28b0318342c08ead8afe000a755c01100153aa631b86bf0c993a9e18d85778c5a15dc2bac57500053a9618783bf1d3117a62c485e89d4711f47294ea1802a3a7e1be8328875b0c3c1d64e9d9cd6192a74dc03700a139860018e6102bd16b635e85ac81fb00dc08c80fc8ca3199c328467d8cfa115a74cc457075a19f633e8e978d1e193a74ac1db036917b622b85ed0d7e19e2749c37b090d3a4618783af043e3a3e32886670c1d3a360f081709d17093c739c4571ce6087a744c5ed0af6182410f4e87823202d2742ce490c113a0e10d86091d0315ec2f6816e9cff093c10f4e7d8cfa115a73dc6071cf31af42f04e779cea39cc22b4e7584560872739c67d1ce31a3c306457d8d5615f2737c093010939b62be80029cd71af43164e69852e087a733c1711cb339642f6458588ae19fc2c1c5850b06000a732c15d1cc7000c730c5e10d7a15d2028c11900a1397e01f81b89cbb0ccc72dc6371cb315ec2bcc5790005395e33c8e558d7e18da729c4571c9e06e22ffc6ab0bfd19ee33d845687ef0fdc1db4e5188ae393e2ff86ab0cf539360b88e4b8bfa392635f85ec9c8f00fc0ed847d0371) (q (ReplayFast.packedGroup 6 0x70c743815f0b5e179277dc30b1df53a661878e988af715ec32650cb85220872864c3e11d21431e1ef824d1d2143161c680829cf739ec10e50c38a3613aa860c0dd217f16fc78350bd889a0b8409c50bb856a153a85cc365021d42de2c0821ea14b0d1c2888319214a11b285ac013039a05a280bc13d0142405a794cf29005542ce2008030a163019c16e813aa15f0e7c2178668a15b09e428a50ab880e0ffc19c50a98396071c18450a787563a7418c507f85de41fa852c6310d0d428e1c68368a14315542a0509f871e0da284ec3df0755426e17a8146a1330d0c31a509789a633ba84ac20900fa026a849c3bf20e13fa61798fe89fcf005c19484071fcd062e007818b02c94246007818b02cd423e0458024a11b1304244508b85b618a2844cded0686378a843c165057e059a842c507080614322cbc5970c65420e1a08318a103107c7d0507f8a0615aa83ec2bb0212049a83dc20d05720c2283cc3ad0b66194a838d071063541de32983aaa0eb0dbc18d5073807a000a838ce9d075941be252820b098141b61a0846b1e7241ae31e86868b73031419985b90c7d41a62b285049fe709347f95067812600347a1906580be0b140934621859e099c310506384e6134c28a506186f60da282fc217013d142e20884050a154176200840f019d416e006812aa0b30d6c23d5057883e0daa7d2c3811f494156031805f20a7083c04e424199d20efc672423f84820c0c11f5051801a038c81b504f86de41361c18368a09700d42c1504989ba0eb4352c6510d49411e308821ca08b3bf418c504382e6059a820c30b0b0940fe1708560a07b08b4812503b8d9a1582211c0a50846043a81cc4590a7e042c2a05037812600b22e8c58d0ba140d60c0816ca06716240db50319cc63e32817c30b0b3d40b61858ebaa01700ec805502b8b3a01d27a1c00d1e8540a62c58668a04f0efc18c50259cfa408e738821aa04300f403a501f861a161280ec42106d53e567ca8076a0370df41b45019803e169a80bc12b021940563368676a027093c3404f69801a3da2808c17b02d93ad675a8feca01f08c40ae4ff59fea0872302c17b02b618140b64fc382e63f0a806cf630665402e0978076a01311f47f650079dd60c5a802c38d1fdd400e7fd81d0a00307840b64fff8076160a316c62d063112463f484910fc53ff60ed816c9ff7054c22d4ff98d86189a78cc6751e323bca7fbc1db02e13cc601a8f309feb3a3c1d64e819d02178a7f9ce5902dd393e0ed8e4e9fe31a6436a4fef86fe0da27f6c03903693fae1a086349f3f3bd479c46359e723e7c31a4ee586823b927f4c4a70ad53f9e00b83249fcb0bc40a34fe3899a108c05283b488d314442344fe1867a11e2726ce4d1c8d3f7e1758fdd84fe097a7edc209013d3f6632883ae9e7f3cfc10d4f83852e3e0a7ebc6c30c413f56127816e9fa70b9c14f4fd187720eca7e7c423014a3e827b3c1bb1ecd3f36128821e81f73ab42e480fa9f5b06ec7d681649f97093c10d4fc9836a06ec0b2817302d93f1e1df8c7a9f8b059c0b282210376086c30081b49f8708840b34f9d849e05bc356c1731f3917c635685f09f3b3e740b34fc197a60d0c5354f9187c23e427dfc3dd06613ef676585609f7710541d64fb987560cf41ec83389f6f0f641994fb584a218327c4c35f1f1139a61288e689f6700340184fb1836e098e300821c84c3098c17f82609f5f0a5c73f4fad82e63aea7d5c341062d3ea61278a969f4f05ec5314fa5802a0c927d1c3d3076600141944fa1899a0eda7cfce6b062d15de2bb83169f3b088410d4f9b867a0c827cccd4f0786313a7cbc3c307553e562d086029eef09447bb4f9387720eb27c8c25301893e3e10481e886a30d4419b4f8d82f2056a7c5c1df1c9d3e2600883269f0f094c0b84f858b6a03127c1c24f0c193e062ee82fa9eff162c3694f7d83b205c2324c64908a53dee20a83ae9ef30a447a04f778456086a7bac27f01993dce19e83b9064d3dc60bc8eba9edf07640da4f6d86820cc27b5cf0b0ac13da6049802e9ecf05cc0b24f658a22136a766cecd08ad3d8e75483aa9ec3160c307821a9eb70a6c7ad4f5f898a151c2a285690aae0c227aec22d04353d6e14e83089eb30b240954f578d621b0c2a74f5589b63d4e33686069ea3088410e4f4f87ba0f846644f4d877e0f0c6304d899b120f046354f4b8306056a7a4c2291e493c0e1e1822d1e060eaa364c3c10d913cc60458e6d0b32013a796c22b1e4b086c73dce7b02bd3c5614b821d036e3c4611081bb02d13c3e1df83aa9e17163c36b4eef802e0ca2766c65107551b3e2bc8e5506611b261d586c79d3a0c6a362c1531dad1afe18785848d7b08640af46b585b63b32355c2011e211a8e1d18f308d4315bc785469b8ade3bba347c4331e1d1a160a686c88d0715c478a4237855e08da1bcc42f06f119ce2b78f248ccf15c4363461d84fa097218dc30b063514662b885188a2f15c428b45138ae2144a090c14d0241047e0a6811e8237053408d411d829a0472091c14d0245157e2b6855e8ac315b42b0455d8ada157218ac30b06290c661858318862f0c2c18b45158ae214522a6c56f0a990cc6186833081230544048408d82a2023225ac573096912e62b984b881c3053c07040db829e036a06ec14f01b9037e0a780de8a9f15bc2a7454b8ade) (ReplayFast.packedGroup 6 0x8c486651a5861a469280fc039203d4856667838f1779484e01e8fbaa1b300ec86c51a3a3460cba8f2c3c123c948461e083bf1659483e8d791a89f773a9c001836f0ca63eec1b5520d84560a5c0e18e7aa25f0e3c8974c4b8142312a905c03f0b051a7e2e286ca8bf708a45964185830a17ec34f5083877e420a904c0370b05481e742821aa40b172c30752038c1e08728c4c22d231148060d18002a3ff0c3401e85829d033a048fb51fd8bd247da8fdc42506d947e60ef857ca3ef08a40ae51f584f608e28f9c03b0b0947c61a08576a3df08a48c451ed807a1612826c36f209a3ce27d5c3410c7e18cc79c904f1f5546fe20f836f237d3cde1c28f36a3d73b0403b5047852e411a7ffc30d1ffd47a60bd815ca3c305ec8f051e787be18f43288f7b23653a3e74783ae9f0b3e143044ea9861a438a31ac341066218ec74b83df1ef63aa420a863506d547961df8caa989b30ec0508c4c836f0a5c0db51e3986e028462451e1849a05ba8efcc45014231628eec30d23ad476e06a80890059476606080c504d603828ebc00323ab18fc32991589e370a9c78d51d39a46028466651d187ea41a2754c3df1d520cc28e7c0a118ad47361df8efaa3970d0455f463586de18d28e4cccf014234928e3cd7d0302359a8a6c183229947161e083bf1911470e1a183bf1f3d47061888d8881e7193474885b501e603128dfc36d07063faa754cea9075d419683280609dff0f041148efe816708b4059432386ba0c8a86cc00321b2194c1d651bd807e2f4a8ddc5e9201d3bd61a183bf1de946e61a18f389caf395c8d950f3878643ca8dbc03f232146d623e85848b2f08241844027993e2bc41e0818301ae0d1c8968597004d46ce1ef8332a13b0efc1e08c9c8af70f7c2bd909ca36300fc2bb51af87063e7a8d6c5490a7d39be0498e6f010646ae1788144a3530f0483851a78ca2435a893c415224d46962bf909ca3470e0c89785769deb0c6477a833187be0cc28d0d0df0b3d3ee67dc8318a33f2fec1df8bf4a33b00141ac80308b2b16542f3519b856e08ea8ccc30b0c59465e74783aaa08b0d0c8224eeb9dd60c6a083c10700c5465686f919388fa167a8c8c3430aed463e15e829ea31b0d5c19c518b8576049a8c4c2970439461e10d80bd016546162b2853ea3070bc42575181865a2f128bfc03f052e45f62c0821ca2f7082404e5169a2d22edc1148c08a2f30d5419c51778c660c6a8bac15d2047408c2f25173839e072418451719cf239ac336815d0632119426d516f8c1e45b6318865122d70c6c89d83aca2d308ac1188baa9ea73d4c26e51678aca141a8b2c1db2021454e19e91530671458e1ee8ecca2c30d548afc3f306713cee23e8bf88be305ec129816f0be23cea8a1d143226e30928a1c3bf228545761d6841521fd456e1158fcaa2b30ccc7bdc3831ef60db28abc34106323bd47df4f9f9f3e0c628aac41f21a5454e1ec8ecca2a3057473c86071ce9453e1ac8338a29b057426a846ca29700fc14b91498b0239d289ac3df2269451e1c59145866e100419d5143878e2ec28a0c03f17ad41c61b4836d06de1054838513386d244cc1b6513f883e43fa74cce991df644ee20a913aa27b0f7c86f9076a2770dbc1b5513986de0cf42bb5137877e0f045db5135875619343258e551cd60c6c8278332a26710541b790929e2b00fc78a4ecd861e3b322bbc30b0aed1ad62b686b48c47053c311469582a21a5276fc14f1dbd42fe0a890be9f2b00f47ca4f83807e3e0a355c5710d55161e1678586a22f09a488b501b807e406a857c151215d18861518620a2430c2c7364eff86163bfa0fbc1f7224142ee18680029e1309c47845037801a40da342c56f0d093cf61868f3c833710e485d419983360c1c0cc4ebf89923afa834c4c920d119ce21c86728c3b0bac30e513185ea0522897c36f06d13d8e7df83dd1ec544b61a3831886a70dec1a9512b897611da894c301060e0972893c3c31d31449622f8516a24708140f344b783ee12da2c3c2a304ce161a890c495096d447e103911d85d6079a88dc30722330c1411c511785be02f427c816b222b037c12b86170b75444e13c8516a2230c6c86f8632a21f16fc06f510d87f60ce2311c2790c45442e764856a8d2b080c1d28694a2130a5c1278804a20f0174242805e9c9f11f47274f6f8cf617fc7b751058976116c882852b090d441625d84aaa2070e3c1b651018ba6048287fc37f06d517462e88090a1fb063c0b250bf84ea42fa87dc3dd201943e61ee90129dbf09e476f503f889a40fa7abcf570a3142fe00e81ff217e038287bc66907cf196c1f350f58b1a161a80dc1db1f0500561be801520360dac76a83249f2f0f747cb50a7866e0cec19e83d9214d36267a68d88a1e715fc1d650f1861e0c2c57250ef8386056a876c30f0616384a7b7c03d1edd28e60a7814b07be0302508c14d02a200e40254a0f947228440bd8a0e947305e40c18a38a1d7077c23e849aa1d328f41158a36a1cf134428a4fb381363ecc04e50e5841e027a871c03b000543861bd836aa1bf00fc00150dd857e08e286dc2c7040a07427cacf95037119be26285550a890c8e008832288d70d1c0c18f4b08d619bc2f150d99d5a16bc73880b501e2087231bc0050c6d435e23e8456a1ab0d3c19350d3899a43467d083ff0769433e1e083aca19b))) (q (q (ReplayFast.packedGroup 6 0x13f47e58fcd02960b4c06c806d03ea15b485e82271f0140965f69299208e369a5f6c30b258e2fb4812926b0c223eba812d147259647225f6c30b24d645145f64e4786164992305c27d04bd0e2e17a856a83670c2c74e860b071606cc7bb91471c8e484a0d9ce9d07160934305830b238211f40ed81b3204a055c75d51c1a58a4a8a1c5c60b1d3a4b1418591c1049e499c1c59195228a4a22933c30b208e477c11592cf1e5a069481251c19d3a4b1418592af239e4682723c47d251d182e74e92c50d7a31b430583e1208e4704766847d24cd182e8f18c6d052e3ebc30585ff1c8e499a8cbd07509193dde1f083bf232e3dda953c4ef24e310242755121806200b410981969e070f841288ead0c9e16dc73880c501ee3f3274ec6bd258a3a74890830b258e35d412883e11e06411c6b951219d3a1af49628c5d18fa44848238c7aa2430efc8908f76a42732bc823c0091dad3a769538e9d0d7a4aec8238d7124260a5c23e86031cbe451493852bba5764b2e23e862ca54f4b4c74ec6bd07160c2c0048c4b18ba31e423e82971cee116c2628c7a87170e2c1b68369082a0dbc74e529d87820c2c01d90e31d4d4a1e2aa92870cdd1b1e1e0838d21460db41b784150d8d4a269518bb524b30a5c92c50a78aaa13ba80dc47d2511394623e901a8d7b4b1418586bd228a39448a390a724d6184423e907318621b141288f5d185d429e72891470d7a4b1423e90a718f14a4e298848ca14f001465892b50d8a4b2a728c6bd228a4b141858e512526429c935838b25393a361278e8ca53b184423e9073253a3ebc61852939ca2473c35e528b9cb23a328e7d145258a11f48e78297228e4a8c5da9259849e4912728c6bd1ca2429c1c5847d257600fc14b86c522fa3762728c6bd08fa451c63c46bd8d7a4a4c316830b228a4a9a35ec62d25aa3944945824f0616451492c86bc9ca318b496292d5228a0c2c9578bb9052e394296ac62d0616001478a8c4a8d8f1b1c86746ad9ce21ab47f952b587c20eac12692b4a5a70e2c85352d18452086c308926aa59f0efc73a91218c22492a07fc30b22423ab432785c71ce203fa966c1df03714b2e1df8caea5930efc7dc50478452411a963c22924d648062f4861102be480410e4fad88fa3eb2823d04724d54b160048ec8a5870f0474c52c18c223f2a95fc25124f94a0e9418d0ea57b09341288dd2a047408c8fb5227a44e336a95dccdf014234ca95ccca3014a315a956cca70146311a7ecc4151fb12e9601d812f255a3ab235ecba301422e920d9c1db0cf619e433b85ff1c9239e40d986bd02e1172601d812f0b923ab274ec33706760cf41ec8e9ca56f13a41618238a56b19343298e490c2205bc7e18fcaa56735140508cf0a56310941f0836b06de1b22957cc5b0142311a956c5b701894aae69480a119a52fb68398beca553077c7ca52a7a3da2ea2952c3e1232e3f3294ac3c12529473e9529147239d4a968a38c42a547451c65852a182764a7e2c886d8a14f0f04853529d979202845ec529b8a3613b294cc24d24d618447ae5297a1be492a7e4c1db1f914a561169186a50b063c1ac929523393c46788821c8bdb123c2f69284a52b104423d5293800a0c2c940520b843e482c30752918b023f32947c67904a639247fb527f849e19e48128e4924fd4a36821816ea50317b49404fad807e076c7d68e4ea5170014944c30b1e294a1e29f82e90ad54a1691f8d971ada35ec1268ff6a50702846af5281849a409493fcfc302dd3c5633d859f0bfe184478a527d9982093469b527b86de428a726c297049a076c7264e67849a399a93cd2790142028c6a95279997a029467f5277852e45f26c9c22d1b25181e303866d1ec9497e0bd925ea4eb0c2c86b523da47a3342685cd0b0142028c6ad4d0b997e02946855273852e00fc2c4847d1c8e49ca8bec22d061645f2939c589037249c60ef8bdea4df0e0c24d4e9d875e3a7418b526da28e373a935c3c1249549a61268f60a4cf451c6345265807e0a5c85bc24d216d498e60180a517a115f60ec857ca4c30c2c2c046438a2e190c1a64f4395063d0c591525f9cb2400292ec42521fd496e1b79254a2770efc185822b227549662f68f7ca4af045c05a5255884a0daa8b8c4250a8d44ee8b885749d4f194c753913b219d494e18590728b47168c3495251a2620442927c30b1d4d03fe07f80bf043d17262e480fea30f1b2418d86330b6618448c3524d852e391a8c6c3f12319492e32986331f71484e1e086310ca23ee28a9c30b242518b61e0830b22a618b2924c3e11d99491e1268e8ca48b07647445145871a4512921c2e70289490667280a11a71488e91180a5014632e291fd23f014a028c65a523f9a420284665523d8142349a91dccc70142347291cc0a5014233d291bc64508a548d661c80a318e947f68fe859e9897312c61c52339f0a087a300c297036e180473a462d878218b2918c3c11d9906de01f81b6a45f444c910cef101bd30d69179221014630d2917c0eb014a488272dc30d1cb60cc2772c30d1dc948b601c803f168948ae18680031f5548a61e38ea6a44f02846984d5d9a1a02846ae52258072070c730522399d2028469e5221988202846294fb787063eda8f0d1e102f617ac73c91f6a43f2d140528b74a43b15942a3521b82f643ba90cc0351799485e0e18ee0a19b) (ReplayFast.packedGroup 6 0x438c9328d5d06de073218ac4c901d602dc300851b062a1594834850722520ffc264851b0aca141c121906907b24a6c35e8221058609ec10d8ec51ebe3f6430743158c021b1418a8c6d1ad50c5630083150772155435e43158c02146c26485550d7a0c54110862d04863a9a316c21b1e4a183c0dd8631232d18063008565099202dc76481530c5a0efc05b862d0cca35ac12682970c9a087c5ac860f0ca24572332c22b0cca0a442a38541082a1524824462d861618b26aec30b2221313614b86648c033b240a98c4d077e35746e38d6b04560a5c23e8ff50c0210540e190ff16cd3576185914b18db39346c84c4da1923722326c30b006e42da26dc38d06750c5626190c2839b37248518bfa83671554246406f89b6073403792c5256606cc80d83dd189a0f0418a464b87ba0c5618a91a889b7192c32691a907060f0487d864d00de073432583c122da0c2c86b92c52352136c3368d5d071e041c01c803d1635192e32683c122da17cc8d481cd00de06cc18592c50c96435c7a4838f1f8a3e44625c24f1ef919b66b180a11a29192e68380a11aad136e32683c1039a01bc004830b1d92312c63692ab07ba455c1d591d30c961944735866d1dae48f411684db21ae0c6428791c9067a3a7625d847498db193451cc3c11471312e32683c1039a01bc0d98fcb147308a45f685e90c22057c10e81a5258519360e6806f189606cc0e6806f1d3a19348f1800506164b14957824f07ba475c0d6927e8d9318f4826464d839a01bc62581cd00de002476492af0d923b5c8ef459186c241422c0d0bb07ba41da083c005020d07367dd81cd0b02411c8e24581807e42ec5f641cd807e07346ae81cd078206cc8b6860f0b0200fc14b8faf043a45f411086ad1b9116060e683c122da183c0d98009007e0a5c10e917d04423b2492d43af807e16047d74315870640320e6c3af1472002476b83af0b2231b478880091d9232cc65683bf06823ddc18a83ad082a073218ac64d0c96395473583151e713c46004830b1d9231f414b803f00123b240028fad1962116c25d903d07060e3c5dc81d9031a17f43048f110361063672a8e491e7206340b6503d86da14dc2544c6d80123b246364f77806e0c2c8d14591875e164451cc3dd239d1b261df822b25822fb22c8c2970d92411c2c846c9877e19968b78e748b2300247648cb28a73194c31983bf22d50eee29c845a875f06cc63981b3258a327c0048faf0c1e469c8b6433184420be626290a680df1b2481e806f0d92002489a83bf1dae3222037c6c9207a4b1403786c907be0c2c89a91d723ce0efc30782f9035e3f3217cc0091dae32ca037c6c907be48c436483df24260c2c7668e7d08ae16141dd85b71d2e18f451c83af23660cc421e83970686106c332865f0b8a164431291d905f201bc09c4e73849a19e42c28e731c9206a40b846c98d924b140d99213190234ec9588df28d9302dc0d983a71eee47041e080a7084a0dac1b79295230e1b2411083e1258a496e71986ad898a1ab28e0c1b30012318c76491c10366327c00283bf256a31ca7bbc0091dae496c9628f76a4b702dc1d383c10452029c92d91869eef06cc64f8f771939473e18591cea44f16dc07b80c4a4270c2c7dd83df239f00fc8eb4f8587be094478180f301f203d47c28fcc81e70f7c07983ae862b413c18a51c18d8a32727ddc1b300123eec1e091a7877e3b5c64e51a1a34e0eaa5d2c03f1e05181e6e5829707c209447e68607174a184420a8bf32326440c6e350c99c9a38ba7ddc03f1f7542d60ed816d08c6126a7ddc30b1f7540f61e09134a04b0d040bd85f4a03734ec0508ce69fc3088410c928c9f97347c0508cc89f8b2f140508bd49f2333640508d2e9e93340c0508d549d4f0ffc2844e9d98a2028461f4e8b87ba0eaa6aec3c1061642ec7534c3589060da25f6c6330ca645aa363c38f23511af6261851b09d118b668292651b91181e12890c88bdb0c2c89e41b3874e06ca113c555090d073687f8b2e820f43fc1bf81cd020e42d20d9d14700da0c2c0d9847d190e49ac3639073180d06ce316830b228a167c8398baa81d30c042b540d9897611e2036c60700da4b1495e80d9061603a41148f490436183c3088583034e167a074d14700da181c05b80a701d60c2c0748d9708fa17b2074c06d01d2181c96292bd228e0c2c0029281036611f401e8226835b06bc0d68e888d5b1554953460781d2036403692c50616181c23e91471a16411c35646078c0e468494146ad807e0a5c35e4607849e468481e90471ab903a606c806d258a0c2c07482290d5a4af4303821a8d5b01b406c80e904520c2c9138297043a181e308919324d906360b98fe081d301b43568d6d00da4b146e980b704c24af406c80050c0e37349428acb01ae451c936914508fa2fd40f5803d03be3f14465818d01d1181e3628dd1045a0f1c3038f5c8d5b01b43568d6d00da001480d926c8d7b45f471d46ad80da489a27ec37f0919089e8a28c2283670c2c00286ad1d5903660d9914709fa089c06c44fd80da0c2c95c847d228a167c8398bb0844f00fc14b92611f9906ce03692c5194d036603692c5255a30d41858297246a473c745406d83660f0474e86bd258a0c2c5f680b7049a029c075806d25a24092036c24d07c20eac32686530b6a3924354861100063e440618f8702de)) (q (ReplayFast.packedGroup 6 0x4aae0a9836325364aac55d8abd06824a8a955c153253606046b48347254720fc230883ca5371e8c3d2845f0f2d4a661068ed0a52f213c196883ea26b44d40a34d899b1236146cc83c718c9174e2e9811ea52b08c4592528f84f2134434d528d82a60ae40e84cab995608a41188dfe995732ac1158c84a51302b40704a1f84e6199c2698a1e870f0e541c35285840a07a21acc35922194a0e2e9819aa4ff054c83c51198eaa0c4c3a848458f7a012442250e7808601143db50d582a6121c10881d09e1b054c88d4efd988a31ec1268c8888d71164003815321561ef42358403080210141f983f10f861ed438f8261228a1ec478690b3005a084c0cb82ff050605243d784ed0ece135405680b9188911ae00390ab21aa116400481530f7e0ce42068357081e1f0c0cc871f0f1a31ac77e905d0a121ec493f84f7017a118467e8aa308d6334a77ec339081e1c7c20687c304f20d5c19d90ab0f7a00240a9827b250202dc06682ed04be13c488c86f3003a037c2e186b921ce42b43e284cf1df944660a9807b22320272940c45904c20974177850498d7054c0cc878d0e3e1f0c3de84590f5e13b426a80ad158631ac0c18caaa4ff103c38f840d0f861efc22c800920ba14243d884f7017a3442786c15303321e34232802315fb2b3457e824f15b509de13b84610a2d03c60788f0c811f080c047527588160332939c13d019949b60e1815e9d73002422d40c5849a05c475c80c495bf0b240934ac3951e2ae4561822d15012a3e5478adf04622a12547c22b04522a3a90ecafb157e08ac56d50c989924872861d0c921861a0c41750c9a4da43240ce86830f8549b639086830fc9499e0b68eaf9d5e0cca41ac83508b549861bd925b869e0c82925c38d20c148f62b682db1e0d48ce02b90e4a453183c7e65227883e0db2909c4cd07610c7e002831ea1fb003c87e51f9803a01ca8fac30b000503ee09780faa3cf172c07e4f9b875a3ce41dc8f9aa3c70d0419751df871e020a8ecc41f21c11c960558724a30f0e0c8c351d7852e06c28e9c4c90a1145d61159174a39f15b431451c9861a396672c816ca38b0a4c2f951c182f205622e3c0fd0b8e39b28dac24f1eb9469e003845aa04708a481151a3861a1b3a8cfc37b06490c7e18f83b48bdf01d42f7816ca08b0efc8224919838608a43d749179232278c05d8916923302f405c8918a32f132c22d5187867a0cba8c2c4cd1ff545fe0ec8604a2fb0c2c9144ee99dc20f1c774831aa2df13248c2488f8046223a8b6c36f0aed45ae0ec816ca2bb100c20483b2a2af101420583b2a27b084c04f513b85fe0bf411c513585da033c0a15111819e0512313c6270cc2106a1a6c32d069943ee86190c980161c7c0ce8720a1871ca400550b7858a07422cbc2eb0b2d3bb610781d08edf1dbc0054a4f85760a7a521c20903cd288e02a8128943f3bb428c4a1d943a28fc50f83c7149d28765118a1d0786290a511c3bf0782288a83cc2c104713b6e01c85789d0f09ec76d4263852e098c0db4293861e160a0bec3c320f23a1a07ac1d9007a0c3c0458f6f0b0639b407a85f30c063b047be816d036240840398245049605f414b829305f7112c17d85dd026d429e7a783df1b29423e8558392a0ef005c0b3504d9f8e36e46df83c318e13f1e8268fc718e941361e383c11ba1406e1fe8fd988020cda7e5c4d30d353eee1518fba9f8b13dc6694fbb84de187a7d6c07b02853e8e10b809a9f23131c1da4f8b88ea08547684f858a4a104406780cd1eef0bb412f4f5f89d6142416091f49ea30adc11c4f49847e1faa788c7ef0fe60cb43fc4f0382a608fa77ec2c304753b161ff83269ce73bf418b4e6b83b2077c6e74e47806a4a2a6aec3c1190d31b60ed8c06989b08843564bfd871a47ea5d2c38f20e11af618580f9849a03e40d68e728beb0d0c0bc85f48d6b111435a4695861a160a327c30f0c9d19962b98694865f0c3419741f7873207da326c4c71f4518d614881148c5b0a4409681148c0f076401e8e668c0311f47c540f98b0a03d685b81ab1ccd03ce07c863501ea03e4079830b227a17b61e08c7689870ae414f43318aaa14fa07fc3470306423a012c047004903e607c8e4701fe00fc8a3830b1e060c2c8da8dda81ff391c07c830b0c0d03e619880ff06163b240a980f8866303fc7238d6b039b054c76440ff81fe391c8a3803f228a0c2c0e690e30b0649ac93a8c78839b46d45fc40ff9c8e03d46e2803f2276372414b84c9061615548da8dc70aca03fc29f8bf3082a172207fc38f235231ca07cc0eb016e45140a1926517be451c09781eb0c0235c207ac0f501fe03cc1858f85007e44f414b858307720efc3078ddd06620872079c30b01e503d607f830b039a130c01f913d052e160c1dc860f1ea24a6a079c3df049a17b407980f901ea48ca2f6c24d07be3ab43279227216d073607f81cd06160efc89e41cd861617b41e0926518f503fe0e6830b0c5a2e947238297007e0c2c07f8415228a0db48a38bfd070647e46ed462d839a0c2c9328606862b063c0078166839b0c5476481cd09920c2c31683b9253608848bf462d86164a5a0e6c153039a451c31683bf228a054c185924b24ca49cc6b8462d9ae639346d141cd81d602dc8a28143074e07341df9147061607ac9328dd9233e04bc300c1df0ed107369258c4d0616) (ReplayFast.packedGroup 6 0x268c4cb8987131e267c10c83a9062637822d4c5a9120725dc4c4896b13162604482898c8b5315b448188c9133224844c989a112e2053c011842f073610fc2d492889207240c483496d873615b4189842f1212230c4be814f0ce12426222856d05b613e45228edc920704ac0208902920f26444ca8979130625b4482c3a909f208646fd4903888a15b41cd890112f6231c4cd82db09f2053c2148edc92030e6c50e837986f210bc91b48ff91fe240c4808909121a241c48282db073628742b6844509f23b72271c28709c608ea8ddc2e10abd048694181209ecb10042018e9c8d4f08c47b2817b23761a9a198c4c50661395e1878e56a6930c3422b5015a02a3d922e8c1fb0ba1446e88d85cca19702d408b90cb02253f461a08fd11ed90c7e1e984c706420c7c19350778c6e4d247a0500d82e641da79fd05d06713ade1ee8eb70666403426a8f3e9e670d047df4eb19d623edc79946cf861a0d0436745c7806e0c342e35353845237e41e08de68c430a8c10c86210c360a629a8d04d02f2362232bc26b017a03721e5c54f0cae0f2a743c56b07e20e4a2e6c2b71d0d047e05482ad1e12173408f4ea788123a9a2bfc57f07554d3e17e830503cd4b3601e92cca69b001476a534b822a043c9a4c2bb025545ee03e917a9e4b08ac0e18f24a013076c804534784f6097c17e823aa68b0dec84f42598a4209642845319821e4c640894fd187b23f4418c5343860a0c1c11d4e73868605e47395341868e060c73943178c7a18c479c904f062d4cfe20f83b4a67b0c3c01b8eaca6770bd40a24911888a244298ac44526294ce62ea8136a66f085413e83088ba33c8402185d0a66b1594255425784d205ac12b532189aa4c82323c56d05463ef20c2cf170042118c0c24399851206521c4c399092a07dc3238388a66710fc16d84f50abe3dfc28b412188720ad4090411d815610cc08e533185b2112c09d531d803e4c720f6c2fd060a07b2997c20901354cb69788ecf18714cae24390db09154ca60bc824f1d01169e1d1801f04e202a42d3532788920e5c2c74ff9829a10e47fc867288e3085423884c0a64b0c4c1e64a238592288a991c35b064d4c8613985189ed710fc7b54a0985a604e2488c4f30abd230648888c1015625ba488c0af0152231a486ca091222242c213890c922310a42178910941310cc21b842d14114c7e05c931d84d6037a98dc3a9087643da98cc2e702914c5e06381448c6f18dc77b531589f2157a047c3a5011d4a261389288a6273c8c97f5019815a406297fc0bb01bd40661d1827120314bb67358bf4a43312ec2544ed5a0c2438476a919e9b430df47f340c384a60f8c0614a93806e4862292c22b0ff114861458281051a1484393840d25da0a1c14085210fd60a34292800702a60a2c5494a8982a61c8c39a872b08c64872293d2f925fe1b92290ca890a4a1164004800702a60a2c140828d0a42100c20684090a4e033c018832707664c0498991c71b42035c767c2511d9d4c4e54f8ac4a61b37641158db09f534c347d48aa2a62308040fc87c0a61f1f5c426849310a143ee004800721f54c3654f825315c14b7696e87269b43054c8e387270e5e3684826483185460abc418530b894607a278ccdd5030635c2550c8151e321bfa549c03115852a26544828705161e44292800705020a34201840d00621c740048153019e4bbc5498a9704562a8267bcce707ba33a2544c01b05160a3438e8009000e0a04201840d0812149c06792ef0f2e0ce41938a8906860d1467b530999e2334c1158d16a60f1bc4982c01f0f2d4c0e1148abe953f09441268ad2952b054c54a8a9ea603054c9808afd152b2a4c0bd8a94a603054c8e38da1198633760c18cdc9b4305e40c0824f1b41471e8e38179030636ba97fc0210e55319e62e818118cd2b160a98ac4a5fb08a41278a90a5f705ec56383411591472e0bd8a82957b2af48e58aba958b2b1455c52f9803a008c38052f7a5ee42245624f1b8f221fbc3a487f500463c6a844d089068a0d1c6ef52f782a62ae46bc83451af92b16562817b15b54bd60768cb8a5e71e3c0ab87aaa5e309341278c46a5db1e4c0118806a5d34bb43f74a8982a64ba4977802315922b5c5448abd23c22bba977c793017a1e7a976c8070f2e20ec41c80bd25be02b453e92ae922f0ff497592e9122d4bae975881101721de2975c0bb017a1db2974ccf31a020d1c54d491787fa054c48b879710764b7c6648179153529f60bc8a7ca5cf086461d52e5815a02a43aa52e3991a326461f8c8101e63142970c07d1db14b7e66c8ce307ba336a96ec71d02d61c8278dc7231e361fb296dc7b100a61d3296cc7ab00a61d1296bc2a705620ab44b452d592aa10bc4a74295852a113496a52c384fa4b0a96ac297253f04dc94f855ea5a7111c226886aa5a313541398514a59f054c11c52cb85c63f72963c2971abd4af622c8009257944ee7868153227607a2961c2ef04bd4b061ff83ef1fc6051295ec40708020eca7efc009019a3f7c0694eb582f247222d2c1c31d6915461cf8435011a154436185a4a5770ea45208670a57306643c852b5815e02b438b52b388b2054c11f8285256d4ac60a98c5f18ba318435e8c369f17054c0cc840f05123e2a957c15318ba31845408c67068e06043cb4fc58012033c0a9885910a61cbc40680bd1f89)))) (q (q (ReplayFast.packedGroup 6 0x103428e83b306720c9c01882d708922b0c3fa87ef1b124bec57391e515e51126003832702a6008c9a8883885af001c193800908b20ecc24087910f3a1e5c056844f08fe1e6212dc15325f20e7a12bc0a901561fd212ac41101e2054c290826f000e1c8c38e8255042e00ac12b8ac3081a149a12ac0f1046a120422c825b210a1cec278850104aa1114398425b81e2148411a82d704b6156418442d788b24212137c215032d095e28e823484ab14840a9841104ba44a4391873b0e3e0b3417582ed0982065c2b682ab0e421c6c247871d03e6052c2b1826f1d9508d6240852108b200240a9850f082210242018529081a45747c284cf04c211241c1906f0c2e08d439887230e4e1cec38f8721088a13e415581f304aa1ad451b8a3d0452289212ac339000e0c9c24081530962123c2608217042a11fc12a423584c20ce400383270902053c11a880d0f7a214c3fa885f0fb202f415581f325be076c35a4235829e098419c848105ae21ac3df88110ff21f74155826b015a07cc12b932d0c2a08d216bc14f04c212042588629017a1fac40f80ad0ada111416b847f101118a60a7826125be18a43d887cb0fd6207c15581f305be09c4056856d218118a630c80ad10061f2427c816b19fa34448368d068c334bc461d461784c2210c41c87ef100e1cac41d80ad017a13e4623444988fe0da21bcc3970ada11241bc4467879a2af41a383431b1d0f3655d8d87030235a21cfca8b23962a0216bc39b085e4c9212bc56d05be3c1a12ac03304aa095c32383cd05ae0e7c47943cd92f627844dc815715790e7e16b8a07140a445c4d742d7957a4bec566816b12ce055c4d54257873e0f3412b801d05ae2af497d8acd15ce05ac189896502ae26a216bc01d05ae269c4b189b1015a0aac2b682db217d0b5e13a82d702d644545638acd159202f4233906b1ed9095e13a814f0c2e227444f88a5115a22ac15582d7017a48f430c82568c2f008c55e92fb159a2b9c0b5831311410f361e6889b1146229c0ab802315790f3600e83cd136a25dc4d689e7015a0aac16f856d217d0f3655e92fb15ce0c4c4db815712f10e7e1cf88cb11a2238c44488c311c223ac16f826f085e0e6c0a882ab239d0e7e1cf8883110e2214445888d02ae05ac1898d68873f09a40a883cd11aa233447c88c511e20b5c2b682ab085e0e7c31443cd80422af497d8acd15ce05ac18988ce84ab00cc3348255116222fc45a88b3117222dc44082ab0ada0b6c133842f073605443144255879a095448d8939124e24dc0239018879b053c44888951132224c056842f07360c4c2b683cc84ab09ac0a786170746095405e895d12424b54497856d05b60aac314461784d6053c48e892912822524155842f073e15b484542558746007c98e8abd0b7617042df86170b1a024412a8923008e254a12ac26b029e15b416d923d215e0954112892a8cd3247c4aa893b12b222ec4a18897125a02f40a7826b263a0aac2df923c8c8f191c44788a88c8f008400e88f28bf735cc56881831bad16a62958f19159d14ae0bc817b15f1137e7208ca9078638d226ccae9151a0f1c57f40f19d9203c2228cc8319120efc63f444f862631fc64a8c8f192208ac7a68169001e0ce4543834519190a366c48cab02f64132145c3a905033194652822b190508ce5af85fb16f503c6078852909be116a078c5490a1e0c1c1818265051a0a1c1458281098211fc240848f08b6058c26f840d0806102429983210a56133429880f1089e114411989c31266271c4e589d51376273c4e982a5059e07e41cd8429062610ec1d48a410c5108ce2d4823313ce27a44f989eb11d613644f845a992a6257c4ac894912ba22fc26cc39b062602b495d423383f2055c26c823313fa27dc5018a0113f60ea41898d84846708641678a331aee36043108233078e03ac0548adf1229136647c88fb11de23f410c83131aed11460a788eb11ba22fc4778157043228c2227c5a909b2113c228864709f243a45294647829e22d447288e902ae0ea451a4451855611142b6845103f21ad42c789df13b2276c46f839b062602b4338458f8ada0b5481d8fba88a315b422885610dae1b6431581f30b1e191c214842f12ad191e4a884271299163e2b6858f264e0e6c4a5906f1249114616a82db1269113e222856d0cd2158436b844f0c8e24c449584290736163a227c14f089e114446888d711b20c4c484464783f2111433485610db215b431582a511a6008c323466985aa0b6c4d94647888a15b42b086d30db216fc31580df054a02f44d944d98ada191c0fc84d913a2272446d89bf087e10a41cd814f05aa0a9431446478ada24f44a792d5117a256c16d839b029e3daa26cc2ab03f2055c26c89dd13da239c16a843f029e191a26cc56d05b613644ff89f911da10fc214839b029e18a226cc2191aee36046bd83bf07561a9426c45a98ada16a44f189c5140a23d44fa8945029e02b40fc8157046516a62b684450b5226d44de892911aa0b6c15281f9029e3ef22d4c5a9127e24dc4a18905128d16a615581f902ae23042d489e10cd223ca460c9e511ee19a60a786b48b5311141d48d9b146a13e44eb82d50c8d03c64b585a9121a23fc48188c125ae053433488c9124226844c2802301e119a62b68445120e0e6c4b68669118e247c2df802301c125ae4bf8975134a) (q (ReplayFast.packedGroup 6 0x148445f82d701e21de43c5876b088a06a41d9877503ee14d43b7840d05aa0c9c2af86d30b7e104428f851d019a1c6c6c4904d22524a240bc81970ec907de3c5844508b2151c3be82bd05c60a7c21383a904ba03ac20c80b707ce198a0d4c40912c103c64b0852108b2143400480f105d622f2078c9610a421164286800901e20bf445e40f1a5a622fc4b0852108b21434278800903ee03c429a82e3053e097418480eb021e02dc0f888b70fd21ea416e9337042604dc43c87150bb6019c1d2858d011a01047ac40f183ee258445f81a925a611642a3840d02a6148422c850d0012001c208851f0812147406680f107660c9c1b291290916065c0e887a90f2e1e743cc80410ada24020fbc8bf12c20d340d4896108b214342908389016e0974171840d059a05cc45f822308f2258422c8547081a0ce40b992d30296054c16b84f10012001c84083650822102428e8325006207dc2b691bb0d9a23140fa847326a241340ed84d888e720947dd87f48713258428e8961117e05cc0048007069a103423c90811daa104420480cd00621a7c54a883900461cba1a6c51f01e1088e99a84bb01e107de00383251092210c42f8313115d06a61b6815312c222fc16b84590a1a13c400480070a6a2304166830105d612bc04381a90ede1de43c587730ed61da4222855f09321b5434c81f70eca07d42c78a1903b228ea0fbc52102a6065c22e846f03ee1e020d4c4af0a42054c96981a91da2065c00d845d08e611bc248822323761b4c36a86d70c821a642ee834d0fae20dc42683a1096d0d361c487dd0f9e0e5c1a64389919207dc4164223a5a621ac42887e9108621e4038838883534b4c0a584af02a60b5c11186e31066214440187a90fd207d403881a91f76175450480eb01da231e56f87608353054c50a8a171436055c0d48e4e8447052c0a9856d23761b5c36685dd118e2314038849911922fac5fc8c070fda1e5411281750446187a462c7c90f1e231410081f90fc612043d548c980e212645048297180d231e41187f30f361f5c0fa8fba918b1f347dd878e91871f1c0ce87e89183116428689610a42097400488ba917f258429084590a1a00242a082e3117b097445dc411019922e60848a4e916f4b4c170929e851b054c3d1883d0f820a343fe4491a61e124424c849510f122d60a9919a916715cc2b88874915f054c23388af030605e46dd48af82a622bc573437988b6400c3cc879b0f3a1e5c3d4804106f122c617982e50a8122be97d8abc915b0b9c08581469157080425c48a980d24cc2453cc3914fa30da1c4c32d07112296171825e913b008c13a84631e2e2bcc5588adb15ce1a7407985c301bd220e2938a94873f0e7c4418c6685f3019c6144027804e0be415f889c914304b41ec92eb017e1c9a44dc2110981152e22692a10ab90f2e361854a84df0f84129881081f72f3c5f78bbf01e62fc2074c03f01f5009e01382f90aaa13142a082b71135009e13781b30aaa12241b784c509d20be414382210a46104420684030a3a03a482391a70d8a116c2508569097a0c9c19d825f032e0c247c280310582009c3cf88110e6220ec429875725ee4c040558ece804f0f2c1ef83e1214e38440138e2c87970e9c33483cb07ba3d3c54d8d0119ce33cc0c18efe87972a8c6698d11268233f2137c3cb0d8a0f6426290470766469c0d9855509120dbc27482f9050e08842918411081a14741378031064e0ce47c288a511420f8c57b8d9b1c724d0470c48a59996336c451ccff19ea39cc54e48a19bd636347118c9923c2370a074c0e90981227e22183970ade3fe21e5c555098a13a417c84cf0822100c44f82c108b6214c1e5873101561d5a44fc2f9113b13142aa889b89d20a1c36282388797214c43487bf056610c41e541fd83fa0e8425c48998046225e1e68ae702f62b1a44ac565197d1f868898ef101b90d9e20f83668e231f84997871091270a5c448c22b1ea639d2447c233045a08ac59046c9881a0ce2265c4cb076d041e18583411dca1b2422b40138026054c083800a911b081c17581e891170fec8e948899ffa392c8044887a37e415a442c08323560212441c179030631da440cd99045a35ea334cc3f0cd2311a34fc69f188a33ec1e08d0c8d3f1a7c62083c719e91ad60c18caa8d4b3344662822d186d1a7e1e183bf18791a163428973054a2702342c2b3055e0aa44b446718ce2267415589cc8ce30acc157896e8cd30f746204553a5121a7c2a9464789ae02bc34246298c52191c2188433121d191e314890b0872282a314c42f086a10dc48946158296053c50e88ae8ac701e47f244e3845208c4677444fa6a22b0a078c0f102a608d416bc2c309c508d607881530a4209bc2408007046a0b5c201840908221034391871f0e3a0ce4193872b00620a3216bc1530a4209bc24080090806102420684490f221e7416b80ad0a3a3e1429782610f2a4bbc973879288930354003840d0062102419384030672054c12a88390f7a1fd4146c15708cd095606a8007081a00c4204832708060ce400484590766148412a85291f0a0984146802325d10a361308153073e2b1454a80ad153e1faa12ac0d5000e10340188409064e002422c84030766054c27f851d019e0a34224904d152a1fac1268ac4846b03c40a9852104de11640048007046a095406a84030812) (ReplayFast.packedGroup 6 0xb5607884590012034c066827f114a15042aa82d48837230c4194419905e06743f242d581e2002406980cd04fe097c18082cd114a3f7c05b8295017e07dc969814b02a610449a3841b05aa0654227856d09e620bc3f287a5052e1062227c14b10661fa443e87a9052e15c420cc1f526723eea1f3c3e7045208ac64e43e79b26318a16ac00901c6033214cc153050222040a9822905010a5605f80f10012054c14a829907ba0b5406980cd08220f9c9a384191af637e464182310837200c27987fe8833002405f829505320b54066845922ad0f9e07880bf052a0a6416a8009019a034c13f88a508b2428216ac3dd07c600248408ce885330a5405f81f701e20b54130829906720e24206834c871313cc27b881e869b21f427c88168533098467382991142207c2798411102d0b5614a80bf01e200247ef80cd069a0b543f484f308221f9216acdab03b607646f7841b18010a5605f80f108b2002414a82d51fbe034c06687dd04fe22942a08829069a36ac0ce81db0f7e0af46f742d590d6098440884f505321b24433429999ce094c6d5429583ee21ac05f80f100124204003824704c2204427a88670812104420688530e6220ec19380b919ca09041a08cef0a4633aa123c4590012001c0a980cd0816103c07184112566214c1938f8b0ff213b4227879e83df0a0c45a41098342115a05fc1f725a603c400481091b6a07bc0698cf125d60a5405f82470e6221ac8dd86d30b16001c205840f08220ce4193883b10ce37cc6f483410a2d0a5607881f7021207bc00480d319e220444508459069a37cc1ef91571bf507be07881091b6a07dc22c800904c202dc7ef80cd04fe229412f8541059a07bc07583e701da3f7c05b8db525a6231c8dd86d70bba04ec0ec8adf0e8907be0048261019a09fc12f82fd059a229405b92d3116e04dc41985d7259e186c40182a3053104260fb80f10012042414a82d507120a44004845907664b4c13081ef103e204445091bb0dae177420c90bd096e0f7c1a692451b9512de9228dd2883307bc148800908b20ecc09784191ba6309c7268e891c7a074c20dc38f095d106601f8291043e0a4c30742d58012116408483b303ee03c4003824301a60b5420c80b9017e0934398841b01e637042078326883707dc96980f10212002412180d3083202fc43591bb0da21984429927d084a2184213841a8833002422c83b305aa106493e88b7084a21ac42f83a910e1106618781530a690a56004845902120ecc0fb80f102a60a5412180d305aa1064187927d096e14d6669914b004e345a25bc0bf052e20a220cc45922e10d3620783388567009c659429588b2151c0048109076603c42128295061e4b1c36f429588b2151c21281f701e20a5469b82b30c0e076445b8cc11fbe1fa2159c4590a8e1094078800902120ecc6af8d37082a07dc9698bdd228a355c1598a090bba1b5c8dd881f04c23f7c04387e9071e076c6b142b39066431c45b4295852e482a084c1f702120d3420c881f10222014159829488e708ac28a441981e2002493a826087cf20cc3e681db03b2152a1a6c0f100120d341c4c38901a50d3608481f701e207bc08480f104c207dc40882b3881622820f7d2d304c2207c8dd86d70bba0b8467188b7027603ac03281d908321f2a084c1f7029603c4004815304860b64069847310d602fc671824507ce042407581ef0f8e0acc984834d10050ace0a98cd3037a289c267855510fe0acc7eb854c83df338c0a982b909860bfc18082e503a21fa40b581d90f522f2c0f78ed082130a441dc92d3198204dc7e785d70bb2343c361858b096e133c08484e10a2a21f2084c4590a7e21fc084819b0ec112de0a98cd308b2345c9848ff5112210548d643e788b2054c2a0883304320f9c401447387724b4c22c815323761b4c2c584b719c6334c45b8473048a0a542a085491126345c2708515105d12de05c80bf08161cc2239d2d323761b5c2ee82d902a6338c66988b7027603ac03281d9069a106424c87c888330b949a7829e869b054c15b829f05fe08e20fbc0f102a61de43c581f70eea0d34130876d05b613e498a86d30b7e106423984b70e364bac135865701be338c669817904521d943b582831ea112de0fb840b0ee91266114932c88e71de4130876d09f211cc67844198ef21e2c078834d04c21db427c81f70eea11642a0841908e74bac205871a88330024003876f04c21db40a98cf104321dac1f3c4e7047d0d360fb8775001249d215ec481095507de3c5877901e2116400483b907660af40fb85470efa0ea41a6826107133dd4452434d8ef20024069876d09f237ec16acdd3049a343a15ec78b0ef203c422c80090a821e1c15e8521114a034c3b684f905aa133c26b88b50ed50b561dc845902a60b547a884ee857b1e1c1dc877908b20024274878309a213cc15e82d52596034a16ace071bba098468b824d0ed90af600480cd0e3609849758d1683ef002422c83b907661de43c580f1000e14d43b782d503ee1e0c27989110da6162c2df92d10ed60af4066871b04c24bac85682791a1e0f0c06e42bd87724aca0fbc78b00121de407882bd09f207dc3b642bd82a60b5c3b58009000e14d43b780f1057a034c3b6821919e24bac208871a857b002407881f7917609820d4c19d0ecd03c622c8009000e054c278850d12c2))) (q (q (ReplayFast.packedGroup 6 0x13b4003832702a607dc6c48467107107de0a9839f08b213b4003832703ee1fbc35a8ac283ef116427692f7115e08a43fa87ff078e0f042328e3680b71164004805b019a455c12341d582a607540c0818317bd075e0ec81df1ba907560a98be902f22fda076c0ed18da2fba076c1d903be36c202dc779017e11640fc805b0ace09744088509052a07e405f805b0ace097440885650ef2075441482d302a603b46628cd519da076c3ee81e9250a081c104820b0f7e1e7c3878865038209a40bd866481db016c0fc80bf0ace097440881d510521de410c87f903ae03b493f875683af0754414815308b2016c0fc80bf0ace0974284881104321fe416b85450aca00240eb927f021a22540ed913b0fb9075e2128cb680b707e40ea88290012054c130881103ee219c151805b04321fe414b820120f2043202dc1d503ee219c05f81d70a5a0a8c4148869055215bc3648261102207e43bc82d30296054c6788cc519aa339c12482a701d603b43ab83b705aa175430f81f1037a05d43df879f00b6065c2378486876f01940ec87dd05e63fa40f38209109601a438742d5807e0984408877926623972153c42519710a8e130844e852b02e41e541d784c2204441487790012218408a81d7054e0a8a0fbc261102207e40ea88290ef202fc004829503ee14b4430811503ae0a9e07b92be83ef143c13088111052116443482a70ff213ac10c84d303ed0a9e434877904c2204405c87310a1e20a422c8009081649fc42984e9021a1d5c26880ed257e350a14ac1f903aa20a43bc80bf00120a8c29682a7052a49fc08692f50ead0a56434850f08b20a543fc42a784c220444148779001208643fc927f021a1d5c07682008547098440888290ef20024430811503ae03dc100ccb7049e33020fcc77903aa20a4169814b017e1164003815305fe0c1c18182650a42219c0fc873105461fe413d828310224bac284879f04020b5415382a505521d5c3df886903a2014c240802b08ee4c02100c1f504021f74985886485ab15c40a9862b0c461aec00d930108ba08fc2678518854707e4398852110ce15c418382ff0ef2075441482d3017e0a8c16a826104fa13c42b2879f03d21f740fa8edf08ba1184260886485ab08840fc87310a42219c0ea8829017e116440892eb0a1208640eb852d10d20a56275909683f3148443381d5105202fc22c827f050a204428487f90432075c296886909d6134c67781f79b66094c70341d790521de40048861022a03dc6a28cb904a634aa0eac0bf0a5e21a40ea81d7052a4bac39881f90a420a140fb41f983aa02fc297886903ae0a549758731099e22d43fc84d70816214a0ebc779017e0ba429d8861076e11042978869085607e4433852104ba204416c82d50ff20abc13381d685ab0adc96741f983aa1de405f82e90a7621841db84410a5e21a4215849310224bac16c826d0e6207e40eb82a1055e4b3c3fc41d78ade052c2a786c10d961754315813903e201940eb82d483f315bc0a5828505121fe43cf82af0a9e1b0436585d50c5604e40fa81f900ca1f7489187be892714bc434856f05d2052c130912904ba09f427885650b9a07a4132827f0f3e1fe43ee8731055e0b740fa86552159113e97583cb88221cc214ac261225213fc2e681f790ce134c3fc41d58ef202fc174853b10c20edc297886903ee075440884cf05290ede07580ef053e0aec3ab429585b2110421583ca83ab02fc3bc81f7102207540a98295047e1fe214ac153198a138c61d41f78a762184297886908560ba40a5845904c244a412e84ff0aca17340f4826510ce1fe427587dd09a60abc16e844f19c1075616c82430a76218429788690856002422c83b705d2052c3708153052a07dc12281d51e061fe498482af0aca113c11584d719964684667444f8ade153c68986cb03b618ac3ee81f103d1075622088690856133c0ea87f9056e0a7c07583cb826e0f2c2eb41d5899e21a42b7814b08b2088415784eb0a9e148436086cb0baa18ac09d81f103aa019416ac309269e1f720fbc00908b214ec1db852f0522338c66d85090aca148466f847d05aa07dc11084ef07723b3216ac1531986338445a8524852b002422c853b076e14bc434829102a6093c6618cdb052a33841158e750ff2183c45a86510a420eac2688866852b002422c853b076e336c297829103ee088495341f7843a183c32883ab01e30ee401340bf88b200240a980f1017e0a5416a886b03ee0984408824f04a213d44338521089e1fe416b85410a7e0a4445a841509ca0ecc66d8e8f0439113e130881104a2054c127849883ef07dc16a886b05c20a5496980f108b2002405b8fdf01a603343ee827f114a15044148297033a04dc3df85dd09021b5c43284930ac10b5614a80bf03ee03c416a826107120d34270853509f2113c2aa826107120d3429a84f90a9608842278459081213ba2a5c4f907120d3429081531ea21faa29ac26107120d3429084590012207c12782510a6a200c45a84e507661b2496f453582a6126624c8cc289c302fc07882d504c20e241a6829508b2054c2a082d709c2207c41982191005138605f80f105aa09841c4834d08b21b240a9854105ae07dc00484f9089e13841d98411096f098440687eb11421c9c0568668889f098422c8009000e104420688a108120c9c1d9869f1019) (ReplayFast.packedGroup 6 0x102c1938153048e33c46698d0f19fa19a495983c104521fd2123c00708160c9c1238e110d7a37ca123c4590012455c18683df01f237ea120d2df0482372c1ef8dd284830f841f18dc283eb093c1298cf6826f103c066c13722f20b4c05f80bb026e07e422e805b019a0024069824108f611d410a82a903ea0aa41698137048211d405f80bb03f2016c066800901a60a8c1368246854704dc05d81f900b6033400480d319e2420467b426d849e341c94b8fe909421f940ed8d1483eb05cc0a984f704da33c46718cd31a0e145c12586af0baa07d438d872b088e0cb409d82a305bb00f40ec85ee83eb145c35c85c30d5e054c3f080df0452006c0fa819505061daa154c0bb0e4e0b4c40b827900b61db42238241100e04dc23d8475042a05cc05f81f908ba033400480d302a60aa44058fe909421f2c2b5839305ba0bfc03281950276006c88785d88553054c1968ce7199245d4811868284830b4c05f80bb026e07e422e805b019a00240698007257a0ecc296853b080e4c8c1b082410e4e205c406881b100a09e4154843105ab13447ab424188b213a496f82d51f520edc12088591f8a217427b817909a6341c8228cfc84830b5412083bf049e33f21dbccef049e345a1d9c05b0176033405f813703f2002406992bd25be0b4c22e800702a60db41b5840726460d847f4836f07660b547d483cb07521ccc43687df04d613dc0b58cf1076e334a1e5c8591f8a1cbc27b826d02f233c41dbc7e11dfe33f21d9d2df02a61db4409880d096e0ea411088a319950b56687824f19d10b4e05d813703f2016c066800901a60a52153c1e903d60824041429588b200240038153081a1024991852306720ecc334823f0d3e1fd427186a483f3116428f8508826f016c05d80cd0012034c22c800702a604dc29081f90a3a3a9c20683b3064e092434f819903ba1e720fcc521019a00240698459000e054c206915d0672102496f8327049206640ee81f90f2e422454b4249800e054c89041f982a606640ee87930e3a1e5c7d4824f122e0d0c67e413780b602ec066800901a611640a9850903f204dc0cc87930eca1e9438e82d909ee09b45518cf119c6334c0fa85bb0d5e037428a8229099e08fc3c841f5888e175432c813b07d200f40ec8eb4826f116405d850900b6033400480d3026e07d419c8247a1024b7a09bc01b03f2116405d850900b6033400480d3000e054c124829519e2091c018802d0426065c17f826505060a9c06f85c30d720b4c09b881708e61faa169c78308e61daa153ccf10e4608a46234137888e092c97f85bb0baa04ec03281d9026e079c3f2424788b202ec284800901a6016c06682951a2233c40fc8249003602fc95e83571a1e341c1ed82470f261d943d2871d048a04dc97f424787b60cf400d81530052091c12282d30f061c6c06f85c30d721454267822b054e1daa169c24507b60b4c23687370e261a1c97f863d0b763ce42ea88a885a709141258153026e4bfc37282a30bb2162c28a84cf04561c8c153c2832686065a151c13b216201a43908fe90e5904de122824b0b76170c2ea86b9027604dc28a81d9052e08ac0b68e850439091e3b68727102e091c13c9312852b006c0fc84590176142402d80cd0012034c05f8295257a0d5c67b824f0eda1c9c40b8793088e09e497f80291e46091a14ac0bb03f2092402d80cd0012034c05f8459000e054c19c8031005a084c0cb8283052a339c67583dd19d23e841d9852d077213ac67786a718750a56127876d0e4e205c40387eb045208ac341845f102a130425184a10f96021c40580712301092600d84590a12016c066800901a602fc0a98cd3198a3334127876d0e4e205c3c9844704f24bfc28885bb19a2175412382130052065c19c82831e9e13ac665852d1f41091e3b686ff21621f2c1798fe9040e020c0f341f988b202ec284805b019a002406980bf000e054c0b981dd005600c40fa81f919a63314666824f102e118440a82170982128425187cb010e07645de41f98012034c06681dd00361164284815302f605dc6888ceb049e1db4393881725fe170c35c8519099e08ac7a441f5801202ec069805b06ae4af496f41dd952a07d412440cd91424bac38d40bb80b602fc004800705de07e418382650a4209f413d827f019a0984278856503d202ec95e803108f613040ee8246817711640a982a720b211ec203836109da02ec34f87f50f3a1a9427188a68177054c15182951b1241340ed84d902f21d9405d871c854f116400381530982091c0ee803106ba101c276822505460a5482681db09be05ec6c442958eea02ec397422588b213b40a9869f0fea216442b86a508c232aa0eec153052a16a40ee8a9503eb05e466e41dd941e22cc15181f503b6077415380bb0f061dac3c084611b5e089476f42a791661c8c39b873508c209dc6d786bb044a18aa151c76901761c8214ac15304920a8c05d87830ed20a543c042a382a61cdc39a8721052b11846ce81db1add09260a98a9519860604666424782a61d9438e878f0176091c66781db1985091e38e87910f4a1164123929b080e13b43ce84e309aa3112123cceb04521f820fcc0bf05de1164004800702a6097412f80cd09fe103c8ab840b01c60ce495983271f1613b423d81f70f4a1e443ce87971586362426a8cab26a60d1c64a41f788b2)) (q (ReplayFast.packedGroup 6 0x9640f483a90e3a1e443cb873f07ce02a41a28cab255d0ea60a9839f07021cac3f780a90e9d0e060a9802308ce1ad4391425988f6054c56187ff0f221fbc3f68ac508ca0a5c55841e982a642248e3879682af1484066805b05fe00241818fd3222209ec292827d028e0c1c22c8153257a101c09381570932151c2a4838104b20d9423f84a903d212d426f84910a9613846348c871126315a12cc007080e054c1b4909f00f601fc01584b509be00745614157819a016c17f814504b2051c2b581570a5a440a1c0c407000e0ca4242838082af016c17f80cd06063f4c0a38f450012444413e8521225609ec0038407024e4af4292830702a6427c76a837f06c6074400d802b00f208942af83a902ad157e38e87910f3a154c3d34225a09a08921d4c15302f63624112c8250f7a06743ec4157880e14840a4883109b210e20a4c7ff0e4620043fa928f0e9103360668149080e009a0a4c153047e49740a4401d8e5e1e7400e870a829305240668521044a0e042038fcf01d60c0c095811f89863f3c0a9840709c20a040758425023e1e7c3ce83a90f41047e20384e109b21cbc3de875510aa055c21692b1016e047a261c1530ffe1c8c3c887af0fea1d249a882b10d1d0e0600384070a420c0c183815320b20ca41ae8c6b0702027c09584610e461e443a48257073d11860a984e1073e1e943ce86f10e7e13540218b2c844b03342038303060e116400390031d3e116418183072006033402d852102920a3c2038fcf04ca0bfc230826109e225842b281e9096a137c397879d10b20894169885d0eaa134c3504225800e10ac240805308ee00ac26182248a97054c6578e030452368a26fd04d09b21c743d2878f015a13540ed8cae89b341340a98d8926a205ec5618361195512d620381530f221f243fa93511b1241340bd81db09be0d8426c4461819a016c2908149080e3f3c18382ff027a079c25a84770a6a1ffc3c887fd0f921fd4230904d03b2450c608453588ee054c28a879d10b21f6442b8461195635bc0ec8be88a2b054c6c4904d195645a40bd81d90f1d12d602d813d016e1164181830720060104066840701d6001c240848305a618a482a801b096a13e6391872f0e2e191c39c44b58a42099406f85bd0d863af425a8749023a1fd225ac11f0eb6199c3af42a98e3a1e4408f873e819b3f3c2908303060e116400482a9019e09ec2098525019a400c7d283d6819b148400482a9019e09ec292805b060e052409e8fb305fe079c12c80b708f6001c0188339096a130427c85150e3a1e7c3cb879b0f1e1bc400f80cc8a2b14940a985270a2a2b0c3ff84650fdd145619c815315de487478844f980b6128492a847f093112d61838fb305fe079c290847b000e00c4132854f0a4e4c4454480df0b821a6428a848f233e0a3427c84b48a2b0e4c2b5849108810aa6290814908f63f3c18382a90826145413d82610aca130429285350a9610aa2a7c47b000e00c40a9871d0f221e5c94d86f1003e48722a5c3d71f4a3d6229ac5210a4a0c0c18384590912121c801838107ad149622c855509d5145602d82a92262148417f84590a1211ce287856a855314840a4805b08b2054c24c85050aaa098411f828e82933f3c29082ff00b60024003827d0506033c28a849902020d342aa8519080e0f5c192814908fe11d4154807b00f211ca28cc009019e116428485190a4a1cdc391872f0e4e13542708efc8a4b148c40b87eb101a13540568cb28a47054c05e8ce30c324c2412b87488a33002406788671022214c3fc84d5256a3bf228ac00904fa033c22c85210a120bfc02d856b2262143e1c791fa89f311dc95592fb2545138e29082650f4a1e4439f87a725363f2a16ac7ff0e92200434287f508660b5221cc52104ca1d5442e88590872134c7ab44e1a56a4b9439744c382a62b0c06b839e8533054c35282991ace09bc6bd429982a61a9414c84c304de317226bc7f90fd607d412044c382a62204352822d04de35ca239c4ad06721164284834d092211ca119c88f04664a545aa44b794b63e9c52c449986060bfc22c85410a7e042c14f43cb82022b7a1dbc459090a150429f82e70216130a081c3cb076e1eda080c459020604042a3449380fe07aa1c4c2ed1fb90d361c4834d10cd11ce0a98e051b4a38c465882291e2111be1788f8e88c7054c2d48153255636721c4c38910d613d4408445f88be21d4231883e88bf1184232883c889f09e43f0444182a62b042958ace8863002400390c288570024296852f02250f6e3a087af01521c7a1dbc3cb076e1d021e5c3db00860f2a1edc6e9008e1d42169c45902060b4a1e5c705076f439c02486f287671bcc00f871e84b3116412c43878f3a1e9c39f86470f21082e10581e88553001c0a982a885a704042a242a9851200b40cc406b8e9a01ac40d42a3859e18820cdc24b21e904de1c384290c9101ae0cd84390ba501a6034876900d61bb2034c07100d21bda066c32d00d629ca05fc32d0c8502ee004908080b7016c05f8459001202ec06980cd026e0ce420891570a12090412381f50dba09b413783e301f237aa136c4590012455c12081f5100e001c20583270822054c67b826d199633fc67a83411a1211ec33481731d0109b6406845907ba0ea46798813077e14b42748d04848f116420885090012455c19c8241000e) (ReplayFast.packedGroup 6 0x1d22111c0cd0012016c057811f01ca031c0fc844905ea116428493170e46104c2768791046a088c82c8477041612d211ac00706ba00ac23784b4844702bc003815306c60e7c19482570e920df409241f985ea104427f9110818f016c066811f01ca116400381530a1a2584063840d0812147c28e832702a3092411f819902821fbc3fa87910e4641346c4839f113205ec1e083c71c6d05060a98199047e001c1938ac303d20f9c0a0883907021e720a0c1531b124d4465583450f2d039622c80091eee0e2c067905d1e7e10448ab840b01c64acc0728f8b08f607dc3ce87a50f261e7c3c887a925a20b6c7bf9314823f02bc02d845900124cec0a292430a820bf418082ed05e2151c2868415023e420411a8fad06ca05040a881f91bf636d46f98cf103b60f7c3ee41f980b602bc9218459267615040a282fd06020bb42a3811f0012420420a82351f5a0d940a881410a1a0f2c003815300be07440818b51167e39345b74151a6761164286800702a603941a6840d08120b5c093906503a2040c0a841418012420408f845900b602bc99d92430a8e10540a282ed0a1a15040a08223079607e211ad33b08b20514176850d05e2050c4428369144611fc248814103f2088e1118d6283f3054c1a682d703f1088e6ed8e311a2a38f414b90c683f311642868141000e03941a684d7081a102419384e118f2324c35e8c42828338146768df704de36c208fc05b015e04068a28142815f016c08f8101019a02bc17a82c522e604aa09fc56504bd047e05780cd00b611640048153023e04fc206840721ba13b40a081f920d23ddc067851922620d320fcc141027e101c22c840d019a02bc0a990dd09da47ec7e7839306aa0d3c1ab92550332120c1c44141827e101c20680cd015e054c08f90dd00b604f41c3413f823e02bc02d833903f2102409f826d0c3e0504111856b2072121492a42238672047c0fc8409027e143c30f413fa3f6033402d8009027e04f4067839320d2097a0fcc339023e02bc8fd80cd00b600240fc813f027a033c891839304be4954241933483f303340578153000e047c86e841323f603ac02d84590c3e050403d825d005a4a64111850d03f2147411a87230fea09543c8423582a61384154839f25de1c72111c0af019a047c00391fb00b6187c03d802d2532050420980270a5211e42e984a10ad5047e05780cd02a643742078339082202bc7e7805b0532102c22c841109da001c2078327027e04f407191231f1611ec0fb879d0a2a1e42057cfcf08b2054c2ed8295023e10941118411081e102c0718f8b256611ec27681f70f3a1e7c39f87910f4202bc14542238bb6002402d8295027a47ec08f842502260a6c1c9813f016e03ac066800702a6033c12f84f120d245bc111840d0812147c28e82d7046a447c2cb802d064e0a340a7857305521fe43f787f50ff61bec1d184f68553054c2708ac3073e007439f84330551047e14a85db1f9e03ac066845902a60ce48559161069e0d5c207840d03321124276811e852b176c7e780eb019a11640a98295067242ac1aa834f06ae103c20681992502112427685ef098614642708281073e0f8434f879c889311640a98448852b176c066845902a60a54207840d080e0e1c224d2b7047d0e1e13680cd00b6187c0a0825d08b213b428c847306990a56066805b0bb6187c0a0825d000e47ec03d80eb08b2054c30c802d052a09b428681f91d4e14742158199047e13e42248386852b18642ed91fb00b6187c03d81411f9e033400481531eee15ec204842502260a6c7ad823903e2054432385d10a1e009c2b585290c2e117425f8295074212e434e85c30c42148c3ab87bf00861c3a310c26b02a6135c2708281265a03741378c6e82a3001c016805d02a218842e884d709c24cb459245d18e9a1ec4403880d0dfe0e8c0558433003e174230fc009084a4c622bdc05b0c3e40e40668f77069a186420983b90bb647ec1c18fcf000e054c02e802d0ab208e431080390c8e15ec6698cf11232311a2bdc6430af5191e38b871f00861b922bdcaf70af62bc2321c0d7194e469464f462182a22cfc53480d7165d187e02d85db23f60bd4215856b0c37128424446198bb63f3c2088299848e09b6066845912c2159c12e8508848f102c22c8411256613b40038327019a016c7bb85ef0482091c14c826d01c917be22c84ed10ce20443ab88530ff202bc2eec4d51df9176e02d81f58bae07d214cc15309ae0a64129826f050208c49a9880c83eb497409541518e621c9c0fa8240829f05440a786e4852b219439a80bd05291766013823e8baf0b2416945d388b212041088f5b0a8107d60fa8b3f049a2df22afcf0d098113de213931a8713101c0f5853509690a1627082570e45055e19283d681cf0cec22c8009000e054c067905d0822102c07183271f164acc23d84ed03ee1e7c3c887970f361cfc3ce832d015e0f9c22840e589e210441c4834c819b033420781571f9e033407280e70a420a2423d8339050a102c0fb40e5819a0a243cf827f0f2614843d284f701ca091a0abc0cd05fe016c0728144819b1484181830705fe016c0048007019a3f4c888827b04fa14940ab80310abe3e9404f858f84b2158629386f1260a1c722afc521019a016c17f800906063f4c888827d02ae11ec0038031067209ec2928153024e))))) (q (q (q (ReplayFast.packedGroup 6 0x296a0fcc1531572070c52e41e9849a093c917419b800e00b40a987b10f861ed41ed87af0e3e0ecc5408a83150a08ac126868282a3001c016814f0f4a1e4c3cb871d0de21cfc2b88279003e0e8c0ab81510f19055e15881fb0086024452d819b14b9054624084830f4e1e6421a82b50ce6011488040c5811e0394003802d08b205cc293847b026e031406f84650e9e1c040228043106a120c3da40df8e261d6c0228043108e120c3e140c581ca001c016817308f6149c09b808f0962031c0a98abf0386031437f874d0f6201142418808818b0394003802d02e611ec2938acd158a031c01483d908b22bf4126816b0a0e15944418441111604f423e8aef1e6e29da047c0e5000e00b40638029025a0f640a9847502420504293845f158a04dc5668abf02ee070c0a880c51e2e023c34b87370e4e162c1279124818b2b3406388070f6a2bf40b583b70aca03143e7408f9e2e023c34e86ff0b86093406f4151959a031c40a87c115fa05ac1db85650fc6031617a9284811f3c5c34e85ab0b86023c06f81d901890506003802d02a611d40cc87930f2e1c74378929b0f46007c33a8acd15b61a7412685c3263904de0a984b68243001c016815308ea06640148459090e089c245855920064d0c2a7839f07fe033208fc1250bae04aa073c43d026d0396200802881c7089c11f40cd89c20a143a440c98e72048438b40c78052100401480c904c20bb412e827f000e09ec13e90b30a0202ee23d845907fe0fc41f680af89da016e0fb81410f2100a6003815300b6033405d80c708221034204802906720c9c176825f0a3e14740a84029805202bc02d8009226a033c07240c780b6033401490691eee02bc00480e3018e103c82e913501cb0e3c07240e380b6033401490691eee02ec05784590012054c07180e70aae08e4276840b071e44d2073c4590012054c27484eb081608e417e911081c7116400480e5019e039c2058adf09d1031e02d80cd005241a47bb80bb015e031c07280e7024e2b7c15d80e281cb4cec8c1814481c7031c02d80cd005241a47bb80bb015e11642a0933b2136039c84f837f0249031e01480af00b6116406380e30a820e3c84d40e380b600a405782e7071e051a063c0af00b62b7c06382e7231d031e0a9823f0672016c066802920d23ddc05d80af000e031c2098327048e038c7c5847b04b207dc0f487930f2a08643c840c7817602bc02d84590012001c20583d7019e0c9499d83650a8d00a60049081005102fe1f38df11e3a35e2014c45900b6033408f80e5017e0ce42068505015e0024207913506ae054c1aa81990676124c79f834f215613c422484ed096a00a40ab40bf80b6031c17a80af08b2033408f80e5001207e42849317213613c40a9822300521cc439b827302ae104c39580bf046a11ec38e839f08ca06048e38229045a119c1ea8d9e8303054c9818ac4817f1cac003801b005a092403d845d0e5a0e5c05f41578e6e08840328459080e1cbc27692d109aa1adc2a5858d02ae223423887210e6a1254396807b0dca023c779801b00824a64092864682af1cdc203872f09aa088422c84ed02a61c7426c905906ba2b0c2fd86b50302367a014c22100b60bd40578459019a047c072800903f2142498b909b00ca13c405b800704e2055c20984ed0052095400d836106ba00ac06f809508de170c26084df0d72215c42c82770f39095606680af023e02dc02d80e509e2426c032800903f20bd422c8509262e055c2098029044213b40a98ac304aa13840568125003a015412bc07b06d10956138815301ba170c35c825525a2145c3ce845d073d0956110845909da054c42c87a509b241641cf402984e2054c23880291da2066494c83050426117409384e101ba113c2de8ebd032100a61388153003600a41b080df032e16f42e085c3060a083475e858d0d72049c270819125a2215c047870a832321643ad87130f8610cc790415784e20bd422c80e5001207e42849317213613c405b8007080e055c11a801b005a4144124819101be01ec092845d0612170c2ac86b90a2e095a11ac1531da2066410a847482af13c422c800702a600c423d8255107e1e5c11a839f0a4e02a43a7812715be3c7c7af815684ab088422c815304aa008c1cf8ac3046a02a42758adf0eb509563d2879f046a007c378807b0f360cb422183e90cba19642e286af1e12418c39f8adf0f4d08d613881531586037c26785c30d7242b2111c05b018e0bd40578459019a047c072800903f2142498b84f1016e054c1118235080e09543ff87230fde09e413680df0b861ae428b845d08ca092495c426d8036008c00f87910df6084c7684255880e016c17a80af08b2033408f80e5001207e42849317213613c405b800702a608e488d823f1e1a44ec15082c10586133c1ea8255006211ec2af826d04de20fc3d2889d10e909be85686b10d8615344208877113a1e9a136c7370e421cac38b871d0e6a1ca40a683a105a21aaa12ac00702a6065c768845d003600b403d82570a26095435887390d86153212bc867109e20fc3ad889f10f509562898279244108d622487f48447016c06382f5015e1164066811f01ca00240fc8509262e13c405b8153077211243ff84130e46088c44687c9046a065c182820d1fa61ebc0ce87ec846b054c22e8361089e065412b8305024e) (q (ReplayFast.packedGroup 6 0x644063867102361d52063c1531b1204740e087490ebe1d6c26a854c812b11441e183c71bc101ee04d8099042642ca03cc24d0d3e1fd410c882480d7017403d809503e200a41ff8459080613a42028401023e40dc04a82f52582017403d833702a608fc035823508f6016a035c15300520ffc22c840309d208fc0ab84050802047c81b809505ea4b040038ec500ba01e4063830304ca0a3c0cc845d00d602dc09e8127053e033416a883108723624228822b086101ae01484010806101408f903702a60ffc22c84e9047e031c147819908ba025417a92c1000e3b1499d80eb05a603340a4806b055e0ab43af406b82a610e46c4904d08a21a7c115824d00d5055e0148405023e017403d8401206e48cc1b4411f80521004202840300ba01ec0038153023e4394776820f21660c0c0cb8c3508e9047e01483ff08b2100c0fa84e9012a017403d815302ae08fc08f82cb0a760db20abc02907fe116420181f509d2025417a92c10802001c7628405018e07e4057815703361c7c3d887c50f7a1f0c3a087af04d6134c826824f0d41066e01483ff0802001c762809505ea4b0420181f5080a07e402e807900f6122410b905f0612006c859819306da47ec846853b2676159405b80af019a116427490fb01b616f4309841903362ca45968511165d066e0cd81c30fea08dc42e419183221eba0fcc2d30251055e22c84e9015e055a0fac09500ba01ec0f8c52d06d9055e06681848283054c1638eec812b017403d802908020cdc0038ec5080a100c1ff8079018e0f6422c8153095e141c0a090b30126025423a849104920c0c141812b019a32a46588c8718f231a464d8c93049e409204ac05d0282025404980070052101400d807b00f212bc2008ec508060ffc1ec84590012054c260845d004e08fc08f80cd02ae11fc241933f06da15040a4841505220a040c2888f0322066c397875510ba2164269869b04d63a420cdc153038636220c8c71f0f8a154c3de418584aa11443de415784ae01720a7c153195e321c6348b2b18863b3c792414180ba01ec03c84af005210040038ec50806031c0a0821720be130423d823509320f2c240847f00c5050622c8507095e0cdc0a984750922066423187930f4a4a6c3d484f51c85017602e80dd880a00a202ec05d01ba05041608153024e08fc27382d2828b054c0cc871d0f261e9494d827903d22b320a0c0dd02a61762030c007090211fc030410b800e00b40a0852708be2bf455040dd80ba07d402e8adf00ba039401482d307fe0236003802d005211640a984ef024e462c1828303032a100c2c7405d81ca001c063802908b2023402f805d01ba042c04784ef09060334054410b800e441c04640dd800e023402e805f090a0372057c45902a602ba06ec02908b2054c1ff8403015f13a411f408d82a602340a8823e811b03940638029011a023c06680270153001c0168153080611d406f8199051d023e1ff8028811b00a41ff8027011a02a40dd80c701ca17441358007019a0954057802d08b2054c04782ff05ce0bd40ca854108fe040c4478f1a811f023c0148145016e02a40dd808d018e03942e880cd000e00b420192c107e603740b9847b04b50376066826b01ba16f475e81bb0322001c12a8327005a054c085819908ba091c3418a8318ba31cc6388c7504564112085c007005a11ec2308790815f001c04780e5005a00a422c8301028a042c10a915f07fe100c960847b015d042e18380e5005205441ff8029019a100c06fc007005a054c11a847b018b0e7c2a740a9811e0394003802d005202a4062810b06020834108814508f2457c1ff84032582009c0fb854e8153039406387b1000e00b40a8814f0f1a02a406f414f82a2054c11f814e82a300a41ff8026829f1ed41d98007005a054c1ed87af01be0e7c5418a851502149428d92fc8217023404780e5000e00b4014845902a60314801928d06060654085840304b2149c983410b8052100c292408d811e0394003802d029e031c22c81530e4e1cac3728717011a1c7c062872304ce0ab40859003251a0c0c2ac8729032a1ce4167871d0ade19cc0ff8fd6821707c4106820504221c7496e81850e6903160a982bf1e1a0742046c72b0dca0e8c38b8007005a053c021808d01521c742938269018902a60a982831e1a0652046c6e50e2e010c0fd81bb0e560e8c003802d029e1c8c05485270e3a042c76882ff060614840a38fd30e6e01943948571011a16342c3410b860a081c7e990fa811f032404740df800e00b40a987b50f5e0ecc56140c9880600a2062ca0d02ad02a60a981f914b208a452a408f81d60394003802d018e11640a9808f018a054411a8199042a0c0c141845d2006066c064883f0e56201c3a787010fde010c0548255048e2c8a064c0c701ca03ac04780c502a2001c01682350506054c0cc845d08b2085418190030336032439b87130eb6037c3ff81fb0b4d032606380e5000e00b4075808f018a054411a82650506054c0cc845d08b208541819003033608e40a78571044609b437286470e4607ec151872902161ccc999873b08560324269873884db054c00f86e90df602a412a82471646070c62e425582a62c940e18c5e848f0934127844e84731c9c37f874d0fd602a43514223844607e42b8814f03d21b9438b83a302ad088e0a98ab70386) (ReplayFast.packedGroup 6 0x1f8a062c153092a1f2c10c823f0f91020e41687cd092a208a038c4590922141c5ec8c0717f2442461840538052100c014805f00ba019c2008087003e014c1098fef0135014e23a802302a60754038823f00a501c60eb81530f9a4bcc10c8d7c80bf01740148459001245541b6853b00af100c20285070196406a029c7c90fe601c43b5401f8052100400f40238eda202c03887ca803f00a41ff800900ba037400380230062017c124827d0196054c00f820f05060994062805300ae032400d81bb00520f6422c84ed019a020c77e80af0a0e038c2b284c1090d038e22c800700460374018805f049209f4062801f00a6015c064815300520f64004805d01960a0c06681bb0036099404184ed1dfa02bc283852d21fd02be9968c8b190a317c61d85f118dd020e02092db10121c9c3f58437055a3c1202fc02900be100c23a405f88ba031400f80230126001c02b832500a606ec014845902a612041ff8403080a02bc27680cd00be020c0a4810b07260fac1f983f124aa4ac4140826122d2050407181df265a11443ec410b818a007c02b836881c7205c96d880d0e4e4a3c40d40839eca00a202fc1eb094a020a011c1530046038c0cc929900be0bfc2908e9d0415038e01480e3080611ea071c0c5003e008c8bd8337000e015c1928053041e017401484590012054c07184c1250a0bf417f82e505e622c42aa810d08063b1c1ff81d504b2101406683a914420de2071c0c5003e008c0038057064a014c01480e30e7e1e5c3cc810b07fe100c202879d03aa1c7405583131921042e062801f00a6008c071873f029a45ec02b820f0052116425181cf07fe0de2071c01f22f6020c0f280c500a600a40a980e3090245cc29083ff080a02bc066839e81c7031400f805300ae00a40a983ff080a0e7c07180cc810707c40f54023803e414c062801f00a6015c020805d0052054c04383ff08061014011808308f6042c1cf80cd015e08fc24082268217001c192873f0f3a1c743cb879901560c4c6488a87018e0d141c88c8c8107001c20283ff08060c940a98199253205840cd805f08ba033424086290292031c041883f143e2102063c06918e1020e3149119055a048c21c85cf0626162c990884680d3076c6494023800e015c19281bb02a64b643e987cf0fb21f943908313015631846388a8718fe008c3c786052532091c13e87ca80bf054c0cc92990a4211d200fc0c500ba00a40038403080a1004016801f00d2020c23d84752532120c181805f24ba049a041c1d30102054c0cc889b018e07540ef811c80d3017400f81d3010200a42008007080a00b4201819b08f61584041810b03aa01a461a410b83b229da041c029080a1004003802d03361584201847b00ba007c0e98081159a29b403381d500d3001c062845909021284241853f0a8241f402f401f805210040038405005a100c1ff805d0216007c0cd806908f615840418acc803f001c016801f08f615840ee8acc803f001c0168153003d042e0148401000e10140168ec508060ffc062804100ba054c0a2810b003f066494c816108ea0bfc240820b0fce1bdc3e787d90e421f2400f85528217001c01681bb08b211ec2b081dd15ce0c2c08d8205250a07ac26082eb05e60194283810a83bb11ec0f482050982075622f929a828b00a42008007080a00b4201805d033601a40a2808383aa07a422f84a5010607c20a2c029080a1004003802d03361584201847b1d8a0ffc062804103760174573830b0236477c10280290802001c202802d03361584762840308f62b9c185815315b6017422c800903e229dc891911d094a00f445880cb028a15540ee921d24d1046e0a9847b0ac2001c0168abf01021bdc3e787d90e421e3c53b81ff007a40647304069805210042018007080a00b40cd847b00ba0e0c04181f10f1e01a40f4811a83e3116489188b10ad2120425441e98f9e1f94232878e83ab1e6c3c784a52535066e0a981479eca066209bd03f0aba1e0c27a876c823b2fdc0ed8c2881cb116429f88b90a810316062811d090a0394241802907fe100c0578121800e00a4202802d08060482062c153041e3bb485b82bf01890486292811f82a611d40cc854f0ac22b1422f8a89158604dc57d8abf159a09d43ff81e91e4903160a9811d090600a41ff8403080a10040138475019a047c87281990189047e0038153049200b41818eec823b054c0dd805d005211640048007023a120410890d5251a42dc17e8303057e15040868121023e3e8c82f83ff010e100c20284010652009c25090b3019a092483f856b02e6117406583ed02924ac41408141028e2c944448c6e828f054c115888f111231ea0a0cc571926321c0798c428243128c942411f88b2150402e802901020da42508e8680cf01a43b9870900ce1f5a08ec487058e05040148403080a100409581208237075453b40c788f2001c0178153018e117c2d48d9c818f11e404087650de21e3c94d82f8813b0174004852f0a5a0452035c5bd0d863af4063405d823a00a420084050806047c035811b115a017422c814721360bfc1808541013a0da4124815788fe11d208fc06b023622b402e802908b2001c03d811d0286158c0a3909b07e60bf42a0812706ca0e4c15e8062823b109408dc0070052017403590ff00f7101403d40c7815e13e4066845909d2))) (q (q (ReplayFast.packedGroup 6 0x8c2008405080611642a3800900ba0074029801f07fe016c03d80a90196017c02e802908b200248aa836500ad02a60a9809f84fa023e7b2819680f700a4200840508060074029801f000e4744038861d04fa12bc1c783651da2018c03d802c80bf09840a9823f000e018c047805f1049023e003806304c2054c11f80f7011e1ec43e185dd0f5d023e1308153047e095499687eb0e9a0124447405f8f7a1fd4406821904a9008e004805d003a05cc029801f00520f6400381530ad2159430583ff080610142008327019608fc0118475015202240478383094e0e3c02f915505ba0892047c01d0052017400f80530ad21594011840500120ffc30580cb08b2406c07183b4804700a402e8053003a15a42b280090c161014065815307b2128425180871eca017c041802280bf2ecc5dc8ba9176e2e8c2f88ba680b7054c11f83070426085406f401d82a608fc014840100a6017c25e805f060a016c02e8029000e3b141ff8405011e020420180070062054c0048ac300ba032c014805308f201c40ea83fd20360e4465585351b12082400e408f80ba00a41ff80af011b3f8c093405f8052101402f407188b2459a02fc05b00e2001c018805d00a600a402f808f064e0c2420180af017601e4046833707d60e447f484a10a6a0202046c05f00b601c4184802900ba002406580af0592100c00380310176023c00f83fd1fc6023478f848c80f30b2407240718a420a3a02fc05b00a600a42b4807107fe017a038c00700621164254840308ee0754255917b0a0e02a42b0854f03022bf43f5405f80a615a402d8459210a014c2b482fd0012017402d80cb091e00a4201805f024e0a747f182f7094a406a02dc053091e01740148007080611ec038807905fa15a41ff840500be00c40938fe300b501e601483ff000e00a4202803100a601c4201847b04860f640a9832700f21e443d2871d0f3a2b0c05684d5255e31ec64e85f5192901e6014840500e2054c1cf81f7019a3f8c56f812701ca0c0c09f407187e20fcc130405f800e0c9c018847b02a603341cf92af0f221e5c3b287a90d661e7439f8a8f19560d240a5844d207e10cc78540538052001c0a980530806017c83f807105fe0c1c13e827f00f2039485983ff0802033423d839f0982138a03cc071060e014c13f827d0052100c00f80c500f200a4003840100620dfc04f40c580a600a402f80c508fe10041bf8120818b01c4183805304fa00a4201801f00f3122c260840108f501c6014805320fe01c41808079225101c6062845900a60c2417185410a8e0bac166805f0052007c02e8071084a049a038c4050806001c0a983ff019a031c200847f064e11d40cb824900e1031e245800700c60024086840508060f6406683290982100423d81731da2006c016807b00ca021c1c180c704c20fc41f6822525c6499c0ed81411945031e0048007016e106c87d80db0b761754063876903521dba063c44d02750316029802905fa097403cc3f504bd017e014845902a64d0c13d93470b9a08ec28182c30a81014e00f800700a6017c03c8063018a4954014812715be0bf474380e4818b00a4003801f00be01e4202840300c6100481b80c505fa0c0c16082c9046a039405d856a818b001c00f805f00f2018c92a812681030024065876b0fd61fd439180b90d3d01e6014801f00a6017c03c808103d6019484a840102a608fc06283ff080a0332062c153047e040c0038325164a2cb45958b21164e11f4447830b1cfa1ebc37d87ef0e921fc433f82b1037a0c4c2a884dc810301e400380290802017c192801f00ba00240a9808100360ffc2018405015e032c0168173047e01ec06680c7018a2caa063c007064a032406380ed108a03dc18980490f6903de0a9823f0fe220242ee884681db44643a740c98f561d1402487d2818b3d0c593847d03b640b2040c0790052100402e8081015f002420280cb015d020603c805f0052014c00f805d0012054c89e8103010203141cc819501960a0c1c9908f07e249540668b2f029e2c8c5928e51163d031602f801f042a122a03cc05f003e3d64246405f80a60174004805f06fe04941b2934a80bf002402e8053217200a402984010012017420280cb015e05cc1ff8153000e08fc06684031d8a0e0c00f83d908b20dfc8aa92b1030a031400d802d042601ec84a914507fa4b8c283856700be0a7c29783030322065c0e1845d111e052202fc153047e089403c805f24cd0316014840106ca054c11f84050806116489e8235023e0bfc181847f053e1512057c3ff080a054c003823f019a100c1ec90b308f602ec1cf8793010702bc77e405380ba00a422c800900a60a9c179915500ad01c61cf92af03aa32ac3c8406783b6304a02fc7b1033a2012029d1fb00ba021c029805f00ce3fbc7d1405f80ba021c00f815300be2f8407687ab03863fbc586405f80be0174043801f00e2020c06287ab0ed21f5c3e5844b05b2052c1528153052e2f3c5e68a13027209140de8f80818b0a5c0ed8bce81071b7c3e68823092e076c0a98bfb1cee2f7a038c15301ed014e02f805d010e007c0a98053019201c404180c501ef2f645f58c2f052e08ac10e86df0f661f3473881a11cf9020e02e8087003e301c0768bd101061da407b87df01c714b424440c5810603143dd819d0fad031606287c1033a) (ReplayFast.packedGroup 6 0x1d0a014c40107fe00a41bd8320805304d42128135005205441f583f307fe100c080830f0616009c70b80070eee1e1426887890a62116a09ac029061e0c2c0a883eb07e60fc470c836d0bbe0e0c187830b181e451c67a80011b72019c1298ec280530c3c185815107d60fcc8a38e1519ea1014200812d02a643fc1b685df181e04bc6a4816100521c0c84a81df0fa100a60a883eb06160c3c1f9914702a643fc67a85df181e04bc6a48401080a04b41b68161030204d41c18e15147e29041f88e1907fe100c18680291c2e055c20e81650cc6216c320851106950606185830f0bbe303c70a81df0e210596213862682c30c2c1878b810112022c878802d000a4d2a0abc30f0616177c607800107420e8c0ef90eb0b4601d20a9c30f061605441f583f319ea054c1c68c0f025e10946a441539fb20546185830f061a3824913815106160c341878e0907da38441f78cf307fe100c200901d014a10847c88ddf1c1e0944130830b061a2064407851109a2382c0ab881c82a30c2c186830f1c120fb47088ddf1a8e05441c78e0d1ca236da0a8c30d0616351c1878e0907de33cc1f68e11080630341c98143025e3d943c286db1c1614447738e0e829f0f4c013414d899a052e003845a8277225c1e6813b030636ea0a4cebb0cee067c2f041478d6a2a3a07dc03d007e050407d8bd10d7a2eea0a2c03d2379050601e9140827f00f401f8bcc827705e41e6413997fe07646d4413784524892093c1d92069033e2088403019d048e0078164824300ec585411f88fa2daa08ec66b1cf20d1c0c1914d2149046e18b85e682130d04185831702f6179c2f9815b021205b2085c3dd0786008a081cb77189647fc2f940f7814a4552076c3dd23a90396185920081c7001c764403381aa00ca070c1c32061037e1e08bec81bb0b940f6829e81b70194075803b00e63b0473686ef1fca1be2066c2291bd5032e277848d077241d2064c37f213d031e01e81d91cb1031601c8584809b00142cd85b1009a476c05840b9878602e205dc30f21e502e618790d8815f00fc01c8b48815b00042cf80a9835e069c73d409f9a9a451c6a3409b82f6026a04eccfd0142354204dce6323ed025e8e29010812b0c3c8ca408f807a3a8a033c08d00ce2fc2046c1d903be36f2041c0071dad02061f980d280fb13242b5407b8142494203ccb1303862f9a038c0390b4901ae01e860080c7133c04a405f80be0802030c1550b51017e05b92be80bb11f4966405b899a4cfa02bc0a124e5015616d931480a711f47e44029898a4a1a011c30f0afd007e1148bea803b05e47fe4009852e394a003c15102a6008c11f801d00a601740148009000e0ffc2028401019a015c2b485650c16032c02f802d0426007c7f481e72036024c7f18124803f007c0118153047e00a41ff840500c2017402f801b00a6015c2b2801d0ad2182c066800708020c9c02a805b01020a8404640618f5e1c7c05687bc80bf002402e8029080a014c02b8565003a15a430580cb02a6008c11f83ff019a1004201823503320c0c23a812709423f8c80d405b80a6015c2b2801d0ad2182c01484050806054c11f805d00aa1dac3f587ff0e461f2416c80b90ae207cc311405580120174014840500a6015c2b2801d0ad2182c065815300460ffc200801f000e2b0c01691550426054c11f80cd20360ff4250839101360154245405782a6008c11f802907fe1014066800708020c9c2018053091e007c02e84590012018c093812b1fc6185402d805f0196015c04083fd072201ac17f82651db2039425580611e4e3d9400d846b055601c403c82df05c21da203cc56d026e1b4c36c85bf0c5607cc3b487cb263e1c82038c73b015a217a035c00908b200a402e83ff02a6008c11f8405019a018c0938fe300be015c0958401080600740298007046a0924016809708ea0c247ad84a505ed017e02d801d00a600a430583010151016e0a980290806007402d805280470074029802902a6008c201805ba3a201c4894809e8047008c02d805f00c70bf403c405f80521004202805b003a014c00381531eca066402f84a9049200b497084aa80bf0074014805300be3d94200840507fe100c02d802300ba0f6410a847f024e04ac7f180410152001c19380090196018c3b68817100e207c4068809089a15c4480406382a6020a02fc05b0046116429f907d0a81016e011801d00a6007c02e802900121594961805f06060a2406583ff024e02747f1805a80bf00a40298403003a101420082351eca092202dc61b2035008e00e805300ba00a422c800902a6008c06e805f0ad2159429d92c3021e0ffc201840101960a7c1da805b0606406c0cb84a108e9017e011801d00a600a4201806305ca017c13e806b0c15017e031802900ba014c00e802301ba100402f82e5148601f4201805b08b200240a9805708460a7c181808e80c700a402e8053003a008c20180dd08b200242578063072201ec17f830304fa0a7c065850708460ff203dc0530052007406e84010806016c0a9808e80d7474412e406380a600a400e80dd0802100c02d815300c60bfc0474063800e007c00e802900a6008c20080dd0806016c0f78ec500be026c031804109563c9c1ff8153011e006c00f805d0606099414f80eb084611fc27c806b01c1017e200800702a600b40a340238052)) (q (ReplayFast.packedGroup 6 0x1ae000806a83cb00042be41df800239820eec0012449075e000914a83ab000486f41cf800e44120dec00121c506e600090d6835f00047f941a9800241ca0d0c0071dc506760038ef6833700042bc4199800215d20cbc0011cd906460008eac830b00042cf4183800219da0c0c0010cf505960008456826b000433c40038002000a099c0011e61002e003800a82570ee41df80271a4d04a68b28e4b1d2904961148c50822b00042c14105800e0412089c0011ced043e0368d3c820b2ab477c8b48820300048f640f9800203e2061c0d5018503be000928a81bb44b4317903481af000472740cd800e3be205ec0071e25023e0ef8001011d02662058407005902360e1917e809b226c243401f803e2ed2024ceaf02dd011623e804380021612014c24f240e05c2000c10f06160c3418780011c1201140218205037600a45c5808d009a11547f685fd0d16012404c8fe703a10126087830b061a0c3c0008e0900923a4c258808d009a115484f8e2524de418204cc10f061e0c34000830b1c120124749804503da129483040498002043c186830f00860114014830b1c12436c023c0171da9010e0878001061a0c3c0148b8b008e010c7ac804d0919010e0268042808f043c187830d000201140149095061641847044045821e0004186830f00522e2c1858e09011a01343ea80491e0201143d680470df2417c2454045821e0c2c186830f0002382402680491e0202343ea80291716439437c80451e5e1d1a024c04d011a1f540878001061a0c3c0148b8b061638240248e9309163d643a380450df2439403dc0111da90126087830b061a0c3c0008e09009a3f9c0878001061a0c3c0148b8b1b1a070c000810f061e0c34026808d0faa00a45c587ad1136084484f8fa30df2011485b87468053043c185830d061e000400a8e08800301ec014833b013249841c18099009a4954014830f0616451c0878e15017a0c2c1878d49181e290451f8e15011a01340008455019a04cc06b8291037217f4301859d0d16172c03a849b074a03743ed87d506160c3c217804908a61894322865f06ee105c07e40d786160c3c6078d49019a04cc05b8a41011a0134000830d08aa035c413882b104206e42fe83e50b3a196c857807481af0c2c18781351a910336185830f181e023422a81351f2902f6185830f1a92303c5208a3f011a013422a814319ea04bc80587710ef61ddc2d0842f0d22126c24f839d088a040204cd147009a423c1b4404986160c3c21783c88087010c38386eb00921bd2046c08d021e0c3c18680d71b85023604c80cd011a0c74930408d811a123c18780bd066e0e3419c83eb02c9035e0ed808c817b0264046804d061e0c3419083cf0179033604c804d064a03bc04c40bd83b6370a04cc08d091e0c2c033808d009a0c2c18690a303b636da046c09906160c3405e8e0d228a023460940bd809a0c2c8a3830d213e30340ec8db68133013406b8105017a427c0898eef022a0c8475080990802193204cc099061e0c3460c8aed1b1a2e2c045870d061e0c3464c840f019a1b9c37e80ab1e561baa08ac0d7020a02f4087804d02263bbc187830d1b1a389c576909f1832005464c8099171608c4045823f0df9044e1e7804d213e0c3c1868c1903b2370a05ec0d702260c3408a830f1c4a01347778d91025238bc80e8ea1193608fc09280bc82530134014864c822b01341908113861a0c3c1e78e24821f013482b4105809a0044192801101df013476940db879e0c8a06bc30f228e035c01484db1cd6308a06bc04d079e496a068d257022502f62078180809b0134913830b06f60c3c0268029061a0cec704407b8052136a02ec3d3098e0ec2026c05d06ca00a4185830f061a0dec704837f21020c2c1868b7f061e38246ef80a5191a04946a381190eb2484c185830d061e382464680a51a8e04640518cf306de00041dc840708160f4438c8e0f01ae02f47ae8ae3009a183a02ec37b029a0e34187830b228e3854607807b03be03442ad830b061e451c70a838308aa127c349858900ba3524185830f08aa04d472f405d87060004185838d061e303c22a91471c2a03442ad849f0d22168403b812d0d263acc1b2805d022a48e46f092471b710346185838d061e303c8a38e1506ca0e0c068805d0a860b241bf812a80bb001c1858001061e0a4414d81df00ba17f42ce8075020a016482d8b81011643c2068c3652316150c16490ff025101ee077836506160c3c003838d181e451c70a838301a2036c1dd807a81b71154089810f052204b495440d180520c2c1878007071a303c8a38d492136036c0978cf50672103c06882ef2215036e1b280db0efd03be01486c9032200a41b2830b071a0c3c60791471c2a000422a89610306386406d818501de3524088810f052248e46f081df1f69036e06d873c832300a41b2830b061e04b419c840d12c2060c70c80db030b1d643b184f30eb9060e439886306160c3c437896109e6386206dc30b071a0c3c6078a41147e451c70a83830052000422a842d0672077c1aa835700ee43b487885a10d22127c24d837f087e12cc5c080990c4e022c06d418184621d2c39287f682cb076c97641578bce166c0ab4161a02e351a0abc0511931054e002832682a3100418f4135852e3782080d23706e9010e0808043008a1ee2080c753008e) (ReplayFast.packedGroup 6 0x18fc32981b1052e2b6c008815101c63802139c03f04e607ae0ec808d038608246f1860323ad040e0818b9e82a33a2c7b98fbe812b01340f5828501c602545868b1b1ca206cc58b4095809a07ac14280e3007e070c04a8151083e01748b481de812b01340f5828501c600fc0d98094850b2ffc10381d7182e02f460a41eb83d6038c0ec803f003a3ad4145828514ba4964534428b803a076401f8eb503d6070c10480710c0611f40d88297050a06cc56e41eb809a09cc00e804d007e07ac0e181d90412180c0d8829704ff05346f041eb83d609ce5b89259048f038c5c441eb83b2070c104860303620a5c0c981cf81c637a20d9c37b039d064e85d80ec819701e41248a74812f133401f8eb900b50136071804d019605340a8405ba102016c1ec83b9012d05466018207184d032e01f801d02a2133475c80ca82a3013401f8311022a183c041815723de320c92c8ca6812f397404b924e8197420402d83d9077239740a8809787060dbc1b3404d807e007414990bb0bce180c3078633009a025c0c984c9036605ec90d908301962c620d9cc05162a0a5c87781c302d7087c0b581b0832700fc85d863f0526179c0a1921b1e662c6a0a1cc05040e30b204bc0e3009a007401f90bb0ca60a4c30185f322d607640bd809707ba3a2c92c8f0f0772009c6ff40979c022e7c14b81c30361013602680e3010600fc04a81cf06de493c1df8c33040e302204ac2930c0602541038281180d0256605924d1861013601f801d2176194c14985f3029613248b5828102e601340e7913901b1013612381d7077e3a2c702401d809a09cc802801c812317cc7fe401d803a013413991470122025c0a18193012a00546094193807e076414985f32022064c08e80151c35064e00a8ae6828700fc8a38143012a29e46148347049207542bb81bb0a720dbc0d98c2e828700fc0638293037214aa04bd147019a00540378067028600fc04b8c10828700fc063817b0502386a00ec04d04e6451c04880eb22c245140a181eb002a064c00e8083012a38740eb8de4803b00fc14985f303aa020c29c8247185e007453d4193a2c203348a7918d080a052c8ce8261032643fc1bf85370a6214f424682f722e509ce048804d228a00fc1498273228e020c140827f185e075c603427f848e075c5bc80e115b909ce0268353012201348a2803f052607543198653228e020c139806704fe075c0dc8de484ff2e1c70e827d88fa01c2139c0830c0645148a392c9048e30bc1448b18848f020c07181b91c8a4964701422f9706304413e8e1a819700fc1498003048e179c319822102b606ec2aa80ca809b09fc117827321fe0dfc064814b0a6201342464273810609fc117809105160a840bd827304560a5c8a84273851a2dcc0e1824901ae09cc14a42a1971a48346f6428b972237c471582972436179473880bf043909fe117827f0106075c7158275183908be071822f0122020c0a590ff06fe14c400a848d090e06ec25d828b054208ac796815f049e17a429c8e108543080c6f7428b9c6637c47288e2e845f038c145822e84e714e41df85e920e2057c1c7822b1bdd08be041814b04e608bc14cc4bb071e40f2139c083012209cc0e7836f06f60a646068e1124b2377a14cc29905420efc1519176839f12ec99581ce854718440de915b183d0a86719925918390a661468b73038602fc0ef42959bbe01ec56b428f87720efc0138b9084af095c1d6428b85160a3607580ae85170a04048428983864022142c37b1e010a0e0d481f285030a4c0dc427f9bda09d4600427d88fa070c0f6427b9bea2dd40468c0284f32e5c0468c22825311f40944277840e38f211cc47d03b608e213ac17b018d054601d924e80bb054402e42739bde38c492c8c1a82a7054c20083b0845f37bc5c78e311c5e093c79240918122080e23e803f0085055e5ba8df900c64334641411d82f2052480040918122053408e9147228a308c0718e3d24b237da08ece25023a3064881838f029614dc90c4131849e08ac111411d81c638a492c8dea812309cc0489147228a0534611817b03b240442f58e79010638ec8078ca2812309cc0a68e25012238a405e8e2703ae37aa048c0911832427c1c7836f023a3fbc5c5411d807e486c0e18156812300fc5248a4b02f607640469011171617cc2f58fef002a020c2d08e790cd60e0c7048e2700ee01d40ad91e908d204740988203074a02440e0822f21e909ce139814d1c4509ce8a3814d1c6909c608a860284df076c0fd426d8456077a135c219145e28b41514269969e03345594267822a183a132c4c702950976128822284b70cf4813416f9c9239542b2816f02da090c0e98ebf1f6e12ba12cc1152405095e74b8190829304542f940018002052212ac001202904de0008136818b00040624249800240c204dc0010135031e00080c6848f0004732423b800247f211cc0011ee1038600080e0801300040044007800e465a11bc00720ed08d60008ea2844f00049484071800201c2112c0070c6d088e0008f60842f000472940e9800203a210ac0012291084e0038eaa841f000476d420b80024822104c0012095081e00083ae840300042e441fb8002399a0fcc00124d107de0008e4683eb000430341f38002464a0f8c00124c907be0008f1483db00047b741e98002497a0f3c00123e5)))) (q (q (q (ReplayFast.packedGroup 6 0x495200fc01f0272017c09d914700ce06cc5878bc3007207ea0d9c03d03ea045459c8cf90c060a2209dcc0d03ea33ca02fc05f24aa0dbc09c801f0d7a04ec8a381b3160a013c5e441b3807a06a492781150a720ee40dc80271a2504ee03791fb070610945e2813b1675017e09c801f004a017c5e98d47168e32ec8a3824d03ee353202fc139003e009435e8bbb197a2cc48a38cbf03ee038c02f4139803e023409c91fb0706109403781b3228e47ec212838304462cdc5868b79007a038c077825316f9088e01c81c3023a035c60341b398022dcc09dc1c3023b00e410481d903fe180c09686350361023601281b2803f009409d801f023a02345878b7f007a451c0228b84811b10948fd83830072070c1119147011a035c609408da28e02348b0822e8447028460681ff03cf04b49a5411d97a6351c5a38035228e04546a685f3023a07a47468aab1a960d646a840fb838604948a381e6803f04ec07d91fb24aa10941c1836f00de4d2c09681ff003e2c44581914707822c5c105c31b0c6206e200fc1ff038600e410580d7228e2ed400f83c11dd507fe01e81fe8417070c01c81ff175e0f041148eea83ff07648f5819681c32d2405780e1155903ee01280fa83cf00e406b813718ad049609281dd169106ce5e88d3b168a451c0e182091a82180c804413b827604e66ef8b710272451c038818788fa379209dc02501f649541b7813b07820c6c31881b922a630048a38c06827732045d58b2522c2023464240fb81f614e45f683b90782009c62c40fb8352000c01c8b0681330f04907402581f602641d38025003a081c0ea802e823741c41a191ae81f70e9c012803f003a0a4c1038603249a03ea078c6530c7e03c2010c245004101d60718da50106036412d8da6805f038c6c580830a72369a010c3d90486065c76090bb0d2640041c281e102e60cbc03b8075067a0e8c0968089004207fc08d845d068204ec0178cc68237061c2fb85f90d9a1a5c02a88ab093903ee08d914701f505ae5f2914717d5046e0718d94807700dc01d8b0882074d24328863d07ba456207dc0e31b49025e1c18e56804b00746bd803f004a007407181931b05009600e8025228e35e2012c03f003a04540dc8d7e803b009489f816b004a025c081801d023600540f3820b036600fc07d420b81d6033483380a706de414419e91b08237046c00a81d7040e385c05e8e18823703ac0f581b303ae081c08d41eb819a1644053416b804a44fc0128097020605ac00e41e79c2600fc0bd91c903b6032470a416b82d600546f041e586864644827832e82d705ac0d9c1b307060da41b791b683670d0c01f832e82d72b64075837f20cd012612983e30091046e57a80bd15ed025e04b8103004a44fc08d415d80ce3e0c60b411b81c6075c10380831c7d03ee9158af2812f0094081801d012e005413f4097802a046c04b8083029a03ac6418c0301f637e40f2904f22f9025e08d809719d1056623e81e68237046c0bc8343062e179c2f9815d02da020c0ec916882af028c8aa411b823643fc20f8ad8823703ac00680cd0146300c01f81d9033616741bf8fef20ca0e0c04490208207046c081414381c6325a08dc297007e075c10382930c1e0874071822104521ab46594103804a005400e80e30236040c6f480df83aa037a08dc10301c6322a081c1d501d903c61bd90e120c210541c18f9a809b0dec870841506b60132069c0f117d9012e0718e20804b012c0698025007e038c08a91d90c1e2dd47d78b9a81a7009400e8099807e0754329837b21c2418420a8383065e0cf4026cf930641012e012804d009602648ec80d28133070c012804b01c6476410586030366402413b8df680a3093c111404f83b609f2025c037004a013400e8293032e179c30185990386486c804804b009e01441b7836b213e10546fe805d852e171a027c01d009600dc1498603038640242f3921b217603b40cd807b0205012e01b82930c06070c80490bb01da065c2cc85e701c6013c025921700a201741b78179213e05641148e048097012c645404f80223c047c4836f009e022404c4103873e32b40b78ca8804b0094081814d16ea075c1038b99017a2e6a081c02502062dc4103824682332df405e8b7a82070754058cbed0772009c90840338782192a012c025006502561a1811b1f1900ce01b81150c1e180c2f3814d038643bc019829702d500ce0418156804b00740198025006e42ec07681c304922b540eb805c804b00cc01b90bb01da009429c805d81c60252019c033006e42ec07682930bce02c4071805c816331fc025c1d7020500ce01b90bb01da18cc29c8037032216bc0cb85990526179c0e190ef02e6040c08c83c100960c640588089067a00ca081c08301c632ca069c1c3006e04540cb85e70c06166490d9009194238d48978050804b066c2c98179068609240129190812b020c580405da42e020c710402f805e0014069404d807e0254026805d162a2c3404d8b0280bb00fc08a85e7243630140a181d7017a30aa026c095007e013408181eb04e609d45ca8b77083e01740eb8b9c84e7070c04681d90412180c0ee81b1052e37d40a78caa83d700fc0f58b711702496414b841f1712491496284cb049a0fe459c4103812a00fc026801d04e60a1413a80e302050a160ec8eb5011a070c10490bb0c06) (ReplayFast.packedGroup 6 0x111c52890f680832e6c0988b9880670dbc188802f96ea020c0e18df91906018c1188eea80570074006802b02ae01045eb402b803a003405b922322aa34f200fc00d003e028421290d30056306403c8b13228e00e4611916102523082015c00d003e00ac050842521a600f4017914722c200cc0f48278806704e45ca402f801a007c01580a1084a434c5c58137193100ae050842521a609ec8b08dea803f0074006802f00562f5c00f8bd48057003400e802b005e00cc00f804182722d2a019c01d024a00aa017c0b70146043c93c402b816e007400692231a7a34ec00fc41f099a0fda006c01f24ba0032012c19d00b20892010c03d22f9003600f8025001a008400a8d1c804300940068c49004a00340108d1f003e01bc0668aa506860262010c01f200a007c00a800d004a347409f80211a3e007c03780cd03ca2a92010c025001a2f3400f8015228e3474692806f03c203345528021196a1af468d4021a2c2348c09580dc801b007c00a8025003e008401780330082003402a8aaa801b32ec1ef8093001a39bc1c1838f2366353431c863f08fa076c3468eb324ce1a0424f8f8702e6090c2ad8d510a1600aa020c025003e00840178033189e0104555803300ab08e40648d4c808302dc06685912482352c114817b013500ce03780cd008200cc02a800182f202540f281a7000101560378a7f0d8e09a2019c47d00662aa453f822901ca40ba019c343006500be0108025005e45146a3402f803e0084020802500de4514082823901923552010c025003e008402a814517a6066c0ec80c7005e05ec6a68d4b1fde12ec1c1818c80ab009400f802100de01540668fc114d60c5c0bc809503ca17cc0cf816c80ab01bc01e81a903ca14e40668083156900ce18b8179012100be1c2802e80430084019809f00aa00f40d4819b0a72392462580d2804300cc010405597aa451c5ec4033a1fe10547f7838308fa00bc5e98ea501062f6a017c47d03b600f40f681ff0352031c0cd81e901de070416c869302ee167487586652041008669d91471a81007e017925506f6007c0198021005e4954287842523f60e0c03a805516ba076c87c80e316c101561c18039065e42ec0cd81151cba1a4c724860307be0e0c0328055046e485202ac1db08fa42d4804849f093605c402a8ff103f901d61b78d771afe11f404191cd1b0100be012801f005e34745a080390066013685d80f0805f009400f8b41007200cc85d812b17d9008600f8025004200bc02f8b40805f008402f8025003e2f3401c80330d2a17cc68d8c4b01c634a2010c01f004a00848fd8425070602a401c8033004247ec1c18e5d07ba000c00f802e8043007c0128bcd1a3a008400f8025006606a406386530c6605cc0958e8b1a5201d405e8d232106349a010c025003e2d0468e803500660e1468d86bd0d2a39740fb85f3004100ce00f80250066451468f8b590a1e109401c8d911af208dc0ed81fb199100ce026805f0065013600f8025006647ec2128383009a02a65848b55007a02a2026c01f006647ec2129255009a00e41c1802506de02a45f1816b174e0f0410540a983b207fc0fd812d269601bc91d404d80720e0c5f08d791aee451c0378d7f03b208d431681fe8067007c0128d1f027e451c1408d24803f00cc02f801f0066009403d804d01622c7c5a28a57169a08a40bc809b813602a411d40b1838600e40cc8e79243634fc62a8ab104524702026c0e3009a2c7c5a28a5726522d42026c0392176194c026401f803e00cc012807b228a038203fc24f1d6d00ce00f8033016247ec1c184250a1e01fc08c80a103622e145b88b3903b6077208cc383269604b409e81b116e2046459c41b1838600e408a8e5d0c060f7c8048cf8823309341ef85b880ff02c4019925506de47ec1c18425003e143c037934b027a01fc08c8083242208cc77583a7242208cc11f83d7249e067c4d54119838600e492781151cba0f0430183df2012310a058c03324aa0dbc00f91fb071a143c0588b8f16fe11f41478efa8163007c01991fb071a143c058804f1c1902c6019925506de007c8fd838d0a1e070c01c924f032e0f042ff9009193500ce00f802501622d1c08c8b49163e00cc0718b5082330e348d48b1e8163009405881190072313c08a85e7242e020c6a7411d8bd23eaa08cc039217647545f683dd0782038c62d40b1803e00948a28d47228a00e40e18c512352035c1c78d54803f06c492a837b036247ec1c1811d003e0464058803d161e28e458141f59672077612683df0d0102c60018e5d07ba038c0588b8882332c345b8803d0006397429c83dd023106ce01e81d91d6a295c00880c702f62d341af919e8363009408e8b07007a04542f98f7d01c62d441278b44823b06c402f81b124aa47ec08e801f00720dbc1c18e5d07ba04e407180030c66305c18d8083226d06c608e802502e9034e0718d5101a635920bac1c3007204e4041826d17b504760ba925506f605d400f91fb070610940e180391cba0f741ef81b117823394037811c8363070c8fd8383084a028408e80e3181505d60128bd1011b00e408a86030be6070c0ec80c71efa06c40ba826b03b9007e012801f011a017c07d413b8142084a07dc125228e03ec5838283169d04e601c81c3041207642f9860302e206c410c81de811b007c046805f86f6)) (q (ReplayFast.packedGroup 6 0xf401f8b0302822c7a0f0c0e30565077680f8a54838300fc12c41bfa03e2c920dbc03903c906d61e0803902ee064412c86530b5e0a4406890ce836729840788b8a836300e435f41afa086031a069ccf919fa034c5e141a7822a17cc04a8d1518962f220cfc03d00722c3a0c6c041183905f61df83411f3e0e0c838417b985a34447588d6082f338646258c0e82ef00e485d409b8072026a0a4c08d18050436050810c80db05340364133826600045ef4133826600046b58021228e35c2099c083029a05240008133007a35a46b983bf01c616046ba4175a256103406c416b808a38c20acc6330c7e3f4205cc22d017105560e18ee8818b03145b84119800618fc08c40ff81fe16547a540d1882a03420a9c1a90a71022e045803d004a06d403981bf05f5054620a91e6821b04f408640b18162194a0a7c0390215051e0ad814702bd04fe03a889b1d25047608e8f4a82770ee401380588093070c01f8048826300e40014129a40a03f2065c0cb08f1008624780208077028c09f4021807604c40008129000249540418bdf18ba35a41b780211ae500ee098801500be00ec0224131a28a00340008d6a807700ec5498b40804b00d409d400d804a0034012813100de0522098c133029d00960a680248257076c80940f1868603c2094cd1902b22f7a012c139004a04ac066812916b504ae09880250266054423e8045007204ac1ef80cd24622c82095c0cd0255054666383df019a2d5c01c91dc829f00046b44131829e00940668045007e04c20a7c025019a011401e80391612050609e8097884a4d2a012c139004a025c6908d7b007e065c2ff924d1ad9025e140803f00023462012c133004a050404b4149800235b20a0c00123f649540a08ab6828b47ec92a814187060dbc84c409788fa3614663809723f50096012832b072647ea07dc34302090096099802500320672012d255084a0092043c13d01f6021a09fc3f9099504ee045902b033504ce0008133029e35b400a812516a504e60008d70826700046b38d7318ba0dec92a8d19007e099c8c4413180722d02094c129037104ae0628b32825300e434a41258072013208cc65302a1043e1a083c11ec5036e1bd80da8213059432883df1ef6395a082c3c1233103ee7ed8f4681e30c5c0b240ef838604ca073c3c3045a0952072cf55043903868198184815308ac6eb409f813e08a405440dd9b662d8c63792171acd035e002915481a73a3475981f28197103423b40c38146002a058c611231102b614b8226815308b46b9409f98ba08ac63d409b822a02562f9860300a502460d7809103f1024e0288fd501230884806408d83da3d9c0634079801e002a03bc39501cd0166188805880eb0dec246407182aa0002004c03f0011015e1fd910d081e015a032c329067a0ee47b14063807e0a5c02dc22904b101662288063078237e202acd5d1bed013e0279041022a077c0d29202809f0394056402f805e44aa024c271036d010601e8149189500ce318865106360c641d583ad087610a41cd86268063038c570402f89ca009a015c23102f900060a68000801b133475c400180020034015802f24ba3482015c00d000200bc6908001001a00c42878d9703b611f4212802b16b600e40fd8ccb1ef2085a017c02b00020034103802e8063003400080311a4247ec1c1842500562f9c0ec8b5b0072038c6cd81fb049e48fc0f38ec2806300ac000800d17ce4964017c0e31b3500ae000800d1af5007e23e80c4803b0d048b640018002497400084250082007c287802b001a00bc050801c805f4d2c09e801d803a03e459e401d807204dc620826f194500060a6801f003a0034017802b003e00740068031169600cc6a98001155e07ac0848d58806740145a54031826e314a015c01f001a00ac92a84250a1e01046fb847d03b600cc6f0837d006100ce21291fb24aa01041c68deb0a1e37dc1b7838321323fac56c8df5006600941b08ce91ed2038c0b980491bf500ce0ed847d006301c45ba402b803e0074006802b083e13348aa905706da177c0029223006234e41e78152806334ec1c1836f21323fac5548d3f01c6351479e804906c218ec0b980310b6e030a017cd49005e00545a5402f809e4d146ad402b803a003469e401f803e44fc00f801d001a00ac92e8bd68057003400e801f24ba00ac01e814b022a13242f98c4b1abd00ae92e8d3c803f003400f802b084a01040178033181e015409d80f9178d01565898039019500ce006801f0056109492a804100660dec5c04033801a007c0158139005f109492a804106f63782015c01d001a00ac02a800d003a007c0158175168e06cc07d402b8066107c266802b24c64342015c08d243e455200fc00d003e00ac2128041005e01645898bc7049a020c7928c2480b3109402081d9007a07ec09c8b3c805f0c4492a842500820dbc0174041814a434a015c01f003a0034015804100ab05d4583404183b200f40fd8139166100ae01580330082498c583803900b5010601e808d243e016a019cb4b011a2f5a015c14d1aa62d2c0a091470386035c6ad401f801a007c0159255084a0284869803300822c4c09b8bb0808300f40ec91fb070649541b780a1084a434c05b80e3010601040e18137194a08ac803815f1dd60cfc2f185e7078a39542ce8e490b360ccc03b8c4b1422) (ReplayFast.packedGroup 6 0x1a459f405781f2003c02e803f00ad01760c881151ce217cc0a080e3173e2cbc0338b9a805f00940018315044211f400780f900ee00bc02e800a80ef0a5c0e04025803a0144001807700fe003c012407f801e010c014c03f110e00a203bc00321fa0c540dd822104c600bc03b80f7083e45540718b4f06da028c5a8838316620f8c0954077a1fa06ec18a822104c6003c005805700de09345cb92071fed015e005806f1696067459e402f805e000a00ec0510006015c0a6801c80d3028c0ac401d8072065c2cc800f01360074034829704b208840b3816902e606ec0638a11002e38d46518a4d23e2478c03b85c680d303e403c805d80de342a00ec039032239c400781150be63e740cb8599033603e400e829704b208840b3816902e606ec063816f00ba2ee46138c2d00cf0d0404c405d8016427c03792ad06de3a6a00ed01f00720644738800f022a17cc7ce806700ba087410d81ab048647240b98069003a01fc1a091f101320dbc92a8c5a80ff01bc6b081b5195900766af8e39003a4952034c123001e13242b2850708223ca202ec221035e0172033c039032239c400781150be63e74287800b01c601bc6af405d8072064473881150be63e740cb859902ee1a24319863f01f208847f0816702d2087c0b981bb0486284402e834123e21b3c197831908da0dc41b984430ae240a4968405d833647240b781d302f5015e01c81911ce2000c00781150be63e7404d83150442087414b8003001e03e401780e30cda002a028c003001e041407c8b3b0016030c0378b8a80630b14086402f862a063c0178008805306845a64025802e041c5ca401780de002a004c00f031e0c54843823d050e44aa001c0030012009456a80170052451c56e847d011a45145374029800600240128ad514ba00e456b802923b22b62014c017023200c2012c003001200a48ec8a5f01ae0092014c0030012011c52f8ae50052009601c820f022a39243078f9d004900a652f8039000a00a4571914701c62ba4575847d03b609bc0208e51153229c45558a5f007204f402b8aeb049e1834148901705fa0c0c12f8080805300e485d80ed004b038c575400380060144014924b004a00f401c8b0c804b451c00b81150be602545bc8c0703b20094093838306a237f2014c051228e000c0048054800701443628009228e000c92580e300ba00f401c8b03162e00a458c405d81c6492c00b9147022a01742f9860f012a06740498e45196246246b14003a28e0534001819f00ce04540cd81fb0be6180c2ce816d02e205fc127824b01c601fc60b81791c3e2e2464b8a45148e02e407a847d038a022a001d147029a0e3404880e317fa0db40018115082a194c301860f00d20eb47cc8207249a387a03fcc1500823882034ce17191e46d470c4051808e014436280091bbe31fc5b88de70072038c6f4810b04fd014600486c5008e01a40cf807f012e01441168bad0082050a03fc0f723f602cc1c1807f164e03ec5d6407f822a17cc1168259052202bc071817880d301fc5938c8d007201a46278207028501a607b850f23f610946478c9300d20e0c79a82351ef230f203fc07f012e08b402880b5807e00e45a3405184b2014414b80e31aa1025e6a78207009501fe07b850f23f610941c180b3012e00e45bf8b8100fe091a04bc22d022a07e412c82911e8233e467a8097012902ce07b8b871c1e385c01c800301da012a057c22d00a2066c2ce81990b5a045405d83c3012e105405980b5012a045c088812d015e07648fc80c6815f305c8648c12812f00140cc85ad01760f0c0684087871e021a048c03f0072067c5fe8b46810b451c1c690c5010a0bc4942405d802e02440d34055830e031201dcc931c1a01746a6400981b2002401d914700aa2de423e820302022d145fe8b0c80ab451c01c814d022a000c0dc86530c6637dc02a8fb880772dcc01c8003029a37ac09d8bec801300248a380e3007602bc01e9147228a025c5818b1700532c6c11681db005102be08a80430be6183c0dc81411741025e8a28083163100ee0719147007200ec08a8003008617cc30781b9028249ac658403ba28e053408a80430be6183c0dc81411c79002606c816300762e2c03786bd167602bc5c7847d03b600245a491fb012e04f41c940af80762e2c0c6803d015e143c588403b883e03dc5a481f1040e2cec01d8b9282c70364082c039020a1af40c6816301c605aa0b1c1150c1e17cc103824f008201447ea8e7f02e208840b9829103b6058c6818d551836072c80b418d81c6000c3298083213a0eb420a91030a7206347194105807204540a680e30c1e3264714824f1eba05340418e2681f7076401240d9829a036403780fb15b2298401c8177035903ee06c806f0209036607d80d915b2298401c8003035b045430785f3030a038c57b8141849e39fc0d5817081b303ec0a0847d035a026419e8341036229745328a6301c603640418a6902e6299c127822d1d0506c61e0817717d906b652a803901c6064c548414181f607741e0901f22c6038c53440fb81f60416082847d036e2dd45cb80e31736081c0208b4b0a1e2c4a082d01f065606ca07dc0fb0686026408280e3165e0f74592824f035a468a082c343013200e40bb91a30c660f7481383190772078207dc10501f606fa082c343020a1af40d88b1d0d7e))) (q (q (ReplayFast.packedGroup 6 0x52a00cc00700360062025c00100a6001c00d802f0096451c0059161003304fc00c404b826606ec00381df022a179c0ad8f4b00d20184065848300950186003801b08fa0182034c001000e05d404180a9238d0046000805306da438433785430a8a132403e8175228e0e3c099802f0022077a029c053000e01b48a380690266000402f925524ba0dbc041802d17e203bc5b2406d8002017c92e804c80d3001c00d80c9010d019e003800100be49746d48145009a451c6d5406583ca001a02ec11b000d014e0298013000e006c0438057a28e004c001804701d6038c041802d006a00740cf805583263702016c0f7000e05146e1802d17e5014e0098003008e013607b847d1b7a373c0208b6b02622fb2008c0bf013e0152003c001000d003e0d2815e800f0134003800f00222b2c07b8aa68023004400e8d2d01b634c200ec0f700be36e2008c011029a34c2008d14701ee47ec92a925d1b860e0c1b78dad16d23fac6e68175031e35b409b8c74801f01340038011001e2b1c02f8aa6801f01348a38007002200d4007925d003900d66db805f1a5d003e026800700220074287805f23f6067c5b283831b523cd466b819d18e2003c09b8d68803b01ec69640118106004400e850f1a6900460088bfb179e49541b78bef00122ea2008c311074e06a48268bec800f001c008804d01be020c01a83a71f8e31ec5f6801d1d522ea201ad14718e500b60a98dc88023020c0268007002236fc8a38db701c637046d48c7101623e5a008c04d228e00b40088dc8805b01341bd909f000e005403d8a5b006a29b2008c37b228e2b240088f0101c60ca46e28dcb1b560ee4288829701ca08b46394007809a451c003802d04ca015c0298ac901b636da02bd1d91b7d014e8ec841f227e31c48818b6517e23ffc2f39217230a04ca016cdb9159600440a5808306f613246e883291e0236b46e983b91b9a0a5c288805318e9001e0268007005a455456580831ba2015c02ccbf50106374463a8fff0c1e46246d64057a13e0324005836f18ea2da400781551ad900b68a391551b85001e0269147000e05346e14007809a001c0a68aca800f001c84f836f220600fc20f8eb9053247c46e64007800e05345fa4007800e3ffc307814d246a36b482391891ba1001e01f9147016e016401683e300ae001c63e402d825e001401f819b1cba468c2ce85b507060cf4060836d01aa10540168201011206ac0394059825e47d40cd863f0b6a016419980c107060da41b6836f082a493c05580e880b302dc8a3814d00af038c120404d809a11f40a68dcf00f636f40378041019a002c5b5800f18f235c40e18bed0bd2485c0af8c4d1bb101061dc83bf0081013623e8ace806b00d402640559b5236b46378db5021e36ba029c22d01c901460108d70808b005459a803900a2451c0228cde80a333648ec8015166a00e40268cda80970e4c1b44041804e376201dc0271b9100c65b2803517e100be0178bcf006a2d0a017c037024100961c781e3095900761df8ba4802f0f5483091870641000600080038106000a004c22d00de0f1c18d90930c6610542d986112195000e0128009029a004c001801d001e0d4c641801718fd00960048013000600740078025005e01bc03c402f829a01648a38df708fa3bec93d8148804b004c00e800900060d4c0079147030e02340a68de11bce00c45ff40098026000c00e800f230a0024592803900963204641800f091e038c01d8c8b07ba1b3c0178c7e8013004c00e8003001e46140048051004a038c029847d0081014e5bc8e031bee053c70240518012004c00e800300f60152004c013003a000c00791850012038c0288059004a014c01c81770c660c641a08e011bfe042c6fa405396f62ddc0be8b7480a3003c0288ed51bbd014600980471bc2379c5b8814f039d012e04d8c86808306042ff81351c92003c80f804116ea48b4084819d166d010680f805316f100ee6428009190d00c689385de805f467c1bd8064805300fc01c8b4a804b005c6f5401d808e000c00e80e3004a451c00780f9005e00c423e8b851926353470f829700523ebc609860f02a2177a018c0e3001e03e40179147029a0234018815d00160e34053835707e60cd2018d14517a500be8a3800f033a2ff40694029818e3f0c03b402580060074007806d00150076001800f003a00bc23e8025170a324c01c820f01f206447248cf91ce205040ce8d4d007601dc8c484150442012c0b490910cde0cc417490a8804b007401280e3171201041038b0f0a1e2d1a012c02f01f2009400e8003001e00e40c881151ce217cc0a080e3192e00c46a882970b8e462420a8e210cde0cc42aa8029004d00c6075809d001500be001800f03de009400e8003005e407c5c281db168e003c07b91fb033a2e041c181f4805f0074001802f168e003c046850f161d00be80f8025803a2dfc646802508fa38340718e110082303428791031a8e105414b81291f5d009600e8003001e00940f78d468053131493882b70ad20a7a012c00f011a303407c8cf3005206ec0179017004a0a741108167212241ea017c29b006100a6007818b024605a40c48f5b202e0b04086402596fe00e407c8cf3011a3ec41318c0d0522058200ec00300a20074012802f01f2003c02b84cd000e00a485d8191022a39c42f98141173e) (ReplayFast.packedGroup 6 0x1ac012400f800236c2002c00515a5002e0018013005e2d92004c02b1dc100165b780cd000200148a28036800b0004002800900de002a002c00500aa0022003c0071a5900260a68005016e003c0534005800200240518019246a4d3402480a11a6200140318d6c800b00240518019014234c40028dac80334d34000806f003235a400480a3009202840028d2c80330024051804900de31c405080631a59002e9a68db680134d34004800119ad0026008806f000232dc0528cda800b001402640078002002c007800701c6020c00f800900be37041ee83a700320112004d25506de0efc004803518f9002e007800100be36a492a836f00a6020c6d940078002001c02f8da900160174041801f001e038c6da83bf0076458466a400f8002003c07b925d00a22da2007c001000e006a005c00b17fa003c005832b000e017c6d4802524a600f2005c0f70016000402e400b8002017c212925d003a01540058025006208dc66b4031a4aa0dbc011804b0bd90076000925506de00c400e40499b5a01bc6d4403180963732003c0e3029a017c00c925506de012402e91450106007c92e805f003a31c46e08031000e08b46dd825d22c2335a02ec05d01ee370a02ecc7300be36dc92a836f07820122029c3bf0091007e00f8dd9228e372402e8dd101c63774005802522061054029405d807a03dc0ea8d34803f007c0a68dd0803f007c6df83a7209a008a00fc015003e2db2003c00701cd016e003810280b3001c0704057800e03c202ac0070211014e003867c80a3001c80f404d800e07ba025c0071dc901260038efa808b001c7664043800e044c0c180431cf2068c7704041845649b201ec007030900ee0039248806f0094005c03d001500d60039162805b0f040114025805a00bc5858da1004a2fc2017c039001500b60128bf1026600b45858bef005e017c5e7402f800e0122016c025002a2fc2015ce79000e060a014c00702c900960a68bf517520f04003814d1d322fd2011c0071d31004601f800a801f000c03881328017010c003c029001e00940038001008e00442878056800f00a4012800f0002002c011802f005a00040718047000e0454697802b1b95001e00086950c1e001c6968e691b81001e0cd8e550002002c0038343232246e48d1836f07060d9c120402f8002006a011c029004a000401780231b56038c0c98db4805f002c000802d800e336402281e519ad008e071800b074e00a4012800f0002098412083fd004634dc07980471b81008e00980011ff6020c0168d2f145228ac69a864f0046396c79a83bd087a0e5c313402d84a2000414b8fcd254a27743048e710a661aa499e89ef09f613445b6402b852e48a2012c00f002600040059147039a00ac012847d19be36c40568dda8057451c000805f0099003e007914700da00040079147004a0004007914708fa35c46d8829700b631e2007c0010016003c66c8dab1ad60454307802b1a5e0a5c0eb8fcd1b9202f46e5402b800211f46e380eb0a1e00d4041802c801f00ac0178001006e346434a85e7010634d4115800f042900de000800b000e017c07b91fb028a36e41c18f3519ad00be00080671a5500ae0038001001600ac66a81150336179c72a80831b6600bc6d491b923223bd41c1836f06ce36b2017c001002a0372015c2970002020c04f82588053000401e803f007200a45858b430a1e047a014c00124ba3fbc012838f179d006e0a68dac80330ee4013904c802311f4014400b82ae00440058053003201d427e802b000e000400d8025005e047c01b847d03ca371c020838d17da06f479d402b8002006c017907108fa010200cc001005e155400c802b20c244cc00d402b8002155400c8025005e001c01590ff06d6438408f836f003600dc23e91910a72371c0de838d17f100ae0008555003200bc01284150076012c00a8047023e0144015847d18f1012e000855500321524017801b077e4124034847d1ff635c2008c00b0096014c1bf837b02ae020c8a3801080970da41b5814b00770d94949402f88fa373a012c47d1a65006e23e8dbc803311f46ec400b80a6055c00581c7041a081410881c9037600648708e930a62052a00cc47d0002006c00c8d33009636f200cc001228e009499a813302ea0064017800700ca2d9c6e280ff17e5006e00080071ada373c6dc91471b8605d408e8dcc8017055c000805300163fbc87f80150706105400d803b228e020c02a8d3100b2370a02ac053000e01546968d35238634ba02ac03f209a095a01dc157002a014c01d404b83aa01045f6403b800211f45fc8c791a6636f494e8dce803700040ab8fef00c20e3423e801518f236f46e78dc707820172005c00b008e00040298007003611f401d91471a6636f46e790e500822fb40de808517f100ee3628053008e0042014c0071b7a07946e3401181c60f5c000904d003200445f6805d0c2234bc6d5803b231231ca00cc0b51b6e01546dc40119a6236b463a8dd1005249da005c1bb0002014c05b80070036074417e8303057e0b1c15c800b01464d34356904d032a004420a80190bce012c0a3815f02ea01a623e930c80970004099806100a100662e58651075a34c46d6923516d20a5c07e400b83a20b1c18182fd000e006c0ca804b0016018400c80e304be4174067847a80c3427c1c78483207a)) (q (ReplayFast.packedGroup 3 0x1e0a680071b5a34c40028297007e451c6e7808f00b200940e1900516d1001e00880071a5a28ac514802900660ee41df8027003d001e041801f000e34ac00a803d168617a402040078106007c0eb801516c600140e191470002003c00291450031001600d802b0012001c02b805b01c60012003c011000d002600d8031006a00541bd8b630072070c0048017003d00d66378031803600ac00a8031024a2c8a018c0430106007a015c14d1b5a00ac00a814d18ea05346dc8229009d00ae0a6801d805e2da200dc01b005e007200dc14d0002005400d401d80022d9a00dcdc3003636da002c02f0009006e0168c728033) (ReplayFast.packedGroup 2 0x40028007004204e400191470035001e02380068007000c004800b0265000e0048003006e002e9a280068013001c023800c800f001c00580070012053400180130039002601180070782004c001802f1645001e0008d69029a35b40168c5c800b00140038bfd006d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27922 : (runProg 6 (evenMask 217) (s27922,get4 s27922 0) p27922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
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
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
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
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h83 h85 h89 h101 h108 h114 h115 h118 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u108 Z2473 108) 112)
  have u110 := (R u112 (R u108 Z2477 108) 112)
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u61 := (R u125 Z3105 125)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s27922 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4462,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1219 32),Z5742,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z7119 u89 89),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3522,(R Z7721 u89 89),Z3522,Z3522⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4735,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1446 96),(R Z6750 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u118 Z2775 118),(R (R Z7239 u74 74) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3774⟩,⟨⟨Z647,Z5092,Z647,Z647⟩,⟨(R u96 Z1645 96),Z6881,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z3035,Z7364,Z3035,Z3035⟩,Z4010⟩,⟨⟨Z999,Z5454,Z999,Z999⟩,⟨(R u118 Z1969 118),Z6994,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3324,(R Z7519 u89 89),Z3324,Z3324⟩,Z4238⟩⟩,⟨⟨⟨Z160,Z4519,Z160,Z160⟩,⟨Z1307,(R Z6209 u74 74),Z1307,Z1307⟩,⟨(R u101 Z2339 101),Z7152,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3615,Z7766,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z443 65),Z4817,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1519,Z6776,Z1519,Z1519⟩,⟨Z2821,(R Z7272 u74 74),Z2821,Z2821⟩,Z3842⟩,⟨⟨Z695,Z5321,Z695,Z695⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6903 u74 74),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u108 Z3088 108),Z7404,(R u108 Z3088 108),(R u108 Z3088 108)⟩,Z4066⟩,⟨⟨(R u21 Z1046 21),Z5494,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u48 Z2047 48),Z7032,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3388,Z7555,Z3388,Z3388⟩,Z4294⟩⟩,⟨⟨⟨Z247,Z4582,Z247,Z247⟩,⟨(R (R Z1358 u74 74) u89 89),Z6543,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2405 48),(R Z7181 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3654,Z7837,Z3654,Z3654⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4953,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z6802,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2891 u104 104) u128 128),Z7305,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,Z3873⟩,⟨⟨Z764,Z5373,Z764,Z764⟩,⟨Z1821,Z6932,Z1821,Z1821⟩,⟨(R u125 (R Z3153 u117 117) 125),(R Z7440 u89 89),(R u125 (R Z3153 u117 117) 125),(R u125 (R Z3153 u117 117) 125)⟩,Z4130⟩,⟨⟨(R u21 Z1100 21),Z5606,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2145,(R Z7057 u89 89),Z2145,Z2145⟩,⟨Z3436,(R Z7595 u83 83),Z3436,Z3436⟩,Z4354⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4674,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1410 u83 83) u89 89),Z6724,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2646,(R Z7205 u74 74),Z2646,Z2646⟩,Z3735⟩,⟨⟨(R Z591 u44 44),Z4992,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1582 32),(R Z6837 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2984,(R Z7329 u83 83),Z2984,Z2984⟩,Z3951⟩,⟨⟨Z920,Z5416,Z920,Z920⟩,⟨(R u108 Z1864 108),Z6957,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z3235 u61 61),Z7477,(R Z3235 u61 61),(R Z3235 u61 61)⟩,Z4186⟩,⟨⟨Z1167,Z5665,Z1167,Z1167⟩,⟨Z2205,(R Z7084 u89 89),Z2205,Z2205⟩,⟨Z3488,(R Z7690 u89 89),Z3488,Z3488⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4478,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1235 96),Z5797,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z7125 u89 89),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3555,Z7734,Z3555,Z3555⟩⟩,⟨⟨Z353,Z4739,Z353,Z353⟩,⟨(R u96 Z1456 96),(R Z6755 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z7245 u74 74) u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3800⟩,⟨⟨Z654,Z5101,Z654,Z654⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6887,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z3049 u115 115),Z7377,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4018⟩,⟨⟨Z1027,Z5466,Z1027,Z1027⟩,⟨Z2002,Z6999,Z2002,Z2002⟩,⟨Z3328,Z7528,Z3328,Z3328⟩,Z4247⟩⟩,⟨⟨⟨Z186,Z4530,Z186,Z186⟩,⟨Z1315,(R Z6297 u83 83),Z1315,Z1315⟩,⟨(R u48 Z2350 48),Z7159,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3619,Z7780,Z3619,Z3619⟩⟩,⟨⟨Z471,Z4861,Z471,Z471⟩,⟨(R u32 Z1523 32),(R Z6782 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7279 u74 74),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3852⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5342,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6911 u74 74),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R Z3100 u128 128),Z7409,(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4078⟩,⟨⟨(R u21 Z1056 21),Z5512,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2084,(R (R Z7040 u74 74) u83 83),Z2084,Z2084⟩,⟨Z3395,(R (R Z7578 u83 83) u89 89),Z3395,Z3395⟩,Z4310⟩⟩,⟨⟨⟨Z267,Z4618,Z267,Z267⟩,⟨Z1369,Z6573,Z1369,Z1369⟩,⟨(R u48 Z2409 48),(R Z7188 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3684⟩,⟨⟨Z557,Z4960,Z557,Z557⟩,⟨(R u96 Z1561 96),(R Z6809 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 (R u113 Z2930 113) 125),Z7311,(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩,Z3878⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5381,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1837,Z6937,Z1837,Z1837⟩,⟨Z3158,Z7446,Z3158,Z3158⟩,Z4138⟩,⟨⟨(R u118 Z1137 118),Z5619,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z2158 u44 44),Z7064,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3446,(R Z7602 u83 83),Z3446,Z3446⟩,Z4370⟩⟩,⟨⟨⟨Z309,Z4686,Z309,Z309⟩,⟨(R u32 Z1418 32),Z6729,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7211 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3758⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4997,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u96 Z1602 96),Z6844,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2993 u114 114),(R Z7346 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3978⟩,⟨⟨(R Z934 u114 114),Z5432,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R Z6964 u83 83),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u125 Z3252 125),(R Z7491 u83 83),(R u125 Z3252 125),(R u125 Z3252 125)⟩,Z4198⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5679,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z2214 u44 44),Z7089,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3496,(R Z7695 u89 89),Z3496,Z3496⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4490,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1242 96),Z6005,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z7131,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3561,Z7739,Z3561,Z3561⟩⟩,⟨⟨Z379,Z4786,Z379,Z379⟩,⟨Z1466,(R Z6762 u74 74),Z1466,Z1466⟩,⟨Z2795,(R Z7251 u74 74),Z2795,Z2795⟩,Z3824⟩,⟨⟨(R Z668 u69 69),Z5173,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1712,Z6892,Z1712,Z1712⟩,⟨Z3054,Z7386,Z3054,Z3054⟩,Z4031⟩,⟨⟨Z1034,Z5474,Z1034,Z1034⟩,⟨Z2022,Z7006,Z2022,Z2022⟩,⟨Z3339,Z7535,Z3339,Z3339⟩,Z4262⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4546,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1327,(R Z6357 u89 89),Z1327,Z1327⟩,⟨(R u48 Z2360 48),Z7168,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3639,Z7792,Z3639,Z3639⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4937,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),Z6787,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2840,(R Z7288 u74 74),Z2840,Z2840⟩,Z3859⟩,⟨⟨Z738,Z5347,Z738,Z738⟩,⟨(R (R Z1789 u3 3) u51 51),Z6917,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u125 Z3137 125),(R Z7416 u83 83),(R u125 Z3137 125),(R u125 Z3137 125)⟩,Z4098⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5550,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z2130 u97 97),(R Z7046 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3418,(R (R Z7584 u83 83) u89 89),Z3418,Z3418⟩,Z4322⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4646,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1376,Z6647,Z1376,Z1376⟩,⟨(R u48 Z2469 48),(R Z7193 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3704⟩,⟨⟨(R Z563 u67 67),Z4979,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1574 32),(R Z6815 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2958,Z7317,Z2958,Z2958⟩,Z3882⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5385,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1847,Z6944,Z1847,Z1847⟩,⟨(R (R Z3182 u54 54) u61 61),Z7451,(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩,Z4154⟩,⟨⟨(R Z1142 u85 85),Z5638,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z2165 108),(R Z7071 u89 89),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3455,(R Z7615 u83 83),Z3455,Z3455⟩,Z4383⟩⟩,⟨⟨⟨Z320,Z4706,Z320,Z320⟩,⟨(R u32 Z1425 32),Z6738,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2673,(R (R Z7217 u74 74) u83 83),Z2673,Z2673⟩,Z3762⟩,⟨⟨Z628,Z5012,Z628,Z628⟩,⟨(R u96 Z1606 96),Z6854,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2999,(R Z7351 u89 89),Z2999,Z2999⟩,Z3986⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5437,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1937,(R Z6982 u89 89),Z1937,Z1937⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7497 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4219⟩,⟨⟨Z1201,Z5697,Z1201,Z1201⟩,⟨(R u108 Z2223 108),(R Z7097 u83 83),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3503,(R Z7702 u89 89),Z3503,Z3503⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4503,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1255,Z6153,Z1255,Z1255⟩,⟨(R Z2318 u61 61),Z7138,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3575,Z7752,Z3575,Z3575⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4798,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1489 u61 61),Z6769,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2807,(R Z7258 u74 74),Z2807,Z2807⟩,Z3829⟩,⟨⟨Z676,Z5271,Z676,Z676⟩,⟨(R (R Z1736 u2 2) u50 50),Z6898,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R Z3078 u44 44),(R Z7398 u83 83),(R Z3078 u44 44),(R Z3078 u44 44)⟩,Z4051⟩,⟨⟨(R Z1038 u83 83),Z5488,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u48 Z2038 48),Z7019,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3375,Z7549,Z3375,Z3375⟩,Z4278⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4562,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6425 u83 83),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2364 48),(R (R Z7175 u74 74) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3645,Z7821,Z3645,Z3645⟩⟩,⟨⟨Z518,Z4943,Z518,Z518⟩,⟨(R u96 Z1547 96),(R Z6795 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2866 u54 54),(R Z7296 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3863⟩,⟨⟨Z748,Z5354,Z748,Z748⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6922,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u125 Z3144 125),(R Z7434 u89 89),(R u125 Z3144 125),(R u125 Z3144 125)⟩,Z4114⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5591,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2136,(R Z7051 u74 74),Z2136,Z2136⟩,⟨Z3430,(R Z7590 u83 83),Z3430,Z3430⟩,Z4335⟩⟩,⟨⟨⟨Z291,Z4662,Z291,Z291⟩,⟨Z1396,Z6717,Z1396,Z1396⟩,⟨(R u113 Z2519 113),(R Z7199 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩,⟨⟨Z568,Z4984,Z568,Z568⟩,⟨(R u32 Z1578 32),(R Z6832 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7323 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3886⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5402,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1854,Z6950,Z1854,Z1854⟩,⟨(R u125 (R u118 Z3193 118) 125),Z7468,(R u125 (R u118 Z3193 118) 125),(R u125 (R u118 Z3193 118) 125)⟩,Z4167⟩,⟨⟨(R u21 Z1160 21),Z5654,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2189,Z7078,Z2189,Z2189⟩,⟨Z3463,(R Z7627 u83 83),Z3463,Z3463⟩,Z4394⟩⟩,⟨⟨⟨Z334,Z4718,Z334,Z334⟩,⟨(R u32 Z1432 32),Z6744,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7223 u74 74) u83 83),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3767⟩,⟨⟨Z638,Z5020,Z638,Z638⟩,⟨(R u32 Z1631 32),Z6870,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z3018,Z7358,Z3018,Z3018⟩,Z3995⟩,⟨⟨Z992,Z5445,Z992,Z992⟩,⟨(R Z1950 u54 54),(R Z6988 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3319,(R Z7513 u89 89),Z3319,Z3319⟩,Z4230⟩,⟨⟨(R u32 Z1212 32),Z5719,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2231,(R Z7103 u83 83),Z2231,Z2231⟩,⟨Z3510,(R Z7715 u89 89),Z3510,Z3510⟩,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4466,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1221 32),Z5746,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z7121 u89 89),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3524,(R Z7727 u89 89),Z3524,Z3524⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4736,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),(R (R Z6751 u74 74) u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u118 Z2776 118),(R (R Z7241 u74 74) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3793⟩,⟨⟨Z648,Z5093,Z648,Z648⟩,⟨(R u96 Z1648 96),(R Z6884 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z3044,Z7366,Z3044,Z3044⟩,Z4011⟩,⟨⟨Z1005,Z5455,Z1005,Z1005⟩,⟨Z1977,Z6995,Z1977,Z1977⟩,⟨Z3325,(R Z7520 u89 89),Z3325,Z3325⟩,Z4242⟩⟩,⟨⟨⟨Z161,Z4522,Z161,Z161⟩,⟨Z1309,(R Z6221 u74 74),Z1309,Z1309⟩,⟨(R u125 Z2340 125),Z7154,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3616,Z7776,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z447 65),Z4826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1520 32),Z6777,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2822,(R Z7274 u74 74),Z2822,Z2822⟩,Z3847⟩,⟨⟨Z697,Z5326,Z697,Z697⟩,⟨(R Z1760 u97 97),(R (R Z6904 u74 74) u83 83),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u108 Z3092 108),Z7405,(R u108 Z3092 108),(R u108 Z3092 108)⟩,Z4070⟩,⟨⟨(R u21 Z1050 21),Z5498,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u48 Z2048 48),(R Z7037 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3390,Z7561,Z3390,Z3390⟩,Z4298⟩⟩,⟨⟨⟨Z261,Z4586,Z261,Z261⟩,⟨Z1360,Z6557,Z1360,Z1360⟩,⟨(R u48 Z2406 48),(R Z7184 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3656,Z7838,Z3656,Z3656⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4954,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z6803,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2921 113),(R Z7307 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3874⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5375,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1822,(R Z6933 u83 83),Z1822,Z1822⟩,⟨(R u125 (R Z3155 u117 117) 125),(R Z7441 u89 89),(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩,Z4131⟩,⟨⟨(R u21 Z1101 21),Z5607,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2146,Z7058,Z2146,Z2146⟩,⟨Z3437,(R Z7598 u83 83),Z3437,Z3437⟩,Z4358⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4675,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1412 u83 83) u89 89),Z6725,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2647,(R Z7206 u74 74),Z2647,Z2647⟩,Z3737⟩,⟨⟨(R u108 Z600 108),Z4993,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u96 Z1599 96),Z6839,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2985,(R Z7330 u83 83),Z2985,Z2985⟩,Z3971⟩,⟨⟨(R Z931 u114 114),Z5421,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1867 u104 104),(R (R Z6960 u83 83) u89 89),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3236,Z7484,Z3236,Z3236⟩,Z4187⟩,⟨⟨Z1184,Z5666,Z1184,Z1184⟩,⟨Z2209,Z7085,Z2209,Z2209⟩,⟨Z3489,(R Z7691 u89 89),Z3489,Z3489⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4482,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u96 Z1236 96),Z5800,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 (R u108 Z2281 108) 112),(R Z7126 u89 89),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3557,Z7735,Z3557,Z3557⟩⟩,⟨⟨Z354,Z4741,Z354,Z354⟩,⟨(R u96 Z1457 96),(R Z6758 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7246 u74 74) u89 89),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3820⟩,⟨⟨Z660,Z5158,Z660,Z660⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6888 u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z3050 u115 115),Z7379,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4022⟩,⟨⟨Z1029,Z5467,Z1029,Z1029⟩,⟨(R u101 Z2015 101),Z7002,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z3333,Z7529,Z3333,Z3333⟩,Z4250⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4531,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1316,(R Z6299 u83 83),Z1316,Z1316⟩,⟨(R u48 Z2351 48),Z7160,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3620,Z7784,Z3620,Z3620⟩⟩,⟨⟨Z472,Z4862,Z472,Z472⟩,⟨(R u32 Z1530 32),Z6783,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7280 u74 74),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3854⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z5343,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1765,(R Z6913 u74 74),Z1765,Z1765⟩,⟨(R u125 Z3132 125),(R (R Z7412 u83 83) u89 89),(R u125 Z3132 125),(R u125 Z3132 125)⟩,Z4082⟩,⟨⟨(R u21 Z1057 21),Z5514,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7042 u74 74) u89 89),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3397,(R (R Z7579 u83 83) u89 89),Z3397,Z3397⟩,Z4314⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4626,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1371,Z6575,Z1371,Z1371⟩,⟨(R u48 Z2410 48),(R (R Z7189 u74 74) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3697⟩,⟨⟨(R Z559 u67 67),Z4967,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1570,(R Z6811 u83 83),Z1570,Z1570⟩,⟨(R u113 Z2933 113),Z7313,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3879⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5382,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1839 u44 44),Z6939,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z3179 u54 54) u61 61),Z7447,(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩,Z4139⟩,⟨⟨(R u118 Z1139 118),Z5624,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z2159 u44 44),Z7066,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3447,(R Z7603 u83 83),Z3447,Z3447⟩,Z4374⟩⟩,⟨⟨⟨Z310,Z4690,Z310,Z310⟩,⟨(R u32 Z1419 32),Z6733,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7212 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3759⟩,⟨⟨Z618,Z5001,Z618,Z618⟩,⟨(R u96 Z1603 96),Z6846,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2994 u114 114),(R Z7347 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3979⟩,⟨⟨Z941,Z5433,Z941,Z941⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z6967 u83 83),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7492 u83 83),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,Z4202⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5692,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u108 Z2217 108),Z7091,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3498,(R Z7698 u89 89),Z3498,Z3498⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4494,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1244 96),Z6111,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u108 Z2292 108),Z7133,(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨Z3564,Z7748,Z3564,Z3564⟩⟩,⟨⟨Z380,Z4789,Z380,Z380⟩,⟨(R u21 Z1471 21),Z6765,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2796,(R Z7253 u74 74),Z2796,Z2796⟩,Z3825⟩,⟨⟨(R Z669 u69 69),Z5176,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1723,Z6894,Z1723,Z1723⟩,⟨(R Z3073 u44 44),Z7392,(R Z3073 u44 44),(R Z3073 u44 44)⟩,Z4038⟩,⟨⟨Z1035,Z5475,Z1035,Z1035⟩,⟨(R (R Z2028 u104 104) u111 111),Z7007,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3352,Z7536,Z3352,Z3352⟩,Z4266⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4550,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1328,(R Z6359 u89 89),Z1328,Z1328⟩,⟨(R u48 Z2361 48),Z7170,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3641,Z7794,Z3641,Z3641⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4939,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),Z6789,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2846,(R Z7290 u74 74),Z2846,Z2846⟩,Z3860⟩,⟨⟨Z739,Z5351,Z739,Z739⟩,⟨(R (R Z1791 u3 3) u51 51),Z6918,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u125 Z3138 125),(R Z7419 u83 83),(R u125 Z3138 125),(R u125 Z3138 125)⟩,Z4102⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5587,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R Z2133 u97 97),(R Z7047 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3420,(R (R Z7585 u83 83) u89 89),Z3420,Z3420⟩,Z4326⟩⟩,⟨⟨⟨Z287,Z4650,Z287,Z287⟩,⟨Z1380,Z6701,Z1380,Z1380⟩,⟨(R u48 (R Z2471 u44 44) 48),(R Z7195 u74 74),(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,Z3706⟩,⟨⟨(R Z564 u67 67),Z4980,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1575 32),(R Z6816 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2959,Z7318,Z2959,Z2959⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5389,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1848,(R Z6946 u83 83),Z1848,Z1848⟩,⟨(R Z3184 u54 54),Z7454,(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4155⟩,⟨⟨Z1148,Z5642,Z1148,Z1148⟩,⟨Z2170,Z7072,Z2170,Z2170⟩,⟨Z3456,(R Z7616 u83 83),Z3456,Z3456⟩,Z4386⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4707,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1426 32),Z6739,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2674,(R (R Z7218 u74 74) u83 83),Z2674,Z2674⟩,Z3763⟩,⟨⟨Z632,Z5014,Z632,Z632⟩,⟨(R u96 Z1607 96),Z6863,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z3005,Z7353,Z3005,Z3005⟩,Z3990⟩,⟨⟨Z989,Z5441,Z989,Z989⟩,⟨Z1942,(R Z6983 u89 89),Z1942,Z1942⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7498 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4222⟩,⟨⟨(R u32 Z1203 32),Z5701,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u108 Z2224 108),(R Z7098 u83 83),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3505,(R Z7703 u89 89),Z3505,Z3505⟩,Z4438⟩⟩⟩,⟨⟨⟨⟨Z141,Z4506,Z141,Z141⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6155,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2319 u37 37) u61 61),Z7141,(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3591,Z7755,Z3591,Z3591⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4801,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u125 Z1502 125),Z6770,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R Z2810 u51 51),(R Z7261 u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3830⟩,⟨⟨Z692,Z5315,Z692,Z692⟩,⟨(R (R Z1737 u2 2) u50 50),Z6899,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z3080,(R Z7400 u89 89),Z3080,Z3080⟩,Z4054⟩,⟨⟨(R Z1039 u83 83),Z5489,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u48 Z2041 48),Z7020,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3378,Z7550,Z3378,Z3378⟩,Z4282⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4566,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1355 u89 89),(R Z6433 u83 83),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2402 48),(R (R Z7177 u74 74) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3647,Z7827,Z3647,Z3647⟩⟩,⟨⟨Z519,Z4945,Z519,Z519⟩,⟨(R u96 Z1548 96),Z6796,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u118 Z2867 118),Z7297,(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3864⟩,⟨⟨Z749,Z5356,Z749,Z749⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6923,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u125 Z3147 125),(R Z7435 u89 89),(R u125 Z3147 125),(R u125 Z3147 125)⟩,Z4118⟩,⟨⟨Z1095,Z5597,Z1095,Z1095⟩,⟨Z2141,Z7053,Z2141,Z2141⟩,⟨Z3432,(R Z7591 u83 83),Z3432,Z3432⟩,Z4338⟩⟩,⟨⟨⟨Z293,Z4663,Z293,Z293⟩,⟨Z1405,(R Z6718 u83 83),Z1405,Z1405⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z7200 u74 74),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,Z3719⟩,⟨⟨(R Z587 u44 44),Z4985,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1579 32),(R Z6833 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7325 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3907⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5403,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u108 Z1858 108),Z6952,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z3211,Z7470,Z3211,Z3211⟩,Z4178⟩,⟨⟨(R u21 Z1161 21),Z5656,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2200,Z7079,Z2200,Z2200⟩,⟨Z3464,(R Z7628 u83 83),Z3464,Z3464⟩,Z4395⟩⟩,⟨⟨⟨Z335,Z4722,Z335,Z335⟩,⟨(R u96 Z1440 96),Z6745,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7224 u74 74) u83 83),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3769⟩,⟨⟨(R Z640 u9 9),Z5028,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1642 32),Z6871,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7359,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3998⟩,⟨⟨Z993,Z5447,Z993,Z993⟩,⟨(R u118 (R u101 Z1956 101) 118),(R Z6989 u89 89),(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨Z3320,(R Z7515 u89 89),Z3320,Z3320⟩,Z4231⟩,⟨⟨(R u32 Z1215 32),Z5724,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2235,(R Z7104 u83 83),Z2235,Z2235⟩,⟨Z3515,(R Z7716 u89 89),Z3515,Z3515⟩,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1229 96),Z5768,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z7122 u89 89),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3525,(R Z7728 u89 89),Z3525,Z3525⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4737,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),(R (R Z6753 u74 74) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u118 Z2780 118),(R (R Z7242 u74 74) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3794⟩,⟨⟨Z650,Z5095,Z650,Z650⟩,⟨(R u96 Z1649 96),Z6885,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z3046 u115 115),Z7367,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4014⟩,⟨⟨Z1014,Z5458,Z1014,Z1014⟩,⟨Z1996,Z6997,Z1996,Z1996⟩,⟨Z3326,Z7524,Z3326,Z3326⟩,Z4243⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4526,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1312,(R Z6225 u74 74),Z1312,Z1312⟩,⟨(R u125 (R u101 Z2341 101) 125),Z7155,(R u125 (R u101 Z2341 101) 125),(R u125 (R u101 Z2341 101) 125)⟩,⟨Z3617,Z7778,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z450 65),Z4828,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1521 32),Z6779,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2823,(R Z7275 u74 74),Z2823,Z2823⟩,Z3848⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z5331,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6906 u74 74) u89 89),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u108 Z3094 108),Z7407,(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4071⟩,⟨⟨(R u21 Z1051 21),Z5502,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u48 Z2050 48),(R Z7038 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3393,Z7562,Z3393,Z3393⟩,Z4302⟩⟩,⟨⟨⟨Z262,Z4594,Z262,Z262⟩,⟨Z1362,Z6561,Z1362,Z1362⟩,⟨(R u48 Z2407 48),(R Z7185 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3675,Z7849,Z3675,Z3675⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4956,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z6807 u83 83) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u125 (R u113 Z2924 113) 125),(R Z7309 u89 89),(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩,Z3875⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5376,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1828,(R Z6935 u89 89),Z1828,Z1828⟩,⟨(R u125 (R Z3156 u117 117) 125),(R Z7442 u89 89),(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩,Z4134⟩,⟨⟨(R u21 Z1103 21),Z5611,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2153,Z7059,Z2153,Z2153⟩,⟨Z3439,(R Z7599 u83 83),Z3439,Z3439⟩,Z4362⟩⟩,⟨⟨⟨Z300,Z4678,Z300,Z300⟩,⟨Z1413,Z6727,Z1413,Z1413⟩,⟨Z2648,(R Z7208 u74 74),Z2648,Z2648⟩,Z3741⟩,⟨⟨(R u108 Z601 108),Z4995,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 Z1600 96),Z6841,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2988,(R Z7343 u89 89),Z2988,Z2988⟩,Z3974⟩,⟨⟨(R Z932 u114 114),Z5422,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u101 Z1899 101),(R Z6961 u83 83),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u125 Z3248 125),Z7486,(R u125 Z3248 125),(R u125 Z3248 125)⟩,Z4190⟩,⟨⟨Z1194,Z5667,Z1194,Z1194⟩,⟨(R Z2211 u44 44),Z7086,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3493,(R Z7693 u89 89),Z3493,Z3493⟩,Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4486,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1238 96),Z5955,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z7128,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3559,Z7737,Z3559,Z3559⟩⟩,⟨⟨Z377,Z4742,Z377,Z377⟩,⟨(R u96 Z1458 96),(R Z6760 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7248 u74 74),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3821⟩,⟨⟨(R Z665 u69 69),Z5160,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6890 u89 89),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z3051 u115 115),Z7380,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4023⟩,⟨⟨Z1030,Z5468,Z1030,Z1030⟩,⟨(R u101 Z2016 101),Z7003,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3335,Z7532,Z3335,Z3335⟩,Z4254⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4538,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1317,(R Z6305 u89 89),Z1317,Z1317⟩,⟨(R u48 Z2352 48),Z7161,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3632,Z7785,Z3632,Z3632⟩⟩,⟨⟨Z475,Z4867,Z475,Z475⟩,⟨(R u32 Z1531 32),Z6784,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7281 u74 74),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3855⟩,⟨⟨Z724,Z5345,Z724,Z724⟩,⟨Z1770,(R Z6914 u74 74),Z1770,Z1770⟩,⟨(R u125 Z3134 125),(R Z7413 u83 83),(R u125 Z3134 125),(R u125 Z3134 125)⟩,Z4090⟩,⟨⟨(R u21 Z1058 21),Z5522,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7043 u74 74),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3412,(R (R Z7581 u83 83) u89 89),Z3412,Z3412⟩,Z4315⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4634,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1374,Z6639,Z1374,Z1374⟩,⟨(R u48 Z2411 48),(R (R Z7191 u74 74) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3699⟩,⟨⟨(R Z560 u67 67),Z4969,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1572,(R Z6812 u83 83),Z1572,Z1572⟩,⟨(R u125 (R u113 Z2936 113) 125),Z7314,(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩,Z3880⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5383,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1843 u44 44),Z6940,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z3180 u54 54) u61 61),Z7449,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩,Z4142⟩,⟨⟨(R u118 Z1140 118),Z5636,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2162 u44 44),Z7068,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3452,(R Z7612 u83 83),Z3452,Z3452⟩,Z4378⟩⟩,⟨⟨⟨Z314,Z4698,Z314,Z314⟩,⟨(R u32 Z1420 32),(R Z6735 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7213 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3760⟩,⟨⟨Z621,Z5006,Z621,Z621⟩,⟨(R u96 Z1604 96),Z6849,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2996 u114 114),(R Z7349 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3982⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5434,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z6968 u83 83),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7494 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4206⟩,⟨⟨(R Z1198 u85 85),Z5693,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2218 108),Z7093,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3500,(R Z7699 u89 89),Z3500,Z3500⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1245 96),Z6115,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2295,Z7134,Z2295,Z2295⟩,⟨Z3566,Z7750,Z3566,Z3566⟩⟩,⟨⟨Z385,Z4790,Z385,Z385⟩,⟨(R u21 Z1477 21),(R Z6766 u83 83),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2797,(R Z7254 u74 74),Z2797,Z2797⟩,Z3826⟩,⟨⟨(R Z670 u69 69),Z5177,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1734 u2 2),Z6895,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R Z3075 u44 44),Z7393,(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z4046⟩,⟨⟨(R Z1036 u83 83),Z5476,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u48 Z2032 48),Z7016,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3357,Z7537,Z3357,Z3357⟩,Z4270⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4554,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,Z6373,Z1330,Z1330⟩,⟨(R u48 Z2362 48),(R Z7173 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3642,Z7819,Z3642,Z3642⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4940,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1535 32),Z6790,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2862 u54 54),Z7293,(R Z2862 u54 54),(R Z2862 u54 54)⟩,Z3861⟩,⟨⟨Z742,Z5352,Z742,Z742⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6919 u83 83),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u125 Z3141 125),(R Z7420 u83 83),(R u125 Z3141 125),(R u125 Z3141 125)⟩,Z4106⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5588,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R Z2134 u97 97),(R Z7049 u74 74),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3424,(R (R Z7586 u83 83) u89 89),Z3424,Z3424⟩,Z4330⟩⟩,⟨⟨⟨Z288,Z4654,Z288,Z288⟩,⟨Z1383,(R Z6714 u74 74),Z1383,Z1383⟩,⟨(R u49 Z2500 49),(R Z7196 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3708⟩,⟨⟨Z565,Z4981,Z565,Z565⟩,⟨(R u32 Z1576 32),(R Z6829 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2962,(R (R Z7321 u83 83) u89 89),Z2962,Z2962⟩,Z3884⟩,⟨⟨Z883,Z5397,Z883,Z883⟩,⟨(R u108 Z1852 108),(R Z6948 u89 89),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u125 (R u118 Z3189 118) 125),Z7457,(R u125 (R u118 Z3189 118) 125),(R u125 (R u118 Z3189 118) 125)⟩,Z4162⟩,⟨⟨(R u21 Z1149 21),Z5646,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z2176 108),Z7073,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3460,(R Z7619 u83 83),Z3460,Z3460⟩,Z4387⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4710,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1430 32),Z6741,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7220 u74 74) u83 83),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3764⟩,⟨⟨Z633,Z5015,Z633,Z633⟩,⟨(R u96 Z1608 96),Z6866,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z3006,Z7355,Z3006,Z3006⟩,Z3991⟩,⟨⟨Z990,Z5442,Z990,Z990⟩,⟨(R (R Z1945 u37 37) u54 54),(R Z6985 u89 89),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z3317,(R Z7499 u83 83),Z3317,Z3317⟩,Z4226⟩,⟨⟨(R u32 Z1206 32),Z5711,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u108 Z2225 108),(R Z7100 u83 83),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3506,(R Z7712 u89 89),Z3506,Z3506⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨Z158,Z4507,Z158,Z158⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6193 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2321 u37 37) u61 61),Z7142,(R (R Z2321 u37 37) u61 61),(R (R Z2321 u37 37) u61 61)⟩,⟨Z3613,Z7763,Z3613,Z3613⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4803,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u125 Z1508 125),Z6772,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R Z2812 u51 51),(R Z7262 u74 74),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3831⟩,⟨⟨Z693,Z5317,Z693,Z693⟩,⟨Z1753,(R Z6901 u74 74),Z1753,Z1753⟩,⟨(R u108 Z3081 108),Z7401,(R u108 Z3081 108),(R u108 Z3081 108)⟩,Z4058⟩,⟨⟨(R u21 Z1044 21),Z5492,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2044 48),Z7024,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3384,Z7553,Z3384,Z3384⟩,Z4286⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4574,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6525 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2403 48),(R Z7178 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3649,Z7828,Z3649,Z3649⟩⟩,⟨⟨Z522,Z4946,Z522,Z522⟩,⟨(R u96 Z1549 96),Z6797,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u118 Z2870 118),Z7298,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3866⟩,⟨⟨Z761,Z5357,Z761,Z761⟩,⟨Z1818,Z6925,Z1818,Z1818⟩,⟨(R u125 Z3150 125),(R Z7437 u89 89),(R u125 Z3150 125),(R u125 Z3150 125)⟩,Z4123⟩,⟨⟨(R u21 Z1096 21),Z5598,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2142,Z7054,Z2142,Z2142⟩,⟨Z3433,(R Z7593 u83 83),Z3433,Z3433⟩,Z4342⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4666,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6720 u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2628,(R (R Z7202 u74 74) u83 83),Z2628,Z2628⟩,Z3724⟩,⟨⟨(R Z588 u44 44),Z4990,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1580 32),(R Z6835 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7326 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3927⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5407,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u108 Z1859 108),Z6955,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z3233 u61 61),Z7471,(R Z3233 u61 61),(R Z3233 u61 61)⟩,Z4179⟩,⟨⟨(R u21 Z1163 21),Z5657,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2203,Z7080,Z2203,Z2203⟩,⟨Z3465,(R Z7630 u83 83),Z3465,Z3465⟩,Z4398⟩⟩,⟨⟨⟨Z336,Z4726,Z336,Z336⟩,⟨(R u96 Z1444 96),(R Z6748 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z7225 u74 74) u83 83),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3771⟩,⟨⟨(R Z643 u9 9),Z5041,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1643 96),Z6872,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7360,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3999⟩,⟨⟨Z995,Z5449,Z995,Z995⟩,⟨(R u101 Z1957 101),(R Z6990 u89 89),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z3321,(R Z7516 u89 89),Z3321,Z3321⟩,Z4234⟩,⟨⟨(R u32 Z1216 32),Z5737,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2241 u111 111),(R Z7105 u83 83),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3519,(R Z7719 u89 89),Z3519,Z3519⟩,Z4454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4474,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1232 96),Z5773,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z7124 u89 89),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3553,(R Z7730 u89 89),Z3553,Z3553⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4738,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),(R Z6754 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z7244 u74 74) u89 89),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3799⟩,⟨⟨Z651,Z5096,Z651,Z651⟩,⟨(R u96 Z1652 96),Z6886,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z3047 u115 115),Z7368,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4015⟩,⟨⟨Z1015,Z5463,Z1015,Z1015⟩,⟨(R Z2001 u37 37),Z6998,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z3327,Z7525,Z3327,Z3327⟩,Z4246⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4527,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1313,Z6287,Z1313,Z1313⟩,⟨(R u48 Z2349 48),Z7156,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3618,Z7779,Z3618,Z3618⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4839,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1522 32),(R Z6780 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2833,(R Z7276 u74 74),Z2833,Z2833⟩,Z3849⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z5340,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6907 u74 74),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u108 Z3098 108),Z7408,(R u108 Z3098 108),(R u108 Z3098 108)⟩,Z4074⟩,⟨⟨(R u21 Z1052 21),Z5511,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z2083,(R Z7039 u74 74),Z2083,Z2083⟩,⟨Z3394,Z7564,Z3394,Z3394⟩,Z4306⟩⟩,⟨⟨⟨Z263,Z4610,Z263,Z263⟩,⟨Z1368,Z6563,Z1368,Z1368⟩,⟨(R u48 Z2408 48),(R Z7186 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3680⟩,⟨⟨Z544,Z4959,Z544,Z544⟩,⟨(R u96 Z1560 96),(R Z6808 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2927 113),Z7310,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3876⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5377,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1834,Z6936,Z1834,Z1834⟩,⟨(R u125 (R Z3157 u117 117) 125),Z7444,(R u125 (R Z3157 u117 117) 125),(R u125 (R Z3157 u117 117) 125)⟩,Z4135⟩,⟨⟨(R u118 Z1134 118),Z5616,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2156,Z7061,Z2156,Z2156⟩,⟨Z3445,(R Z7601 u83 83),Z3445,Z3445⟩,Z4366⟩⟩,⟨⟨⟨Z308,Z4682,Z308,Z308⟩,⟨(R u32 Z1414 32),Z6728,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7209 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3756⟩,⟨⟨(R u108 Z611 108),Z4996,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 Z1601 96),Z6842,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2991,(R Z7344 u89 89),Z2991,Z2991⟩,Z3975⟩,⟨⟨(R Z933 u114 114),Z5424,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R Z6962 u83 83),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R u125 Z3250 125),(R (R Z7490 u83 83) u89 89),(R u125 Z3250 125),(R u125 Z3250 125)⟩,Z4194⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5671,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z2212 u44 44),Z7088,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3495,(R Z7694 u89 89),Z3495,Z3495⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4487,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1241 96),(R Z5977 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 (R u108 Z2286 108) 112),Z7130,(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3560,Z7738,Z3560,Z3560⟩⟩,⟨⟨Z378,Z4744,Z378,Z378⟩,⟨Z1463,(R Z6761 u74 74),Z1463,Z1463⟩,⟨Z2787,(R Z7250 u74 74),Z2787,Z2787⟩,Z3823⟩,⟨⟨(R Z666 u69 69),Z5163,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6891,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3052,Z7381,Z3052,Z3052⟩,Z4026⟩,⟨⟨Z1031,Z5472,Z1031,Z1031⟩,⟨(R u101 Z2019 101),Z7005,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z3337,Z7533,Z3337,Z3337⟩,Z4258⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4542,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1322,(R Z6307 u89 89),Z1322,Z1322⟩,⟨(R u48 Z2359 48),Z7167,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3633,Z7791,Z3633,Z3633⟩⟩,⟨⟨Z478,Z4930,Z478,Z478⟩,⟨(R u32 Z1532 32),Z6786,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7287 u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3858⟩,⟨⟨Z735,Z5346,Z735,Z735⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6915 u74 74),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u125 Z3135 125),(R Z7414 u83 83),(R u125 Z3135 125),(R u125 Z3135 125)⟩,Z4094⟩,⟨⟨(R u21 Z1062 21),Z5544,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7044 u74 74),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3417,(R (R Z7582 u83 83) u89 89),Z3417,Z3417⟩,Z4318⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4638,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1375,Z6641,Z1375,Z1375⟩,⟨(R u48 Z2464 48),(R Z7192 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3703⟩,⟨⟨(R Z562 u67 67),Z4970,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1573 32),(R Z6814 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2946,Z7316,Z2946,Z2946⟩,Z3881⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5384,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u108 Z1846 108),Z6942,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z3181 u61 61),Z7450,(R Z3181 u61 61),(R Z3181 u61 61)⟩,Z4150⟩,⟨⟨(R u118 Z1141 118),Z5637,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u108 Z2164 108),(R Z7069 u83 83),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3454,(R Z7614 u83 83),Z3454,Z3454⟩,Z4382⟩⟩,⟨⟨⟨Z315,Z4699,Z315,Z315⟩,⟨(R u32 Z1424 32),(R Z6737 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2672,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2672,Z2672⟩,Z3761⟩,⟨⟨Z622,Z5011,Z622,Z622⟩,⟨(R u96 Z1605 96),Z6850,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2997 u114 114),(R Z7350 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3983⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5436,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R Z6969 u83 83),Z1924,Z1924⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7495 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4210⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5696,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u108 Z2219 108),(R (R Z7096 u83 83) u89 89),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3501,(R Z7701 u89 89),Z3501,Z3501⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4502,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1247 96),(R Z6119 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2316 u37 37) u61 61),Z7135,(R (R Z2316 u37 37) u61 61),(R (R Z2316 u37 37) u61 61)⟩,⟨Z3572,Z7751,Z3572,Z3572⟩⟩,⟨⟨Z391,Z4792,Z391,Z391⟩,⟨(R u21 Z1483 21),(R Z6768 u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2803,(R Z7255 u74 74),Z2803,Z2803⟩,Z3828⟩,⟨⟨Z671,Z5248,Z671,Z671⟩,⟨(R (R Z1735 u2 2) u50 50),Z6897,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R Z3077 u44 44),Z7395,(R Z3077 u44 44),(R Z3077 u44 44)⟩,Z4050⟩,⟨⟨(R Z1037 u83 83),Z5480,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u48 Z2035 48),Z7018,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3359,Z7548,Z3359,Z3359⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4558,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1333,Z6393,Z1333,Z1333⟩,⟨(R u48 Z2363 48),(R Z7174 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3644,Z7820,Z3644,Z3644⟩⟩,⟨⟨Z512,Z4942,Z512,Z512⟩,⟨(R u96 Z1546 96),(R Z6793 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2865,(R Z7294 u83 83),Z2865,Z2865⟩,Z3862⟩,⟨⟨Z747,Z5353,Z747,Z747⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6921 u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u125 Z3143 125),(R Z7421 u83 83),(R u125 Z3143 125),(R u125 Z3143 125)⟩,Z4110⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5589,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R Z2135 u97 97),(R Z7050 u74 74),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3427,(R Z7588 u83 83),Z3427,Z3427⟩,Z4334⟩⟩,⟨⟨⟨Z289,Z4658,Z289,Z289⟩,⟨Z1385,Z6716,Z1385,Z1385⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z7198 u74 74),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3710⟩,⟨⟨Z567,Z4982,Z567,Z567⟩,⟨(R u32 Z1577 32),(R Z6830 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2965,(R Z7322 u83 83),Z2965,Z2965⟩,Z3885⟩,⟨⟨Z894,Z5398,Z894,Z894⟩,⟨(R u108 Z1853 108),Z6949,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u125 Z3191 125),Z7459,(R u125 Z3191 125),(R u125 Z3191 125)⟩,Z4166⟩,⟨⟨(R u21 Z1151 21),Z5653,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7075,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3462,(R Z7620 u83 83),Z3462,Z3462⟩,Z4390⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4714,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1431 32),Z6742,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7221 u74 74) u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3765⟩,⟨⟨Z634,Z5016,Z634,Z634⟩,⟨Z1624,Z6867,Z1624,Z1624⟩,⟨Z3009,Z7356,Z3009,Z3009⟩,Z3994⟩,⟨⟨Z991,Z5444,Z991,Z991⟩,⟨(R Z1946 u37 37),(R Z6986 u89 89),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z3318,(R Z7512 u89 89),Z3318,Z3318⟩,Z4227⟩,⟨⟨(R u32 Z1210 32),Z5716,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2230,(R Z7101 u83 83),Z2230,Z2230⟩,⟨Z3508,(R Z7714 u89 89),Z3508,Z3508⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨Z159,Z4510,Z159,Z159⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6205 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u125 (R u101 Z2338 101) 125),Z7143,(R u125 (R u101 Z2338 101) 125),(R u125 (R u101 Z2338 101) 125)⟩,⟨Z3614,Z7764,Z3614,Z3614⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4816,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6773,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2813 u51 51),(R Z7263 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3832⟩,⟨⟨Z694,Z5320,Z694,Z694⟩,⟨Z1756,(R Z6902 u74 74),Z1756,Z1756⟩,⟨(R u108 Z3086 108),Z7402,(R u108 Z3086 108),(R u108 Z3086 108)⟩,Z4062⟩,⟨⟨(R u21 Z1045 21),Z5493,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u48 Z2045 48),Z7025,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3385,Z7554,Z3385,Z3385⟩,Z4290⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4578,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1357 u74 74) u89 89),Z6541,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2404 48),(R Z7179 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3651,Z7830,Z3651,Z3651⟩⟩,⟨⟨Z531,Z4951,Z531,Z531⟩,⟨(R u96 Z1556 96),Z6800,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u118 Z2879 118),Z7303,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3868⟩,⟨⟨Z762,Z5363,Z762,Z762⟩,⟨Z1819,Z6930,Z1819,Z1819⟩,⟨(R u125 (R Z3152 u117 117) 125),(R Z7438 u89 89),(R u125 (R Z3152 u117 117) 125),(R u125 (R Z3152 u117 117) 125)⟩,Z4126⟩,⟨⟨(R u21 Z1098 21),Z5602,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2144,(R Z7055 u83 83),Z2144,Z2144⟩,⟨Z3434,(R Z7594 u83 83),Z3434,Z3434⟩,Z4346⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4670,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1408 u83 83) u89 89),Z6721,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2645,(R (R Z7204 u74 74) u89 89),Z2645,Z2645⟩,Z3733⟩,⟨⟨(R Z590 u44 44),Z4991,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1581 32),(R Z6836 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2973,(R Z7328 u83 83),Z2973,Z2973⟩,Z3931⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5411,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1860,Z6956,Z1860,Z1860⟩,⟨(R Z3234 u61 61),Z7472,(R Z3234 u61 61),(R Z3234 u61 61)⟩,Z4182⟩,⟨⟨(R u21 Z1164 21),Z5658,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2204,(R Z7082 u83 83),Z2204,Z2204⟩,⟨Z3467,(R Z7688 u89 89),Z3467,Z3467⟩,Z4402⟩⟩,⟨⟨⟨Z346,Z4730,Z346,Z346⟩,⟨(R u96 Z1445 96),(R Z6749 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u118 Z2774 118),(R (R Z7238 u74 74) u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3773⟩,⟨⟨(R Z644 u9 9),Z5090,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1644 96),Z6878,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z3032,Z7363,Z3032,Z3032⟩,Z4002⟩,⟨⟨Z997,Z5453,Z997,Z997⟩,⟨(R u118 (R u101 Z1960 101) 118),Z6992,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨Z3323,(R Z7518 u89 89),Z3323,Z3323⟩,Z4235⟩,⟨⟨(R u32 Z1218 32),Z5738,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z7118 u89 89),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3521,(R Z7720 u89 89),Z3521,Z3521⟩,Z4458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27922 ok27922)
