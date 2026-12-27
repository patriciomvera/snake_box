import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s9370 : Store4 := (node (node (node (node (node (lf 1204357) (lf 837761900606865448) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 891789696731267084) (lf 61026049810471) (lf 61026049810471)) (node (lf 21878079559) (lf 108856349179930) (lf 21878079559) (lf 21878079559)) (node (lf 3391773) (lf 1107993268392181828) (lf 3391773) (lf 3391773))) (node (node (lf 352283) (lf 109962102210632) (lf 352283) (lf 352283)) (node (lf 16376070325) (lf 78068144439310) (lf 16376070325) (lf 16376070325)) (node (lf 46734814781461) (lf 108856349114404) (lf 46734814781461) (lf 46734814781461)) (lf 3522881)) (node (node (lf 84628054252200188107194376) (lf 74769206820872) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639145) (lf 107756703268884) (lf 12416639145) (lf 12416639145)) (node (lf 958501) (lf 7305793449980110340134) (lf 958501) (lf 958501)) (lf 3482023)) (node (node (lf 161631833538599) (lf 76968230027276) (lf 161631833538599) (lf 161631833538599)) (node (lf 1548475) (lf 3355738138) (lf 1548475) (lf 1548475)) (node (lf 16645005492) (lf 108859839004714) (lf 16645005492) (lf 16645005492)) (lf 89619862028304))) (node (node (node (lf 9463472261) (lf 95668451049518) (lf 9463472261) (lf 9463472261)) (node (lf 3288719401) (lf 882782497342373900) (lf 3288719401) (lf 3288719401)) (node (lf 40136939708425) (lf 1107993268392067098) (lf 40136939708425) (lf 40136939708425)) (lf 3309861)) (node (node (lf 11745239183) (lf 136350381572172) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 882783596854001678) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 8187625508) (lf 47834326425623) (lf 47834326425623)) (lf 3293511)) (node (node (lf 10478020867438799962124) (lf 882780298319052808) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16711622825) (lf 135247849406484) (lf 16711622825) (lf 16711622825)) (node (lf 1646761) (lf 134148203626538) (lf 1646761) (lf 1646761)) (lf 3408249)) (node (node (lf 26940786663461) (lf 76969169600524) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819325111) (lf 134148203511834) (lf 12819325111) (lf 12819325111)) (node (lf 13872528070710125068344) (lf 107759522054194) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 89620398899224))) (node (node (node (lf 1122313) (lf 98966985867316) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1107962482066341900) (lf 1482805) (lf 1482805)) (node (lf 1630351) (lf 1107994367903711258) (lf 1630351) (lf 1630351)) (lf 3457321)) (node (node (lf 29139004497941) (lf 136350381604984) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 107756703137812) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 107757643005988) (lf 5973385289) (lf 5973385289)) (lf 3227987)) (node (node (lf 270361) (lf 882780298319118344) (lf 270361) (lf 270361)) (node (lf 67623924949019) (lf 107760327360532) (lf 67623924949019) (lf 67623924949019)) (node (lf 68727597867093) (lf 107759522054186) (lf 68727597867093) (lf 68727597867093)) (lf 3187075)) (node (node (lf 12416524455) (lf 1098955282677186572) (lf 12416524455) (lf 12416524455)) (node (lf 1564861) (lf 882796790993436698) (lf 1564861) (lf 1564861)) (node (lf 69827243729007) (lf 108859839004722) (lf 69827243729007) (lf 69827243729007)) (lf 95668450738204))) (node (node (node (lf 221197) (lf 100066497560630) (lf 221197) (lf 221197)) (node (lf 64324987412517) (lf 9076680866765797359628) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823237144659) (lf 891803990382395428) (lf 185823237144659) (lf 185823237144659)) (lf 3326259)) (node (node (lf 963857191877664914) (lf 630578722004631560) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3825639465) (lf 5503221780) (lf 3825639465) (lf 3825639465)) (node (lf 8120901657) (lf 882796790993469478) (lf 8120901657) (lf 8120901657)) (lf 3318163)) (node (node (lf 1368103) (lf 639588116256112652) (lf 1368103) (lf 1368103)) (node (lf 1556667) (lf 9076680872263355498518) (lf 1556667) (lf 1556667)) (node (lf 68727329169461) (lf 108857154650154) (lf 68727329169461) (lf 68727329169461)) (lf 3441021)) (node (node (lf 1548429) (lf 1098955282677268492) (lf 1548429) (lf 1548429)) (node (lf 1638597) (lf 5503270938) (lf 1638597) (lf 1638597)) (node (lf 3449251) (lf 9002902928456405270596) (lf 3449251) (lf 3449251)) (lf 10939432988)))) (node (node (node (node (lf 1335429) (lf 92369916166184) (lf 1335429) (lf 1335429)) (node (lf 105015105872015) (lf 76971317215244) (lf 105015105872015) (lf 105015105872015)) (node (lf 179226167279687) (lf 891820483057057818) (lf 179226167279687) (lf 179226167279687)) (node (lf 3440925) (lf 107760327475268) (lf 3440925) (lf 3440925))) (node (node (lf 1155085) (lf 1117002669690388552) (lf 1155085) (lf 1155085)) (node (lf 16376103093) (lf 882783596853886990) (lf 16376103093) (lf 16376103093)) (node (lf 64327135158293) (lf 5503270948) (lf 64327135158293) (lf 64327135158293)) (lf 3547567)) (node (node (lf 12349284488) (lf 74772293828616) (lf 12349284488) (lf 12349284488)) (node (lf 12416639129) (lf 108856349114388) (lf 12416639129) (lf 12416639129)) (node (lf 565285) (lf 9002893904764476096550) (lf 565285) (lf 565285)) (lf 3252619)) (node (node (lf 95668787273890) (lf 9002686724887965515788) (lf 95668787273890) (lf 95668787273890)) (node (lf 1548469) (lf 107756703219738) (lf 1548469) (lf 1548469)) (node (lf 2023543) (lf 134148203888682) (lf 2023543) (lf 2023543)) (lf 1116982327450206224))) (node (node (node (lf 13221568645) (lf 95668451377198) (lf 13221568645) (lf 13221568645)) (node (lf 168228903354419) (lf 891789696731332620) (lf 168228903354419) (lf 168228903354419)) (node (lf 13490512069) (lf 107760327360538) (lf 13490512069) (lf 13490512069)) (lf 3162407)) (node (node (lf 11745353871) (lf 10939760716) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258023) (lf 7305793436785970806798) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 107756703334436) (lf 65426781003799) (lf 65426781003799)) (lf 3342663)) (node (node (lf 10478020867438799912972) (lf 891787497708011528) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 34638576115755) (lf 134148203626516) (lf 34638576115755) (lf 34638576115755)) (node (lf 24562753582) (lf 135247849472042) (lf 24562753582) (lf 24562753582)) (lf 3424633)) (node (node (lf 31338833174565) (lf 882782497342177292) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819325103) (lf 135247849357338) (lf 12819325103) (lf 12819325103)) (node (lf 16712130805) (lf 1098986069003108402) (lf 16712130805) (lf 16712130805)) (lf 1116982327987077144))) (node (node (node (lf 92919001391241) (lf 98966985932852) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538661834789) (lf 7305793435686459179020) (lf 33538661834789) (lf 33538661834789)) (node (lf 1622158) (lf 108859839004698) (lf 1622158) (lf 1622158)) (lf 3162419)) (node (node (lf 46731190542357) (lf 134148203487252) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 8187494420) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 1098986069003108388) (lf 8120901717) (lf 8120901717)) (lf 3277139)) (node (node (lf 270353) (lf 1098953083654127624) (lf 270353) (lf 270353)) (node (lf 67623924883483) (lf 7305793441184017317910) (lf 67623924883483) (lf 67623924883483)) (node (lf 68727597867061) (lf 1098986069003108394) (lf 68727597867061) (lf 68727597867061)) (lf 3219847)) (node (node (lf 11342766217) (lf 1107962482066145292) (lf 11342766217) (lf 11342766217)) (node (lf 1548473) (lf 1098969576328445978) (lf 1548473) (lf 1548473)) (node (lf 1056893) (lf 134148203888690) (lf 1056893) (lf 1056893)) (lf 98966985670684))) (node (node (node (lf 352269) (lf 100066497888310) (lf 352269) (lf 352269)) (node (lf 64324987412501) (lf 882782500966400012) (lf 64324987412501) (lf 64324987412501)) (node (lf 22683484243) (lf 1098969576328445988) (lf 22683484243) (lf 22683484243)) (lf 3350935)) (node (node (lf 963870386419851410) (lf 7231763262812585050120) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825639449) (lf 134148203511828) (lf 3825639449) (lf 3825639449)) (node (lf 1990819) (lf 891803990382428198) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 30239724216359) (lf 7231763265011608305676) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094074909) (lf 9002902903167637831702) (lf 4094074909) (lf 4094074909)) (node (lf 16645005554) (lf 108859033698346) (lf 16645005554) (lf 16645005554)) (lf 3473789)) (node (node (lf 1540236) (lf 747674506776330252) (lf 1540236) (lf 1540236)) (node (lf 13423386756) (lf 134148203560986) (lf 13423386756) (lf 13423386756)) (node (lf 3293463) (lf 9076689904751377694788) (lf 3293463) (lf 3293463)) (lf 136350381572124)))) (node (node (node (node (lf 1335443) (lf 92369916493864) (lf 1335443) (lf 1335443)) (node (lf 104465350049934) (lf 1098955282677317644) (lf 104465350049934) (lf 104465350049934)) (node (lf 21878194247) (lf 107757643005978) (lf 21878194247) (lf 21878194247)) (node (lf 3490077) (lf 1098986069003452484) (lf 3490077) (lf 3490077))) (node (node (lf 42333143965709) (lf 109962102538312) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 882783596853936142) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 134148203560996) (lf 64327135043605) (lf 64327135043605)) (lf 3211591)) (node (node (lf 15944730714125) (lf 74774978183176) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 5503270932) (lf 16711622837) (lf 16711622837)) (node (lf 2040009) (lf 107756703334442) (lf 2040009) (lf 2040009)) (lf 3277175)) (node (node (lf 100066833784994) (lf 76968230076428) (lf 100066833784994) (lf 100066833784994)) (node (lf 1564735) (lf 108856349065242) (lf 1564735) (lf 1564735)) (node (lf 1684415537855774774) (lf 891820483057057842) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 89619862355984))) (node (node (node (lf 13221601413) (lf 837768497676632116) (lf 13221601413) (lf 13221601413)) (node (lf 168229171789875) (lf 76971317280780) (lf 168229171789875) (lf 168229171789875)) (node (lf 13490495625) (lf 108859033698330) (lf 13490495625) (lf 13490495625)) (lf 3211559)) (node (node (lf 79724190736521) (lf 136350381572180) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258007) (lf 9076680867865308987406) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 108856349179940) (lf 65426780905495) (lf 65426780905495)) (lf 3457357)) (node (node (lf 12751986830) (lf 1098953083654062088) (lf 12751986830) (lf 12751986830)) (node (lf 32439015923739) (lf 891820483057057812) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577896691) (lf 891820483057057834) (lf 16577896691) (lf 16577896691)) (lf 3449251)) (node (node (lf 22542605918217) (lf 891789696731136012) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819226783) (lf 8187576346) (lf 12819226783) (lf 12819226783)) (node (lf 207816154374202) (lf 1107993268392067122) (lf 207816154374202) (lf 207816154374202)) (lf 89620399226904))) (node (node (node (lf 110512261243017) (lf 1116991674574110772) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538661834773) (lf 882782500161093644) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448841) (lf 134148203888666) (lf 5436448841) (lf 5436448841)) (lf 3195187)) (node (node (lf 46732801187861) (lf 134149076582420) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 2818867220) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 108857154650148) (lf 5973385241) (lf 5973385241)) (lf 3293523)) (node (node (lf 1368227) (lf 7305793433487435923464) (lf 1368227) (lf 1368227)) (node (lf 12752224443) (lf 882787995840184342) (lf 12752224443) (lf 12752224443)) (node (lf 66528305913909) (lf 1107993268392067114) (lf 66528305913909) (lf 66528305913909)) (lf 3244411)) (node (node (lf 101166412513416) (lf 76968632811532) (lf 101166412513416) (lf 101166412513416)) (node (lf 12752224440) (lf 107756703268890) (lf 12752224440) (lf 12752224440)) (node (lf 1056889) (lf 891820483862380612) (lf 1056889) (lf 1056889)) (lf 102265520603164))) (node (node (node (lf 221199) (lf 102265520816186) (lf 221199) (lf 221199)) (node (lf 64324987297813) (lf 78067741704206) (lf 64324987297813) (lf 64324987297813)) (node (lf 22683500627) (lf 3355787300) (lf 22683500627) (lf 22683500627)) (lf 3473729)) (node (node (lf 13745439023113) (lf 74770146295816) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639541) (lf 1098969576328445972) (lf 8120639541) (lf 8120639541)) (node (lf 1982626) (lf 891803990382493734) (lf 1982626) (lf 1982626)) (lf 3211631)) (node (node (lf 161631296618535) (lf 7305550241306580729868) (lf 161631296618535) (lf 161631296618535)) (node (lf 8389107765) (lf 91262015537178) (lf 8389107765) (lf 8389107765)) (node (lf 136355885498548) (lf 1098987168514752554) (lf 136355885498548) (lf 136355885498548)) (lf 3506557)) (node (node (lf 1433647) (lf 7305658327697637818380) (lf 1433647) (lf 1433647)) (node (lf 1613956) (lf 135247849406490) (lf 1613956) (lf 1613956)) (node (lf 3424537) (lf 891820486546735172) (lf 3424537) (lf 3424537)) (lf 10939760668)))) (node (node (node (node (lf 10872832132) (lf 810743601377476654) (lf 10872832132) (lf 10872832132)) (node (lf 12752117926) (lf 1107962482066276364) (lf 12752117926) (lf 12752117926)) (node (lf 1646665) (lf 1098986069003108378) (lf 1646665) (lf 1646665)) (node (lf 3178789) (lf 1107993268392411204) (lf 3178789) (lf 3178789))) (node (node (lf 9664831620) (lf 10939433036) (lf 9664831620) (lf 9664831620)) (node (lf 34638307680295) (lf 891790796242894862) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 135247849406500) (lf 65426781003847) (lf 65426781003847)) (lf 3260743)) (node (node (lf 10478020867438799962132) (lf 74769609555976) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12416524441) (lf 134148203560980) (lf 12416524441) (lf 12416524441)) (node (lf 2039977) (lf 108856349179946) (lf 2039977) (lf 2039977)) (lf 3309943)) (node (node (lf 100067236438178) (lf 747674506507796492) (lf 100067236438178) (lf 100067236438178)) (node (lf 4228341807) (lf 5503221786) (lf 4228341807) (lf 4228341807)) (node (lf 113643749955258445950812216) (lf 107757643006002) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 810737553325326360))) (node (node (node (lf 107761535877253) (lf 900818892459933748) (lf 107761535877253) (lf 107761535877253)) (node (lf 168229171806259) (lf 1098955282677383180) (lf 168229171806259) (lf 168229171806259)) (node (lf 182524299550732) (lf 1098987168514752538) (lf 182524299550732) (lf 182524299550732)) (lf 3309863)) (node (node (lf 9731932296) (lf 10939760724) (lf 9731932296) (lf 9731932296)) (node (lf 101717107859607) (lf 2416132116) (lf 101717107859607) (lf 101717107859607)) (node (lf 16510542022) (lf 134148203626532) (lf 16510542022) (lf 16510542022)) (lf 3195219)) (node (node (lf 270365) (lf 1107960283043020808) (lf 270365) (lf 270365)) (node (lf 67623924949035) (lf 1098986069003108372) (lf 67623924949035) (lf 67623924949035)) (node (lf 16510779635) (lf 107757643005994) (lf 16510779635) (lf 16510779635)) (lf 3506553)) (node (node (lf 10920724719606218129416) (lf 76971317084172) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 96718788214909369626001440) (lf 91262283989018) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1711438235534524476) (lf 107760327360562) (lf 1711438235534524476) (lf 1711438235534524476)) (lf 92369915805724))) (node (node (node (lf 122893) (lf 98966986260532) (lf 122893) (lf 122893)) (node (lf 29140480991253) (lf 9002893890470824935436) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823237144659) (lf 135248118464538) (lf 185823237144659) (lf 185823237144659)) (lf 3309875)) (node (node (lf 1252047979033067543) (lf 5239505895649074839560) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 135801968320663) (lf 107756703219732) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901705) (lf 134148203888676) (lf 8120901705) (lf 8120901705)) (lf 3342675)) (node (node (lf 160532187643941) (lf 9002893888271801679880) (lf 160532187643941) (lf 160532187643941)) (node (lf 1540283) (lf 882787997719232534) (lf 1540283) (lf 1540283)) (node (lf 8389566517) (lf 107760327360554) (lf 8389566517) (lf 8389566517)) (lf 3416479)) (node (node (lf 3959808043) (lf 76969169682444) (lf 3959808043) (lf 3959808043)) (node (lf 46734412161093) (lf 108856349114394) (lf 46734412161093) (lf 46734412161093)) (node (lf 3219847) (lf 891820485741428804) (lf 3219847) (lf 3219847)) (lf 109962102112284))) (node (node (node (lf 352271) (lf 102265521143866) (lf 352271) (lf 352271)) (node (lf 12617973941) (lf 882783596853805070) (lf 12617973941) (lf 12617973941)) (node (lf 64327135158341) (lf 107756703268900) (lf 64327135158341) (lf 64327135158341)) (lf 3506497)) (node (node (lf 84628054252200188107210772) (lf 1098953083653881864) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825541145) (lf 3355787284) (lf 3825541145) (lf 3825541145)) (node (lf 958533) (lf 1098969576328544294) (lf 958533) (lf 958533)) (lf 3285391)) (node (node (lf 161631833489447) (lf 9076437672385918910476) (lf 161631833489447) (lf 161631833489447)) (node (lf 8389107741) (lf 2818867226) (lf 8389107741) (lf 8389107741)) (node (lf 16443654324) (lf 1107994367903711274) (lf 16443654324) (lf 16443654324)) (lf 3539325)) (node (node (lf 34637770743847) (lf 882782497342308364) (lf 34637770743847) (lf 34637770743847)) (node (lf 1630279) (lf 107756703334426) (lf 1630279) (lf 1630279)) (node (lf 3490073) (lf 107759522168900) (lf 3490073) (lf 3490073)) (lf 810740302842593320)))))
set_option maxRecDepth 524288 in
private def p9370 : Prog := (q (q (ReplayFast.packedGroup 6 0x54c027802500f608b40f080f101c2051c017821d0406004405c80530412039c044806e80a3055c117404b80820054130809b04ed011e09d809f02be010400a831d064a026c15a4041813e000c109813b02be005407e803f83720cc419b8125057100ce0a18344802b0054019803f03960d2404e82be807f027c09d815e8067027c09d803f02be00ca01fc09f0426064408f834f02460b02019c363013e084c0c881c506a500b60108314802b016c04f8015042e00b409d805502be0644109803300f603c4108814702920854107808702a203dc103834301020e12019c09f0426085c0118013028e079c10a803302a205d2009c0c70006009c0098074802b016c0168047007e031c00a8075044a004c0a38231026e021405e81e501b601040b381c90302012c115404182aa08ba01fc05b008e00b40f680bb006200fc03a8011028e08c409c804102fe073c0a08166807f016c02381ed006202ec04f802d0276015406080c9043608c40ae813902820b2c15e80a9015600fc1cd8050808f00b402d81470292011c111806900d607640ed817d033e08a408a810f004600940f1802f0022004c0f580bb015d01ae0ac822c80d304c41164047808e04dc099822080b700b404f81f303fa051c0a481fb03ee04dc023c0bd02d2054c0bc402d828200b201ac0e901aa0864075805b041100b6051809f005a011c0ff81ef006a080a023c09f00d201ac023807f042e021601a822e80ff013c04f817301be05bc0ef81a101ca01fc0298207006a0822029c055010d011e036809f0276057c0f981f9012e0264005836b02420dca016c09f000604ec0af80a300aa08cc1658235014201a4035806d047e011c0f981fd03f2024c0ac81df0342039403f80cb03e207d404280e1005a01ea023c09f0276057c036806b00d208d41658233018a085c1178093020e011c0c1818502fa03bc02980e5014e032c0f6821b043e030c07081bb00f5041e066821f01c2035407480eb0436016c10540c5804204d2050c20503de02840ba80cd00460804070807a81470504051809f027601540af82f28147031404f8107012e0334051820c820f027c09d805502be0cfa062c141013e04ec02a815f05790286102813503dd005600a8074813f0284071813b02b6031404f40998132094c04e823c8133026404b823e8087050c1a740398072030c0214101820e04020bcc17903b10676040805c816f048c1624065816e01920ccc1430671064600180fc823f047c15b413d80aa04f20bac17302e906360a18320822f00841af400780aa001a047c01b04e501ce0a08348807b050416d4005822e00140a182ec800b045c002814305c1001601e819d019e06440908117028604fc0c6800505ba049c08c81af036e0e2c0cc81bf00e6023a0c6c0cf031a001600282e9027a0baa0c6c127031a0e5201ec03d022e050c172419d822e050c16f407380e609020c8c11702860aba08bc021022e050c194411780420e740108143074606741c68121032202441998127022d0e360a182b481db049c076433381e60c9a0cec38d0666067416343a3807a050c1d0c02106410e7e00d826c873b050c18e439780420c8a13ac01904e90e3609f8324807b00f40a1802102220074150403d82860b7c0a18111003e0a7201bc03d006d067608f819c8667025c0908190858b026c0c8408b8332022a079c14d01e50ade09282c4805b00b4013426981a20d820ebc0ad02c9074e00d802104d1071609081c48397026404b82c6838b047c16341c186ae0c2c066836e835706ac08241a382120402039c073034506360c68118837f042408141bd80e601920ddc07901e9067604c819181a20e320bac0df02e904d60b9813480df06740c8806e82cb05c40b241b983720aec09083328373047c09182b68237048408d4117820a069408b41ad812e0232079c16b02b90366059806681af04a41cb40a381ae03c406c40a1814603cc05040ed82e20432026c0ed0099068e0528064811702ac045417982f2059a004c009000d02be018804080e301c40578064820f041c07c419b821603e20bac04f037504d6027839c80a704d4029416982ea072a0b3c17502d101260278048808f013c023405182ea059a020c051008105be0b9816e8333066c0cc417b837205ea0cfc1c1035903be0cf80ee833b0674077415981ba0562031c05500c5019602a806480cf015403341a181de068c0d041b1825a04120b6c1bf038904360b681b1023902fe0e981bc80a7013c01980bf0081002e005810c8097014c012804a82b305cc0ac816e8377075c0dd816e873b037c0b78047037707740c2c1bb030904f60a6813c839b002c003403f817a013c09c8031007d06460e0819082fb07340be439b839e05fe0dd817e83af037c02541cb82a6072a086c10d01f5072e06e816e836b033c0da407580aa01d20bcc1790395075606883448387015409e40e981d203520c0c1d7030106c60d881c303a906a60dc81a88317061c0c54061815601841ca4399824e0e5e082811d034b06940e981ae872b02ac0474393801a03f21c8c0ab071f049c0da438d811a063408d41b3837e06ca0dac11d011e06360da81b9032d05de006800680bf017c0c68177032a023a030c061071206520e8c08b032a05dc0c6805e830f07440c3438b83a606921c4c1d30319) (ReplayFast.packedGroup 6 0xe60068072804f009c010808e806f006c19d403180620d1a015c00905350006000808880130004004400f80060c62002c01904f5000600080a3001e028c0008143072e02d2000c001005600fc002802b006e0bd400f8111053d00de002802b0042044404d402b800a000c01d802b0146011a015c0370072001401580a3068a01a41c8402b807200ec00280a305820d141ab8355016e00aa01dc039000a028c17a4039806e00e400280030042028c178403981460034002802105620b8c04b814100d202341838197009602a41844037800a00dc01080a3060500de00280a30699004600882668063003419e4025831a0d32008c01b05dd003602a8143001a00c4058400d80220034012803182220046008814300a9004600880a300420bfa008c03100220d9c1b2807f00960db4054818f06d2067400d806d0185004601b8393002100de01b8141010a006c1cc80a0806f006c1c9828c806302bc196402983520402013c2fd00320a1a012c01f00360962011c271009609ca003c04b0695000e0018006803b0b2402582c6800f001c07f8112800f001c02a401180360a2a003c00700220a9c00d825d072600ea008c011000e0e4c0a1801f0699004600f8095000f001c008801d02860e4c02d401d8036066c04f4011803e001e003814303360a92003c19b0286007417a40038222009400180070086000c00380250042021a001c11100aa000c0028011004a0d441a28357069a0bd40a080b906a604f41aa40118062000c0028037004a01a4011836506d203b41b6804b0021008e002802300420c0a011c005000201e4013802900c6019c01180a5008202cc06081b4806f000c0028025018900c602a8003000a00c401b802506a20d1417a834d017205040158354806301540018039004a074c0028031000a006c1358293053202e414a40398006001401280c6806f001400080fd06ad00c600d8141005f012c14b40258146000a003c0ad0669000e0888003000e01540a08025005b012c1ae40258282012c010830e800f001c0568003028200940258362804b0504025802c800f000c00380ad0282050c012802b80960d4a012c08500960a1400c82fa800f000c05681410286001c0258021060d001e05681410006021406b804b01f20524032801b04c5000e003805500060094004802f006e00aa017c071005e06ea012c003000e01540a1830300320a4a001c007010a000c02683588007000c042800700aa03e403d80e3028a0524012816100c600f403e812b023a06bc05f814b00570d6c010830c804b045c1884007800e00ac01880ad028600941bf4031815a0094053402b810a070c0a7803101f1001e00180ad000e050c007c08b0609001e01780710072001c056814300d20e1c1a881bb0056003a01cc02f00e206ec00380ad001e050c024814300d200ac17a834501720d5a015c127037a02941c782ff06de01bc0354003800600e401580f90292018a053c14301ae0b5a01bc14306ca0dd4166837d04aa0b4c01b837a804b01540a180a705aa0e041c1802506cd029e06b839905b100e6097803880ab02ec05380548177044405683a105c902e606880ec815b02b405780b9004202d205cc31f000a0c8a057c0af01720b7c0048274817302bc00480b8815f02b405d824706460c7c05782b4817702b406580c90176008412040bb8176049c01082eb027e012c17440bb8212040c0d38021036602ec08c40ad815a0e4c05c40ad819a012c05640cd864a0c7419482b5064602dc16f40cb80420b9a05cc021017102b61918399064d00de05680368193008417140c786ae0316010830a802301fc00840b5816a0b9a061c2890012094202ec05d0316015a022c143008902760a1809c801b003401f40c1824e04a416c40bd82860b0203fc14100fd015602a82de8177048415740b98036099205ac00505c5027e0a1825a802f050c00b801f013d005e152801704fd02c600f82a8815f068c0d2811a815306a40938104814f007401082a0811700841a7404f8116013a051c00101f90286148804b051d027e00d825a813b05041a9409b803a0a9204cc1430525025600b82808127050c0a083788113090c004826e810f050c182400380060732042c00302ed020e0a182f0806f04ac01b81648013000c004405f819e017a03fc14306d500ee0a182aa807300e401d407580ea0d1c13482f680eb01fc03a80d306e101fe18080cf062501d606880cd06c100de0e3817b006d01be1b7817106d101ae069810c806301ec0a2803080d3070403480d3019e0bfa034c1d505e9016e00f8021053d015600f80210539014e0a182ce80a3020414a404f824e06aa026c021073d012e0b5814d02b50126184802106a9011e0108338808b05041c24041816a02c407a403f821603ea01ac2a300da08ea018c0e302c100be04180d8805700ac0264025836204b40d3816d03ad008e06080f4802b01b4009c0ab00250046008832e8027025c0e84003802a027c09d815f0006064401f40038082027c09d815f002a000c15d81f9006207a4117832f012a015418d804702de07740c2801304f20114174401383f2008c03c80130092080c06680350439004609f832a8007010400a809f0276057c0018393007e0142001c09f0006012c09d815f0082005407e803f045e07e4113817301ba)) (q (ReplayFast.packedGroup 4 0x1400180070022033c00d800b00120a6402880608023001c00880210565004602a8007001a00840a18011062e001c002800300aa005401082448023001c00d800b00550036006800900aa050c0a080070036058c0058010801b003402a80070042050400d8163004500360028007000601540a18019001a01b400e8097002e023403b805c803b0e4c1684019802e0e4c003800500aa033c0468091035a03cc02a814100a5005e001800700aa0034036819503260e240c3819d00ae02441c980f30089004e002800700be000a006c39300aa05040a1804b04ad0016001800d000d000e001800500a900460178298800f01540088007006500460038011001e02f400380130006001404b8143013a012c02783548023001c0088111002d001e00180050336003c009800b00520e640c48141003a00640368057012e001c01c4019849e012c126401380220a0c00c82f88023000c0028393013a050c004824900da012c1aa82c100260d12002c025000a0e4c008400580420e4c0024025810600840cc400f8006009400780370059003e012800f0006050c1c98340805b09f4012c02500aa01d400d802104da050c006839301260ddc025808100c20dea012c02500b20c841258141005a0d7c16180150061009600580250012002c02a801b0131) (q (ReplayFast.packedGroup 2 0x2ac156839304bd0026003805500060004004801f003601b401a8393046d0006003800500aa000c00880210036002c055801300da0004002800700060044067800b02220e44007400b800e0034005802107260c22005c00d0012009c002800700aa000c00880cf003602ac0308013010201b411c4009801a) (ReplayFast.packedGroup 0 0x1540a18007000600140068011003e006c00080090026))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9370 : (runProg 5 (evenMask 217) (s9370,get4 s9370 0) p9370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h82 h85 h89 h101 h110 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u102 := (R u118 (R u110 (R u101 Z1958 101) 110) 118)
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
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u103 := (R (R (R u101 (R (R Z1920 u69 69) u97 97) 101) u102 102) u117 117)
  have u109 := (R (R (R u101 (R (R Z1922 u69 69) u97 97) 101) u102 102) u117 117)
  have u39 := (R u103 Z1977 103)
  have u45 := (R u109 Z2295 109)
  have u105 := (R u110 (R u109 (R u101 Z2326 101) 109) 110)
  have u125 := (R u110 (R u109 (R u101 Z2329 101) 109) 110)
  have u77 := (R u110 (R u109 (R u101 Z2330 101) 109) 110)
  have u106 := (R u112 (R u110 (R u109 Z2375 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 Z2377 109) 110) 112)
  have u78 := (R u112 (R u110 (R u109 Z2378 109) 110) 112)
  have u120 := (R (R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118) u126 126)
  have u86 := (R (R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118) u126 126)
  have u56 := (R u120 Z2840 120)
  have u119 := (R u120 (R u118 (R u116 Z2867 116) 118) 120)
  have u88 := (R u120 (R u118 (R u116 Z2879 116) 118) 120)
  have u22 := (R u86 Z1095 86)
  have good : Claims4 f s9370 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z4270,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1161,(R Z6973 u85 85),Z1161,Z1161⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),(R (R Z7435 u77 77) u89 89),(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51)⟩,⟨Z3452,(R Z7752 u105 105),Z3452,Z3452⟩⟩,⟨⟨(R u5 (R u1 Z211 1) 5),(R Z4562 u106 106),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z7083 u82 82) u85 85),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2145,(R (R Z7503 u82 82) u85 85),Z2145,Z2145⟩,Z3619⟩,⟨⟨Z591,(R (R Z6779 u77 77) u82 82),Z591,Z591⟩,⟨(R u96 Z1444 96),(R (R Z7228 u74 74) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7588,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3830⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6903 u74 74) u82 82),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 (R u86 Z1547 86) 96),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u96 (R u86 Z1547 86) 96),(R u96 (R u86 Z1547 86) 96)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u126 126),(R (R Z7659 u85 85) u125 125),(R (R (R Z2998 u106 106) u114 114) u126 126),(R (R (R Z2998 u106 106) u114 114) u126 126)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4394 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1206 32),(R Z6982 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1822,(R Z7451 u77 77),Z1822,Z1822⟩,Z3495⟩,⟨⟨(R u103 Z336 103),(R Z4610 u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1374,(R Z7118 u89 89),Z1374,Z1374⟩,⟨Z2204,(R (R (R Z7511 u82 82) u85 85) u125 125),Z2204,Z2204⟩,Z3649⟩,⟨⟨(R Z695 u46 46),(R Z6819 u85 85),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u96 Z1457 96),(R (R Z7236 u74 74) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u120 (R u116 Z2673 116) 120),(R (R Z7640 u85 85) u89 89),(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩,Z3859⟩,⟨⟨Z990,(R (R Z6935 u77 77) u89 89),Z990,Z990⟩,⟨(R u96 Z1599 96),(R (R Z7408 u77 77) u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z3078 u52 52),(R (R Z7693 u89 89) u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩,(R Z4094 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4434 u102 102),Z141,Z141⟩,⟨Z1307,(R Z6990 u89 89),Z1307,Z1307⟩,⟨(R u103 (R u101 Z2016 101) 103),(R Z7459 u77 77),(R u103 (R u101 Z2016 101) 103),(R u103 (R u101 Z2016 101) 103)⟩,Z3512⟩,⟨⟨Z471,(R Z4722 u126 126),Z471,Z471⟩,⟨Z1395,(R (R Z7192 u74 74) u77 77),Z1395,Z1395⟩,⟨(R u48 Z2253 48),(R (R Z7524 u82 82) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3701⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6829 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1485,(R (R Z7256 u74 74) u125 125),Z1485,Z1485⟩,⟨Z2958,(R (R Z7648 u85 85) u119 119),Z2958,Z2958⟩,Z3866⟩,⟨⟨(R u116 Z1024 116),(R Z6943 u77 77),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1643 96),(R Z7413 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z3222,(R (R Z7704 u89 89) u125 125),Z3222,Z3222⟩,(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R Z4486 u106 106),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1316,Z6999,Z1316,Z1316⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7492 u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3561⟩,⟨⟨(R Z560 u67 67),(R Z6727 u119 119),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1424 32),(R (R (R Z7208 u74 74) u82 82) u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2261 48),(R Z7568 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3756⟩,⟨⟨Z936,(R Z6890 u89 89),Z936,Z936⟩,⟨(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),Z7360,(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125)⟩,⟨Z2965,(R (R Z7653 u85 85) u105 105),Z2965,Z2965⟩,Z3876⟩,⟨⟨(R u118 (R u86 Z1141 86) 118),(R Z6956 u82 82),(R u118 (R u86 Z1141 86) 118),(R u118 (R u86 Z1141 86) 118)⟩,⟨(R (R (R (R Z1759 u97 97) u102 102) u106 106) u114 114),(R (R (R Z7427 u77 77) u85 85) u105 105),(R (R (R (R Z1759 u97 97) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u97 97) u102 102) u106 106) u114 114)⟩,⟨Z3333,Z7738,Z3333,Z3333⟩,(R (R Z4162 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4286 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1191,(R (R Z6975 u85 85) u105 105),Z1191,Z1191⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7444 u77 77),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z3454,(R (R Z7753 u105 105) u125 125),Z3454,Z3454⟩⟩,⟨⟨Z247,Z4578,Z247,Z247⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z7085 u82 82),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2146,(R (R (R Z7505 u82 82) u85 85) u105 105),Z2146,Z2146⟩,Z3620⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z6786 u77 77) u105 105),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1445 96),(R (R Z7229 u74 74) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7594,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3854⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z6929,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u96 (R u86 Z1556 86) 96),(R (R Z7401 u77 77) u82 82),(R u96 (R u86 Z1556 86) 96),(R u96 (R u86 Z1556 86) 96)⟩,⟨Z2999,(R (R Z7670 u85 85) u105 105),Z2999,Z2999⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4414 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6983 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u116 Z1847 116),(R (R Z7452 u77 77) u125 125),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3498⟩,⟨⟨(R u103 Z346 103),(R (R Z4614 u102 102) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1375,Z7128,Z1375,Z1375⟩,⟨Z2205,(R (R Z7512 u82 82) u89 89),Z2205,Z2205⟩,Z3651⟩,⟨⟨(R Z697 u46 46),(R Z6820 u85 85),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1477,(R (R Z7245 u74 74) u89 89),Z1477,Z1477⟩,⟨(R (R (R (R Z2810 u39 39) u51 51) u53 53) u56 56),(R (R Z7641 u85 85) u89 89),(R (R (R (R Z2810 u39 39) u51 51) u53 53) u56 56),(R (R (R (R Z2810 u39 39) u51 51) u53 53) u56 56)⟩,Z3860⟩,⟨⟨Z991,(R Z6936 u77 77),Z991,Z991⟩,⟨(R u96 Z1600 96),(R (R Z7409 u77 77) u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u116 Z3080 116),(R Z7694 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4110⟩⟩,⟨⟨⟨Z184,(R Z4442 u106 106),Z184,Z184⟩,⟨Z1312,Z6992,Z1312,Z1312⟩,⟨(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R Z7460 u77 77) u125 125),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119)⟩,Z3553⟩,⟨⟨Z472,(R Z6221 u74 74),Z472,Z472⟩,⟨Z1403,(R (R (R Z7201 u74 74) u77 77) u125 125),Z1403,Z1403⟩,⟨(R u48 Z2254 48),(R Z7528 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3703⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6836 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1486,Z7353,Z1486,Z1486⟩,⟨Z2959,(R Z7649 u85 85),Z2959,Z2959⟩,Z3868⟩,⟨⟨(R u116 Z1025 116),(R Z6944 u77 77),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u96 Z1648 96),(R Z7420 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7715 u89 89) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),(R Z4506 u126 126),(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1317,(R Z7000 u125 125),Z1317,Z1317⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u45 45) u57 57),(R Z7498 u82 82),(R (R (R (R Z2108 u9 9) u33 33) u45 45) u57 57),(R (R (R (R Z2108 u9 9) u33 33) u45 45) u57 57)⟩,Z3613⟩,⟨⟨(R Z564 u67 67),Z6738,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1425 32),(R (R Z7212 u74 74) u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2519 113),(R Z7569 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩,⟨⟨Z941,Z6891,Z941,Z941⟩,⟨(R u32 Z1531 32),Z7367,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R (R Z2993 u106 106) u114 114) u126 126),(R (R Z7656 u85 85) u119 119),(R (R (R Z2993 u106 106) u114 114) u126 126),(R (R (R Z2993 u106 106) u114 114) u126 126)⟩,Z3877⟩,⟨⟨(R (R u86 (R (R Z1142 u82 82) u85 85) 86) u88 88),(R Z6959 u85 85),(R (R u86 (R (R Z1142 u82 82) u85 85) 86) u88 88),(R (R u86 (R (R Z1142 u82 82) u85 85) 86) u88 88)⟩,⟨(R (R (R Z1761 u97 97) u102 102) u114 114),(R (R Z7431 u77 77) u85 85),(R (R (R Z1761 u97 97) u102 102) u114 114),(R (R (R Z1761 u97 97) u102 102) u114 114)⟩,⟨Z3428,Z7739,Z3428,Z3428⟩,(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4306 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z6979 u85 85),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R (R Z7446 u77 77) u105 105),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51)⟩,⟨Z3456,(R Z7763 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z262,(R Z4582 u126 126),Z262,Z262⟩,⟨Z1360,(R Z7108 u85 85),Z1360,Z1360⟩,⟨Z2156,(R (R Z7509 u82 82) u85 85),Z2156,Z2156⟩,Z3644⟩,⟨⟨Z676,(R (R Z6792 u77 77) u125 125),Z676,Z676⟩,⟨(R u96 Z1452 96),(R (R (R Z7231 u74 74) u85 85) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u120 (R u116 Z2671 116) 120),(R (R Z7633 u85 85) u89 89),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩,Z3855⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R (R Z6932 u77 77) u82 82),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1572,(R (R Z7402 u77 77) u82 82),Z1572,Z1572⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7688 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,(R Z4042 u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4426,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6985 u89 89) u105 105),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u116 Z1860 116),(R (R Z7457 u77 77) u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3500⟩,⟨⟨Z380,(R Z4662 u106 106),Z380,Z380⟩,⟨Z1376,Z7135,Z1376,Z1376⟩,⟨Z2209,(R (R Z7513 u82 82) u89 89),Z2209,Z2209⟩,Z3675⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R Z6826 u85 85),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨Z1483,(R Z7248 u74 74),Z1483,Z1483⟩,⟨(R u113 Z2921 113),(R Z7643 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3861⟩,⟨⟨Z992,(R Z6937 u77 77),Z992,Z992⟩,⟨(R u96 Z1606 96),(R (R (R Z7410 u77 77) u82 82) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R Z3131 u45 45) u53 53) u57 57),(R Z7695 u89 89),(R (R (R Z3131 u45 45) u53 53) u57 57),(R (R (R Z3131 u45 45) u53 53) u57 57)⟩,(R Z4114 u126 126)⟩⟩,⟨⟨⟨Z187,Z4458,Z187,Z187⟩,⟨Z1313,(R Z6997 u119 119),Z1313,Z1313⟩,⟨(R u48 Z2041 48),(R (R Z7471 u77 77) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3555⟩,⟨⟨Z478,(R Z6223 u74 74),Z478,Z478⟩,⟨Z1404,(R (R (R Z7203 u74 74) u82 82) u85 85),Z1404,Z1404⟩,⟨(R u48 Z2255 48),(R (R Z7532 u82 82) u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3704⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6839,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z7355 u105 105),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2962,(R Z7650 u85 85),Z2962,Z2962⟩,Z3869⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R (R Z6947 u82 82) u85 85),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R Z7424 u77 77) u85 85),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7734 u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),(R Z4526 u106 106),(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1327,(R (R Z7068 u77 77) u82 82),Z1327,Z1327⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u45 45) u57 57),(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R (R (R Z2109 u9 9) u33 33) u45 45) u57 57),(R (R (R (R Z2109 u9 9) u33 33) u45 45) u57 57)⟩,Z3617⟩,⟨⟨Z567,(R (R Z6753 u74 74) u89 89),Z567,Z567⟩,⟨(R u32 Z1426 32),(R Z7224 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z7579 u89 89),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,Z3820⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6892,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1532 32),(R (R Z7398 u77 77) u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2994 u114 114) u126 126),(R Z7657 u85 85),(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩,Z3878⟩,⟨⟨Z1148,Z6962,Z1148,Z1148⟩,⟨(R (R (R (R Z1763 u97 97) u102 102) u106 106) u114 114),(R (R Z7432 u77 77) u85 85),(R (R (R (R Z1763 u97 97) u102 102) u106 106) u114 114),(R (R (R (R Z1763 u97 97) u102 102) u106 106) u114 114)⟩,⟨Z3434,(R Z7740 u125 125),Z3434,Z3434⟩,(R (R Z4182 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4370,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),(R Z6980 u85 85),(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,⟨Z1818,(R Z7450 u77 77),Z1818,Z1818⟩,⟨Z3488,(R Z7764 u119 119),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),(R (R Z4594 u102 102) u106 106),(R (R (R Z295 u69 69) u78 78) u102 102),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨Z1371,(R Z7109 u85 85),Z1371,Z1371⟩,⟨Z2203,(R (R Z7510 u82 82) u85 85),Z2203,Z2203⟩,Z3647⟩,⟨⟨(R Z694 u46 46),(R (R Z6794 u82 82) u85 85),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u96 Z1456 96),(R (R Z7235 u74 74) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u120 (R u116 Z2672 116) 120),(R (R Z7634 u85 85) u89 89),(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩,Z3856⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z6933 u77 77),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u32 Z1574 32),(R (R (R Z7404 u77 77) u82 82) u105 105),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z3075,(R (R Z7690 u89 89) u105 105),Z3075,Z3075⟩,Z4070⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4430,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6989 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z1948 u37 37) u46 46) u54 54),(R Z7458 u77 77),(R (R (R Z1948 u37 37) u46 46) u54 54),(R (R (R Z1948 u37 37) u46 46) u54 54)⟩,Z3505⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4666 u106 106) u126 126),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1394,(R (R (R Z7188 u74 74) u77 77) u82 82),Z1394,Z1394⟩,⟨(R (R (R Z2236 u105 105) u108 108) u111 111),(R (R Z7519 u82 82) u89 89),(R (R (R Z2236 u105 105) u108 108) u111 111),(R (R (R Z2236 u105 105) u108 108) u111 111)⟩,Z3699⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6827 u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1484,(R Z7254 u74 74),Z1484,Z1484⟩,⟨(R (R (R Z2942 u89 89) u105 105) u125 125),(R (R Z7645 u85 85) u105 105),(R (R (R Z2942 u89 89) u105 105) u125 125),(R (R (R Z2942 u89 89) u105 105) u125 125)⟩,Z3863⟩,⟨⟨(R Z1015 u52 52),(R (R Z6939 u77 77) u105 105),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u32 Z1642 32),(R (R Z7411 u77 77) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z3184 u46 46) u54 54),(R (R Z7696 u89 89) u125 125),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),(R Z4462 u126 126),(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1315,Z6998,Z1315,Z1315⟩,⟨(R (R (R Z2105 u9 9) u33 33) u45 45),(R (R Z7488 u77 77) u125 125),(R (R (R Z2105 u9 9) u33 33) u45 45),(R (R (R Z2105 u9 9) u33 33) u45 45)⟩,Z3560⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6713,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1406,(R (R Z7205 u74 74) u82 82),Z1406,Z1406⟩,⟨(R u48 Z2259 48),(R (R Z7549 u82 82) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3706⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u22 22),Z6845,(R (R (R Z904 u2 2) u17 17) u22 22),(R (R (R Z904 u2 2) u17 17) u22 22)⟩,⟨(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),(R Z7358 u119 119),(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125)⟩,⟨(R u50 Z2964 50),(R (R Z7651 u85 85) u125 125),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z3875⟩,⟨⟨(R u5 Z1056 5),(R (R Z6948 u82 82) u89 89),(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨Z1723,(R (R Z7425 u77 77) u85 85),Z1723,Z1723⟩,⟨Z3320,(R Z7737 u119 119),Z3320,Z3320⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),(R Z4546 u126 126),(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7072 u77 77),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2144,(R (R Z7502 u82 82) u85 85),Z2144,Z2144⟩,Z3618⟩,⟨⟨Z588,(R Z6761 u74 74),Z588,Z588⟩,⟨(R u32 Z1430 32),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7585 u89 89),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3823⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6899,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1535 32),(R (R (R Z7399 u77 77) u82 82) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R (R Z2997 u106 106) u114 114) u126 126),(R Z7658 u85 85),(R (R (R Z2997 u106 106) u114 114) u126 126),(R (R (R Z2997 u106 106) u114 114) u126 126)⟩,Z3879⟩,⟨⟨Z1159,(R Z6972 u85 85),Z1159,Z1159⟩,⟨Z1765,(R (R Z7434 u77 77) u89 89),Z1765,Z1765⟩,⟨Z3437,(R (R Z7750 u105 105) u119 119),Z3437,Z3437⟩,Z4262⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9370 ok9370)
