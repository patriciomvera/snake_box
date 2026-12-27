import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s37554 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3350935) (lf 909834881834975282) (lf 2113542)) (node (lf 160532187676709) (lf 7896026204447548293148) (lf 160532187676709) (lf 160532187676709)) (node (lf 178126521434181) (lf 738678859641421846) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 1107963581577723918) (lf 1827033) (lf 1827033))) (node (node (lf 42334217707533) (lf 3539321) (lf 42334217707533) (lf 42334217707533)) (node (lf 15906218149) (lf 8043708244528061857822) (lf 15906218149) (lf 15906218149)) (node (lf 112713566560397) (lf 107762944606258) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990867) (lf 891795194289242132) (lf 1990867) (lf 1990867))) (node (node (lf 46731190542357) (lf 1144046259834699888) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 8043699252721969889338) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929188018558074372242) (lf 7453124191697502322696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144052310303523002) (lf 9224110709665224228886) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 120407194820755) (lf 7379454317788934766616) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107381) (lf 1125988426656464904) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 9224479997138087886856) (lf 138003542139091) (lf 138003542139091)) (node (lf 3440913) (lf 9076743924857162055706) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1126035154961088562) (lf 1543577607)) (node (lf 100067236446375) (lf 9298077833243826683932) (lf 100067236446375) (lf 100067236446375)) (node (lf 5302181895) (lf 1157560354231730198) (lf 5302181895) (lf 5302181895)) (node (lf 974919) (lf 7305604285601620901902) (lf 974919) (lf 974919))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450159) (lf 7822320299542938452008) (lf 1450159) (lf 1450159)) (node (lf 12322848423588720590862) (lf 909834887673495620) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 138554707181748) (lf 909817289648668692) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 47832447049751) (lf 8043483056850111528976) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974287310998) (lf 9298140910026889052236) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48934106587159) (lf 7453160220494521352200) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093889002893577470014) (lf 7453367393773962166294) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 85837127663781805736280084) (lf 7600959361861928157208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 891801246301208588) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 6124994649384040972300) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 1107975676205875236) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 9076707920249398837318) (lf 40134926082057)) (node (lf 11879653543) (lf 8043537107742221467678) (lf 11879653543) (lf 11879653543)) (node (lf 13490512009) (lf 1107974029354909722) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 7453232281387094294542) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105864873598982) (lf 878297595452440606) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288670225) (lf 7379508373079091216430) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 1126008769299300422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 135805995245751) (lf 137447141163028) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870386017198226) (lf 7527109330774125920272) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416622761) (lf 9372026973210245202010) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 9076536749378697986056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056889) (lf 7453223280784909303834) (lf 1056889) (lf 1056889))) (node (node (lf 34636696838159) (lf 9372062965723380514840) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 882794047180668942) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 7748380185467472363532) (lf 14832738461) (lf 14832738461)) (node (lf 3260709) (lf 9224317882944665042980) (lf 3260709) (lf 3260709)))) (node (node (node (lf 900812294115631236) (lf 3342701) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12483674284) (lf 9297978755151535980574) (lf 12483674284) (lf 12483674284)) (node (lf 927853687049044106) (lf 91270270042150) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16174932143) (lf 9076680867865308987406) (lf 16174932143) (lf 16174932143))) (node (node (lf 82209907356971112272592904) (lf 963877534855512118) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1378133375436881971) (lf 9150503894947532996662) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432081) (lf 1126035157578367094) (lf 14027432081) (lf 14027432081)) (node (lf 68727731871803) (lf 1126029657402867732) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 32437673631771) (lf 6198808653873847435288) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393243) (lf 88519813005320) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368585) (lf 7305793433487435923464) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 1107970178647736346) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843104910) (lf 6862945485923151052828) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 90170758299668) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 8707754992490189996044) (lf 17114587351) (lf 17114587351)) (node (lf 3211569) (lf 7453376409769309945894) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 909835981346619442) (lf 1204363)) (node (lf 98967590600869) (lf 7527109337371195686940) (lf 98967590600869) (lf 98967590600869)) (node (lf 117111478853765) (lf 88520752775190) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810649) (lf 6124994650483552600078) (lf 1810649) (lf 1810649))) (node (node (lf 1207006484530167821) (lf 3277179) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 130304007577765) (lf 8855419026968287068190) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 111061479538738) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980582643) (lf 1125982378402168852) (lf 16980582643) (lf 16980582643))) (node (node (lf 1243039678521868309) (lf 6641512492847125954576) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 93696104730989123407855638) (lf 8043708259921224646714) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369429) (lf 675614712372822024) (lf 48933972369429) (lf 48933972369429)) (node (lf 14020102025499227422780) (lf 7453232285785140805654) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 120409073868947) (lf 7379481339386699038744) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058221) (lf 141296639574028) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356763) (lf 7231763265011608305676) (lf 138003676356763) (lf 138003676356763)) (node (lf 3178773) (lf 747687701452734500) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 9076689904751377694788) (lf 2617368583)) (node (lf 1384489) (lf 9371900838335818137628) (lf 1384489) (lf 1384489)) (node (lf 963883583378350274) (lf 1157515274522755098) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16712081577) (lf 9224065669270903930894) (lf 16712081577) (lf 16712081577))) (node (node (lf 7527046286980976582788) (lf 878288798419763216) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433767) (lf 9371765739143089799212) (lf 1433767) (lf 1433767)) (node (lf 114912858267791) (lf 1157554859760517188) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511255) (lf 91262820859924) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10256777044239291965446) (lf 7379409277394614468624) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1515577) (lf 9372081008709192351820) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 7231817306008113594376) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114816759) (lf 7748524306153106620438) (lf 17114816759) (lf 17114816759))) (node (node (lf 121506572230797) (lf 9298059816646293913624) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 1157540562351046668) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 7453178237092054122508) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 7748515306650433257508) (lf 3375389) (lf 3375389)))) (node (node (node (lf 84122371432581) (lf 3391835) (lf 9224317901636362715206) (lf 84122371432581)) (node (lf 97318121808009) (lf 8043564129339985739806) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490495625) (lf 747687708901818404) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441399271468) (lf 9224119712466432475150) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 783713206245908618) (lf 927848736225869854) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879702701) (lf 8043708253324154880046) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 1107996567665557578) (lf 5436448841) (lf 5436448841)) (node (lf 1117028513516011702) (lf 1062957271447273492) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 13745439023113) (lf 7896107262643771342864) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622825) (lf 9372081032898448162936) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 7305658325498614562824) (lf 5973401673) (lf 5973401673)) (node (lf 2105593) (lf 9224110711864247484442) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614550798350) (lf 6641539521041959993372) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056825) (lf 909805198712061966) (lf 1056825) (lf 1056825)) (node (lf 8523604059) (lf 891789696731332620) (lf 8523604059) (lf 8523604059)) (node (lf 3211559) (lf 891803990382493734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 7600896314765679738910) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 891803996489564198) (lf 59928820162635) (lf 59928820162635)) (node (lf 16107815086) (lf 9076689875064563744782) (lf 16107815086) (lf 16107815086))) (node (node (lf 79724190736521) (lf 963880284506996808) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 7896161326730020814902) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 6124949611188743929864) (lf 1728595) (lf 1728595)) (node (lf 1702429936633724986) (lf 7231817313704694988822) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1270046982769180699) (lf 7895909108658213191704) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16845856923) (lf 725164211529007112) (lf 16845856923) (lf 16845856923)) (node (lf 16711884953) (lf 9224254817156718952456) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 7748515301152875118618) (lf 3383707) (lf 3383707))) (node (node (lf 270365) (lf 8043555121041219354652) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 10804936724) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 9076707888363561631756) (lf 17114587295) (lf 17114587295)) (node (lf 3277107) (lf 9224263840848648126502) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 9463472261) (lf 3178821) (lf 1126008766681628722) (lf 9463472261)) (node (lf 1368103) (lf 8855274910680699322396) (lf 1368103) (lf 1368103)) (node (lf 954873085387358340) (lf 891801246972297238) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1777873) (lf 7453160223793056235534) (lf 1777873) (lf 1777873))) (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884109) (lf 9298239963929923944478) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 129753177489458) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16309199029) (lf 891797393312530452) (lf 16309199029) (lf 16309199029))) (node (node (lf 17044108140551) (lf 8043465042451602014224) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802102669479) (lf 9298140900131284402234) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200349672429731860) (lf 909801896485748744) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980599005) (lf 9224119716864478986262) (lf 16980599005) (lf 16980599005))) (node (node (lf 8043618172539944263818) (lf 7379508360984463310872) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980091053) (lf 1157509776025010188) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 747674506507747340) (lf 138003407790235) (lf 138003407790235)) (node (lf 3211543) (lf 7748380198661611896868) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 9224281871739832057924) (lf 4765048839)) (node (lf 26940786647049) (lf 9150566931048665137180) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 1157532866709061658) (lf 1646665) (lf 1646665)) (node (lf 16644964520) (lf 7305649321597894688782) (lf 16644964520) (lf 16644964520))) (node (node (lf 25840603766799) (lf 878300893584719896) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105872015) (lf 9298077842039919706156) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 1157562556342026308) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800631) (lf 945847186716147732) (lf 8523800631) (lf 8523800631))) (node (node (lf 118208171548823) (lf 6641584550441164013584) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639541) (lf 9372062998708729348180) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415255) (lf 9076491713382424199176) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114816703) (lf 7748542320551616135190) (lf 17114816703) (lf 17114816703))) (node (node (lf 990895282853224588) (lf 8043708241229526974488) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292319) (lf 1157562552583929868) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 6125057699778824273932) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 8707755005684329529380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110511187370117) (lf 3440993) (lf 9076743951245441122378) (lf 110511187370117)) (node (lf 11342749833) (lf 7379508364282998194206) (lf 11342749833) (lf 11342749833)) (node (lf 1663051) (lf 891802896977936420) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 945833992576712718) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 927837191354310794) (lf 1135014319085289502) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11879686313) (lf 7822320306140008218676) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 1062964971585765458) (lf 5436416017) (lf 5436416017)) (node (lf 1693423836756377656) (lf 945864778902454292) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 84628054252200188107194376) (lf 9371846788543219826704) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064487963) (lf 141301337702433) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385241) (lf 9076545756577952743432) (lf 5973385241) (lf 5973385241)) (node (lf 3195139) (lf 7748380193164053757978) (lf 3195139) (lf 3195139))) (node (node (lf 122606218076303) (lf 7600770212876601507868) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564857) (lf 1157554856136638478) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 1125976880844259340) (lf 8523604047) (lf 8523604047)) (node (lf 3457321) (lf 1107976775717503014) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1171595) (lf 3539313) (lf 1171595) (lf 1171595)) (node (lf 11068532865974057410572) (lf 8855274911780210950174) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928551710733) (lf 945847192018108454) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132188794928) (lf 9224281842053018107918) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7674638256168252850316) (lf 1144026468625399884) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363464596172608782372) (lf 9371909859828724056118) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 185823505580115) (lf 9224002615577585745928) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204578857179) (lf 6125057705276382412822) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 87421711769747) (lf 6862900447727854010392) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124061) (lf 882794046778015752) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905995) (lf 9076689871766028861448) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 7748524308352129875994) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 6862972507520915324956) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 115459526115348) (lf 1630403) (lf 1630403)) (node (lf 778273) (lf 693632409685622798) (lf 778273) (lf 778273)) (node (lf 3424565) (lf 9224281855247157641254) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 13221601413) (lf 3293509) (lf 1126010965704917042) (lf 13221601413)) (node (lf 3691372583) (lf 7822320292945868685340) (lf 3691372583) (lf 3691372583)) (node (lf 5839069255) (lf 945844442500841494) (lf 5839069255) (lf 5839069255)) (node (lf 1712289) (lf 6051225688587089690638) (lf 1712289) (lf 1712289))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 11142112670088899641358) (lf 7379508369780556333096) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 137449758998578) (lf 1695823) (lf 1695823)) (node (lf 16980287669) (lf 1125984577425457172) (lf 16980287669) (lf 16980287669))) (node (node (lf 47830433718279) (lf 7379400270195359711248) (lf 47830433718279) (lf 47830433718279)) (node (lf 135802505322647) (lf 9372026963314640552008) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368581) (lf 5682272789415183171592) (lf 14564368581) (lf 14564368581)) (node (lf 16980484285) (lf 945838390623223830) (lf 16980484285) (lf 16980484285))) (node (node (lf 15944730714125) (lf 7896026202248525037592) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 1157516373094875148) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 945832893064839180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424537) (lf 882795691481907236) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133315338247) (lf 3195219) (lf 9076861041537218084932) (lf 40133315338247)) (node (lf 97318121824421) (lf 9372062967922403770396) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512069) (lf 945844442769276954) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 9224110705267177717774) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 878288799225069596) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719401) (lf 9298140892434703007788) (lf 3288719401) (lf 3288719401)) (node (lf 14966972615) (lf 1157540566243360838) (lf 14966972615) (lf 14966972615)) (node (lf 136905775538391) (lf 108856349179924) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118209782145171) (lf 7822230214356251344912) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 9298276023513268551766) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 7231862342004387381256) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099733975230) (lf 9224480004834669281302) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52228882915351) (lf 9371927857734559154200) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 725164211931660302) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 747674507313201164) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 9076707901557701165092) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261177481) (lf 3539297) (lf 9076861049233799479378) (lf 110512261177481)) (node (lf 12550791341) (lf 6863008537417445982238) (lf 12550791341) (lf 12550791341)) (node (lf 181424653697099) (lf 1157554857613033508) (lf 181424653697099) (lf 181424653697099)) (node (lf 1135039063399170220) (lf 7305793436785970806798) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 26939175854089) (lf 981891932693938220) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686377) (lf 9372080995515052818484) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 1157562557281550418) (lf 16174948559) (lf 16174948559)) (node (lf 2039993) (lf 945866977925742612) (lf 2039993) (lf 2039993))) (node (node (lf 972878685320454294) (lf 8043708236831480463376) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 67623924949019) (lf 137449759055994) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 909801896485994504) (lf 14564384981) (lf 14564384981)) (node (lf 3318163) (lf 882790193923768346) (lf 3318163) (lf 3318163))) (node (node (lf 122608365592719) (lf 8855148809891132719132) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548473) (lf 88520752545812) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 9076680866765797359628) (lf 14967070927) (lf 14967070927)) (node (lf 3522861) (lf 7748515307749944885286) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1663115) (lf 3424633) (lf 1663115) (lf 1663115)) (node (lf 11879686285) (lf 8043681222930297585694) (lf 11879686285) (lf 11879686285)) (node (lf 100344827939109294114897932) (lf 1107976778603741222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974449) (lf 9224480000436622770190) (lf 1974449) (lf 1974449))) (node (node (lf 14161207443) (lf 1080983770423492698) (lf 14161207443) (lf 14161207443)) (node (lf 12685058213) (lf 9372026953419035902006) (lf 12685058213) (lf 12685058213)) (node (lf 133605361361107) (lf 6124958618387998687240) (lf 133605361361107) (lf 133605361361107)) (node (lf 1144052860663513306) (lf 7453223278585886048278) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 120407060603027) (lf 8043492068447412797464) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107765) (lf 945844441561317384) (lf 8389107765) (lf 8389107765)) (node (lf 50033349713947) (lf 9224281838754483224584) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 7748542322750639390746) (lf 3211535) (lf 3211535))) (node (node (lf 29140078370853) (lf 7379508363183486566428) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 137449758998548) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 882783596853755918) (lf 1056857) (lf 1056857)) (node (lf 3506487) (lf 9076861025044543668262) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 1138821) (lf 3375425) (lf 945863679390810162) (lf 1138821)) (node (lf 99517413531813) (lf 8043600157037493141532) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521466949) (lf 1157515274254319638) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 1125977980355641358) (lf 1827025) (lf 1827025))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992653) (lf 9298086841542593069086) (lf 12684992653) (lf 12684992653)) (node (lf 121509793849485) (lf 141300398063666) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846348531) (lf 909809593067159572) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801155093) (lf 1144052856904466556) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258023) (lf 9298077849736501100602) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206032956583854226) (lf 7748272096877392019464) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2072701) (lf 747680004871340054) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776331) (lf 7379472332187444281368) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107373) (lf 1157562552315494408) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139035) (lf 6051171644292049518604) (lf 138003542139035) (lf 138003542139035)) (node (lf 3457297) (lf 9076861018447473901594) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 7453376426261984362564) (lf 2617319431)) (node (lf 11678318759) (lf 9371864809538799108124) (lf 11678318759) (lf 11678318759)) (node (lf 5839052807) (lf 1125988427595989014) (lf 5839052807) (lf 5839052807)) (node (lf 974887) (lf 7453178238191565750286) (lf 974887) (lf 974887))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 9371864816135868874792) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 1157536168062566468) (lf 14027448523) (lf 14027448523)) (node (lf 138555109834932) (lf 945846087204503572) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 47832446984199) (lf 9371648630159615164432) (lf 47832446984199) (lf 47832446984199)) (node (lf 1107986675685179542) (lf 9371927886321861476428) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65426915254295) (lf 7748308125674411048968) (lf 65426915254295) (lf 65426915254295)) (node (lf 115457138711704186634616894) (lf 7748515298953851863062) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736280076) (lf 7822320290746845429784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 909815644810723340) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 7305586270103599759372) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 1125990074983792676) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740061028098951421958) (lf 3391829) (lf 9224281872839343685702) (lf 9740061028098951421958)) (node (lf 101716168335497) (lf 6862963501421172195358) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 1157560354500165658) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639378441600868428) (lf 7748380186566983991310) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 96216999387275) (lf 878300893987373086) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703081) (lf 8043618181331607306286) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 945866983227408458) (lf 5436465229) (lf 5436465229)) (node (lf 140204310192311) (lf 891820483057057812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419859607) (lf 7896044212248988041232) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622745) (lf 9372081016405773746266) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 9224110701968642834440) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1056881) (lf 7748371185964799000602) (lf 1056881) (lf 1056881))) (node (node (lf 52228882882575) (lf 9372080980121890029592) (lf 52228882882575) (lf 52228882882575)) (node (lf 499769) (lf 891801246435426318) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 8707610877302113878028) (lf 16980353181) (lf 16980353181)) (node (lf 3309861) (lf 9224434976534976888868) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900812294652502148) (lf 3285391) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11678351498) (lf 9371765731446508404766) (lf 11678351498) (lf 11678351498)) (node (lf 981896882577490058) (lf 141298384650278) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114456239) (lf 7453376396575170412558) (lf 17114456239) (lf 17114456239))) (node (node (lf 82209907429036952849072140) (lf 981891933365026870) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 168228903354419) (lf 9298077847537477845046) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948553) (lf 1157562559697469558) (lf 16174948553) (lf 16174948553)) (node (lf 69827243499579) (lf 1126035154961088532) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50029859676187) (lf 6862891440528599253016) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325083) (lf 141296371138568) (lf 12819325083) (lf 12819325083)) (node (lf 16711885013) (lf 7453367386077380771848) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 1125984577425653786) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843072142) (lf 7379454319987958022172) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515681) (lf 141298250317844) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 9076689873965052117004) (lf 14967038111) (lf 14967038111)) (node (lf 3162419) (lf 7748524314949199642662) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 945864778902454322) (lf 1597579)) (node (lf 94569275629700) (lf 7600896313666168111132) (lf 94569275629700) (lf 94569275629700)) (node (lf 117111747289221) (lf 141297310908438) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810641) (lf 675618012786769934) (lf 1810641) (lf 1810641))) (node (node (lf 95117487743115) (lf 3309947) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 9150566932148176764958) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 141300800766002) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712097973) (lf 738675003700232212) (lf 16712097973) (lf 16712097973))) (node (node (lf 1243039680132481045) (lf 7379382255796850196496) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 93696104703966975552176150) (lf 8043735281518988918842) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 51132995624981) (lf 747672307484491784) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672121417788) (lf 7748380190965030502422) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6862900449933387776138) (lf 7527055291976643887128) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685058205) (lf 725162012774154252) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 7305550241306580729868) (lf 138003407855819) (lf 138003407855819)) (node (lf 3277077) (lf 7231871364596804927524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3342667) (lf 9224263857341322543172) (lf 4764852231)) (node (lf 26940786663461) (lf 8043744272225569259548) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263121064130) (lf 747686059164614682) (lf 113263121064130) (lf 113263121064130)) (node (lf 16174882985) (lf 6125057700878335901710) (lf 16174882985) (lf 16174882985))) (node (node (lf 1171471) (lf 918841536031588368) (lf 1171471) (lf 1171471)) (node (lf 12819226767) (lf 7527109346167288709164) (lf 12819226767) (lf 12819226767)) (node (lf 14027448463) (lf 1107993271278157892) (lf 14027448463) (lf 14027448463)) (node (lf 8121147447) (lf 882796790993436692) (lf 8121147447) (lf 8121147447))) (node (node (lf 87421443301523) (lf 7526983229984559317008) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655833) (lf 9372026966613175435342) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907479) (lf 7305604282303086018568) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578889951) (lf 8707754997987748134934) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 121508719730843) (lf 9371846792941266337816) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325087) (lf 1157554856002420748) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 7748326142271943819276) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 9224254832549881741348) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454789) (lf 3318163) (lf 9076861042636729712710) (lf 92918464454789)) (node (lf 11879653541) (lf 9297942726354516951070) (lf 11879653541) (lf 11879653541)) (node (lf 14027399305) (lf 1157516374705487908) (lf 14027399305) (lf 14027399305)) (node (lf 139104396091597) (lf 882783596854001678) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927828394321764490) (lf 963877533244899358) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879702697) (lf 9372026949020989390894) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 1157560357721391178) (lf 7583965261) (lf 7583965261)) (node (lf 1144050661371592886) (lf 1107993268392067092) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 31337759301641) (lf 8043681215233716191248) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622809) (lf 88520082333708) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 7453232278088559411208) (lf 8120901719) (lf 8120901719)) (node (lf 2105585) (lf 7231871359099246788634) (lf 2105585) (lf 2105585))) (node (node (lf 86441664369572614550765582) (lf 6862900449926877265948) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056817) (lf 1157536164438687758) (lf 1056817) (lf 1056817)) (node (lf 6376087583) (lf 909804095509250060) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 909818389160411174) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155211) (lf 3457393) (lf 1155211) (lf 1155211)) (node (lf 59926403915789) (lf 7822257243650597011486) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 1157533967026012198) (lf 59928551710789) (lf 59928551710789)) (node (lf 17047339182) (lf 9224263827654508593166) (lf 17047339182) (lf 17047339182))) (node (node (lf 97316510998665) (lf 981894683016511560) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638579221) (lf 8043735279319965663286) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033618231379) (lf 630578717978099720) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140467) (lf 7305604289999667413014) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1270064574955225115) (lf 8043483061248158040088) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1126004373065261210) (lf 738678858701897736) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794139) (lf 7453376393276635529224) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 9076680874462378754074) (lf 3178761) (lf 3178761))) (node (node (lf 270361) (lf 9297933718055750565916) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 107762944606228) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 8707809035685718540300) (lf 778333) (lf 778333)) (node (lf 3309875) (lf 7748542329347709157414) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 11074084997) (lf 3195205) (lf 945866977925742642) (lf 11074084997)) (node (lf 30239321546759) (lf 9150422815860589019164) (lf 30239321546759) (lf 30239321546759)) (node (lf 954875284410613892) (lf 1157533965952270358) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2105561) (lf 7748308128972945932302) (lf 2105561) (lf 2105561))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 9372026940224896368670) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 141303082745906) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980582613) (lf 909811792090447892) (lf 16980582613) (lf 16980582613))) (node (node (lf 30238650343447) (lf 5829873768000938803216) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 9371927876426256826426) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544200349672429617172) (lf 1062924286098046984) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980598973) (lf 882787994900512790) (lf 16980598973) (lf 16980598973))) (node (node (lf 8043618171440365453450) (lf 7896017195049270280216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 738678858970333196) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 76969169551372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 8707610890496253411364) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3457359) (lf 8707809066472044118084) (lf 1122313)) (node (lf 10920724715757726105608) (lf 9298140883638609985564) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453701) (lf 891801247240732698) (lf 44535120453701) (lf 44535120453701)) (node (lf 16107765928) (lf 7453223274187839537166) (lf 16107765928) (lf 16107765928))) (node (node (lf 43432789811215) (lf 918841536568459288) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226791) (lf 9371864818334892130348) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 909835987185123398) (lf 14966972619) (lf 14966972619)) (node (lf 69826975031351) (lf 1062940778772611092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782161559) (lf 9371720687753653223440) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825541145) (lf 9372081013107238862932) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 9224065665972369047560) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783967) (lf 9076707893861119770646) (lf 17114783967) (lf 17114783967))) (node (node (lf 1302559) (lf 8043744270026546003992) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 88520215658510) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 7305649320498383061004) (lf 14832853197) (lf 14832853197)) (node (lf 3359007) (lf 9076689887159191650340) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261111941) (lf 3473761) (lf 9224317903835385970762) (lf 110512261111941)) (node (lf 11879653513) (lf 7896017198347805163550) (lf 11879653513) (lf 11879653513)) (node (lf 50033081294923) (lf 909817295487451172) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168844) (lf 1062927584633176078) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1187857) (lf 878301994170105896) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 9371864822732938641460) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 1157554860700041298) (lf 7583965201) (lf 7583965201)) (node (lf 2040055) (lf 1062958370958917652) (lf 2040055) (lf 2040055))) (node (node (lf 101715094462601) (lf 8043699229632225706000) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624059232283) (lf 141303082745889) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 9224119709167897591816) (lf 8120901705) (lf 8120901705)) (node (lf 3227907) (lf 8707610884998695272474) (lf 3227907) (lf 3227907))) (node (node (lf 122608365592731) (lf 7822131141761518780444) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564849) (lf 1107974028549603342) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 7305793435686459179020) (lf 6375989279) (lf 6375989279)) (node (lf 3375405) (lf 1125991174495420454) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865973856010252) (lf 9150422816960100646942) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551661581) (lf 1157540564095877158) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200477232) (lf 8707809036785230168078) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7674638256168252850312) (lf 981897981551394894) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11363464596172608782356) (lf 9150566945342316298294) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 185823505596499) (lf 639585915219591176) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204578857147) (lf 738672805616582678) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 102815008792731) (lf 7379409281792660979736) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107771) (lf 1157532865501102088) (lf 8389107771) (lf 8389107771)) (node (lf 52232909840411) (lf 9224263824355973709832) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 8707755000186771390490) (lf 3260685) (lf 3260685))) (node (node (lf 1319065) (lf 7379481341585722294300) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 129753177489428) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 738668406630416398) (lf 761945) (lf 761945)) (node (lf 3359031) (lf 8707809049979369701414) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 13221798021) (lf 3342661) (lf 1062964968028782642) (lf 13221798021)) (node (lf 3691307015) (lf 8043681221830785957916) (lf 3691307015) (lf 3691307015)) (node (lf 4899528711) (lf 1062938032812687382) (lf 4899528711) (lf 4899528711)) (node (lf 9445732885817342951584) (lf 6125012664882062114830) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 1360121175480778766) (lf 7379517376979811090472) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 43435743043599) (lf 141304022384690) (lf 43435743043599) (lf 43435743043599)) (node (lf 138555110080724) (lf 747687700647411732) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 47832447000599) (lf 7526974222785304559632) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 9372081006510169096264) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804037) (lf 6124994647185017716744) (lf 14832804037) (lf 14832804037)) (node (lf 9445872513899808129212) (lf 1107967979624480790) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129237069845) (lf 9371765728147973521432) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341883) (lf 88520081686540) (lf 8523341883) (lf 8523341883)) (node (lf 9224362949183415074970) (lf 1062926485121302540) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473689) (lf 891802890870865956) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 9224480030123436720196) (lf 22541666230281)) (node (lf 92919941079177) (lf 9372080982320913285148) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 1157540563290570778) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 747675606824828942) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961448981879765196806) (lf 878304192388087836) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3288719377) (lf 9372026947921477763116) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 1157554859894734918) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672215) (lf 111055640870932) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782210711) (lf 7379517363785671557136) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639145) (lf 9372062999808240975958) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 7305649318299359805448) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105473) (lf 6125057707475405668378) (lf 2105473) (lf 2105473))) (node (node (lf 34636696870927) (lf 9150666008041444212760) (lf 34636696870927) (lf 34636696870927)) (node (lf 9371806279240076607646) (lf 738678859104550926) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353237) (lf 7231871351402665394188) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 9224281854147646013476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 9224435001823744327762) (lf 110512261243017)) (node (lf 11745468555) (lf 7527091324072197799966) (lf 11745468555) (lf 11745468555)) (node (lf 181425459003467) (lf 1157560355171254308) (lf 181425459003467) (lf 181425459003467)) (node (lf 138554371571884) (lf 7453367389375915655182) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 26939175837705) (lf 981891932828155950) (lf 26939175837705) (lf 26939175837705)) (node (lf 16174686353) (lf 8043618185729653817398) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 1157560360003092588) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 1107996566926999572) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161576584) (lf 9372026932528314974224) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11585104751533025091610) (lf 725156514947497992) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 945830694041829384) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 891797393312727066) (lf 3326211) (lf 3326211))) (node (node (lf 7010483411371519295630) (lf 9150296715071022415900) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548465) (lf 141297310679060) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 9224254819355742208012) (lf 17114587355) (lf 17114587355)) (node (lf 3359023) (lf 8707745999584586399782) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 15906250925) (lf 7822338308443889827870) (lf 15906250925) (lf 15906250925)) (node (lf 114912724082885) (lf 1157560355305472038) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177905) (lf 738672804676943892) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161240211) (lf 1117012567442522202) (lf 14161240211) (lf 14161240211)) (node (lf 103366442524836) (lf 9372062982216054931510) (lf 103366442524836) (lf 103366442524836)) (node (lf 133605361377491) (lf 639585917232857096) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144052860663513274) (lf 7748371183765775745046) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 102814874558603) (lf 8855148807692109463576) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094009373) (lf 1157540562082611208) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 8707809033486695284744) (lf 67626072694811) (lf 67626072694811)) (node (lf 3244303) (lf 8707773014585280905242) (lf 3244303) (lf 3244303))) (node (node (lf 1315079681447624741) (lf 8043591149838238384156) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1459212463857270853) (lf 141304022384660) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1056849) (lf 891790796242714638) (lf 1056849) (lf 1056849)) (node (lf 3522871) (lf 9224434977634488516646) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 1204357) (lf 3408193) (lf 1107993268392067122) (lf 1204357)) (node (lf 99517145063557) (lf 9371765730346996776988) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747322053) (lf 747686058896179222) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 5682272792713718054926) (lf 2105567) (lf 2105567))) (node (node (lf 1207006483456327693) (lf 3219847) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 15906349229) (lf 8043735266125826129950) (lf 15906349229) (lf 15906349229)) (node (lf 130305886871693) (lf 108862456250418) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880275) (lf 945838390622994452) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 5756068777307456864272) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258007) (lf 9371864826031473524794) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206034056095482002) (lf 9076437670186895654920) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025499227553884) (lf 7231871356900223533078) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 120407194820747) (lf 7527046284777389129752) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685107357) (lf 725157614727577612) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356811) (lf 6124958620587021942796) (lf 138003676356811) (lf 138003676356811)) (node (lf 3490065) (lf 9224434971037418749978) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3244363) (lf 7748524331441874059332) (lf 4764803079)) (node (lf 12215189671) (lf 8043708243428550230044) (lf 12215189671) (lf 12215189671)) (node (lf 12027664488512367419398) (lf 1157562553255018518) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 581671) (lf 7748326143371455447054) (lf 581671) (lf 581671))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 9372026945722454507560) (lf 12819226791) (lf 12819226791)) (node (lf 114912858300559) (lf 945863684692525124) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 1107975676205760532) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856673923078) (lf 6346391609265000529936) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651826838) (lf 9372026965513663807564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 6051225685288554807304) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093889002893577273406) (lf 9224254824853300346902) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 85837127663781805736230924) (lf 7896107267041817853976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 1157536164304470028) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 6125012663782550487052) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 7305793448880598712356) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205152083120300038) (lf 3424597) (lf 8707809067571555745862) (lf 9740205152083120300038)) (node (lf 12416524455) (lf 7527046288075924013086) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 1125988427864424474) (lf 14564270277) (lf 14564270277)) (node (lf 1639378441600868396) (lf 8707610878401625505806) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 113809185431691) (lf 878304192522305566) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703057) (lf 9297996778346138517550) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 1157554860163170378) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371822294) (lf 909834881834975252) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 963870386419851410) (lf 8043618164838932889616) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622837) (lf 9372063014101892137072) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 747672308289945608) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105599) (lf 8707601877799440515098) (lf 2105599) (lf 2105599))) (node (node (lf 86441664234464075638292494) (lf 6346391615862070296604) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499761) (lf 909805195020738574) (lf 499761) (lf 499761)) (node (lf 6376087639) (lf 9076545758776975998988) (lf 6376087639) (lf 6376087639)) (node (lf 3326245) (lf 9224480012531250675748) (lf 3326245) (lf 3326245)))) (node (node (node (lf 900812294652559497) (lf 3375473) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12483657866) (lf 7379535385880762466334) (lf 12483657866) (lf 12483657866)) (node (lf 981897982089117834) (lf 882796797234806822) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17047617742) (lf 7748524301755060109326) (lf 17047617742) (lf 17047617742))) (node (node (lf 82209907429036952849072136) (lf 1144021519950659638) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 168229171789875) (lf 9371864823832450269238) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027399313) (lf 630578715964833800) (lf 14027399313) (lf 14027399313)) (node (lf 13946306041455445753914) (lf 6051225692985136201750) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 50031738724379) (lf 7379400274593406222360) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845889723) (lf 725162012505718792) (lf 16845889723) (lf 16845889723)) (node (lf 14564368537) (lf 7748515291257270468616) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 7305793443383040573466) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 8043537106642709839900) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 91270269943828) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 9224263826554996965388) (lf 17114587343) (lf 17114587343)) (node (lf 3195187) (lf 8707755006783841157158) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1062958370958917682) (lf 1597587)) (node (lf 98967322140804) (lf 7822257242551085383708) (lf 98967322140804) (lf 98967322140804)) (node (lf 954875284611965122) (lf 882794047717539862) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105565) (lf 7231799294908138962958) (lf 2105565) (lf 2105565))) (node (node (lf 112709673787531) (lf 3342715) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884133) (lf 9298140884738121613342) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 115459526115378) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980533461) (lf 747682203089190932) (lf 16980533461) (lf 16980533461))) (node (node (lf 1243039680132513813) (lf 7526956208386795044880) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 93696104730989123407757334) (lf 8855419042361449857082) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 46734814781461) (lf 882780298318872584) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025498287898684) (lf 8707610882799672016918) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8043492070650799079562) (lf 8043564126041450856472) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980091061) (lf 1157507577001721868) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 7748272099076415275020) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293461) (lf 7305658340891777351716) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617434119) (lf 3391821) (lf 7748542345840383574084) (lf 2617434119)) (node (lf 31338833174565) (lf 9371909845535072895004) (lf 31338833174565) (lf 31338833174565)) (node (lf 117661167575234) (lf 88521021210650) (lf 117661167575234) (lf 117661167575234)) (node (lf 16711753897) (lf 738668407570071566) (lf 16711753897) (lf 16711753897))) (node (node (lf 17043571204103) (lf 981891930814890000) (lf 17043571204103) (lf 17043571204103)) (node (lf 1564847) (lf 8043618180232095678508) (lf 1564847) (lf 1564847)) (node (lf 122609439695047) (lf 1157560357318737988) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528440148023) (lf 891803990382395412) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100615582834835) (lf 8043492064049366286352) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639543) (lf 9372081009808703979598) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 7453178234893030866952) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578889919) (lf 9076689879462610255894) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 990895282853224602) (lf 7822338305145354944536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325179) (lf 1107974028415385612) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 9076491715581447454732) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 7453376408669798318116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110510650499205) (lf 3375457) (lf 9224434995226674561094) (lf 110510650499205)) (node (lf 101716168319113) (lf 6715425577628246376478) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270217) (lf 90170758414372) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091565) (lf 891790796242960398) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927837190414786698) (lf 981891931754414110) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11879702673) (lf 7896026217641687826484) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 1126010968322555978) (lf 5436448785) (lf 5436448785)) (node (lf 1144050111280234678) (lf 1126007667169984532) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 84628054252200188107210772) (lf 9150485859658302554128) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9150418326558640242840) (lf 88520216551438) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401625) (lf 7748380183268449107976) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 7305658335394219212826) (lf 3162371) (lf 3162371))) (node (node (lf 87421577519247) (lf 7379409283991684235292) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788214909369626001440) (lf 945844441963970574) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 945832893065084940) (lf 8523604055) (lf 8523604055)) (node (lf 3326247) (lf 945847186716246054) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 7896044219945569435678) (lf 59927477723149) (lf 59927477723149)) (node (lf 42336231399437) (lf 909818394999078950) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 7748542316153569624078) (lf 1974385) (lf 1974385))) (node (node (lf 114908697043081) (lf 954875284275494988) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661834773) (lf 9371900852629469298742) (lf 33538661834773) (lf 33538661834773)) (node (lf 1522266157846528083) (lf 7748263089678137262088) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105067229371) (lf 7453178242589612261398) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1270064576834273307) (lf 9371648634557661675544) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094124085) (lf 747686057956655112) (lf 4094124085) (lf 4094124085)) (node (lf 51133398212635) (lf 7748524298456525225992) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 9224254827052323602458) (lf 3211529) (lf 3211529))) (node (node (lf 270353) (lf 9371720694350722990108) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 108862456250388) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 9076743917160580661260) (lf 778329) (lf 778329)) (node (lf 3326259) (lf 8707773021182350671910) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 13221568645) (lf 3227973) (lf 1062960569982206002) (lf 13221568645)) (node (lf 3691323431) (lf 9297996768450533867548) (lf 3691323431) (lf 3691323431)) (node (lf 1630279) (lf 909815645481811990) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 9076473702282449567758) (lf 1777825) (lf 1777825))) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 9298275992726942973982) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 135250735710258) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980582581) (lf 945840589646282772) (lf 16980582581) (lf 16980582581))) (node (node (lf 47830836387863) (lf 6641530507245635469328) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 9372026955618059157562) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804051) (lf 1107960283042840584) (lf 14832804051) (lf 14832804051)) (node (lf 139105067180253) (lf 891795194289471510) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618172539877081226) (lf 7379517368183718068248) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341815) (lf 1157515273583230988) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 882782497342128140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326231) (lf 9076545771971115532324) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13745036271623) (lf 3539279) (lf 9076743947946906239044) (lf 13745036271623)) (node (lf 10920724719606218145800) (lf 9371927859933582409756) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 40136939708425) (lf 909815645750247450) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644636840) (lf 7748371179367729233934) (lf 16644636840) (lf 16644636840))) (node (node (lf 43433863553039) (lf 963877532842246168) (lf 43433863553039) (lf 43433863553039)) (node (lf 11745419407) (lf 9371900847131911159852) (lf 11745419407) (lf 11745419407)) (node (lf 122609439694991) (lf 1157536168196784198) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986667575) (lf 1107976775717404692) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 8043564121643404345360) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639529) (lf 9150666042126304673878) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 6125057697579801018376) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783935) (lf 9076743922658138800150) (lf 17114783935) (lf 17114783935))) (node (node (lf 17044242358287) (lf 9371909843336049639448) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 725162012908371982) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 7748371178268217606156) (lf 16980353243) (lf 16980353243)) (node (lf 3408159) (lf 9224263839749136498724) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92919001391241) (lf 3490145) (lf 9076861044835752968266) (lf 92919001391241)) (node (lf 12416524425) (lf 8043591150937750011934) (lf 12416524425) (lf 12416524425)) (node (lf 1486237360290627659) (lf 945846092506480676) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 138554573168812) (lf 1107963581577969678) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 9346855575561) (lf 981891932425502760) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686381) (lf 8043744285419708792884) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 1108000967859552338) (lf 14027448525) (lf 14027448525)) (node (lf 16712130745) (lf 1107994367903711252) (lf 16712130745) (lf 16712130745))) (node (node (lf 119309428007049) (lf 9298077826646756917264) (lf 119309428007049) (lf 119309428007049)) (node (lf 67624193450035) (lf 141303753916449) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 882780298319118344) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 9076545766473557393434) (lf 3260675) (lf 3260675))) (node (node (lf 105014031999119) (lf 7895918118056491204636) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564833) (lf 1157560353694859278) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 7453367388276404027404) (lf 8523603999) (lf 8523603999)) (node (lf 3391789) (lf 7305793449980110340134) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307602444) (lf 9297996769550045495326) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 1062940782329954342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577380161132188794928) (lf 9076743918260092289038) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7674638256168252833928) (lf 981901280086278228) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11363464596172608667668) (lf 9298140897932261146678) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 120410953392339) (lf 5534662808028219293704) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204578660539) (lf 7231862349700968775702) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120407194837147) (lf 7526983234382605828120) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074925) (lf 891801246032773128) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195803) (lf 7748542312855034740744) (lf 67626341195803) (lf 67626341195803)) (node (lf 3293453) (lf 9076689881661633511450) (lf 3293453) (lf 3293453))) (node (node (lf 1319057) (lf 8043564128240474112028) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 141303082745876) (lf 1728707) (lf 1728707)) (node (lf 761937) (lf 747675606019375118) (lf 761937) (lf 761937)) (node (lf 3424567) (lf 9076743931454231822374) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 882795696314450053) (lf 3211591) (lf 1108000964973576242) (lf 882795696314450053)) (node (lf 10846928735012546469894) (lf 7600977378459460927516) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5839118407) (lf 1157554856673509398) (lf 5839118407) (lf 5839118407)) (node (lf 1990851) (lf 693632411296284686) (lf 1990851) (lf 1990851))) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 9371765736944066543656) (lf 11879702695) (lf 11879702695)) (node (lf 52232104534031) (lf 891820489163980868) (lf 52232104534031) (lf 52232104534031)) (node (lf 138555110080692) (lf 90163309215764) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 30238650327047) (lf 7600761199080276983824) (lf 30238650327047) (lf 30238650327047)) (node (lf 855785096552431766) (lf 9371909871923351961676) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 990910679573217476) (lf 7231799291609604079624) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2089087) (lf 1125982378402398230) (lf 2089087) (lf 2089087))) (node (node (lf 51129237069837) (lf 7379535382582227583000) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309039) (lf 882794047046451212) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 1107962482066096140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490073) (lf 909817289648783396) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 7748542346939895201862) (lf 40133852274697)) (node (lf 11342766245) (lf 6862945487022662680606) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 1062938033081122842) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930605) (lf 7231871352502177021966) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593097067841052678) (lf 918841536836894748) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 3288702993) (lf 9372062976718496792620) (lf 3288702993) (lf 3288702993)) (node (lf 13893165199) (lf 1107994370789785670) (lf 13893165199) (lf 13893165199)) (node (lf 140204444672183) (lf 115454224252948) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 819742003801809042) (lf 9371765723749927010320) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416639129) (lf 9372081014206750490710) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 7453223270889304653832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056895) (lf 7231862351899992031258) (lf 1056895) (lf 1056895))) (node (node (lf 52228882915343) (lf 9372026936926361485336) (lf 52228882915343) (lf 52228882915343)) (node (lf 516157) (lf 747686058359308302) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 7305658327697637818380) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 8707809048879858073636) (lf 3178789) (lf 3178789)))) (node (node (node (lf 756688309946753156) (lf 3244397) (lf 9224480037820018114642) (lf 756688309946753156)) (node (lf 12550774923) (lf 8043600158137004769310) (lf 12550774923) (lf 12550774923)) (node (lf 181425459019851) (lf 1125990077601628196) (lf 181425459019851) (lf 181425459019851)) (node (lf 17114734799) (lf 7748515294555805351950) (lf 17114734799) (lf 17114734799))) (node (node (lf 44531361882121) (lf 878301994975412276) (lf 44531361882121) (lf 44531361882121)) (node (lf 8855234388183685070992) (lf 9297996782744185028662) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432137) (lf 1126029660020228204) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 1062964968028782612) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 972878685320454280) (lf 9372080975723843518480) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107355) (lf 1157502079175065608) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 1107960283043086344) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 909811792090644506) (lf 3350935) (lf 3350935))) (node (node (lf 8191075032088930599054) (lf 9297870667660967264284) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548449) (lf 88521021014036) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 7453376395475658784780) (lf 14967070879) (lf 14967070879)) (node (lf 3457327) (lf 9076680881059448520742) (lf 3457327) (lf 3457327)))) (node (node (node (lf 24740957921293) (lf 3473785) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992677) (lf 8043699237328807100446) (lf 12684992677) (lf 12684992677)) (node (lf 121509793849541) (lf 1125991177113255974) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023667) (lf 747680004065902612) (lf 2023667) (lf 2023667))) (node (node (lf 115459056910483) (lf 1135026965952036954) (lf 115459056910483) (lf 115459056910483)) (node (lf 1499191) (lf 9372080996614564446262) (lf 1499191) (lf 1499191)) (node (lf 133605092909203) (lf 7231763262812585050120) (lf 133605092909203) (lf 133605092909203)) (node (lf 1144052860663316666) (lf 8707601875600417259542) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 120409073885339) (lf 9297870665461944008728) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107757) (lf 1157554855733985288) (lf 8389107757) (lf 8389107757)) (node (lf 67626072629275) (lf 9076743914961557405704) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375377) (lf 9076707896060143026202) (lf 3375377) (lf 3375377))) (node (node (lf 160531650773029) (lf 6863008536317934354460) (lf 160531650773029) (lf 160531650773029)) (node (lf 1459212463857270853) (lf 725164212468531222) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 909805195020632078) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359035) (lf 9224480013630762303526) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 1597573) (lf 3440961) (lf 1126007667169984562) (lf 1597573)) (node (lf 99517413499013) (lf 7379535384781250838556) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 1157516373765963798) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826977) (lf 6051207674188580175886) (lf 1826977) (lf 1826977))) (node (node (lf 1207006484530069517) (lf 3244411) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 15906218125) (lf 8043744273325080887326) (lf 15906218125) (lf 15906218125)) (node (lf 130306155323589) (lf 141300532297778) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846315731) (lf 1107967979624251412) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243022086335823893) (lf 5829855753602429288464) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 65424633159703) (lf 7896134307331279798330) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 9224011622776840503304) (lf 1744981) (lf 1744981)) (node (lf 14020102025499227553852) (lf 7305658333195195957270) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 120409073901723) (lf 9371720692151699734552) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 88520081440780) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 639588116256112652) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522833) (lf 9224480007033692536858) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543626759) (lf 3260747) (lf 8707755023276515573828) (lf 1543626759)) (node (lf 12215238823) (lf 8043735265026314502172) (lf 12215238823) (lf 12215238823)) (node (lf 118211393167559) (lf 738678859909857306) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081609) (lf 9076491716680959082510) (lf 16712081609) (lf 16712081609))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745419407) (lf 9372080988917983051816) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 1157540566109143108) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 1125990074983677972) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777044238889312262) (lf 6862900443329807499280) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1107989974220062870) (lf 9372062994310682837068) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 47834326425623) (lf 6125012661583527231496) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093889002893308837950) (lf 7453376400973216923670) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 103914386186381) (lf 8043681219631762702360) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 945844441829752844) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 7305604284502109274124) (lf 8389369941) (lf 8389369941)) (node (lf 3326235) (lf 7453367401470543560740) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205152083657170950) (lf 3539285) (lf 9076743949046417866822) (lf 9740205152083657170950)) (node (lf 11342766217) (lf 8043555122140730982430) (lf 11342766217) (lf 11342766217)) (node (lf 119310502109321) (lf 1157562553523453978) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639371844329504812) (lf 9076545759876487626766) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 113811198828687) (lf 918841536971112478) (lf 113811198828687) (lf 113811198828687)) (node (lf 91882494582086001678942224) (lf 9371783754641110941742) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5436465169) (lf 1107996569813041226) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371822262) (lf 945863679390810132) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1253401) (lf 7822320286348798918672) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 9372081028500401651824) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 7231871349203642138632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105597) (lf 9076536759274302636058) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614550798358) (lf 6420178592157042720796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466993) (lf 909815644944941070) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 9224119711366920847372) (lf 6376087631) (lf 6376087631)) (node (lf 3162407) (lf 882796790993535014) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 12483674250) (lf 7527109338470707314718) (lf 12483674250) (lf 12483674250)) (node (lf 1679437) (lf 1157532867514368038) (lf 1679437) (lf 1679437)) (node (lf 17047617710) (lf 8707754993589701623822) (lf 17047617710) (lf 17047617710))) (node (node (lf 82209907429036952849055752) (lf 981891933633462330) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 168229171806259) (lf 7822347328837284118582) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948497) (lf 5534653800828964536328) (lf 16174948497) (lf 16174948497)) (node (lf 1702428837122097210) (lf 693636809342795798) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 50031738740763) (lf 7526974227183351070744) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528610971) (lf 1157507576733286408) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564270233) (lf 9076680864566774104072) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 7453367395972985421850) (lf 3547567) (lf 3547567))) (node (node (lf 270367) (lf 6862963500321660567580) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 141298384551956) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 7748542315054057996300) (lf 14966972575) (lf 14966972575)) (node (lf 3227955) (lf 9076689888258703278118) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 106662426919044) (lf 3547567) (lf 1107994367903711282) (lf 106662426919044)) (node (lf 98967590576260) (lf 8043618171436002656284) (lf 98967590576260) (lf 98967590576260)) (node (lf 918844288368394372) (lf 1157532866440626198) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1810593) (lf 7305586271203111387150) (lf 1810593) (lf 1810593))) (node (node (lf 112710479093899) (lf 3375485) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739076749) (lf 9371927861033094037534) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 141301337702450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980533429) (lf 84665750994964) (lf 16980533429) (lf 16980533429))) (node (node (lf 1237015) (lf 7822104113566684741648) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9150566947541339553850) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 891787497707831304) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980599021) (lf 9076545764274534137878) (lf 16980599021) (lf 16980599021))) (node (node (lf 8043618172539944263826) (lf 6715425574329711493144) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12684992669) (lf 725164211797442572) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 738667307118788620) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326229) (lf 7453232293481722200100) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764917767) (lf 3457357) (lf 9076707919149887209540) (lf 4764917767)) (node (lf 22542605918217) (lf 8855419025868775440412) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661570228418) (lf 882794047985975322) (lf 117661570228418) (lf 117661570228418)) (node (lf 16644964552) (lf 7231862345302922264590) (lf 16644964552) (lf 16644964552))) (node (node (lf 43431850270727) (lf 878294296514854936) (lf 43431850270727) (lf 43431850270727)) (node (lf 1433743) (lf 8043699245025388494892) (lf 1433743) (lf 1433743)) (node (lf 13893198023) (lf 1126007669787672644) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 909818389160312852) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 9297870661063897497616) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 9372026969911710318676) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 7748326140072920563720) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114816735) (lf 9224263832052555104278) (lf 17114816735) (lf 17114816735))) (node (node (lf 8117414157133615939724) (lf 9371864807339775852568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 1125988426924900364) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 9224065668171392303116) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 7748524313849688014884) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92919001325701) (lf 3408225) (lf 9224480031222948347974) (lf 92919001325701)) (node (lf 12416524453) (lf 6862999530218191224862) (lf 12416524453) (lf 12416524453)) (node (lf 7969930299079227113608) (lf 882795697723179044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057627309) (lf 909805195020877838) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927837191354318991) (lf 1080971123556745246) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174686383) (lf 8043618184630142189620) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 1157562556744679498) (lf 7583965257) (lf 7583965257)) (node (lf 13872528070710259286072) (lf 909835981346619412) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84628054252200188107210760) (lf 9298059812248247402512) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 10805583892) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 8707610875103090622472) (lf 8120901717) (lf 8120901717)) (node (lf 3187075) (lf 7453232287984164061210) (lf 3187075) (lf 3187075))) (node (node (lf 105014032031887) (lf 7526983236581629083676) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564861) (lf 1062938032275816462) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1107962482066341900) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 1062940778772709414) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 11068316686594672459788) (lf 8043618172535514284062) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59929625469003) (lf 1157536166049300518) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200706608) (lf 9076707889463073259534) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 7674566190327676371080) (lf 981896882039767116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 29140480991253) (lf 8043744286519220420662) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823237144659) (lf 8707493781512778776584) (lf 185823237144659) (lf 185823237144659)) (node (lf 139105067032763) (lf 8707556839604143472662) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1270064576834289691) (lf 6641539518842936737816) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094124077) (lf 88519813251080) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 8707754990291166740488) (lf 67626206978075) (lf 67626206978075)) (node (lf 3178765) (lf 7453376403172240179226) (lf 3178765) (lf 3178765))) (node (node (lf 1319071) (lf 6715398554930970476572) (lf 1319071) (lf 1319071)) (node (lf 1614019) (lf 111061479538708) (lf 1614019) (lf 1614019)) (node (lf 778321) (lf 9224434963340837355532) (lf 778321) (lf 778321)) (node (lf 3391797) (lf 9076707902657212792870) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 11074117765) (lf 3260741) (lf 1107996566926999602) (lf 11074117765)) (node (lf 2751782919) (lf 9371783744745506291740) (lf 2751782919) (lf 2751782919)) (node (lf 5302198343) (lf 1157536164975558678) (lf 5302198343) (lf 5302198343)) (node (lf 2105553) (lf 9224047654872394416142) (lf 2105553) (lf 2105553))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 1360121175547961382) (lf 9372080983420424912926) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 8707854109071898083468) (lf 141303753916466) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16711852213) (lf 1107970178647539732) (lf 16711852213) (lf 16711852213))) (node (node (lf 30238247673863) (lf 6862891436130552741904) (lf 30238247673863) (lf 30238247673863)) (node (lf 135802505322663) (lf 9372080998813587701818) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916741) (lf 1125974681820758024) (lf 14295916741) (lf 14295916741)) (node (lf 16980484317) (lf 909809593067388950) (lf 16980484317) (lf 16980484317))) (node (node (lf 1286173) (lf 7527091320773662916632) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 747686058225090572) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 891789696731086860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408153) (lf 9224119724561060380708) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541129293831) (lf 3162451) (lf 9224317900536851087428) (lf 22541129293831)) (node (lf 10920724719606218129416) (lf 9372026939125384740892) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119310502125765) (lf 1157536165243994138) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355549610152) (lf 9076536752677232869390) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 43432789794823) (lf 981891931351760920) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819226767) (lf 9371909854331165917228) (lf 12819226767) (lf 12819226767)) (node (lf 13893197967) (lf 945864784204152902) (lf 13893197967) (lf 13893197967)) (node (lf 140204444672243) (lf 1125991174495322132) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118208171532435) (lf 7379508356586416799760) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639513) (lf 9372026971011221946454) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 738665109035188232) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310257855) (lf 9076861016248450646038) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 34636696870935) (lf 8855419023669752184856) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325167) (lf 1157507577135939598) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 9224110704167666089996) (lf 14832853149) (lf 14832853149)) (node (lf 3440927) (lf 7748542328248197529636) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 9224480033421971603530) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 8855247890182446678046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486237360290627659) (lf 1062939682818326564) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 131957301805228) (lf 1125977980355887118) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 26939175854093) (lf 1116999921246863400) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879653521) (lf 9372026952319524274228) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 1157560358258262098) (lf 14027448521) (lf 14027448521)) (node (lf 16712130745) (lf 1126008766681628692) (lf 16712130745) (lf 16712130745))) (node (node (lf 828750302635278472) (lf 9371864802941729341456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 67624193450011) (lf 141304022384673) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 891787497708077064) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 9224119719063502241818) (lf 3293443) (lf 3293443))) (node (node (lf 122606218043535) (lf 8043492070646436053020) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105535) (lf 1125988427059118094) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 7748515293456293724172) (lf 14967070935) (lf 14967070935)) (node (lf 3457325) (lf 7453367402570055188518) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13624369291) (lf 3408249) (lf 13624369291) (lf 13624369291)) (node (lf 11879686309) (lf 9371783745845017919518) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114947084) (lf 1157554857747251238) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974509) (lf 9224317870850037137422) (lf 1974509) (lf 1974509))) (node (node (lf 10403111059) (lf 981902379597906006) (lf 10403111059) (lf 10403111059)) (node (lf 12416622757) (lf 9371927874227233570870) (lf 12416622757) (lf 12416622757)) (node (lf 118211795902611) (lf 6051171642093026263048) (lf 118211795902611) (lf 118211795902611)) (node (lf 138005018534075) (lf 7305649325995941199894) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 102814874558611) (lf 7822131139562495524888) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074909) (lf 909815644542287880) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 9076707886164538376200) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326221) (lf 9224263834251578359834) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 6862999529118679597084) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 135250735710228) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 78068681179150) (lf 729169) (lf 729169)) (node (lf 3473719) (lf 9224317884044176670758) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1006706695) (lf 3342663) (lf 1126015363751493682) (lf 1006706695)) (node (lf 100617059377319) (lf 8043699236229295472668) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834057990151) (lf 1107974029086474262) (lf 47834057990151) (lf 47834057990151)) (node (lf 1982658) (lf 7231817309306648477710) (lf 1982658) (lf 1982658))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702671) (lf 8043618178033072422952) (lf 11879702671) (lf 11879702671)) (node (lf 100948774286038799349235726) (lf 891820487016497220) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136355683926196) (lf 891802890870751252) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 47830836371463) (lf 7822122127965194256400) (lf 47830836371463) (lf 47830836371463)) (node (lf 1107989974287311014) (lf 8855419052257054507084) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761367) (lf 7305586267904576503816) (lf 1761367) (lf 1761367)) (node (lf 14093889002893577470046) (lf 7305793441184017317910) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 85837127537679366701088780) (lf 8043618169236979400728) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228309023) (lf 1157532865769537548) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 1125976880844013580) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 945846087204618276) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926016521) (lf 3293523) (lf 8707773038774536716358) (lf 40134926016521)) (node (lf 97318121824393) (lf 7379454321087469649950) (lf 97318121824393) (lf 97318121824393)) (node (lf 14564270279) (lf 1157554856941944858) (lf 14564270279) (lf 14564270279)) (node (lf 62129722466349) (lf 7305658328797149446158) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593105863934074886) (lf 981891931620196380) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 7583703085) (lf 9372080991117006307372) (lf 7583703085) (lf 7583703085)) (node (lf 14966972559) (lf 1157560357452955718) (lf 14966972559) (lf 14966972559)) (node (lf 140204310421687) (lf 135247849472020) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963857191877664914) (lf 7379535378184181071888) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16711622839) (lf 9298239996915272777818) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 7748371176069194350600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056893) (lf 7305649328194964455450) (lf 1056893) (lf 1056893))) (node (node (lf 52231030431771) (lf 9298275989428408090648) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 88520215904270) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 7453232280287582666764) (lf 16980353229) (lf 16980353229)) (node (lf 3227941) (lf 9076743930354720194596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900803498022609028) (lf 3309933) (lf 9224480052113669275756) (lf 900803498022609028)) (node (lf 102266259734666) (lf 9150404802561591132190) (lf 102266259734666) (lf 102266259734666)) (node (lf 120410416455883) (lf 1157562554194542628) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114734767) (lf 8707745986390446866446) (lf 17114734767) (lf 17114734767))) (node (node (lf 82208726765350394861289480) (lf 981891933230809140) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 32439284441139) (lf 9371846809433940754486) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948557) (lf 1157562559026380908) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979451) (lf 1108000964973576212) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1269787) (lf 5829873772398985314328) (lf 1269787) (lf 1269787)) (node (lf 16845873339) (lf 725157614459142152) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 1125974681821003784) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 945840589646479386) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843104918) (lf 9371657643955939688476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105533) (lf 141297579147284) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 7748524300655548481548) (lf 14967038159) (lf 14967038159)) (node (lf 3506479) (lf 9224254833649393369126) (lf 3506479) (lf 3506479)))) (node (node (node (lf 42333143965709) (lf 3506553) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611185293) (lf 9371864810638310735902) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871749) (lf 1157562554328760358) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056435) (lf 82466727706644) (lf 2056435) (lf 2056435))) (node (node (lf 29139004497941) (lf 1144034165206794330) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307680295) (lf 8043681238323460374586) (lf 34638307680295) (lf 34638307680295)) (node (lf 8929206034056162730178) (lf 7305550239107557474312) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135045111048782010) (lf 9076536757075279380502) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 102815008776339) (lf 6641584554839210524696) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107741) (lf 1107974028146950152) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 9076861008551869251592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408145) (lf 8707809043382299934746) (lf 3408145) (lf 3408145))) (node (node (lf 160532187643941) (lf 7379517370382741323804) (lf 160532187643941) (lf 160532187643941)) (node (lf 178125984563269) (lf 1157509776696098838) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 945833992576466958) (lf 1827037) (lf 1827037)) (node (lf 3506491) (lf 891820483057057842) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p37554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc2d7874b15f2134c16281ed0e922bec39d83eb0da221dc43c875f0ec21eac3c088510346038c2fe815f037a02ac8888a62953b1d143a58af90e8e2bf431e8aa922aa0b0c019874915f61cec309860d07d60f941ef83f7080a2bb42a785a70da221dc3af88430a2605744cd8101228919be3a2874b15f21d1c57e863b15be2eac03f912b14090b0e56f87450e922bec3a58af90e8e2bf447286170c261834337863d0c762aa4572915505864534246849700da01ec04a809d127a28140f682c50b5e0dfc54e877f0ebe1eac0d181a5229614742a5855715e2266c27b9091229d45563a2874915f6184c1f583e5066e45548a9c15d13350b0e3a2874915f62bb42a7874715fa1d2c57c866f0c762b9431e8aa915be1cec1f483df0da221e43b08781058644ec49e82c50d462a741499131840618c2161c7450e922bec576854f0e8e2bf439d86d110f21d843c0874b15f219bc31d8ae50c7a2aa456f86170c1a0b0c54e8449092d2a7603d8095127a07b4898466f8e8a1d2457d8adf16fa4554220874b15f20b0c33788690ec21f3c65d91530aae266c02d8a9d0c4a08d28aac335066e2a7402d899aa2a72b7c5be87450e962be4161866f10d21d8443c874915f6454639d86d08cdf1d143a58af90e7619ba161c2c3058a2a7402c893ca29f184c1f583e502b9453656f87450e962be43a38afd080a2b9431d844916f9452e0af8adf0e8a1d2457d874b15f21d1c57e873b0c2e18341f583df035a28143689141033221e431e863b0ec22aa45728781092e025449e9143858a44c626980e695bf1d143a48afb0e961d1c309860d0ca644c48a1854f0aa62bb456f84050a39452616284d30ce9451e1bc870ca2871d2c3a386530caa1d1430683eb07be450c8a2ca05013a06c28a1c6390e8a1d2457d874b15f21d1c57e873b0c260fac1f285af06fe1c348a08891078e0cd419b875f153a266c433815d0cea016c2678adea2830dfc2d786d10e1a44fe43b913d9126224289dc61707d60fa404a80f4a26b44d420151398e9244de3a58630a26b206c3e28200a2671f0c40cc84b103144c63a288e5225f1a0430f479f8ece1e7a896d0c110ed44ae30683eb07be06c2894c3df07ae2f541b5512780de0652892c4f3107b000441e88630ea9448e0e6818ca2431d2c3a2866491071f1c3b5c8830ed5447e29a90b4a23b15dc278511b8e961d1c32941838756060c0f0511985a2080c12b49eba2320dcc1b789eaa233279c1be8a14a22f1d042a585c50bf9441626e9104a22b1d14333511389ae003c86983ef089d44461eb860503c105ee0bd8177001d443e03480a2a21b07c40d6510b871607c40bc81ac913b1da444e8726a21307c41c283a707d9441e33f861ea20b1014227419180d2003a0c7c1910012063a21bc3ef09ae176487e84370c36117c2b08412973f2e745cf83eca207181430383eca2031a0c19050ff880a16e424750fd8b6216cc2094be397c62f841f650fb900a0f3221bc4d7086e186a87cc3ef0821439687283cca1ef19f43634437886e130287ac069013d43ce34186c4a1e31d9c42c50ef843e0c72876c76110f143ae44987d4a1d3224c42148558eca21542fe50e78c021302418c8571061439640190e3913e22723c8c8850f2143861138256a1bf3f042bc8fbaa1bb224c3f750db90761e8643987a0972b01ac0074b93972a2e4c1f650d983e6056c30983ec8fe3069417a87ad10f61fc286bc6830c3d43561c482d107d9055e0f9815683b707bc0ed4be797ca2f9c1f650d387e2003a0adc1f302b5208e1f7800e8ef311643bc88851045434627890cf88b64336412883aa19721cc3bd50c987e611923fec89f0ff9431e39486cc88530fc421450c58e521992861c46708b51c9e39e8726a183224c3d550bf8e8619cc85ec3cd10d621b440450bb9076221e4398886a1730fbc21c8428a16f01ac13f809ea16b0fc4217485b9106216a3c9c8630f2542ce306860507d60f5c0c0859701f2077a848c6170c1a003c00a908f8022125a643c3e907be006c00c82928f9b41f43d0475980ce42423abc0010eb21d5a3aec75d0f992f56108874b0e921d1c3a2860d0c0a2f5434186f90df6423c33286c50d8e15ac1a785950a3e0bf42578c87212a189465c4c878c4a321a856c8850ef12f563a587450cca1d2c3a38745093242b437c86870cce0abc312862319ae310c65f8bd5095e00a466590b18af242be83f845c8ea71d4c00050ada15a12bc3128623197d42b6306860521571654854c3f5214f1a1c30f50a5802a003a412c87310491f163ae87c4a1470fcc00c84810825428683a8836a12f1d2c3a39096a0d7000483582008f13220c3c4509f833205b284ec2e52137424c278483f909620fa84cc8631079425e1408654a12b13cc1739093907e212c3f550918032003a847c7490e8a0f941eb86c50d8e14dc18e508d83320432845c3011841422618182e6a10f1f8c3dec8830f7942163a4874707ca0f7c841c2fb0d391dbe441876e8fd3218c3f4508188b641fe000882520fb21cc3a9507ba0ee0ffa414c84b105141e6235845aa0ef208483ac883102141ce3a487450a661b12838c06701d20332837c1ff20db0004835c7bd11061d32834c26b08e2419e0cc8088a0cb019c007481d910a2072831c62319951f2644287c8a0c31d2c3a282a90ccd) (ReplayFast.packedGroup 6 0xc343b387faa2a7454c3a5874512022e528aac89f0fe5454e30983eb07ca00440ae514b8c1a0fac1ef914101ee06b28a0c3eb07ca184c0ac5137866e1b3c0a8913390fe422e42b879c999701cc0074cad86fe069262dcb7d10992f462fe87838f3221ec42847638ec61e0a5bec89f0f6506160c2800e96a7054489d81a4964f1d243a387450cfa1b14363869d0a3e0bf41748b2589de424c1714b1d983a324c1f283d70642336c18282c2935f184c3028541135e23c2582c069222129fe3a4874507ca0f5c18e831f0cfa14ec36249af8e961d243a28a7e86171d2c3a38745061626bc5a34af1a2661002572cc9319b60f941eb914a95a703d44ad4ab3995a11ac6654aa393821ab44da4a7f944618ec5a286ad166d288e3a487470e8a2d243568b3c935f18fc55f430b8e961d1418549578e961d2431b48f1992e422c63d430b8c76190455d41758e961d2430b8613089e18ba0b9c74b0e9218c40b9817522361d143a58b250e8e2ca44ab863d15662bc4478800f144605d488d87450e962c943a38b2912ae18f45598af107be0fa40b988f10e922c9c39d86130c0a0fac1f282fb15a61a740e2867d0cfe1a042078439089214f412b815d163a08444d7854b03d61b4443a887f0ed21d943f9879d14fe0b0c08d86ad029a316c177830a94ff0f941ef83d70642087c07b836b04cd288e0ba87450e922c9c1f283df06620bec5694957a236324c0ba8c590e8a255c56982ef17e9255e1f283df05f51fc6224840e8fdf100c3e9d13303fd1aae153822285eb1d1488d874b164a1d1c59483df07d205d41498ab30c7a31641f28bf505ea324a0b9c17522361d143a38b290e962c943a4860d07d60fa41ef81730d560a4c559863d17562df40d88a2300fa255c025804d0c6d1e1e3b3878682e705cc355c019038a0f7c0ba83e505f505ce01983e507d205d43a286ab1546095c001911b0e8e2ca43a58b250c2e18341f583df052603d455989570c7a2eac03e80d514462f440d782a704be05cc06446ab8e9208a489b42f585f60bbc5694175a2721d243a581750c5d07163a487470c26183434e86a30d0214720bac6ab00f607dc3a2874716521d2c59281c5006601644ab81ed058a134c073877f0ebe1f540ba8ad304062acc31e837d04e905d63a281c500b626bc02c817512ad0bc630b83eb07d202a4053806701e50716355801700f607dc3a48745164e1d1c59486170c260fac1f483e505e2255c0798067038a288c05385af06fe080c569833105ea03fc57242f583d21fc20e2c61707d20fac07980ab0d5601ec0fb911b0e8a1d1c594874b164a1cec309860d07ca0f7c0498ab3057e18f41be8b5316fa09d43e987d70ed21d8c3d9889702ba2fd40d6870d135e05240af85eb183a07140e68a7e85e31aac00b860d07d60f7c06982f1040602a4051806903590bc63a2861307d60f945698ae502eb1d243a28b2706621d1c59483790e962c9416281ed0d56005c0fb88f10e7618341f583e507be0f5c2ab82f501fe288c0d6806922a61d7c3f7889105e205d41e688070ec221e436786a502f6003c58280f705be0c8416141758e8a1d1c594873b228229fc0b98175160a2c8c1aa85a30e1145063a288f1073245028a9c7490e8a2c9c198874716520de43a58b25058a07b4478873b100a0f340bd800f160a05c41cc8a7e85eb1d243a28b270aae0cc43a38b2906f21d2c59284d3058a07b4355807b03ee1cec30283eb07ae0bd43f7875f0efe1e5c40280e3029a0f34055810f0382078c53f514f8c2e0fac1f4805901e91aae3a287490e9618341f583df0362288c355863095cb05744d746ab8e8a1aac569911b0e8e2ca43a58b250c2e0fac1f48203040a094455980f515ca255a8a6c74b0e9208f4318514ba29631da355c7490e8a2c9c198874716520de4174874b164a185c1f583e907ca0f5c34e867d0c62094411e80f5063e255c16181ed058a134c3558c9718f60bfc85f514b863e0c0c161514587fe44cc0fe514182f62c1289dc7ab11261e5a435c76310d5022e045800ea2572c143708b229977155c8a04af987d20f7c57c820715f700441494af98c2e0fac1f4800f15e2080c030808b00e203c2578c3e907be2bb6035829295cb065c134863d00fa02a45d54adf8e961d24318805b0c5d2aa63a487450d8d281600b800e93370044007493d8026003a472c25104150b0e16186758e961d2431742c395be1d143a4874b15f21d1c57e88e5140a2b9431d82c315da19bc654869b0d02334c2868bf48cdf1d243a383e507be1a8c209801b05f50b0e4cd83f70e8a1d2c57c8a0515ca132c3a38afd0c7616ac39d82c300f611e4416882f0ebe1d8c43388970cea0f1438642c38e8a281457282c30066185c1f583e901ea19bc49e499b858600cc3098617089e1d143a58af90e8e2bf45028ae50c762b7c30683eb07ca2fd40ae851d1336052460e80f90a6a050204dc09b001d2a7607b800e940b28142338a9d08622b7c3a287490e8e184c30286a30d360ba433e868119b6334c64982e30fc61d3c40883ff195210e465d853d0a4a2bc254ec74511ca184c3068405225e1472531c06d001d2816161803315be1d143a58af90e8e2bf430b860d0c7a4554554913b127a2a7424b807b013a281453182c300661d143a48afb0c260fac1f2855722a5298e3a3874515fa)) (q (ReplayFast.packedGroup 6 0x5744de80ff15ae185c1f4813501ea256c58c89570266080c03e8aba86f31d143a5861707d20fac09a80f512b61d1c5a385af03d21834656807f05ea125c2028b1904df1d143a5861707d20fac09a80f512b6184c1f2815d16c600f44de41858e8a1d2c30b83e907d604d407a895b1122210c3d58747168e0dfc2d781e90e922d1439d860d0a9e1c3431c812b195a144c03f83f7092e0bd2095c74b0e8a184c1f583e5020204aa099c7450e96185c1f483eb026a03d44ad861307ca2d7401e812b82ba26f206cd14d0e8a1d2c30b83e907d604d407a895b01ae1d7c41687ab0e8e2d1c1bf85af03d2183430280d907ee10140b9807f099a068c5cc847502be2f542288bb10b32454a06cd14d0e8a1d2c30b83e907d604d407a895b01ae1d7c4488747168e16bc3a4873b0c261834227863101b201f403f8abb05ea080c24b8ad70c72451a06cc6130c1a0fac1f28b8d02ba147407c853514fe050206bc7450e961d245a2887701ae456c4de40d78c260fac1f28159026a1d143a4874b0c2e0fac1f480d712b603d402a80570c6d035e3a287490e962d1406c8b3701ae2b5c0998185066a04ac55241858e8a1d2c06c8b370e8a1d2c39d88770e922d142a586d082570fac1f2861302ba00cc3a287490e962d142a5884f0efe1d1c5a385af03d2240439d805b009e2c6426885fd222e03942e78b4101562a4c0958185222104ce3a5874507ca0f7c16082bd154a2aec10182fa81b31d143a588050e8e2d1c1bf81e90e922d1439d8131025e04cc54982c3065a0e7c1e687450e961d2430983eb07ca057406c826f12b6015431b426f8e961d1448082c1057a0aec5528abb1596013c12d800e81b31d2c3a2805700b6256c1608aa481af20143da87970e8e1d143a58b4706fe07a409a8749168a1cec30b83eb07d20cc40b889bd04de17b42a58553166e2c648a0813102662a4c161839f079a072c05580f112b603643a587450c260f941e082c101ae2a940e5805b152604c40ad40d98e8a1d2c3a48b4504de154c58c854b166e17b43cb8171137a0cc440287b50e8e2d1c1bf81e9026a1cec5c6813102662a4c161839f079a072c16080d9154a016c5ae426f8e8a1d2c3a48b45066221dc8a84171866207a42ab80ff029904d63a387450e962d1c3a48b4500f6452c4de81eb0aae0cdc1378ad718262c1460981710e8a1d2c09a8a93229626f40f589010c1a0fac1ef81ad02be01a40bd8379001e2c54447817907321da45a087b30b96071a1bcc7470e8a1d2c5a3826f15ae0de40b889010e7601a40bd800f162a05e45a085a30dc21c22609c7470e8a1d2c3a4826f026a2a4c8a589bd07ca0f5c087811502262cdc16183210d821a72607c1eb0b5e03fc65647d190da1f425a9c1eb16a509be13783e507be453417d4bb78e921d1487b4b678e921d1c28b88078d021a6a3ccc0f703211de61e6814f100e05d643d879882e30f941ef8b66826b1f543a5874512020f941ef83d70ef205c41908135176d05c63bc87d504de1d143a589010c0a0fac1f283df07ae0c6c0f18171001e1d6400b801105f6303c342907302e9303e3a487470c26183428e86a282e31d143a583d70c0a0fac3bc826f0636077c0af86a50e922d148a589bd066e155c0f5807b0e8e2d1c39d8171146e16bc1bf81a3225a1b3a3bcc7450e9243dc16187d50e8a1d2c48083e507be1de45dbc00f16cf005c00c82fb03892c1651b85af01fe32b489d814c8fe7201c1e647798e8a1d243a58b450c2618141f583d70ef21ab459b81370a8203ec0ef47d587d6019c58247798e8a1d2c8a589bd0c2618143ea80f701f630842a087788fab18141f583d70faa077a0b8c60d07d60f7c0b881ac8fab043c13782110e8a1d243a58b45229626f419b85570e8e2d1c39d860d07d60f7c1eb81ad146e1b3c2d7837f10ea21dc3b4875f0fe622441868709072a1b6c139c36b162909be3a5874512021d245a2827304de01ac00780f70faa2a4c09a813705862cdc36586ad188631ec64b8bd52252338c1ac8b148fab1d143a5914b137a1d245a283370aae1cec3ea8aa98ebe21dc36847d58e8e1d143a58b4707be09bc139890100d6003c07b860d07d606b451b837f0b5e452c4de80f903d601ec39d86050f5622440d1870902c61b6c2cb8b4084df09cc3a2874b229626f4480826f00d6003c27bc74b0e921d1c3a286130c0a0f941eb87d5063a1a6c161811b166e13dc55485408fab1d2c3a286130c0a0f941eb867d0d020c942a091568ef3046c59b42738e961d241f483e5002e004412b863084df1d143a5914b137a1d245a28c071826445414a8c0f176e00a43328499095e305c1398b6704de1f54449915c84e7304c3a58749088218ba137c07b0e961d143a38b4703ee09fc55d837d04de09cc15e830b0ef202fa607cc132296303c00880e90882017a607cc1300d6301c3a5874512021d245b3801704fe003c132862f212e10e4607912909620624864515d90ee456e19b855722a1303e60b8c1d0c2e1834607848d08d605ca609cc070c4a304a5b3cb67180e1d2c3a283e907ca095c601822f154944563a59114a2b31e6443d8780a2af2cdc08d82c2a2a715f45a0514ba282454c3fdc10f0e961d143a48b450e7604ac8a5812f025a03dc5498a37166e0b0c365854b0d5a0cb41cf8c4302c22c5436791291102) (q (ReplayFast.packedGroup 6 0x35e30b813501ae183424784930c721d143a4874b168a0fa41eb83df07ca015c08780d921b226f419b855707d603d44ad8747168e0dfc2d781e90e76184c3028b670e1a22443af884f10ee1b3c3528541166e14a42958ba916f603742fe40d981ae015c08787470e8a1d2c5a3837f0b5e04d44808749168a1cec30b86130c1a181401980d9165e20144de8557066e04ac17a90ff0926123c31c85170e1a22443af88770d9e1a942a08b370a5214b42168cb8825707a43a387450e962d1c2d7837f00660364597812b04e6068c40289bd0e922d142ab8337030a03fc56b8057021e04d4480861707d60fa41ef807f0106256c55d80f106f20a4c03880130406003c35584f686f3119c88d42738f561d7c43b87450e9620144de874922b62d12137cc3708e22e420c2c1e9030904ae02b810f0e961d14309860507d60f941eb815f03be2a4c0b187fb1681036606b8057021e1d1c3a2874b168e0dfc2d78749168a1cec309860d0c0a0fac1f283d70a9e03640af81df1526058c5a085990b2a1b6c2748709112a1d84422851102021eca06cc7450e921d2c5a28747168e015c087837f0b5e184c1f583e504dd035e02b810f0e8e1d143a58b4706fe16bc3a48b450c260fac1f280d902be035c019812b165e09be3d9854f03d20cdc080818582a244ec0d0412b81ae03643a5874502562d042c6807700ae184c30681850a3a1d2c3a28901214906162c8810f0e961d14480861307d60f941eb90b302b22a4c0c289bc81af03643a5874502562d042c88057021e24041f483e507be0f5c86c89bd01ae42cc5498185822604541618b3704de0c8206bc74b0e8a061406b8b2e830b1d143a4874b168a0fa41eb83df07ca015c08790d9137a0cdc2ab873b1552061206bc7450e96036403b8901001e141c3a2874b07d20f5c1ef83e500ae043c86c89bd0c2e0fac09a80f512b603640958b410b1a09cc58c803d16ba2dec03f84f105ea20dc06b874f16e6204420142738c261834204851c82571d2c3a2812b0b8a2cdc02b810f0c2618142e38b2b07ae0fac2e58a9303c612c429f80d9018e1514342856b01f601dc131827305024212139c0d900ee04d43a587451202185c3068463092e035c007412b81b2057c1398057021e04d43a587450c260fac1f28159171204ac4de427380ae043c3a587451202184c1f583e502b226f407f810115ae2cbc348861e81b3015c087874b0e8e1d1430283eb07ca0f5c0ef8a9301b22d040b18805137a044c1618273188e440437c42738e8e1d143a58b4707be0f5c36d86e104e504ae3a287490e962d1419b85570e8e2d1c1bf85af03d204d439d861707d60fa40d087ab0ebe1e5c42781510bfa00cc06e8ad281b3015c08787450e96184c1f583e50f661d143a580d906f22cbc0808bde81b31d143a58901025601e406c800e900b015c08791408ff70de43d9c15913790de63a2874b07ae181402b810f07d6077c54989010c2604540898b37058613d42a0826f8d82187a099d13f0d9d04ae3a2874b07ae181402b810f07d6077c5498161162a0f7c1b5858b01f903663a2874b07ae181402b810f07d6077c54981b703d21d245a2873b0c260f940958133165e153c0ac80d9137a00cc0898101226e0b0c352832082671d143a583d70c0a043c1f581df15261d243a386130c1a0f941ef8159137a045459b84f50b2e150434190828257015c087874b0e8a184c30683eb07ca004c00d8159137a045459b80d9165e036e27a851c81b31d143a4874b168a0fac1f28057021e184c0ac89bd066e185c1f4813501ea256c3a38b4706fe07a439d818502561d7c5c48b63100a036c1e640d78e961d1400a840708162c64597812b04dd015e3a387450e962d1c1bf85af0e76035c3af889101b20de406b875f026a1d2c3a289010c2e183424b84930f6601e402b9091030a04cc59784051631015e3a387450e962d1c06b875f0f5604d45c6805707ca0f7c3fd89bd05f6303c56b47b38f661d143a5813507be0fa402b82931576183430b8379092624041f5807d04d6256c60180f101ea01e4848826304ca03dc153912918951ece3a2874b01ae1d7c4488747168e0dfc2d7873b0e190de602b81350e961d141f483df02e6446c1498abb0616020c5d540578e961d143a38b4706fe035c3af88910b5e1cec02b80d98c721c3202bc37901b2035c3af88430e8e1d143a58b470b5e04d44808749168a185c3068057092e124c1fb8405165e153c2898101137a1ecc03c909080af0de406c801301ae1d7c309860d02e6015c5658b99154a147407c80fb17b606645ff4b999596035c3af80d906f2015c0b980130e8a1d2c09a89010c2618341f483e507be0f5c5c68b9f175611ac28e8ba501f22c1603c800e954b04d43a587451202185c1f583e900fe2a92565c0d908920de2552c95b01e22a76038800e8ecb1e743b2887f0da1255e61b80f7182d015e0b9801311221d1c3a2874b168e0dfc2d789010e922d1439d8b2f0a9e1c344ab841300ad255e42187ab0b5e07a465684730a25015e09a874b0e8a24041f483e507be0f5c08089bd0f66015c007895b00f201fc5d2846b173d1ece1f583e50c261fec0ac476980de2a721bcc0d904a2255a06cc74b0e8a035c3af8185165e22443d58747168e0dfc2d7873b0e1a18e41bc80d90e8a1d2c1f583e50c26) (ReplayFast.packedGroup 6 0x187a2a9c38f036114ae16980f0899f139c16d80f289970e4c38d44c589ba16cc30d44758e8619ca204c1f30262078a0d8c1f103610fae1bf870a86fb00543f843358bfe180c24942f58ab6177c26b861a857f17f462d81ca84e707b403f85ad034909be0f4837b00fa069211bc0010f9a05a20d6c3370aae17f43c1814c83431a0c37d4185854e099a0b8c74b0e9204d621c862e82670cd411b412b8d0a41ca047c48100da0282028c1010b522d4a027c8570f09012e16284d301c501263a387450e922d243a5873b07d618341ef8049009619d402781b1147601444e183370aae1b4443c887b0f0221a4047914f0c61023e0f4803300ae1d1c3a2873b07d20f7c4ae805d058a134c8a48251011e039a028cadf0091013e02487470e8a013c56f89c2809f01ec02480330e8e1d143a48b4900ae1cec0f583370aae1b4443c887b0f02013c8a1895c809f1d2402486750e960164318404b809200cc3a387450e922d2448180570e961cec1f5860d07be001400a8011038a06c451d81e900a22c6c31b84cf0aa6013c02589c312ba0cdc16286d110f221ec3c0886901ce452403e863915f22afa028c7470e8a0f7c30683eb002206c451d81e9002600cc3a48b4900ae1cec1f48051009a270c4ae83370aae0b1426986d110f221ec3c0886901ce4524047c07d0c720a4c55f40498e8e1d143a48b490e760fac30b861307ca0f7c0ae89c30cea04ac0878765011e071422780490266005c17d41338e8a1d1c4e1890307d6184c30683df0f3206b451d81011666147407c8535001e1f5409f408f8e8e1d143a48b4907d60f94309815d1386155c19b873b0da221fc42b879d03d604ac087814f0cea21e443d885110ee224c41689030c2e18341f483df07ee2d9c099808f080a2ca409a81b101ea28ec4ae8171007601fc56c8aa7030a09ca09ac05709961d1c3a289030e760fac306860507be01ec3cc81ad147616b42fe847508a216545a185710ae630ea047c7470e8a240c33a81330e760fac1f2861302ba270c3a48b490256043c3b2860d07be2ccc2098101147606b40d8808f01ee14aa099c407081219ba095c6750e8e1d143a48b4907d60f94309815d13860cdc39d85570da221e443d8869026610e489c812b084e2cb402b84c5038a1d1c3a2873b07ca0f7c17d8203157e0afc339412b8e8a1d1c1f583e50c2605744e18749025504ce33a87470e8a0fac1f2861302ba270c30b844f16ce184c302853f0e921d14095c12b0cfa1b12095c7470e8a0f941eb832106fa2bf206cc5af195a1eac3864049825609bc06c83f10e961d1c3a286170c1a0fac1f483df036204cc07b82f502e61964139813501e203d40e6800f0e8a04d400a80490342153e29a813e85eb14ac17a42738e961d1c13981728a571d243a383e507be003c205801b05f61a8a099c3f102660b0c1f283d70877081c190430b87e2005421d840e83430c2c6698bf50e8a184c306851d195214345148083156904ce09582fd176e04cc5b382f502e60c2c3a3874b03420bd630b860d0a56125a0d0c659163904ce17e8bb707d60f94309815907be18340d8812b00ae1d243a286050a8204cc1be854f0c7a068451c82f51459153e3a48745157a2adc17ac6ad0a9d068617e8bb70c2618142a0812b07be18341f581b107ca0564099837d03d609bc0af83f10e961d243a387450e760bd40d08b3b0202046c5988c1d0a3a1ecc32c437d8e8e1d14511854f16790bd639d82f48267015c3a487470e8a1cec4c3896d1382270c4da87fb06fa16bc196863d0a9604cc38647b18cfa2c9c283869a8ecb07ac19b85570eca05320d0c5af06fe1c340d087ab91321d7e42b87b085eb0cdc65d42078cfa187a095c26f01b20fc43a587490c2e184c306860502560a043af8a7f05862edc5728207001e03dc07d87ab0a820bd424b91310f751fee3a4874515451eee1f887490e8e1a8c3d9c4050859081e103801b03891eae07b80fb135d1d7e06c826f229a04aa2a7c11b184104ae1ef83f10e921d1c309860507ca04ac30f86810cfa0bec35181c5080a102c216800f01ee1502137c3df07ae09bc1b5842f8cfe1d82137c60d07be0fac0d780d907e21d143d987ab04ca099c134826f08ce10bc27b87bb0502153a27bc4f7146a285c0b389de885f0fc430b860d0c0a0fac1eb81df2222031c3af842f0856123c09b8407001d1eee3a58749185218c43178229086210e48a28c308a9f0fc406c87b30f5609bc30b860d092612bc86444f789ee29dc0b18b1284df18341ef83eb035e015c3a587470e8a05cc23186530ff6153c31d87bb04dd1fee02b87470e8a28ec51a8a170dc218ec66f47bb9686059458b47b38e8e1d1433f86fa8f57183430285970ecf1a043b0c3f10c3d1d7e1f884b108c91d3e202849681b301c406c425b8ece1eea06cc07504b601e430b83e907d603c430683df035e1d14295849302e60c2c2a78bab01b2248a2a7cc3f175606645fa452b8e961d1c32a425b84b6445227bc16502c22a3a1bcc359212904ae1f483df025504d606c8923010624ca06cc07f010227b202bc74b0e8a18341f583df026a015c0d88a3681af10ec02f4057826a1d143a5861707d60fa41f283df07ae015c08780d901ea43644ad89bd01ae05cc03f8b5d02922e22139c65906162eaa0c2c3e907be080c095d11b0525)))) (q (q (ReplayFast.packedGroup 6 0x44062868eac96632cc456c50ff849e43f617b820ca1ef138429550978a52425a878c01720c943be2188c1c87f70fec218842d1853147c61450e184a2110431950d987f6435627790cf8862147c21650b7847a088a859c4670825425e1828b28954b10e45524221a1c208825a1c449168542462b5908588b6420e41090750805300e0128c02a0fb11ac2014aa78ea630744128aa6a0e70b9c65fc7e90ea902a60548003014932ee1f183209973129c21e842a995b0c141734b3b844618ac334432789322cec2154323864e0f441914c97869e4222647c439081d31ee2b585030a0e31ce598840298d7009c3ad4c638a2e104a62dc81910520ffc553caa708b1312e31086231fc5311e013875698871a1c2824c3f848a088a618d07507fd30a6277883b106e209483a8459154e0fea610d0cf09e5307659883fe982700843a94c0f848a0c3c1124c0b80421d52603c2e905c5300e00f8e3097ff117486684f097eb0f4c1f082a304820c841104bdf8fd20b9a5edc7030c892f56151824104452e660c681f10352186a55dc57915752e46866845c971b112487c4b89907a13ba5bdc4130a0e13c25b9c77710352d9e85a842d16c712642188b5da0f611625a4c33710192d1e21c842a968b08bc0fe4b43802a43e25a0c0251a352cfe3dc83cc8fff1ee43ff4b3d887210b259dc43115f12cde1f7861e966741dc22c4b31a0ea0002597c56b08b52cb611482249657007c3ad4b2982920084593c1270f261d5258fc01f0ead2c763ab87eb05c52c6e3ad882b08b12c660378b17839a032258ac33b06412c4e435847496070d845814b0789c203ca581c36707d92bf6375861e8e5f1cbc332487790ee44f438442398472088a57cc46b07fd2bd606a808695bf14942948ef695bb1c743354ad988d614342014ad7845207f2569c8531597117455fc51f093242d255ec579085610b424c851f15771174866885290f715e443d4ab9885620ec24c882508b92ade0108756956b12f42154aa985de28ea553c431154b12642154aa38a1a21ca549c01f01aa1d4c3b8808694770b8c51cd087040128de40a884f0c91208e0348019104528d61f79106945b0ba4134820e9453215445246438e0619b432148938036104a442c01b041d21ee867885290e713bc436d0a108051e661f8879890c711c422c485d8cda191a42cc2e710af1fb441548538af213ca428c67110d621320d6c1eb035903660f480d880a31544028446580ee11922b9c5510ae50fae39f83ea909707a4656480f86824352400c33b21dd1b463a086d0834707a40d1419f83d2067a0d2c1e903491c8e39e87228e4b1cf4392471f8e7a1c7a390c73d0e41037e0f680de81c307b407046cf8e821b3a383c73f0e0d039e0f680e681c707b4071415183d605420a6c1eb0299053e0f5814e8e131cfc384470d8e7e1c32382c73f0e091c2e39f870a8ce31d0c33847d9901e1f623dcc8570f711d6e400875a8fdb20043f647a790021e9a3cac8010f291e3e400878e8eef20043bb47a590961e923c6c84b0f191dd64258774906721b4419482f90da20ba3eec86d0fb91f5e43687d6908b21ec42247f590f61fd2424c89310911e8e43187a28f17218c3c5484f90e621723b8c8730ee10b1e44282c68edb22143b645fd90b217f2426c8530bf9202e42885fc9013213c2fe47e1909a17f21e6c80b07991d3640483cc858f1f8416340018e9a00023adc75b00011d661f78758838f079c0e341c983ce0722072c1ed01c9072e0f381ca8813178c2044553812e154a265c747099514ae0fa852a811f0064047441180361042025c1ed0095288e3a19148942f0fbc87e49ed8ac244120c1c1ef0305277e1a091189387137487f49c1802e42da07ac1f501e903be0fa80ee81e707d4079440f87de103a078c1f501e106be0f881ae88c30fcc23041e383de078a0efc1ef03bd104e1f784128a030fd428044ff87ea13fa206c3ef081910b61f8842c88570fc4215450387ea140a282c3f50a0905760f9815c82b307cc0ac446387e6118a0eec1ef03b907860f781e08e731d1439c471b8e8e1c6a4a1c06b1285133e0fa84ce86fb0fbc1be49bd8b6e442a4dac07921911f3e43d87ce901b0f342fe90f11019200e40183cc935f0f34407880c930f12f485a496d80ce03a4051495d81ee0734893489f81d203223e6c06f0f991f6e44f87da92b71204149418580e206124a1c28704c924d65368b070166250a3aac755000124ce153822683432f541b487470e8a0682491c07101a102fe06a80be920700443cc47518ea20002480c3f3040d222630b87450e9619943028667055e13041f98207111123c62b58891869e4252444d061111231ec3128cbe9113188c3108c6a88cb1634232487990c62222421c09105251eae07d859285871eac3ce874705861eac36f8af4905b1d2c3a38057167e1b7c586481184b21952402c57d08b91f563ea8c0711e20c1463147fb8dd242ec27947f181ee07340a247d591e20c0c1838c0a8f9b073406847bb98e60c0c64747b398ee336c1818c928f571d1c1618adb0dba2b723cec6e30dc201223c2c74702e62c0c36e8b008f072ab436f8ab88ef72ec42388cde8ecb19cc356c92d017224d2339c0b3016a2922337cb21163e18f45574659836a009c060800120fa1dea2b9c1e902020ccc0a845718d1a) (ReplayFast.packedGroup 6 0x4ac0e282c318fe19bc0248c25013222243a587490e8a18c4317844104522e0c57c802310261f243118ce3113a0bf48cd821c825705cc16181c5231232c40958049184a22243a587490c1a0f7c3178441229a056c13487b30f324434178415b858607143a587490c624534114914518bd04ae16181c5111204ac0b88cb08257026416181c502561d2c3a48bfb07ae126422c882120ea056c1ff43d7809207141618c25111242d488f851f154633620b9c74b0e92056e218862e82570b0c0e28099230e2eac00c877a809305cc0ad87490e8e2224087812b0092181459c415b82560124337867502e6043c444874b0e9218ec3028b34825719d40b9810f0cde0714444861307ca464c0ad8b83025605245fd412b8e961d243a3812a809319d40b9810f0cde0714444874b0e921d1c30983e50092464c0ad8b8317f60524095c9bb0c7626fa024c66f0cea012409586b30a4614a435285cd013211bc238846902e6043c0e287490e760fa41f283df07ae25a45d487e516a2215445287850642297c290c3a50e4904ae28f81c511121c7c2908a7f025625a46714a7f99b229fc66b471f838a147c570866f0cea01242e6809908de11a439d8855114a1c7a570cb5714fe2d5233ac889230e185c30686a90ce929fe3a4874521e525a68ca88888c0b0fc430986050fab429c8c8861e8f0b18141eb81e303be1e143ac46758faa462433a8431038a32c444484411706008460e412598161e4c09247d582e6043c44483f10e920f941eb861f0d060c8457090610fa91ece33781c5176209ac62f47b193aa044c4b4417382e6071444483f10f6204ac85387b28f6322241f88a7f21ae29fc0e28cd90f62326a571d0e30e492ace0b88baa94ff05cc0e282c30f65291e50f8a7d02c22c02521c0fb0b1e06324abc9c5148e0594521482d89ea1652403c0e900bd1eee1b482648f671a9c67147858e8e1d140c0817f0df905ce44486170c1a461c33781730d5305c4246466fa30e071466f82c3885e22220b9c04902e50716444874b0e9218bc318844107d20f940e2906104ad0716354888907e244bc444914d14fe2edc30b860d230e05c424686db01321d1c3028593038a15dc3f28cd702e61eec36e8ae2838b22248a68a7f176e185c306918702e2123404c81c50f0a0b0c2358ab318ce0c0c64141c58c2e18348c3888902e212343a587490c5e110431886db01320fa41ef83d706d64454157825901e619bc0e28b9f040a443a354c6db111202648c387490c1a1814403859319a615dc416914d192629fc3d88cdb0f662b9457982c30d522242416d18719a61d2c3a48631045231644ab87c303fe0ba44164957813215dc414845d09324482403d187111205c4654874b0e9218bc218863104521d1c0958cdb0c4631dc8a68c59105a0ba40ff87c3103210042838806905b22240b881c48f631d243a387b08fcb461c669846b194d1e7622e8499231a42d231fc81908010266830809883431a0c3b04099813232d425e9120813331bc04c8ccf0342418a04ccc6f0c7e2f2c4168c6f00521d2c3a280990ccd1e0e29d831e81332224645860d0db618142c9810f18de1d2c3a48295174a0bf404c82e70fca1f243c1409991120d3c3ce8359186e255c03a81930132434a5d2d063113b1d243a2889c905b322c36d8c6f00521d2c3a487450c1a18141f283d7182e0c74180863f0b260b0c1a782e70fca1f2433382950f07087411486308c7f22240959062813302648c38cc50e8e20b43c280490c7e1e0c6438097174a328a04cd1870c2e183404c8492a31f2c440b08a329757461c8c78cde8f0b1d1c0b98b210dbe1e12337c74b0e8e19ba5cfc3e907ca0f7c1eb8bab08e22e7c2358baba30e32a42368baaa35701ac051496d802225b25d2c473174946a60388262a34f15e427851a5a1da202a432c7e905c50de616284d310ca11d202bc57b06f1012602b863b0091468e36e8a76a34301e4132519f80f2099a8cec06d090211828cdc2950ccd466613f80170415465e17e8932a32b1a1c3b0519388ce0c2c8c751918d0615028c5c0132315463e667846b1961463628f84f2a31708ec1055187a30e46260b88888a30f45e43a587470c2e183432a8653230b0a1c2475183902e15dc84c84f0996b32d43128c6ea3030da44a1517f81fe2d4a8bed0750801458e8b18670a2f345e4444517ba16a13ec4da51798e961d142578664a2ef0bf48bac7eb05cd45ce143806b04c545c62368aa2a2df44f4404516d88ce141c449516b8aee13ca8b4c07506d2099a44ec53b0d95219644e8864a137426c17151678aee30828b2c7bd03f9458e43588a2a2c301b4242846083db07b4426880b0ec605d407283c702a1457e00d840ea2bb0ed40f0405b80b60d1c0ae515b8d0e163c07d8502a2af10c4319515381a2032c16680f4a2a3008c6b6514f804600b468f514b847a42dc112820d06720ebc19051498112451e3bb882aa28736940338e1a980f0bf4603514185fa089289fc19901121dc43a95139804e2a9a89bc7550f4605aa898c38905920fb2896c01f154d2ea65d48ba707d930ee61d8c3907d944a618182e2a24f14f409f4c2988e211ac6dd43fb87f620544128459093230a485a511b8aca056288cce4b086a33ea88bd0ed0da1444619d820ca217008c3ad50e5a1ca1c92882c82508b5)) (q (ReplayFast.packedGroup 6 0xc948efc6d30c692a6e54d8aa1110607d40f9806516b62e5c8e98ad112762e7400283e303de0f5409f80db134614345d38785063d036e30a860f01b52a860f981ef12e6001400181f1031a269c0b18b8e9537220c0fa81f300ca2d6c5cb91d315a224ec002861503de183c0808149171604fc54d803b1542189428e853517412a6e30a83e303ea183c1ea89470a3a14dc18f493b83ea07cc54d8995007624ea568c00503de07cc5684883972e00140f781f3170e220c568c2fd027a2e2c1808b9a910708a400181f503de07cc568890b12e6220c8eec295016203245c24883a3a62e741f183dd07ce0f544418b5b00262e4c8ee821d0c4a00b45d08623171610b429d8baca3bb1f2c3e388190f7a100408281fe9107008c023888304392b4611491d3173a001430a83e303de0f7430783e707aa07cc08080ff02b62e4c009820516b62b440a4851d171604fc29a86251741476e01991d3173a0f8c0fa81f107ce07cc48c8965006a00ec4f191d7052a476417e821f04ae2e5c102821d170e27e43e581030c7d47660f981f112ca07bc4e68005027a27fc0898b8aa3af07c40f789cd03ea246400191d6a3a7001400183e303ea07bc0f883e703e6006c00a8019170e2d6c8e98919139a25940a4803b1716278c09e8257043e475e06491d913e5474e00a801916b6475c11491d2a3af005400c8b5b170e006c002800307c607d40f783dd07ce07cc8eb814901fe2e2c09e82fb126e294454c8257043e032456091d981622e128ebc0190036475a8eac76d0ea1474e00c801b23a647548ebcb8707aa0f9c1f183dd172607cc17d8b9b05de26428eacb8707c607d41ee80ff00760bec49b51d3970e0f8c1ee81f3130203fc17d8a98a3a3005c147820e905b16c42eb882ca39f15ec27951cd831616dc0d851cb888210aa345c68b0c614726015849b1635471e031805d0ab613941f451c580160b5c16580cca3870b2c1678630a3830b142698474a2b3187434d869f071a0d041f248d386720d044694547866e155c0a7915901c9150e2a386010a8546fe1fa83f10ab614f28dec61d000e0be434e8391041d46ee1f883f309ae13028dcc3370d9d46de2f481e2a36b00a400f8d48851b15ec2784289851a0a241f251b389de46c68508400a35f01cc2588460a35b12dc2304315862a089a8d4c52709dd466e3c7881aa31708ec00990b7041a462c8ccc225075e0ce4024519584fe09928c9c3b90bd207828c6c5b50e35462626d80f4a29b09fc8a651878502195a8bcc33f07c9453613182650c36321a884c5bf221144ee13f8281092d44c62ed86f50e7144861db83ad233d447e1d783a7233d445633f87009963006c03c8c93041e082c13283811961442639d871b070e0992831c5e520c30ecc39c4ce380f2336666c849499bf175c1f4855b0ab2104266dc2f50bbe10442ac83e899b3006c209846322be15842ec85b109ae0fa266bc495136a334e21590b508df175c2374ccf8502196a653c5e322b9321e00b827f2332321c653820e998b45bc3844ca984ca098c105820f19260e046544ca78702329a65ac369032532c68d0826319530ea4653c2cb07c9328e2e081b09027204c2004c9b8b7a06c2649c20f0682082a645c013049a0832643c27f002e46641a0820e99071e9c4154c7f8b720fa263bc53b0281125603c846089231254305849098df09f44e080170716083a4adc47f12b5319e21a83fe98bf05240234c598aee2ec25c1cb83030930de2928aba984b099c1c18262982f0a7416c822297f70aa41314bcb899e2ede123822288df156c2374bb188ba43342794bab855245a25d2c48f0cad2e7e1428b5786be09920bec22316ae099a052c287128602941c2817d22192e6603c919f1707088c5abc263074e2d5619d8b0296a3099c5818262966b0ec409d85e303c5060e1548b39166a0eac0c181e304c6089c111830f16052cd61548b39113a099c1d88b349673179c2f4866a966b01d40f04b0385a20e0c1f24af398022d94572c1f503e6004c11d805c95c307d40f78ac4958f2acc2014ac5854e032255fc46708052ace85084f094ff18946424a5f855e07d40f780c8937f32143128c609377006c3258699082525a601280311a952276154822683bb178c0ee48898ab2177c1f448438e521b12407c58b08c51f962358458830f0eac2ee818703bd1f4e16988428f93019c074801112da02843d9c38f221903be07a80ef059a46a23ccc55909ea15023c2c0f90a6e1a14280477ba1d609c23a4c5e10e911d2e06780cd0bc604ec1d8806f03bd1d261d986c30e711d1e23f84608e8b00d4042473b8722194438d45698ad2056238fd1070e351ace29d90b48d5344ec0a646758d1e187a337c2a922e5186e03582630752099230bc6770c260edc33246138cee19a2306c5b30b72140a302c6770cad030601390ad0f22030455f81288b9b0914188822480930124898452380922e62262c049160511be02484c485eb012417a4437809210da234c049101d0fb6024910887d3012430d43e580920fb21efc27b04c50f5e02482630446089c13d833b07d90bc63e281fc858715ac4da41c5a31e2a320b9c163142905c65628ac70dba2b0a0adc7d3080104ae114820c809345e4024409984d2098a024d1870c2e183444486a911120b0c0e28ab3058607148c48cb102e6) (q (ReplayFast.packedGroup 6 0x7c08f8325066608c41bb814d0a6b05d43f943c38f6a1edc8608175034a0f0c0a642e18d8644c211ac3bd077e1aa40d2419f83ea07bc49481f1123206344a5816317b9052e1f1820507ba0f541f3801717c600445b08003008e474c5f5819f045e2f9c11881f503de24a40f9890b0222052c00280a5169e07c448c81e501b6251c2d4832506ee06943af83cd03822b145d9419f83ea07bc49481f3121604440cf40a583ea07bc49481f3121604fc4a4811517b1011e1028011008e2d84052803b006a0f741f1801707ce0f545f191d3023e2faa0cfc3dd07c60f9c1ea8be3023f07d40f88001183a1ef423382e103f9029610291d3008e00445b0800503de07c40f9896512e6047c0b189a7033e16a4052419f97d607bc0f989a30802036c40d813f0eb600845ec40a5808e047c0f981ef12e607c44b2816302c226744d380a50dde14d44d488990ebe212a052c205008e474c5f581f303e225940f78973023e058c4d3815f02c226740cf8003046a0f7430381f50c1e165c27480a50e3626a442587ad0f5e21143b185110bee0964054898308ce0af460e80ad01c508d60f981ef12e607d4064898901622eca052c1f50c1e1214052419f83e6269c0f7897303e22594303860f0b321b6c37a86ef135626a42ea83a510962b8c3d4411f83e607c44b2804723a6001400181ef17ba063408f85a9033d047e0f981ef12e62fac4d1840101b641d409f89a517b2047c000419f808e07cc0f88965033e1ebc3b187ad108a1ea45be823509d22f740f78973000a000c28885ed0bee18fc0e483c101c518fe0f781f1031a16345f7856b03e625cc05680b3215d08d6001800503e207bc102804717ba062c0c681f312e625948e986150c0e07d4307851d134616a40cf875f113214d42c98235016202cc4c489a104b2117c05445358db61bbc4d484f986fe1c2211ac1ef0006011c0fa8bb3096e032a023c20523a608d40018005002e004402381f303de25cc0f88965000e13e40c689a702c62da46138535000607d40f78023015a30ac5628bb88a6b0c94000810522f913e60f981f112ca18543078535020a268c28e84f90c3d14d61f183dd03e618fa192c0010f7a07d40f88c1d0402119c170c2690151011e5b88c4f064a14d41a787c7181a2adc01087eb00021dac0238229045e319411282fd19020bbc17047c783e607c44b283e303de0f7409f80db1346041431fc2fb132114d60f981ef12e607c44b2818b133a0584617432583e607bc4b981f112ca06344d38163185d08d61028011002e474c0028003064a08d45b880350292303429a82ef190114d60f981ef027a0bf458e8c80846b000c0028205002e0044192863f0a6a03fc3e381ef040a005c1f183dd046a02b4409423580760b0419980df0f021f3c10b823490270bec5284535800600141028017002218fc01d832507c607c41ee853516dd1f1e0fa81f10eb6000460e881b0f7a119c20080a9020609a4100463f864a0f8c0f781f107ce07cc5688bdf139a278c12b863f043e04f44ff811316ca00d4000463f83e207bc4e6832507c607d41ee80c913e602c45df853585f60bbc4fc432587c607d40f781f107ce07cc5b581490076300409e8325139a278c12b821f019214d44f9432583e607bc5b58149180204f401d83e303ea0f9c07f83251532294412b821f01922b0429ac0b117750c961f183dd05f508168e983e303ea07bc0f883dd07ce0f545ce8981064a24a44e68995147e2e1c07f8ad114a208145c94325970e00144c0832502222e2c0f881f50c7e24645cd81f303de04f417e853505ce1fac40c91d3173a0404200463f800a07cc0f78981064a04445c5813d000607d40568035170a2d6c06580c900ca087c5cb8625097a2e8229ac00503e607bc4c0832502222e2c09e813f23a62e7400181f503e20d3c54d818b1232475c5c7899502ce278c50d821f170e036c5cb8a190c4a14345d08535174d0c964c091d3173a0f8c0fa81f107ba0f9c1ea8b87064a2a6c48c91db132a2d6c00991e100010c965c3898123a62e740fa81f1064a2464409810117362a8431f87ea864b2e1c4c091d3173a0f8c1ee83e707aa220c4ca91dd172e0c948ec91db05fa2d6c10e80130f8e47865ef8b92a3bb26044ca8b8723a62e741f181f507ba0f9c1ea81f323ba2d6c572806517262b448eb821f23b147765c3898123b6204c65f8aa117352f7e83a87bd0802040c0ff4aa181fe0b824cac1f503e608a401d806516b526068e98b9d000a07d40f781f103e6242c4b28973064a204c4418b9b132a262410f806513022d6c01b8a9b15420c6c5c58b270a3e10b45d08527174e1a14280850717be205c2004aa183e607c44b281ef12e62a6c409899517362a842b5800507c60f545d68321027e147c84a8ba70a6a18845d04a9b800a000c0f781f1069e05840c58b8e90270c9400281ef03e60bf409e8b8b15362cb44094a9b83de07cc08e811712e5204e00281f303de0bf409e8b8b15360c948e98b9d23ba08ec1028b5b170e052402389910eda041440951dd800a07cc0f782fd027a2e2c8e98b9d07c60f741f383d517262e1c5688973154204844d280db134604148374ad1820203fc0ad4a9b83de07cc51f811313010c961928b869107000c0fa81ef23b90c960fa81f3110601945ad8b9707c60f54568893b1536) (ReplayFast.packedGroup 6 0xfdc03987a90a1e2fb429384f28a6b00ec160853502a10c260f883090c7a28ca367c6a70e4518f60f8860f07ba1c6c45f91068943181c1ea8207169d0c260f781f113ae0e640fa892123ba1c0c1b9830914620cdc2ab863d0dfa128415d82c513ea197c51744a18e061bf419b873f03e207d449081ef13ae07944d78803106a21c43ed91e5217e28bc32e865f144a27d42e980b30942189414c463d83e207bc0f6860707aa18f439c86cf09ed1c864d788810da11b3e0f781f113ae17543929117114118f639f81f103ea24840f681ef03ca1a9436788751102438c4d782bb058a27d4517865f0e4213da184c70323ba0c2437e863c94d31a5c513463d83da33740f881f5124207bc5348a2f0c7618f452389e915f62e0401e803b143618b44f24afb83ea186430781f315f618b4224908f00b92bee0fa83dd07ce07cc032805f04a22bea534c1f103ea24840f986290c4e2794505c06500762e02184c7030c0e0f5418487390aeb19fc37f430983de07c44eb91dd03da07cc35e86bb1406050c0898729184507b630383d50db607b439c86d303da183c1ee86db0e3607bc0f883090aea059c0b286e113b915d636d860707aa1ce435281f503e2284c2ba8a6902c6245c26984c71422197450545758aea258a8d2c1f503de249c1628a70942707bc0f88a7302c6284a0b9c1ef03e205ca534c1f503de249c26984c714e21974534496383de07c40f9896302c625c22bac5750ade07948d249ef809606640a6487d83ea07940f881f3141e28cc518892112d628bc1a983570e7e0cdc2ab82c5135e220436743098db6181c1ea81ed0e721a9430783dd0e3607bc0f891db06b20d4c1ab91e30612173e518816115150c268ee86a503ea07940f88741066e155c367887510fa22048aa886b135e479c8d291e902c2174c2e781b91242289451583090576198c36189eea3d307d40f7892d23820aec544865f1491479e0fa81ef23ca058449691c1098e2a2432e8a80a3cb07d40f889212382131c517865d1449478e30783dd0db61c6c0f781f123c222fc10351e182c216bc54651dd83de07c40f9897902c225aa8d2c741066e155c8d286cea3b707d40f781e503e207cc53789451622283c4cf8b0f0e7e16bc19b85570d9e21f443f886b23822c3432e8b090ba6131c42a41ed8c1e0f7436d871b03ea07bc0f281f103e613dc39e91d322fa29bc4a28b11141e267c2ea85af23b20b1416082bb161a2a7c0b886290c5619845878aff1612155c01e84d1016621340f68763033203828ecc1f1141e183c1ee86db0e362c442d7837f03de29bc2ea83a503e6267c0fa89450e7a07948ec89af114e1c9c8ed8b0d0d4e2c3c3138aff09a2155440651db83ca26bc43881f5238225128ecc1ef14de17540f9899f03ea251439e81e506660cdc54f8b0f0c522c34269862d08ea2bfc437855510a9475e07287630e992cfe089832b167e072a8e9c1ef03e21b8c36f81c4a2fb07bc0f886dd02e705cc53a513183ea07c41ee83e7052601ac00c80a0a24730d45c78471187942ee2408019233a118c8d78437081d310e123822500c618d419e856897c7041420142c985920a4a5efc42b216a10c428f91b28f6716dc3d94b3388d62ccc56c4b7d88822af25adc5d70a7d2d3e8838738827704ec560c5e303bd2a8604e8ca28a370b4c07a45198a32146c1f44a9b88fe118a54cc2af04cd29461c482fa947f1a0c38044098cfe1c3c37f41318812157c09883d102b128e62d9849294330fd489749ff905611723a2c0050006448a084c745021127e620089f3902e42644ca49e38bd21ce2232c3f308c926ae155829f07c926a634d83450d4105de0028177014d269e17789a58402268e17289a184d226761a7826491130e9c1078b550419183626a86870c1a1a1c62188890a05265628684f088230fbc2084989802241924c1c4f121761b9a4c0c7470bb2118a3ffc365224244520e4c39906b61ffc0e44973855e45a24b2c4390c65254600280a0929f0d3c84e494d84d607f24a5c1f503e2005c050478387c607bc1ea81f3027a1e0c09f4949869e0b924a3c2a90cd124fe3118c04926f188460849298a522a8a48cc5292129242e28f813e9107188c634484b8c4a188463c48458a4a149c60f48138a1a2b1a3e7c1ef03e603dc3e3c31b02791ede0fa81ef01951ed63128c708bef17dc65b47af83ea07bc15784b7019d1eb60fa81ef0f5312c406546ef979a16345dc46a98862017a31fc62318e117de2c68c328bdb32dc21a854f845e45121e1c3e307ba0f9c1ea8ba90b1a2e3a192cc33086a2da2170ca3905c908d621a804684630abc064420585de0b920e3cb65045e30020d1c1ef03e603e42a7419f9856052e3128c32823f1b4c34e40db98e2189465b40a598661884620404783ea07bc0f881f3000a474c1028017008e24644858929014a040407f8947126e1a5c34c894d129e0cdc2ab837f0b5e047c06d894b02c6068c88b87ac823f07d40f7892903e6242c0f88919027e252408a8c01181a2b441148634814b07d40f78047125207cc48581f112320814008801723a6001400183e307ba0f9c1ea8b61169e2fac5f180a5033e036c0a5894717b216a42a8813d046a0f0c08f81c717ba17540c582e112a1047e0fa81ef125207cc48581f1123207941ea8161127e0b844a885d50396))))) (q (q (q (ReplayFast.packedGroup 6 0x172427b85c713a2198c4e3839703e6257c45c85c513aa18f44ed833703ea244c0cd89d9036f134c16281e5217d066e09980e702ca059c0f781f1033617242e384f70cba27420cdc13301ce059c0b281b7033607bc0f888b9035a27741b985a30e7e07b40f28cc4836f07bc0f981f112be15542ab89cd0c4e276a0cdc0e703de04cc0b3816503e222e40d689dd06e61cfc0fa891303e6257c0f681e50bde131c26889d1139a1974330862709ee271c4ed839b05760cdc872414d8f3e1e1c3d440e7833607bc099896301ce284c2ab833703e2272c2d288c503da06b40b9837f037d039e0a681ef0336231409981f1073e039c0dd85c50b9229b431e84f6829b07bc0cd88c503e21cf40a640e783de066c09989630aa215545358a6509f2189c8d281ef14e20e7c0fa89270c5a28f401d80e7009e06da27cc1ef03ea249c0f889cb0c32183c03d807f0e9e299a1cfc1ef03ea249c139c4d309a229c43138a64837704cc0f781f10336272c2d281f5124e258c0f28855101217f444c90c121d21e1c3cf81bb14e218a43138a3d14ca0b0419987da837704cc0f781f10336272c2d281f5124e258c0f682c503de07d449381f1139613e453a86930d2a29ac527832f06ee1f6c139419b83ea07c40998163122e0e7c50884d3058a07bc0dd84f70336172c0f684758e4a2c4c451439f83de07c40dd84f7033607d40998163122e22ec2e5896303da07cc0d687250dfa22848768309142618a43138a0b13c10c2619b85570da106ee0fa81f10266058c48b88bb03da07bc0dd8a110cbe19744f880cf0162441c5eb41bb83e204cc0b188bb12c607b430381ef07aa07cc0dd8a130a2618f44fe81430226308c3948b4e837707d40f88163122e134c16287430b96258c0f28557037607c445d85a30b3e28542b88a0c837721540dbc86f08e9066e0fa81f10266058c48b88bb12c607b40f783c1074a06ec0db83a3073e13dc4f889fd0cbe144c5088a1309a6151c01a803b0eae27843e5821f043a31f439485d0826707bc0f8813314de066c5868309074a0e8c27b865f15850c260f88133141e07bc53788e703362c340d6918f06fe16bc0f9899f06122c3c2ab83370bf207d44a281ed03ca16a427b85d50e4a22944538855135e131c15d8b090cc22b0a2d4c1f5128a07bc53781e50cbe19745618b090576174c263880c8a43175429041bf90ee1b420d6c3dd0c1e1c7a0cdc1f30266267c1848b0f0bf2239c0f88a0f03ea25140f78a6f03ca0f7430781ad0e3e463a0a6c4a109ed012e0df84d3058a20341e6819b033a013c845804b036a05320dfc2c5037d06b61628557066e0dfc0d681bf837e06f40dc83cd009e422c4f741ad86fe16bc26982c50aae0cdc40685fd037606dc3c3804b033206b2184c5f90266239c0f9899f03e207d44a281ef14de07b43cd830906660cac1978a9f15b62b3c3148513161a13dc26985d503e6267c0f88a0f03de29bc0f286970d2a2c2c8c785a90aa233122fcc13311ce07b48838b58861304cc41a879b061207cc4cf81f1141e07d44a281ef14de07b40f283cd21f6422c89e8781153e00ec2b985f916151e0609988350f360c243c0483591ce07bc53781f1074a0e7c27b851315b51e6e0f88133141e07bc537837706fe2b3c34a918e8f0307cc4cf81f1141e07d44a281e5079a1c243168afe8e13422c02785550fb517e6349918f0b5e1c22184c1f5128a0b041628a9f0c522c32099c1ed03ea07bc0f291dd061205841b8892d026617e42f985510aaa155c5428a7915160e5435d875f135e0b041628a410c562a223afc1ef066618b452046bb83de226c34988348c7b181c1ea86bb169d0e560f788cd03e20e541cd8a5d034b144c27b413383de0c240b081f5125a23341b891dd03da07940f881a5148200ec16083330ebe13dc43a8a890e86134c29a839514ba144c545813301ce445c3c0413386660b0401d81ef03e20f741f3807b00fa06644ab815105261e6c0fb87d1026514d619982c100760f3429a804f0c7921d60fa81ef125a079432e865f1502033c52484c70ce60e5c5a691d68ebf477419981f503de058449682c100760dc40f2873d073614d44d783cd0332229c02780e70bde1c920d2c1ef061205848ee81ed034a0cdc1978a8b14aa18a4544850f83de05840fa892d06e21a548f08a8d0e12143c44b45138c0e0f5435e8b4e834b0c240b081ef03e206941cb83950736292452e84f7043e144c2e8c3e307aa0c7a289c1ef119a1afc30f450f90d647020d2c30902c2143c0fa81ef125a07b40f281f107ba183c0d282bb058a2924544862b0cc2197c53c8a8109ee445426885d10e361c948f08a28834b0c240b081ef034a29548ee81f5125a079428783710fe605d41e6804f0fb61d7c4d78847113621d434c8a850b5209ca0d2c1e50612058428783710fe605d48ee80ff034a0542139c10102a209cc2898035183921d6184837102c207b40f791e1106b1c2454647db807a13443d4c1510c7b0664073450f83de1d0c3a08a890c522a2a0d2c1ef0612058446683dd0c1e069439f871f1519069618481ef02c247740fa892d006a1d6c40d8841007a29e407f88cd06e207b40f281f1135e1fcc1e6884702ea1d7c0a68273148e069454283fd080a441c65741a584e607d40f786190c1e16a413781a500f62a4c24b84931766) (ReplayFast.packedGroup 6 0x16944b181e50d261a545358a4f0aa2040419780dc8a2306dc4518963016a102431c81f503de07940f888bb122e272c43a85cb09ee1cf438286930d2a28344fb859f0aa20cbc08180dd97f215f42bd8bef0a2206b442390e9170e1e7c40480dd02a11c160f781f113960e942e5817322fa168c4478704914702d420481b70c7207bc0f8816502ce22e443a84f70dc617241cd88a313ba0dcc383888f95c6223a451c1ef03e607c44af86930d2a274c4e4810317f10bce0f781f1036e02d420488bf10ea13dc4eb839923ba07941a991d306b21a4c34a8a2713f60cbc08190fb21ba0bca43bc1ef03e228bc0b08a8890eb181c1ea81ec8b9f06dc2e78b0e838b06dc0f781f10389214614082608b9f07bc0f885ce8fb706dc0f781f115b629640b189fc8f5307bc0f98005027d1e6e03684628e9f19dc31741b7816a10240db46ff8cc61bf2375c6770c3e17e437586528dc31ca451f41b783de07c40c781b70dc230aa0dbc0b50c0e0f540db8739055217e2370c1b703de07c40c78623188106de0f781f1031e311437f82a918561d3c0db8c35136a052e257814a836f06dc1f183dd07ce0f54370474f8e9e1e061f882068e9f07bc0f8818f120230d437f82a918560abc5dc802918661c9624d90ae8e3f07d40f78a8112b202c456446ff84ce002c10346e18aee30ec36ec6850c3d189e39c85f98cee199a2d4c2c509a642f419244a18cee02d21aac4b721910c961628670836f0f8c1ee83e707aa0fcc1fa81b684db0b1426988508393155c5a441ad80da1214231419f85f60bbc4fb419b827a2ff20b8c3f30c3d039e0fa81f304a20172023cc2f0c2a1864192844f008d02d60b881ad03de07c40c780e7033606ec0fa83dd0c1e09a40548b8f033e01f450f8a09016a1b6c370871b144102d605a81ad03de07c40c780e7033606ec0fa826901522e3c0cf807d143e172c5048c3d04da31140e49115016609843318a1c833f07bc0f8818f01ce06b40fa819b037625044a9819f03ea0f7430786db0dc21c6c4aa419f83de07c40c780e7033606ec0d681f5115612820b8c17103de07c40c780e7187a066c61a81bb016a07d41aa8c2713822e3c0cf8c450dfe1c0c324885f0eea20a422c8087093207d40f780b3177201c4065419f83de07c40c780e7035a066c0dd8c3507c60f741f383d5033e0fd44778577187512868838c4486ab07dc0d6817103de07c40c780e7033606ec1aa86ff188a12846179131155e2ac43708aaa8943039c0f781f1031e05c41aa86ff188a06b461e819b186a06ec25085a90c9244ac36e86df160116a60f781f1031e039c61e819b186a06ec0b883550942191c33686ff0c0e0f5439c85a90f8620641ff84310ba31b4c31745a983fa08a427c45758552088a27cc6d30c61128642f886110321f1483e82010a0e11d617486a086ab06b40f781f1031e039c61e819b037607d41ee860f03e61c0c38d864910be218440c87c5146a30bc1ff81fd040210c4114806516d22f7401f8be3123506b6307819b0c3212341f7819f8c3e05c633e867f0c0e0f5439c80e703de07c40c78c450c1e0f7438d8c41033630d41f183e70d0230ec2bb819f03de07c40c780e7033606ec30c860f02e21b7c59081ad092505c60f781f1031e039c0fa89450c46476461582bb055205c20cfc0e703de07c40c78c2d1882066c0dd83e30c32183c1ea8b23092601ac13382a918560c7c1818af68337467c4da81ef03e2063c07384af0552067a05ac19b016a26d4331919e816b07bc0f8818f01ce02d40ddcc35187a07d40f88467224611ac05489c1226230ba05ac1ef03e2063c07380b503361ca462081bb035b01ac13382a9035906ee30781ef0c32124c46384a0835b188c615419ba22a02d2099c1330dc21b7c5474133a34629ba05ac1ef03e2063c0738c45016a181c1ea847503de07c40c780e7188a02d430383d50ae902d60f781f1031e039c622860f07ba1c6c05a8133151a29d43718371152e066c0d68355185906de61d8577186906b60f781f5036e24ba0cdc1f303de25f4468832b066e29842898a94816b039c0f781f1031e07d41ee860f016a1c6c622819b09f22a3453a892f0dc62a5c32f865d035a06ec52544f983de02d407381f1031e311430383d509f215d653788c50dba07b453b44f98c0e07bc1ea84758dc21b7c4668a8f03db081c39c419b94e22a243708a90816b445405a813301ce07bc0f8818f03e6066c0d6897b119e07b454841ad83de197446481ad150502d609980e703de07c40c7819b222a12640fa81ef08ea197c0678bb909f224bc05a8a4a89f307d40f784f9016a22a40d644f99182441a0ddc0cf037511d60f78a91119e07cc4bd81ed8cea295c07f8bdc837f019c3db419b8e0615d2099c1f103de039c0c78133033627720ddc0b51771066e0f881ef117207cc4af86750ae227244e9810317b904ce0f781f113ae272c0c780e70e061b842ba8c4481cf07d40f781f103da04cc073816702ca244c0cd89d9058a134c0dd81bf09ee0e6c23a41bf837607c409980e702ce07d40f781651226066c4ec84d30e8622e40f281bf238221bc42a839f8b46167c4ee857113a506fe0f881ef117207cc4af854d0aae275431e89da837707c409980e702ca059c0f788b903760dcc1b689dd0cea27220ddc0e70266059c0b281ef03e2)) (q (ReplayFast.packedGroup 6 0xcdc390413383e2012c50781f312d607d44908133006600ec01a89e50eae1f0c0ce836f06da27a40fe89fb13be080c0c28bba833b07cc0f8804b12d607d449081330076279401e8a1b0c5a173c19b8741141e07bc4eb839903ca05463f990ed03e607c4025896b13ca286c31683090b9d04ce071813303e2012c50781ef13ae0e640fa8921016a0794072804f02a206742e781610d2a10244fd8b5906da0f320cec1f103ea012c490813303de275c0f9896b07c60f542a3810f02260c84501415183e207d40258921026603943be90e3009e283c0f789d7073207cc4b581b70d4a05442e78547022604540dc8a0314561c8c36184f682a3038c0f8804b141e07bc4eb839903ca05840ce83cd06da05420cec1f1009622fc0db81ef0e7a2d6457e84f682c307cc0f8804b12d60cbc0a8c69513f5038e09981f1009606dc0f781f5124207140a885ab0b4e291c513816101c61bf40ce826f03920392137c1f303e225ac0fa8921007a00d450d8c1d03db101465741c982c207c40258a0f038a0dcc05a86390efe44f4383419d809607c40f789d703ea24840598a25016227d40db80e309ee05840998a0f016a18e4330852122c621da071c1f103de012c4eb81f51242038c512819d0162198c4fa419d809607c40718a25038a05442d38a2703de06dc2d58a470bd6283c1b9873f0266275c1cc81f312d607d449088bf03ca2cfc50185130b9e0cdc3a683cd0ec61ee407281cb006600f408a8a1b1456109c4f640e383e2012c0e281510b4e289c0f781b70b56291c2f58a0f06e61cfc09989d7073207cc4b581f5124222fc0f280b3167e280c28985cf066e1d343b1883301ca038c019803d00f6286c4e189ed08a2105424f4161838a07bc0f8804b141e22fc0db860707aa1b6c36f81ed09ed05460f8804b141e07141b9873f026607bc4eb839903e625ac0fa8921117e06dc0f281510dbe13dc06c8a250166174c59f81c91406144c2e740d98db6181c1ea81ef03e206dc0e2804b141e1b7c27b87390d4a22fc06c887d0d6e187a0a8c1f10096283c1b9873f026607bc4eb839903e625ac45f81b7016a18e40f2870b1132226c4d7832b066e0cbc50185cf13f6144c27b85d510aa1544534413383e2012c50781ef13ae0e640f9896b03ea24840db80b50c7207942fd85f5099a134c2638a4710ee2894327864b038a27ac06c870b113626bc199833713ca037e31485ce81b306dc0f781f10dbe197427b404b836e02d431c81f503de012c8ee8161125a04cc0ce80d9077e0d5c1cb83950b9e155c13781c523c20fac44a8897113605d43b1827502a205340a78199098e196406f4275836e012c0b081ef03ea24b48ee8133033a03641df80b50c720d5c13791e1038a0fac44c870914f2225c435803b148218ac511887684df06dc02591dd02c204cc0ce80d9072a173c2ab81ef03e20e6c27b8397149207d44968371016a18e40f2865f10ee134c13789570ca229f403f85ad04ea21bc027883110aa038c23b849d0cc62a0213ac1f503de288c496426f89a601f413890eb10ce19c20cec1f503de06dc0258161125a02d40f887430e7e21dc546864b0c9a29f4054807f169504ce0fa81ef036e012c0b0892d05760b1452488770cbe07d40f781b70096058449682c510ee02d40f882bd12ae193c53e807f0c9a071437e813312862eba06cc1ef036e012c0b088cd06e247740f281f101b217cc2a685510aae15545438a850b9e29e431e875f09ee26bc35d869323a503660f781b70096058446691dd03e203641958337065e29742e78a550a2613dc34a91d30942143c43b40d983ea07bc0db804b02c224b41b891dd016a18e40f281f10e9a26bc87d83cd0fae20bc435889b21821c2406c8535033a09bc40691e10b5a291c32585a910ed09be0db804b02c207bc0fa892d06e202d431c85eb0ce221dc13781c50e1604cc32e865f0ce62a02137c1f503de06dc0258161125a0dc48ee80b50c7207c4326864b12ae29f403e827504de2b4423c419d83ca012c1b890fb01b21d34435876303ea07bc0db8161125a02d431c81f101c601f403f8957148e193c192887681b307d40f781b7009605844968371016a18e40f884cd09a6291c43b864f12ae01f43bd404b836e02d41f181f503de07940f883d503e6239c537899f128a223c06c83c90b9e1d042ab840910ea13dc1d285d500962c340ce8b090cc22b0c10382bb01621d3459f87dd0fb60a64108831e833b07940db81ef14de07d44a281f3133e0f242e787410aae036444781f1016a239c204887509ee0e940258b0d0baa18e426380b3033a0af4556864d038a16bc42a88990e1906763a6880d0ec6067407143c9836e20d406c888f03ea25140f9899f03de29bc47380b50c7207940f8840910ea13dc39e84a1161a0b1402589af0be6154444d8b0b0e1a1a4c58840d9911e07d44a281f3133e07bc53788e7036e02d431c81e503e20f241958337065e1f6c2e78acf0a2613dc2ea86950d2e071458585af0aa2040438680d9113201f403f8855155a291c269864f1619223e1bb837f16222b3c4738674908f1c34266916e8f3f07c40fa8921141e06dc05a82bd058a27a432688768d1b07cc0f8896b0d1a1a3c51389fb02062fa2382c64b22f903760f781f1036e02d420488a30a22058c462887509ee172439e81f5124e) (q (ReplayFast.packedGroup 6 0xee44f1419d877246da0bacae5231505ce03a87ba82c70d2c2b441618b7e1cea02dc56700b505462de8552829b170c2654133868e0562072c07908c5038e1c880dd8b761c6a06cc6770c6102d626b840e809716742ff859a80770c6c113403583de07c405a8639036e012c01a816502ce037427b80d9007617ac2f785c713a2038c4ee83730e16225c43581f103ea07bc489865d064a2762071c1ef03e206dc06e84f7009600d40b3816511722bf443a40d983de07c40b2816711721b6c43a403b83de07c40db80dd09ee0364025803502ca07cc0b3895f0aae07d44898741016a18e40f280e3077a0e5c4e380e500762774385889910aa134c32f89d8807702d406c8741036e012c01a816502ce07bc0f981f112be155c07183bd01ca05343ec83c103ea244c31c81e5007621344358151139e0584099895682c302041384151807618e40f781f102a103960f781f111720e7a071c1ef03e206dc06c804b006a05940f9816712be155c0fa89130e8202d431c80e310e203944ab836f057a05342fa85a30b4227744e781518c9619c44ec414d913618e40f781e503e217f4385803b13b903960f881f503de244c0f280e50bfa133426989cf0c9e2762072c1ef03e20532071c0d9036e012c01a816503de07cc0f8816712be0cdc0fa89130e8202d40f280e512ae038c0a6c5a30b42277432889ce81c706dc0f881ef009600d40b381e501b21d040b281f5122607cc4af833701ca255c2ab80b50c72038c4ee81338c9a09b44ec40e586de0af44d740e381b206dc025803502ca07bc0f981f102ce257c19b855703ea244c3a080b50c7207941b9870b135e226416282bd10aa27644ab84cd0c9e273a06ec0d9036e012c01a816503de07cc0f8816712be0cdc2ab81f512261d0405a863903ca1b8c2e4839b01ba27742d183730e16226444d8855135e133426982bd139e2764327895681bb00d41cd804b0b921b8c06c81b702ca07bc0f981f102ce257c19b81f512261d0405a81e501ba16844e7864b0ca227644ab82c506de439206ec0b5036e012c01a816502ce00ec1cd85c90dc603640f781f303e2257c2ab874103ca1f8487186ce807707c40fa81ef1226133426989cf0c96276201ac0d90e82012c0db80b50c7207d40f781e503e2258c2ab8337081200d40b185a5124e231443a84f70b9200ec01e84d10266037442a83c5057a226438689570c9a05ca01dc04b03de07c40db80b5081200d40b188c510ea13dc2e481f5124e169406c89630aae1d040f2803b099a215443f81508077012c0db803502c607bc0f880b50812231443a84f70b9207d449385a501b2258c19b85570e8218e4533803b01ba193c4ab837b00fa2d4c07f8a4f00a2187c3488a6a81bb07bc0fa892703ca29c48d284d301c500ee0f78a6503ea249c2ab87410076037451e4035816a10240db804b12c607d40f8891701ca00f401a8a07029a16842cf856f141230740f68a0c829b012c0db81ef03e2272c0fa891712c602d420488bb10ea13dc1d285cb01b20cdc2ab874103ca05340b0887f110221544d784cd09a62824508864f0c9627aa0b0c55702a31a9c8dc414d83e207d448b81b70096258c072803d140e00ec4f082c50c562842072c1ef03e206dc05a8409117621d427b804b1396172c0fa891701b2258c19b85570e8218e40f2815102c2284407283c5057a279c327864d1412211c0b940e583e207944b181f5122e07bc4e585cb02c228441d280e5099a05343828a0882c30b1426980e482a307bc0f889cb036e02d420488bb10ea13dc1d2804b03ea245c4b180d90e8207942d185a10b3e15b42b7815102e628245068ccd1422194434c847f058a279c4fb8caf06ea100c0ce881b02221d6a0a8c1f10b4616840b9864b141103960a885fd0f0e03920a6c1f503e2245c31c81e50bea1334504864f0c9627ac0b989af11361c2a06ec1ef03ea249c0f2862b01b904ce01e84d101c705342fe40dd84da29c206cc04b036e02d431c81f503de07940f881f301b2058c2d28165124e25c44628a7301ba18b43148a6504e629c48d285550e86288c437870910aa0cac2e481a50fb5037602581b701b2058c0f7816514e623140f9897103ea249c2d280b50c7207c451e803b081221d406e84f702e645f41bf870d112a05d42b98a6b0d2e293c07f8bf881b3012c0db851101b1037e29d842c81b307bc0f88a1302ce276a025c1b703ea07c40258a0f1242038c16082c513ca21dc06f804b01c606dc0f88a0f03ea2484162887702660b044f282bb13ea0f1c0f789d703e625ac1ea855701b2053c08781131002280a06cc04b01c61e7c0e281f103ea248415e89e9016a06dc50782c510ee193c50f85ab099a0f141e581ef13ae18e40f2879702ea44f4405870b0ba603645124151836a06f45e8814e826707c40fa8921058227940f9896b007a18ac50d40e383e2012c50788bf036e038c09983510d1a187a099c1ef03e206dc02580e30266275c0fa8921016227d40598a250cc613dc39e81b5141e0e640f9896b03ca05440ce85cf02c21fcc0ba814f0aa21a4c513419d8aae0cdc3bc415183e2012c0f789d703ea2484507839903e625ac0f2803b007a279450d862d0b9e1d0419b8150826707c40258a0f036e07bc4eb839903e625ac45f81e502661b6c1a9887509ee1cf417985cf0aae) (ReplayFast.packedGroup 6 0x11ac4f34a0b81d20282504c0271839281e63586de940712f45ef474b930e12f415a89330d561d2c02c842a93fb05bc090c12105cd27ee3d1816e93ef0a5406049f583720abc25e817f1245279e29a8abd104210c4618411b9546100c40d878f0fda046a435c4e9021e279a1b8c1b706e112c625881b719ad125e00484af06e61184307861903e207d44e084968533335c435829893e31d6c36fc84110361b7a4f7c50d0dc527ae00484d093d3100c1a884f093cf057c07e49e58012261c15a8933097a04ec06849e3801212f40dc8987055e03441d58ac090671d5c3a887eb106603023bec009096e1df20c3c1871245278628f912493bf07f44d082e68a5f10fc297842c93bb09ac5494371a35e12c41b849db837a063a4ecc57920f127562389069228e116a4e9c49b13a31f5c4ff49cd9e2e03dc7ae49cb8756077a4e4cf1301ee3d62463c8c701f603e477349c79d7a03e473f49bda02603ec7ae49af935e03ec07c8ee4935f3d0c07b8efa933f0d9413349939dea03dc79e498f9df203dc7a0498181f603dc791497d9cfa03e4758497b89361172440c8811cf925c6429841d08b925ae7b480f91dd1258e75880fb1d1925667db80f91df107ae0f580fb01f23bb20f5cf7901ee3cc20f4c1e903d6041a139c2732266053a4abced901f23a0a4aaced901f63a4a20fc41f10a5254e73d80f91d45251607d8ea2928314341a948c582be03ec462492f9d2603dc741492788e61c36386908c92371dd43e14177801209fc0bb9194882f206c415846b08b2105c1ff4917869e06e2468c2470d55233e07b8f5091932dcc04448c79e3203dc7af48c59d0a03dc74a48c18bce077a45dc26b20d522e63c6908c915711cc63948a58a1a1334451c8990eb5226e3c487e29133108c20d91b2912f0e3c132489588e63072447d08705c9220607b8e8c8a1f0bf444e44d18a1a13dc287881b09a2265243fc50d09ee133243ec50d105e133243bc50d099921d685680bc90e305bc3d287ea90df10d469745238eae148a435c29509321962433c8010f8521963128f9090ab1644864484d85de07fa423c031004a353232ec7030cb9210e177906a906b0bbc40085678f861fac2b34833877a0b9a417c2ef0efd203601580311c79120e002800909061e6c2db80a689ef1f1427b478780121e1a405c4b703720abc86486f50cd5201e1778522900300ac3ab47f38fd61f0c4d3477d8efa43223f0c527005e44923edc4e901f91f66074809e8faf00ac3ad47bf907a26523ddce7f01ee3a3a3dcc50d18e51eb673d80f71d151e7e12a80628f330c441134797828e042a3c3c26d054e2e0c499477f8f8a1fb42b3477d83720abc0c380d08beb00942fa477b80be0174218822922891de638e81c48ec700943afc52722491d3618d82248acf00244d24179800a00240bc80a301420e3c2b347438a1a0bbc3f741818012117c0c080ca82f30014004879b02f202823a0c7ed11190efe2bc846b077e2b6239ec02f0a4e127a39dc4350a1a148629084008e4715e419547218a4e2aea099c13300c11c368cd840282af055c02e470b855e098a1cac39507c9159e886809d0b6e1e6a0abc15702b2159c03047098ab21472383c5ff0c1214fa382c09f0146170488646fd87ca440c30a853e8dc7206441f86dfa1aa1002367c02d20fd1b0e2358aa68d77432423085d70b66165a35bc09f160e029a353c0050882018a34ac1f103ea027a349c02f0ead1a4623085d90b2d1a3612083e48ce315e4868465d84021924325c84f0f7d18f613491a08c531894734460d937a029a2fec6251c6117ee65f82e48beb10d460e45f3862e173a2f7c0090aa517ae1db86c68b9f0a9411345cb874e0f922e4c2470449046e171811b0215171e1f283110b5b090c11245a9959a293408a898e8b4f1694529811313251696090811b12dd168e1da81e28b3f01ac1ca459d83fe166e43287c085230aa4612428b85220a2c1f2457397a618845e1456f8e3a1b1a2b6c269069e46822b4c7c50fda144a2a9c2a902f915462bc8abd09e210c48d8454d84d22fea2a3c7290d8d14d62bc845a8a471f0c3f585138a2607fa290c817213246a2289c22922820b8a288c2a90075143e41b88410f7a13de3f689a689a7091c03144d186a2100a266c841103613bc20c840089970aa45db44c78b6216e423144a188d6115224fc75b1082214a24ec57908b911e63108e46880b162c407860d21910fae03581e5072a45e40e443cd8862037a1cdc39b05c50f2e220842c879311ac0168aa6878f15e484043c58aee0f0683e846b077f441440a43bd869e0e7e14a826687370bf436443998a3e0722161c49905850e5e1348aa8872b0a0c5ab437f8b2e00d21bdc3590af642721bac75b10820a321a8c56b06a10dce257846106e3334c8644357895e2f7a1a9c02f0a4e2e221a8c46708c50cde23390ee866709e41508262865720f4278432580d2148a184c06d21750bce1f78cde858b0ea464342c187de336a0bec17d044d02d626a80b4857b11fc4c04177801205da15dc2a5044503be28d80ee85332e641134239853a08e213ac011100d09ce2ab91b884e300ac8da426f8bae1e62136c07115c1060e0f7818283db01c456241e58d06431a0e4c68310850716154866a82770ec409d41bd871e2a820dcc071153106de03987ac834b)))) (q (q (ReplayFast.packedGroup 6 0x2ccc53b888096671d2c1cf87ad13ce2c4655d8b10962700245894b11961a00247578f090a1a03dc7a788c91b7e31b48a648c9800a2322586cb11161a2c8655d8b2096472f742a94b21801a04dc30f842f0cfa3adc6fa8eb50aee009c294912496232aec5884b1397de154a588ceaf161b2c2c55d8a2d097a281c72047ad8e962c345888ea113ce1eb2588c74b0a1a28341cf800918a6154c7c74b0d961a0e7c31c800500120fdc74d855305520f9c307861907ba07c40fa8263091a02841494b0f8cfa3e52586c74b0a1a283451684bd140e38ca584cf0101ee3d224f9cad90aee27ca4a9c67d15ed229e1ac82e6873f254c35d839e84b700245fb837283971c9c0e5825b114d28b62868bde924f3c7407b8f629193249c51688c895a715ac07246bb8c720fdc24b43cd895e0dcc85a861f0d76181c30a9190873f1d2c1cf83cd161224bc2358ad301ee188c74b86b3097a2c1c6f84ad3873e0f343a58953161224bc235816315a63422584cb09161711ac53b4b098a1a29745ef8b0901ee12f45328e22961312f45328e10879b1d2c4f383cd0c4626f476d4af78da61a7a1e6c50d17be0f040af84e914ba03f45328adb16120a3441b862320ea2bdc1e68400961312f47384af7897a39ba1cfc9530e9600b4361839e952f0ba4085421d805a284a095c2e9025608721cfc00d073e2a26311861f0cfa3b6a1cfc623001a0e7c3aec207202d0e7e016800500120c0452e875d0fda0e7a530c623202d29562288a5493e31aec85a495392a6188c75289bd801a081a4acc67d0da61b124a9c95912a61d2c28689bd17be1264599898e937b1d2c0168623166200341038fb892a7254c4acc00906e60cdc0db80291775254e3a5850d07822f7c25e89f11c651d2e55889591512254c3a5800515ed254e4a98ab114c1254e5448ab1000a26f45448959156200144a98a9715ef25f45f88aac952f00140878a4d02c62a5a4a9ca8912b22ac44a98f91149a34fc54cd1cb0882091c11186610c65058e128844102c61a9a54ac57d08b527961ac907292b32ac4004874b151225645308a29095e0dcc11e90b5183204e4112495995621d2c5448959000a26bc55d8af701ee3c2a4deca951f6d2566558815f01fa0014544800d12b22a5423589bd1576441c7fb83590afa116c84288270f461fa40b6810505c925660af8ab115121d2c4ac8f9115161b0c4f281391c6a089400f82471a7d2a265588a89001212bc1b983372396008c5bc4a898e962ac454481eb08d62c1c53a84bd23962b4c54c4b0780522a9a544ca891562057c07e8623026e2c1c0148b00960f00243618cc320a2453406f8de708622252544c74b156226bc4ac8a8915fb188c7df49bd991a2ab47e6474b95621d2c4de800906e60cdc0db802717990cde00484af08560cdc23049bd800a26f454a846b15762a9c01380211c862b046a649bd821e03f40af802d15fa1b0c4de4afd805a0c0457e4b01801a2bfe1038e7495fb001400487570f961fac1cfc2e705c60d3c174820d04520e7c10e4afb8da6083c071c69f01c61a7257bcc39155a3d42571c69f0d3a1c4428e4a9796f22ab46a64a9599862ab47f5474b821e2ac45308fb708d62a9c54a8a9700421d2c69f4adb801a441a0b1c1630c692b4e0118aa695a3188c76d44bb801a12ea567c3d519752b3680b8ac98c463f2a561ca8b09fa187a560c4bd23952aee11e8574956300348974aaf801a1b72556d0b7047a08348cc820a955705bc08e82e694ab00245f08a5480b703f476f89e50d6600ec02d84b922b92a860108c5e953f453413f8694953334bc07b8d2294eb389407b8e1293eb12f415a866893c70be410747e59ea23fac07b89f508d63c2c89c8e42864f0c9c3f24137826e278a256ca75095a1aca54bcefb005a3e4254acefb004e38d2548ca8920392a3e02d803b14ea1acc2f3915c951b04e444e44bb8c3e13f425d4a8b88d62d9a544c46b151111d638184749513057c5b3853b0a6603f2541ce8101f23b42540c029115529f653e80f701f23dc253eceeb01f63ca21dfcfaf077e3eb21e0c579078129e6134817294ef14341fd4a758d66016c063803a94e714ec4c349f1805227c2538c46701c916b62868bdf09322872187c30f0b590d5e2868356895b12b401d405b863614ec02d80de94df002425790c9085642d424a856b0862147c2338a6b89e642841ff4a6984ce248e1a782e6826f12f41578987026e248a533c27d16ad28a60048a28895b0c6c29d80df095a457402dc22500b6050a532c0290eb529860048c5506e5297628686de94b3309c2a94a5786022c7252ac3731d41294e1809072949f394407d8e1c949b008436149e393ea278a525cc550aa51c36236870c94931f9483b907c948f05240854a4198b6201a51fc46b18b528f623383fe93ef089411182fd13ed28ce135906912360802518c757100d12ee25790b4895312ec25483e8945f11ac89c4a2998e20dca4f7c9ef0fe5048e09182e290e321c41734a2793de201a510c579144128962bc875b144321044158ad2943f43344ca4a1d8af22e444ca4a1b8b22118a152c29d054928568048a038a1a280a509c50d13e1171e13588c8854b0a942e34a078a1a281a1a8c84118e60d444ca48c988e606644648402942300b463943bd877a1962507c00906e1283623583fa93cf) (q (ReplayFast.packedGroup 6 0x41d484c90d887fb14341fb842b216a10c428f855b0a8213bc2ff85d7106e147483a8ae715d6114c1fe41639e9e03dc784412f82c60f2c128812f0d4d2b0e4de8abb00b62b0c5a68eda9587016c5618579157a2b2c5a6c6231d662a3633b8a8c95973ad45658b498046231a580c4411a152b2e2208d14958729c43118880951b0fdc00280090fca0a045464aaf9a2a10bc01088cf1dc52a86002914a952f165401a4a91847a082a547c3d507ba0dac1324a8d8c1e186434a8ba494eb0bbc2b449a58f861fac4d246b78cfa1ada52bc02d14ad294e1408bfa949f00245138c5d0aa5292617782e30fda2972520c05b145a29743ad84bd138d1dae286800502921dac60582290f162a5c106476b8042302c00090990ed613bc8678aa0945f1d5c507c7eb13fb143c17349f788da2a9a4d1d06b0fd6268a4efc0051559271e01680271c89255e0168a5292ab0d642bd802118261d5489287a10fd227f219bca0f066d0e7e1cf8bde866f002419b492f88da0fea19bc33706e6009c5d948cf8aee231e3ad912510562b2a109c2ef14ba1f143f6884d05c6084c3ad48c585de1dfc52e483385de14341bd47e5800a00241408ca88f0f008c39146c1803e354a27ec01f14250dfe1ea860f07ba0dac1bf44bb984600145568f00895b15e47f843c98a1a28b41cfc57709322ffa0f5c0051dfa306c55641398ac6147208dc2291099016e08d84bb00b607ac08d800906e612bc5168c8c823707ac1cf81391f962984557811a873f0034561811b8272046c0f5805b20263f2c5168a5d097a2994727411b8236279c0f58fcd0c462a4209cc1eb001213f444e855302722a2c64441eb801a44bc0f543278a1a13c452a840283d7016c1cf82ef03d60c9c258883314ba00241b98337145200a45e6432783d60f244de839f00b60bbc3bf82c320a2188c7f542c3903620ac19341eb8236057c256811b0586057c07e8a8f001224bc2a98a8b1985046e08d84bb03d5046e558811a83d7046c36081eb0fca1e1a419c7c50fda08042b682e48fcb0cdc0168a288f0f1b0408d84b103d61eec5a78a748d83046c462811b02e22d2436041eb82360d5c02d417b86020c147fa411b823607ac0bd9013145e04dc52746b78da62bdc34e85bb0a39166e2cd884c82f7016c0f5810f01fa0e7c177811b001a00140048787198613f409b8feb06022aa4171826904d61f8c13182651bce1ef415682a102f60d7442686230d6e0f94114905108821b5c31a4787823607ac0878a2f09fa04dc3f286231601046e08d81ea89fb1b043b0411b80b629745168499023612f42868a4918d6393a08dc05b0a1a0e7c17782c30236119c239846b14ba0bbc00280090f1e1f143f6810d04020b8c0cb82690602029c6df41eb89fa1e1c0f547bb919e3c2a0f5c1eb08d604dc3f28b0714e91e1e27e81eb08d60e7c02d8a41118d13f600683c9139a29ac88389268793016c52e839f105e016a161c39f144e016e004805b17d20dcc02d82c317d213a44e380091d760f241b8c5531d510b0e02d800d00120dc40af82c309fa271c758810f07920f3475d44fd86e2016c1618ea913ce2d9c75d42c386e2016c1cf878709fa271c6ff8a2f1d76002401381b50ea61d4400089f70f421ef411481fd04d2098c1328295069e0b0a27ec05b06e2279c75d815f095b003400483cd095a23121b8c05b06e23aa402d87bb005a0cdc02d87bb1d7628bc09b8df686e3016c3dd87871bee009c51783371d75016e006861f0d0213f402d837102be003430f810f00120f3409b86c112aa39b47f58027036a0c044194955879228bc72146c1913a0aa45ac86c10d7e088c333862b085913f6006861f0d02016c1b884fd12aa12c45a68dfe89fb016c1b88a2f026e37fa02dc37100b625f427e8b6712ad016e1b884fd12ae016c35288c5895e24bc85a46c39dbe03e4743405b8976016a27ec00d0c3e0dc41cf86c3151628fc27e87c30fd623144be805b0d4a24be5468b58918b002410d821713bd016e462805a8e97009c0da874b0ea90dc61b88623125e279c006861f162619fc0af84e9095e27c600489f096272c4c757492f86e2188c4974b67896200241b9833700522eca497c00d0c3e19fc5b3892f00122da475784b106e60cdc0138bbc96d3003430f867f06e224bc08786a516b12d9e1b8892f021e1a945358eb716b30024567c553159e2272497c3710d4a22045ac892f00120dcc25783d50c0e1ce40e24b59801229ac5fc855296af03dc74c4371937a0dc44f3825b1db50b0e32c82c302dd0dc64de8a7106e200b45ab83371db52d5e1b889bd08d62c1c09b8e0086e326f45ab8edb14e200241b88b4d1c012d5e75a8a7108d61e1c89c8e0096a700b418089e4969f00a419b4b4d804e0cda535c57714d52d2e2bd835913f7009c0da89fb0ea929ae2358a6b09321154410882720ea42641ff90cf09e529ae21590b50862147c535465d85d219725a4c0f709592cfe25e86ab13ea18ac2154b3398f245346e24a719d2e03dc743474b8f2604a235dcf4701ee3bfa1cfc39f0e960d5c35d4a558ad629c235dc39f14aa1aec1cf4b118da61b1a586cb6d229a33a2585c8ab1b4929de4558da08f5b386c07b8e08873f0e7c3a587ad161a2c4453b8b331616002459f8b2381ee2c8a59fc00917b2154a53bc74b073e1eb4588846b161a) (ReplayFast.packedGroup 6 0x386286899511462102027c833159605e443583590af62b34286899506f620e441d883710820bac17687a1110e41d43f687d7213e1ba417383a106b215ec4c1873f0c421004201830d113210d421985ab0ff21fdc8aa87f50e46013c41887d10fba2284070847704660a6c39386410c7617c4163880290672b2c0bc8833159b003431082071d692b2e312817895872ccc7ca4abb896e0ff2547c57b0fc129be15784b715ba1ba215ac2b50c25293e33e86d30d3505e60bc815f1452293a529c623201d293e1ab800d1d5a292e31182071da928a60048a2894931fa443c82e508ea1b9a241c4831e5928a644e829105520d4413343bf854e30941df4919860a2462241c9fb1cd10efe0c2893306a30e9c1b54179949205e400683bf040e0d421dfc50d0af6265441b907508060d5c00484e920fa11cc8048cb31bba20cc8a683be86a314341ab8a4b1576120a0bcc50d0af6265441b90750806119c0af800d001213a41fe80e50bb2165c103800907fa12dc307850d0af6265441b907508060d5c0028179229a2ab424184731b160d446de4483a09640345738fe482f300241fe84b70a1a15ec4ca883720ea100c2338401086221043f6883b110e0d5c5258473145205e42418269149e3e6c7d983590d631ac41734a4f8af6265441b87bd06ae20cc0fe900f0452188c3198fc90cc22f2a525d00d10663ec2524c00d0af6265441b90750a1a1004201843108ce187c33b862f0d131a243294a4180121f941408a8e945b19dc3294a299b9220cc6d94a1d98663dcc3f28f3e940f30143f28ef093e33f9463487e51f19258e65e8963209527362bd85792085258e3f28fb2918b1434361486d8af6410a3ddc525239d1aee31186251da917be3108eb48b5b3dd4391904086af13a41ab43718e1e194a1abc9bd01820dc42d6835715b6143452e8ac3159a1d6c016839f1fa516b61b880c10d76057c56d85ad13e212bc2d6c1370f7616b46448a5d0eb600a42f78fca8f7716b472746bb86e21aec06083710a1a2b6c1cf89268d871d6c639884108ce2b4c2784371937a03040048ebf17d2188c1b846bb945a030425789cc8c1b0a142b3c35d04c90dce0d68485051e18348e8433785ae03ca10ec57713290306060833705de26f410e825b0c460dca1cbc6770c650dce09b80091cea00a43ab89a2866f016c4de821d06e6096e060825b05de0cdc10e8137072e390c6238566866f030412d821d001a0e5c3dd8a291fd6441c7fb83590afa0874060805b137a0e5c5148feb1fea002435d82ef0efe223433b83370d631ac4374433785de0b8c55487eb04d20cda1cbc009113a0aa417e839704c51aee66885531fe5096e02d821d001221b4525805b043a21b40048a5304b50f361778b1c82731c3c09c43378cae119c62d425b800a33445568fbc818326f410e83cd01820cdc311813704b639d48288b0712ae11b41a789431bd90f36060805b137a0874311905886e7188c36140c186e60cdc35d805b043a3fcc4de817b02be043c0068009026e0f347218feb004e06d45538751018211b414a91731b812206883905a90db31c47f987e51f211b0e7df8cd50fca41621b9c21d06e6258a19bc21d137a1b0c19b86bb843a0dce0048bf10aa50cde311897c843b26f410e8373066e1aec1808a490c4604dc50346bb866e231419b8373043a26f431186bb14ba28b453284991c6e12c450e8fb8866f0dcc31189bd149e0dcc4408137066e38044368eda910329c41088a6f1db615e45658abc86e70874520888115a223140048c4915b63e5c09b83731c5621b47c74ad1910223144408a41043a3bc43b580f700b63e4c286800d220e3e5c1ac857b051a20ec41b87a120ea427c6d882871286186c1b58719157f2afc32d4881801a29044408137220e3adc19b8eaf10da37d2440ca41110104e6350869d098e04e2440c1371bea22045378b13157a289400f8b00940f281c71b4a41937a2904561c10f16b12abe29483050eaa44943c987e90252059c6564a59850e121432b4a4f95b63b8a520c21d1482143456d8a59149e0d6414688410fda27f252cca27043a002455780f714b12abe10e8a27180217ba520c9bd1482057c004855305520a441ea826715b60daa520c00916462d624fac3050a522c92436c027119d1eb633b89f48ed73bc407b8f3a8def2d5c74443518a1a00240148a6506a11a9e86d909e87fb143423090c908ce15ac1fe44978e1e1a8210ec21d137a0fdc0b8800906e612bc24b83d507ba181c30a90b521920a042a091a101ee1bdc1b543fd90da265210ec7ad07fa08741fe89bd15a20ff43d689bd0c4604bc55743fd9576016c1fe8c6d0fca3fb2093c0210292049a1fecac30a1a2aec4de87ad021e0c8c5208aeb060a14a41fe84ef093221043f682e305d24744353876b08da04bc6744aeb8ed604bc6a84ac396421eb2546c46d1b851eb655d89bd0f5a016c54690550c463fb23d6cac30a1a2aec4de805b000a1eb45468aeb0af219c4391899508da008c42087ed161a44a4174820f04fe04bc6774b0d80b604bc6bf4aeb958626f455d87ad00b6188c5468f8301ee3cda3d6c50d000a00243d6867108da2bac3f282810d2a2e5a575c05b000a002454f8dc28f5b14340048a5d025e04dc1fd87ad08da2cac5864ae786b20a3484990888d4f143422c8821104e))) (q (ReplayFast.packedGroup 6 0x16b2091c15902f21a0c0958579021e048c1cd842f06190e6e3698021156e127c39187eb0a3e141c3648c0715ed0c36254839b1add048e2bc846b13b20c341e388270a0e1fa484c8af710a60ba4091439b8da613a41238223044a13e42e682fd062e0b3c1cd81c90e261bf2254c68309d2187c3878007149e0e6c28382fd0e5608941238b75155a34ea1cdca4f023e141c174909a82b305e4095810f0ade056429785510a0e293c387871113ce008401689c718ea353c25491ca82b3043c09581790ade0084013802d0da60e6c7c68e3f1a920944009820d21fa18d4174844d1d5a0564286870d00ba03a46de456f8da61a0c24f87230a3e141c87986c915ee1cb419c831c873705e4095810f005a440427483c10e563f920bcc78102f10a962bc835914421e9c39f4179825615e437286d30cfa057c103800b077e05e42838af7149e0ba41c682a5093e1d5c28f87eb07350a960138021178633fc1528bb682f315bc278817910811b9633e85790dca141c57b82e914ae3fa41ac87268dcb15bc391802d1fd104ae37281a10255144e128801304190bd6038826482571b943bf8cb305ea3eb40958fe121ae0e560038aac82570c0401690d70016001c4ab8757069e1f2c3f5826705c60a5409542f58dca1dfc6598683021e435c00582f50b9a1fd4731802718d600043aa884110361ef43f483950a0e2bdc1748512872b1b4c65990d70016173434184e90e561004277903f0862147c45585d10c6a1b246ee82d9062e0e523fac6ab054e08cc5a842f58dca1dfc7f0830105ea398c3a587dd8a3e1f4636981c885eb1b943bf8cb3021e13a436990d700161a0c39481c9055e06e433586c70e0e0bd4131836516aa18d23bfc3f3220d1cae36986830e1e293c08f82e90efe0bf436386c90e56156429f477f85c628ec3f5826910322afa361c02d0d851dae420881b13d11b9637289010f02410a372c3590af61dac2b7c6d30cfa0d642bd828d06f620ec42082e9110e1fb408f82e70e060bf42b786e48ed7141c3934741836a233239fc7ed15561d6a393c67d15ee293c174870305ca1d0437346f787e6332a378c0270d850efe03883be823f19f408f46418e1e196a31dc01f1a550dce002800906e517c638785ef850e196a2d5c62321ae410225dc281092f1c3c32a41398cfe04e2219c2f719150f36018883c874343243788664830b09b415381850d56098c1b2824516050d5e33f8496809f2b6c02742ed84aa0d320b3c79302ce04a2163c02f155d0a6e0108aae82ef32f45568fb282c7188c820404f809e058c0bb835705360bb458480050c4a0b1c25d80f7188a2ab21adc7fd06b50bb61ab804f02c605dc14d86f70a1a249c31284cd14ea0b1e78880f71ead0a6e7bb80f71e5d05de0bb816306ae40444a08ec082ef05dc4a0816302ee18844de8ee282ef0d5c0b1800d02ee3ed414d8fe90c3e058c1ab86230cfa413a0bbc35702c63b5c28682ef064e3fa4403878d107e042c27781190ead058e0bb816305da0d5c02788a51eb603dc78a423b8c423c3a0f5cf3f01ee3bda0b1c3a104760b1c0bb82ed0a1a013c002816301ee07ac1e2898f186a2ab43128f4e82c705dc176850d009e00140f583c5131e3054556862502c507ae31281ea858f0bb417782c704750e8611d83a105da05dc004850d009e001443b862511321fb40f583cd01ee28a43b58a9f16150f3600483cd113a0aa417e8a68879b0014004876b153e29da0f5c1eb01ee28a43b58a411ea507ae006861f079a227415481eb086611da1e6ca071e190e864f582ec847705dc176804f06ae0e8411d83cc87430d5c2868577078a26541d0882f10810f3679380f71edd08ee286804f06ae00241fe89eb074212dc2d585ef11562a0400f83cd14520aa407b82231dee08ec68f45ef9c1e03dc71045ab800a00242d580f718663cfc8a68da68b573bdc54f8da2879b3c1c07b8f4c87430e8450e80f71dee30443f243a19e5603dc7b942b18ab21b22119c3170562089a0bbc2ed0a1a0d4c1198177021e0d5c7e489bd08ed08ce0bb862506ae26f4529417785da05dc293850d23522104310883720ea10042188aa30e76043c0028233105e26f41d08aa1188635021d0c0091f2a31e456187e508e63fe2119c62502ef0bb4274810f01fa26f41d0823302ee043c23b417786ae05dc4948fe684670bbc3bf850d06ae2104119899509de15dc2949040874326f4176850d06ae002431183271f6632f44b1914d1bc611cc508417788ce3e344f8817708e636f2193c02d06020f32176c2ed009e00341d082ed021e26f419385ef08ef0024514889d0552099c1118363162910ce35f85f88743081c3108a70864f1894176c357009e0bb474880f71d010bb61ab82ed1d5a043c00489bd159d0c36559907c85db0d5c175c00d14950a6e66089de81c308f4106404f82be28a4070804f02be002414d8f9718fa3adc520850d1ff623248a68dc68467206c420800913d10386070804f04660384027829b10fa3ada163c50d0efe133214dc62501c108ce3128fd281c3013c1ab815f01c23ed4520904d1982002476b850d119245346f2417982be31ac1df8e6a81c3013c1ab90111dae03847f48807103220fc19389cd132903860278357001a188c103904e809f08cc02781790af603843128ea8809f013c119c15f1451) (q (ReplayFast.packedGroup 6 0x1f0c3e087750fd20b9c5cd8be920ce30b20cdc07921920f741f383f3001e004414981f503de07b413483e303e60bec25487b709d211943778bdd185a0bbc8358aa9004e0bf40cd47b780f207bc0f887b7031609645db47b797ba0ff461c44a980f243241fb86070c1e057c25481390b2d12a603c90c907e6187c1f181ef07aa07cc34284fb027e0c842e4409b804612a201cc26907ee1864307913b11a223242b5845f01360f741f382930c9e01e40fa81ef00722dac0658b5f07e6119c30f87b70c6610ac1148b7510ce07f23dbc3f70c2a1864218844f07fe42d440b917b0a3e42642798b78807301e41f983f708ce185430c89270f6e23a401c87c303fa08a4319861f0862113c60e801f22f62f323dbc0790f6d249e1f183dd07ce0f545c98a930f5e2eea474c3fd17662a4c5c340398eea20643ab83ff003e00e40438b848137234403c83f3013523461fb88a18c32183c45048c9806a09741f9809b07ee1864307913b07ee00741df48c5979a2a4c5d448c182be03ec37783c315262de2455c6bf0e71229e0fa81f300bd228e0db8bec9143461424648998ad60d3c01a48978c4a31423bdc1f503e61dea3cec83f10521e7243ec46d210921de2b2814285af0b5c07a486d8ab216ec1f4484989aa123c24885bf0ca920263058f6f10da40f2305c57f209215f47b8457f8af215dc7bb452b901221242bf44e789be123a0d7c38f0126139c30581ae89cf024c29542db89ce0b6a435c2770492082a42ac36304cd1e9e01487568a2b14543d345cb8672172a090c121224916a638784090df6176c2d88594862b0acc18a413780e204dc00745a78b4e16a21cdc2ad073520ce41988550af215ec8184855a06e15f481648339eda3da42bb8f669063305c333482f905e3d247a185771e8120be86f857d0af63eda405cadf0a4e3eca403cfed1fae11cc6df44ad895a3fdc7a8857d1fd512b6256857b0aee3d3a256c4ad1ead1ff62d9845f0b311fe603c82628fef01d444b818a8feb0b4c04982928f97032446080cc8b8705342e18943035d0b6e16d80f08f4f1a04281472f89721cba3ccc6810a2e140227ac4f50e111cee39d90f88e7f11b422d473b882611bc281472d84521672395d0f9081e156463f47278e661b1a388c481081d02fe86580be8d430ba484e456f8c4a15bc31183f30c3e19f401688c51da915be01686a10add1bf61038fb28d43000c350418580e20612378c98112d50a6e038829a866701ac19940d7802a035a372c07714351b0e03b88548c1b01d430646a38682095a350c4af219211842b58467224a307428f843108511a363118fb28b5b188c6f1456f809e0efa2a8c56b032912c62868e9089070fc483243bf87e62c121cdc2a107c90e5638786f8858f0abc8b98dbc857710c451e42a5895e10aa14dc2a704da1e643fa429980f2202a119c5610d45059e24d8720825718847dc41238466048c39e82c702ce149c09582991aee10d42748415021e150c39e82c7005e149c3ad9125103e15ec21290570932441c1548b3b11d10a6612385c90d560bf43a58e6e825708cc09182c702ce00bc293815f0efe0efc1cd82fd0b924494095857b086a3602119c90102461cf40b382990cfa0a9421a873b0a42141c5278af7071a08cc14d8bef1bfa0e545a590d709050a6e0b3812312020a6415284350a42141c527867d15ee0e34119873d0a4e0aec24184b1053638ca258c16721ae002c091890105320a9421a85210a0e19f457b82e9005e1a4c4d144838e7a149c14d8e7085772a3c09142338d5609b411982450d190a96369867d0e7a149c5bb82a51af2435c00581851a021d2c1a982fd0a0e1b1c112872d04824562152cb4b00ae465c680429b8a1e1d2a14cc4cb02cd07fe3108d5082ef18847ca416782ce048c39e8625058e3fbc01785270eb60fcc42091cf220e3ff20b3c67d02e2048c0b3873d06a614347574167860200bc2938755224a059c4ab412ba24a295460e412383fe14a418280570e9604ac0bb83f10246043c274817d220e0a6414d8d068533472c1e58441048e177c31a855d0a8107fe091812b02ee0fc40be910703fe0a641528c6b1696297477142a59cde0a9473c429985762d2c6708298857739e44aa8d0483ff0f2c2e4851f05fa0e6a0bec2a704da01c40be4177825605dc29483050e962abc294830500ae00840ff9107001606142658cfe83ff39ac4688d7282ef04ac091815f021e32f425885510b5a410428385790eb61d5c41587c313b2412c241867f220e1c3c00580070d361a845cf817717ea0d1417483e503fe08a415d448382be413c1df84828aa3057c1f99107209e0efc2bd848386b2120a258c027004239a44688d7082b301ac8a6412b824604ac1f8910702b214a418280570e96188c72484b11fe215e448b891882b30fc488381591ffa15ec1ac89fb1c8e12c41528fee82b30fc4883802d02b2255c1ac90570e461434771415987e2441c0ac850d12ae0d6477144a9a0da2d121cdc0570e9639e2186c7ed114d04ae091812b0a520c1402b8623060a043c19184e90a8614a44708179a20e3fa2095c1231fce04ac1f9910702f104ae7f3802d02be04ac82085070eb6295c4ab882b05d20d644ec904f06ae412a0bcc301021e413c2bd835909060b9c3f3888714dd056637884b10d86391a095cfe7005a) (ReplayFast.packedGroup 6 0x258e24c849c8f6f07cc0f780db0f06318409e831b0f6d08c60fa81ef00e208c23c1c0db04221e0a453c0150892229a4b0cbaf0aee2e9a4afcc3317da06645d0495b98c21e0e3c18a7e92ab1d543d1909e92a304fc06d81a30a6e1ede3db8c84846b185430c84150469250629e8142846b113c11a493b88ce3072498c4fb0c3d1ea60f783dd07aa07cc09f893b0d0e13ec01a892706d5036e06d893112821ea427d893a928324c406d80f907ea250400786070c1e01d41df8598928342a406d493b87ea187a2cdc2ef0b3524c601a83dd01b603e41fa83d5124e429c1b5492783de07c403a818c8a0711fc207440b8816140a491cbb305de2eea3e7c7cf038e0dfa478c22f20dd234686b837e8b4f44943ab856b0fd6248c01a41c7838e435a070c56b0069036e07084150b4e03dc48585a70cfa03dc06d863f02e208da06dc5a70f9e038420a80db03de07cc07b813d027e147c17e893b11e1169e1bf80e1082a2b6c485837f15b607bc0f9813d06360dfc56d867f02e2181c3078595006a0d3c0f981ef027e147c09e82fd01c2234431285a72129224630a860707c607bc1ea81f30a7a0c7c0a140e181c203dc006826c81c307bc0f9813d11220fcc4a080e103de07cc17e813f0a3e24c2485c6150c0e07bc0f991269123242c17e8890921707bc0f9813c9123249c4a080e103de07cc4858cb30c0e183c4788c330b2a15e444880349283249c30a860703de07cc005813f040e14f249dc00b21ad249e07081ef03e604f409f851f124e0bf41f8893191e209b2494cbeb05de313a478c1ef03e2062c478818c924f10bc31f491d887243e2483c01f224903860f781f3196e038417e813d01ee03041bf8a35194903860708bf08c7f01d41bf40e1920e3294060863f07e207d40f780e1123a1fac3f187bd124e07b45e6492790320f8c1ee892918aa0bec1778aa9109a08a449383e303ea07c41ee83e707aa07cc032801108622ea41ff808101062452494c013124f2c7c5bc491d800607bc0f882e7069e062c136d10706fd03861368bcd123a0b8c17482e305de038462a491d83ea07cc3f587e30eae1ef400f8b7900ba2b94114884d18a9241e0f981f501ae2de431f81ef03e2241c51a837f03da01d45e6818b003e0d3c839490781ee241651a837f8c0e0dfa31fc9050c7e3352482c78301823294474c43901bd23460f781f3027a04fc18d853b01b5232600280030c0e07bc0f8860f006a062c2ca48c58c0e07bc0f8860f001600341fa8593031922ae3108b7e9147149c2968cd4912f2ddc0a48bee90cf188460f47b78c4232523b2c45322491c7e3128c108ddf0d3c01a856b224917b60fa81ef097a032a2d3cc6d18e215e4615454f83ea07c4004895084bb07d40f787650e3d096e003861e846f181c0f781f10c1e06340c583690b2508861f183e70441071e30a860703de07cc1f8800d07ea04f409f831b0a79066e1f183dd07ce0f5446240418c0e183c12e8075152d00fe1ee83e712b500f600f83c6807309a423386190c1e0fdc89d88d10072013c09c803d01f22de464680c10bea32da01ec26902720fdc30a83e30c320f9c1ea803f04ae0c7401e8b6b180231340cd8c49060206dc2278c51086a24ea01ec3e707c6095c0fa83dd05f601045b28c05038e30245ec854f04b60bbc01e89308083013c1f183dd07ce0f5417d823716c22f9c5f88be90a9e03ec0208435114508de11b8b6f16da0bbc254c02d20d508de1f183d5063a0f9c12b83f30c2a181c0f781f3029208dc07d825b18c201041778207036e15142d3425b83e207cc1178b4512c225fc3e1881917c508de0278c71191a03042f6403f83ea07bc0f68269033600fc5b28bb51812007c4218bd8807f07d40f781ed042209a40f881f3046e2dbc55b80210f861d6c60e906b18e62fa40fe881b17c6040c01f8904846f013c1fb861507c60f7430c81f3008203ec5f882fb16f2096c65b814905de113c21a8990808301045af802110862eca020c0270082210c5ee4041804e07d40f781f3036a28243ab906b0f860bbc0fe8b61008200fc483419b809e0f8c0f781f107ba07cc5b58c5518022eec07d8be105f6309c0a48b2b036a25bc40d8be312bd04e6027800503ea07bc0f9805f0ef610c462a80f9180204e40f68a09177504e66248441112d00e6468807907e60fdc30c860f227609a4233860703de07c41ee83e707aa07cc01c8139033600d40c68259046e04f41df80110526193c333861f0de622aa11bc34f03ea07bc0078011019208dc1d08465177a00b45da44658052009c602423787c60f741f383d518922eec6138c0117c22e4c01481b5033208da0cdc8d100f20fcc0cd800e874307d40f98c1d000210c43de8ad700c9066e01c88d108be0fdc30c860f22760f741f380110526193c0b8819b04b219a20cdc0790c0e07bc0f8860f07aa062c1d086650b2e1a1439c413987ee1864307913b007223441f98079001e066c5f081f503de07b45dd801107aa0f741f383e317260a4c1348467027215ac22f84a9184e11941fe8c54895307d40f8819901121dcc3b887a30ea605ac05680b7123904e61f183dd05f601e41fb81ef03e20f5401a818d06d642a409c419b87ee1864307913b007223441f98079001e00440f7826908ce07c40cd845f006a06341a782590446089c11482fd03fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c64e414b87aa0f741b586070c1e00d42cc919f052a125424c804103ea07bc0a58c2d0cb22efc0f681b7137d052e1ea83dd06d6181c30780350b32467c14a819f0552010414a849509321ebc0e38b530295071e0208bbd0cb230aa0cfc041092a126462286590f5e2f5a029c7b71901010601e8bd900a6119c020854f1716001400483e303e20f741ea8c09038e2ff407e819918c630342368473182a306c4078c2306d629041ac819f1801071e01e805308ce010400280fb1832013c60684130a0e071c3aa909909e215ac01a80e506d230544908c22838f00f40fa81ef03e621145da81ed180a109c06b837e8083014c233803d07c608d41188bb5054a010444984131802006400a8bd917162d9406a81c7181229441778890838f00f411a8231176a014c2338041082600645c5801516ca03545ec8893054a0f8c52887c680830a9411a81c70a2e010411b8904854b00f411a83ef038e3054029846703ea07c40548b8b08e2306c32d857108ca00f411a81c7182a014c0fa81f108ce02a45c584711836195c32d843b180208c45da8413002a2f645b280d50f8e0a944484465807a071c60a805303ea07c423380a9171611c460d82350cb60fbc33a443b9376221211ac03d038e3054029846703ea07c448a8c0c838f05c411a803d07e607d40f781f10cfa1a0433f89050c7e06342b581c7108a003c3ea8bb4838f00f460c86070c2a150489281c7167a304211ac23502e21a0433f863e846b00f41f982351822081c433423580a6119c01e823517163034257891e846b014c233803d03ea07c403d806d0142252c3d480a9011e30045b28269046a2f6460881b7176a007c83582a585de3022029c03d12b62e2c49c8c1507e60f8c1ea871f176a1e0c606854d15262d9449b83a108ca00ac3bd8c11054a014c21d8224926f00f44ad8b8b0e3e2ed42a68a93127230541f98af3040e24fa2a6c03d127230541f98079040e153449b4783807a256c5c58939182a25ac3c1826904d6306c23f807904c6125433086568f9f03ec3e7496b807a24e460a83f31802006c103878304d22a4449fc03d126f24fc60f4783807a24e460a83f3040e307c38f8bb503ea07cc3c18b6501ae24da3c1c03d12b62a4c5c5477b807a007c422878316ca1dec606471f807a24e460a81f503de01cc562803d127230540db871e92b700f449c8c1503ea07c403d808f00da30344848b65121608d45ec8c11036e2ed400f8c730a1a30644a8c68102e1242e0fa81f11215242600889090f51250600580070d2924e601e8939176a25048e48c10928300f44a08921085e308a4a0c3f108b6209c3f4910708a20fc401e860707c6183c1ea8207183e187c3408c090642164c44e8035192e301249cc0710bda00f40fa81ef03da1c7a498d12f046d248601e856b0afa15dc5fe8c1901f6249a3c1c03d003e1e0a0adc2290862056a48fc03d08da118460a47cf83de07c43e7491588da11ac5c58c1b050e02a2487c0732359242e050890980721a5211ac03d17163034008823516c9241e0f881f5138122460fa81f103e624240808914908b00f40fa81f3003e00ac5b280d718211f5600a842703da30123e7c58d00ee06323e3c1f503e207cc49c891f01fe243a3c1caf308c91c7e38f8c04884f00f4011802d16c9101e01e8c2f178227ec60643cd8502082a1bfc03d006200b460842f186d2164401a426d87e200f430a86070faa2cf20e3c03d108a228c60c41a387e600341fa82370c0e183c1f983f50b29036e8ea8042808b4754022403d81b600f41f981a3190a071c07b80f906fe188486b8c94838f036c0d18c8503de07cc3108625192a1f1c63041a3807a12bc06d81c716de00f40db8bbf003e07d40f8849508ce068c640808f1736035413680f717d20004616876f03320212136c0db0346320401e849500f20fcc00784070855068e06d81a3191a00f403c90c90ad6071c5b781b7177e007c0f781f3120e278409f41c7807a01e40e3826d17f5071e06d81c71902241c4ad41c7807a01e4136826301b6185430381f503de07cc06b8015190a0efc02e80f701f20dfc3128c61038e087c4a0426d81b600f41f981f503e609b4626801315ca0efc07b80f9120e0dfc64080d721ae2242136c03d07e6036c1788c81002a0efc07b80f904d90bc601e807901b607dc3c1846101ca2fa413481f503de07cc483813f079a109c0d18065191a08a428682f10ed50f360f981ef120e04fc28f856b01b62fa46428921191a242c28687cf09da0f34630492183e607bc09f803d07e624c2483c0db01f21ede0278c8c8f5307d40f8801101411e0e01c803f190100f606d81f503e232243c18b9b00d608c45df803d190a00ac24d87a90142119c58d47a99736004400c8b6f046a320201ec0db191208c45df8783173601ac0f781f307e2068c646803d027e003c11b851f002230b45b78579120d00f606d81a3191a08c45df81f50f062e6c64481f301ee153c0278c2d08ce320406b803d16dd1e0e06d8c890c0e07d40f781f10c1e1e0c07b80f917d230b46468595033215e401a892113ae0d3c4aa80ad04622efa3c1c0db03de07cc3c18c2d00ea254411b47838f06181c307815f0f5216523c1c0db191207d40f781f3124e30b43c18c6103da04fc5df851f0f6e068c646857910a620ec41282a904ba) (ReplayFast.packedGroup 6 0x4254640407f808e117c03f81bf178101fe023807d88be010401391250a3e149c85a8c9c808f0104088804700fe1b9461780a9178202245ce806d0f3611842b5849900f9022602380a91782044403f86e5011230ba054c90f00fd022605e808280ff011c088804104622f04013807f01120da400680fb006a32942b591250a52435c655407f808e08c45e080a9173a01040f781f1185e06d403f89cf017b06645f5407f8082011c0888231178230bc0da8027194202a45ce860703ea07bc3078751215a020c03f88a9017a114c49690a70b29020e02080270eaa1e8c04140a9808e3204088804107c607d40f781f103e6153c0548081002e0044118808917d629444948b71178230bc0a481b512dd02060fa81f100d60282023c111008e1b9402080e5092a08c42b5858b093202045e68bb902462efa040c04100f2009c03e875b10820f541ee83e307ce30ec4ca8bdc80fb0ef44fd4047808207d40f8807d0102039c5c78c35015208c403582871772242c3d481bb004e2a9c02340e7810204441f181ef03e20f741f383d500ea0224521854f027102260f781f100ea290c11b408180fa0444040846d186a07bc0f880751486088411b4081846201f4088808101ce02245ee40e78082044403e8081004e1d5c3f5875b1056210430a83e303de0f7430783e707aa07cc04480e7006a0d3c6168cad1882052c61d851d0a1a13bc4d6811514f5052e1fa820681cf2cbc61a40898082009c03d81ef03e201d40b98369148609a40c588c91526013c5bc80e7033502060f781f1177201d41b48a430316013c5e6407d822207c432c81c70ea61e84118808908da020403e8bb3033222f4883407d88da01040fa81ef03e207cc0da807d139e0a94549819905022fcc5b0889500261aa2044c04117de2f1c0cc8083836a05a444c814a810300043b7808117762ecc5e3906903322f3c04482690c81020602081ef03e206d403e89cf152606645b083a117c101f60fa81ef03e202044e7807d125502060fa81ef03e2020c0408912833731540cd83a116f119d62368c72838f08c433a865900821b3c5d18b8513f61d5c2bc87eb174e0fd45cd8cad038d1b3e088806b1216001c883467582220d3c01a86070c1e057c855465984620104013802f178610bc08845f78042009c5af458d8afa42021bfc1b517810a960fa81ef03e229144e2807f1249068e65b87cf1865067e020802d005e31a20a5c027036a44da088c1ef03e2052c0af8075033e04441a780350316097407d804f233e014c06085f705521ed2088c19f029601d408882a503460dfc3e78041191207d40f7895718da07b45e380270adf1d5c3f58cad040e331a1bfc37f0296067c08882a50ad601040fa81ef0b1a15bc5f4899510821d6c016802718c207b45df456f80ea08dc24a86150c1e147431f804103ea07bc1ea83dd0ade0f9c1f18be703da2ecc01391250a4e12bc5f6463f808207bc0f989950a1a21043f6875b05ce045c08e89768b1b052c03a819f02220a942a6c041191a068c0fa81ef12ae31c40f68bcd004e1d5c3f58465995a10ee1038cd486ff052c0cf8111054a0104303860f01f60624027859300a6467c4ab82a918e10a9603a81ef03e203940c680fb0443013c6614139809e2ea2088c14b022211440cf804103ea07bc09c846b04420a945cd895705ce2e5c3f581ed0eae009c5c242a583ea07c40548907050e09a462b8c9115522fca110c14b00ea0974462819f008207d40f882fd054a02a4143822119220c0463a42a580822e6c18281c7840e2eb209cc07508a209740fa81ef054a07b421d813905fa0dfc3ab87eb05ca08845c2804103de07c40e38113139e03fc5c3422183ea07c4054890712120964110413983ea07bc15281ed008215340fa81ef054a07b40f88b85015209a409c41c783e607d448681ef12ea02c4154898a8223052c03a845104ba067c0fa81ef03e207cc23682a5038e0bf4088896712ea243403e898504b204e4058898a822307d40f7846d054a07b4020858d022211922c6c1f503de11b415281ed008207c449589cf00fa04e42a6c02708cb01d4839843a827307d40f781ed00ea01040f88bbf05ce1fac4148ab708b62d7c2b58ae5027206320e3c1f503de052c0cf846d054a01d4228825d008207c40e3854d022624ac4e7807d08ca29122a6c1f503e207cc4b3890d00fa2614232c259044d0dfe02081ef03e60dfa21dc041084e2efc635882a854b01d401e83e307aa0c74152804118c21b3c21341c780ea01040f781f314b6265c0888753104a071c213cc9908b607bc0f8856b0aee063407d8c8c854b01040f781f312ae31f40e382a508b620ac3ad837f822e04744ba42a583de07c42b58577031a03ec63841c7808207bc0f982e714b6265c3f581110ead067e0a58075008232040cf81c718ca09741a7895684bb181c0f781f10c1e00d43d5818a838f0aa40cf8ca103ea07bc0f68bc1195e052c640803d0c0e0f8c30783d5038e089c17e832104ba164c65280350aee0d3c3ce917484bb010401380fb0a66249c85a856b046b126485741c7808207d40f781ed1782009c0cf8ca1195e052c30386190982327424d81c7194a03ec493856b215d071e303860f09d215dc2c9825c833f03942b58495029616343d784af033d02fe05f8752833f01045e08027194a)) (q (ReplayFast.packedGroup 6 0x20e04180a50a3e02f465b80b3008102f6040803901f61e62059c529197a02c601c80a987de081a052c0390a3e2cf2041c08101061f3c01c81f5008207cc03f80b101ae029405e80b301b6052405440db964e010205ed125191902ce17e808101061f3c05881b700fe04040f9803903ea035c05281f1011e01048928301174e31c406a8225045202cc0a480da8167020c04087cf015102c6041807f01021f3c058407f807207d40f980bd01ae01fa041c039008207d40f9823101060226013808901ae2f0a041c08100ea07bc04181f1148600e413680b1a24a32da054c039008207d40f98bed0152035c0108b6080872cb402140a5a24a2de2041c0410c0e186404180a509822f0c013875b111a3304040804100ea0974642834f0dd2255c38e81c518d10296020803900fa020407d807504ba0d3c0f981f501ae02243ab87eb014a32246568cc70a661e62052c03903e607d406b80b1104a117424c8b470071020e040807d01f600e402081f503de07cc0378083014a035c44b80cb0932117441280b1817a1d4a052c03907de01045f6814916ea005454e4083810201bc020808315c2067c6348b2706023212041c083010101f6040803d0c2a181c052853f00fa020e03785ec80fb01f40f9803903ea00f43038615014a14fc06b860f0b26020c044810103ea07cc48881ef12f21a9402081c3038202cc05889b1131a198433189b706f226e2080d125179901f60f9803903ea00f43038615014a14fc06b860f0b2600d41a7804103de07c405e80a9029201f45bc8b6f13ae044c84a40a9a24a2fc203ec041029203fc080807c814b181c3078593006a0d3c020803d07c607bc0f883dd07aa07cc4d98a871456044c577831d014a052407f810115aa01f457282fa814b2fc484a8be88107010401e86150c0e0f8c0f783d503e615044d98a8702260c84577407f8072229c03f4081815205a405280810f5e020a0c4c0150ded020e040803903e207d404780830c420622041c03903e207d4040808f0152068a040c0a902d200e40cd80190102119c1188573008205a40548c6b1056020c6638cbd02cb126c22c40838082009c0b481bb0eae1fac0418c6b10561884659845b02ca32b464241bb82d202a4052419b82d202a405280a9033608c431081a3975a2f4c5fb81990105066e118818982d230cc4af8083178505a601c81690036006400183d50c0e0f74307818906d600d42cc919f23420b242578746831309b401c416980720f741ea8169006a09b41b54169815200e401e8b3d04de247208ac57708b5039e002840a815300e41f780e680ff0104017802116e901f65bc909d16dd014e28391a8808f19dc32a4039808e00f4303807f00721f3c30a80a90a7e057c03e804107c607c430783d503e6013c02981a317e2147408a8321114633541828a01133204045744115920201fa023c07f007201dc3e781ef03e206340c5834f008e153402081ef03e201fc01c807703160d3c0c6856b0f9e0fcc03e86150c1e246428e863f040e2fda023c04700fe117c01c80770f9e01f464683fd17d102a603f803900ee011c0f781f10152063422f842b086201fc0db804703de07c401c8077031a117c8e58089127601f2054c07f00721f3c03e80c100a500e603f83f3008e0f741ea80390152187c08a868706d600d422f84fb085104560548039007a185430381150a8210b2054c07f008e00e40db807d08ce10c42208089183901960a48c0b0f16041a01cc065022a32f4441807f008e01f401c807917f5019602081f503e600bc3ad881b015204540b4843100ca091c425416980fa28f4023413980262392054c07f07e6081c054807c822b01fc1f980e78c3e1a1446840a9815210d445540a9808200bc03e893b008d01fe3078619008e123c0548069091a01fc073807d0072250449840a9808e01f401c860f0c32123c4a080a90c3d04462bb8812817b01040fa81ef005a008404481ed16d902a630c860f008e1234247894307ba0f5433f836a811317dc020407d80fa01040fa81ef005a009c63281ed178101fe02386150c0e07d40f781f10c32183c24788a1064a001487a407d8c1e1864023807f091e0fcc03e856b006a0d3c02087570fd632046568207195501fe03e856b006a0d3c0fa81f10eae1fac64082e5138224a203ec04100fe2e7403e8bc100ce011c04488a10d2a00445b88021037e126465084670229022603e87af178101f6044807d194a1f3c61780ab080e0d3c01a858b19020d6465740898082009c02384672102328203fc07d194a183c30c804700f62544247407d8c1e1864023807f00f6123c0448bc100fe183c30c804700f6123c03e8041004e13a401a834f017a02a46404089808206dc3f08c9c80ff011c30a860703de18645ce807f022202244508169000a04e41928c2e82d301040fa81f121ea1a54617806706fd04e65ce8041022202240da8bc100ce01fc650804708ce07d40f7801101962dc424c8021022b41fc22b41118c32183c023807f091a2e7427486070b2a01a411b80e78312250a044c4e9017901fe5ce807f09d2022405ec1f103de275c0f989790c2a183c5f5851d02022a12044cc81008202245e0802700fe00d41a780a98eae1fac090408980fe00d41a784e9008200f430a860703de07cc0db8c9d0a7e149c4d98a870226) (q (ReplayFast.packedGroup 6 0x1fa1f5c01100ce25b41c780a086630cc436843e987020ea404440d78552099c44e83a701ad0f9e03a81ee87cb19dc33243e38e8e2a6c058850287bb1b0c8b4859106d21bfa16bc4db05ad0f5e03881d5039a031c1338c2506d50f5678a85251e310f0e2f1853c877b3b0c7688e811d72048c74843a18bbe1784335439b9e0e3c3c2928f0a86ff178c09e854286f318948234355894e023a192c48b08250c263128f2c85e72bc410042f18882037a162c38303250b063128808807304fc0a2856500710af60e6813e844b0c6c29d8224854b1d3c8dd861284870d743fb4225a16a10b411382250c5a198c365423f847e090c044428b8bbe103c26a8220806b1a0428b803481170fc4008813904a204bc045828988820182137cf4f0c463df2136cf4b0c463daa12ed0590c463fca11bc49b18b100d628080350e7508c601a839a844300d439541f5806a21b20f9c0350b9507c601a8aac83df00d42a941ed806a1f920acc03502b1071e01a8404838700d41f541c1806a0a2a0dfc0350a3106ee01a8308836f00d48ac41a3806a0a220cfc035238d066e01a89aa832300d42374181806a22220b4c03516a1057601a8b02825b00d41794121806a0b1208ec0350581045e01a8cb0820300d467140e1806a335a06dc03519b1035e01a83d6809300d402440bd806a1312058c035086d029601a8468811f00d41f44089806a0f92041c5c909a604b419e911a810301cc1aa407f812a146a03ec01b0416457c327863280a701cc15e404180de07448a9403f8022064201ec13f00730cf40ae40358c3207c40f781f50c0e185401c8081007e006403480a108ce01fc01a80fb064a15ac3ad882b08b600fc040806903ea07c401c80190142119c047809f03de00d4521807f01f61d6c41580b10eae1fac0c5834f04fe2fbc1028c52806b01fc040803903e207d401f808f00d2006405084670eb620ac01e80b106d200d42b5845b191100f6029803903e207d401f808100d2006404f827f008201f40418301007a2f941778c48810701fc3ab87eb00a601042d382e70a4e0d3c0708082807b020401c81f103ea00fc04780690032027c050846703de0bf416f803d010615ac1138259031d01f6040803903e207d401f80690032027c03f87570fd6014c1f1827f14a201040f781f3163a0b942d286ee80a700e40f881f5007e02040348019013e0f8c13f8a5104d201040f781f317e2315464682ef155241ac08e811712dd00fe0408075007d010e48d8af4807f010c2338041011200bc01f80530a4e1bbc01ec4150c0e186404084e914be130401e86150a7e0104293802f0eb620ac3ab87eb03de07c40f980a506d201f405883530b4e0b943d8810517de15dc5fc40b182020202052c04103ea07bc01a8a6d126a15ac0908bbe80a7010c2338089007e00e4020802f0eb620ac3ab87eb00a60d3c05280b1191232b40548cc68163020407d8b2f124d0296020802f0eae1fac01c83ef0335014e04081ef03e200d40c5856b01f608c46618bcd0936115a01fc041011200bc0218467010200e40fa81ef03e21f3c052834f006a062c2b5818100a64684134803f118218945728c70814b022405280b11095029601c80810f9e0104044802f0eae1fac05480a5191a32b466a40a581020104178802f007a07bc0f880530ad611dc0c6408983ea07bc05e80a5158a022205ec083008602f404081ef03e215ac3ad882b0eae1fac0c7846701ae0da404080db0203109c64440db810207bc0f8856b031e0d3c0208cad0162331c2bb8ce081af00e404081ef03e2063407d818f069e067a05ec0830ad61d5c3f589b5095e07bc0f88081010615ac0c7834f00823214173895705fa227463440438102057c0208043017a020c01780d701b6014c1e140db8102010c5cd8075008207d40f781f11746036c11b818b02020d3c5c281ed12ae2e5a06dc0431746010405e8083005e020403a80fb14be036c5c240d7808202f4041802f0086020403a81ef03e2063407d8053174d02f6021808100ea07bc0f8856b031e0634072836901f625845d140438462010a029c75f0081010e05e80410112010c5e68169010207bc0f8856b031e03941b48bc70aee2f5a021c089010202f401c804103ea07bc0f881f300a61d5c3a887eb0eda036c041856b031e0d3c1b481a30aee32645fc8cc101ae255c1738b8118fa0bf406a81490085068e04081ef03e2020c2b5818f069e02f401c819f87de01040cdc4651919036e040875b103e01d42288237000a00e41f780410936103c21880db084905a689285270105014e044808100720fbc02081ef03e2014c041856b031e03941a7856f1911014e044808100ea00e402081ef03e21d6c42081690ad6063407280051986014c209416981121d6c310884100720fbc0b484f3087505a601c83ef0082036e10388a2817b020403a8039008207bc0f887cf01f6249c0c5856b069e020c01787570eb608c43f5882b017a036c0808bef05ca0bbc28b889318a50406020808101f6249c2b58083005e1c9206dc08312f6322205ec041010203ec493856b010600bc0f781f100ea062c1a78a430f9e2efc5e38bd70d261d6c3f5888b05ca1b9c41589230e06116c6678471179d02ce3438b36811300e402081f503e600bc04440a580820084016803903ea07cc0cf80d716d9) (ReplayFast.packedGroup 6 0x9ea1b9c7850a6e141c84883728edb06742f1475f9dd2009c70f46bf8d7e41823a5c6231cc11d262dc851c8e8f188c73a47458c464072399c62320690a9615282310dae095406c42a58bf21ccc39a91bb054a02241a483968e770ebc1d3826688ff10e455a43eb81d20faa029c47f00a6104a32ec9530cba293a324c46b0c911cb62ac8876886f0b4421b472b8026082a276c579157213b22cbc073121e020425b85b30f9a03440eb859689433e747a08fb702463be2155cfdf0aee3f6214fc46b20f61282024c29f055601241f482f48e4b0f7c044471fa0fa11ac51b4717805200c46c547138e92418c85a4129836a149c094471180f207ba1fcc31707f213322b1c0110ac51bfe28686f78af22b1a22bc579213d0ea61d484568ca30a0c03582648ab7025487b42c987221944164423f8ab614fa021c47304d6010c4a64223847e088a377d14300de01a46c244c78012428c32c919d098e158425ac4b5011d1b3e259808e8d971b3c01686ca8d9f1b3c704802319e91b3e01480270d9d1b9e2af82748da31b4480f857d20251b462bc857b2031148e00f85228d9f007c68d46cb804e008467c46a9803e28c2353c2fd0e591a66177888f10991a5623883c68d2703440ef866a8d1315dc85746878ad61b82338c3ab01911996233867088df11bc13243ff88d641f41ff850708621042331c491092616e45c644d380ce099c2cf819a889f18d4271844e880b005426943b9877210122d4c5a904f519861f790d68a3309f428c40418c06010232fc10f1015070e19981c28c2b1854442412d802a04b206bc29101ad080e1f98202857b03dc15e429d853a20c232cc0190e21193e2ec87fc8c87004c435415d867605720c1c17d030518fe33f8ae28c671b4c33e869b071a254a30cc29d07bd1396344861e866f139402c83368c2f07b400746158036104c34c865a8c1f0014215460780120abc06845e38d9a1b1c38385a70bc6157404745f7801207ba2f6c6211fb9179e23885772101178612a819e84e70c04181827286c31c4c1b0453389360c5a1ead00f0a4e40721cdc39b07aa3f9c2938ff487ab14a42968fe2860f0c0c18383d48a0b0c2478743b79e6a0c0c78c435b86b6200a13dc27b220d0d5e3048611091d09ee33f870f06ae1a6c1a2848300160e2413d808906ca1bec13383b700910b3600580d101960b341f444838e1e011a208ca4f0c861742096c4470822159402f411d820211ec23e812d023a26d218bc75b103e20ac29984cc86230c5c18880888733004424143738d0a1412146c57b0d4e0a32101c06d002e0dcc0074121928604848b9415b87e23c1c1f78f0504063c343108f0f07e63c24235815b07ea3c2c36989530a0e0f1443983991e21080e1f78f0507ea3c2c0ad83f11e0e0fcc78486211e1e1b4c4a9811f0e9e141c38784311e22460c200415b87e23c1c11d815b1de239f42f08f0d05ee0be436983f11e0e0fcc784867701b20944101824b1a36195c044802508ce185c24c8b1a8bc30fd478583ef1e0a14341f88f0707e63c2423583c50c4221cc78887dd1e1d056e1fa8f0b07de3c141f88f070c423c3c0ad85dd8a1a39f20adc6d305d20fbc78285dd1e1a1d3c0ad80d88bbb1b4c1f78f0505d20fcc784861d001611ac83e87ef103608a43e284f9040219e4134826504c607cc32f86c680ff0abc038826300fe03322edc06701d21f2a2eac2d509f101f6128844900f9174e0128756885710e421545cb8012000c01a415187ea01d40a8800e83c3050c0a080f703c10d861b086fa83b3002c25f81d9056e03422c4c5890e010e8e2ec866a86ff0fd400683f106fd02e61d180b88b93156c2ae874e8b4f180c308853e8b4b11ec04743958cfe0e52029c05300e606fc25287468b4711ac83d845a8b3302843d980a28b1f43e42e884df037d14e633e86d30d9214c429c808e8b170bf43a54461894a1182215c42d051610aa063c5e7018e168a073c5170d02103407390f883630ff44ae8385036112e600d81f086ab12e41aa45738af220a441f89708adf0e9c1d8818a89c331bc38240f3899e03cc27086568ac70fcc53145538c22439a041c2470105153e2ee915c8a9b007c06a88750ea115060d9851f028914ce21284eb08b907ce1c081f28a3309dc04483ad076e099a185c2cb07c20f4c0b442b1802a0f2c5a1830b239615642dc85df016a023a078c6d30cfa254c2dd869c8187158c158408d85c6226c523408384460fbc224801516860df4041806109c2003c061808d01e1140e2368b5c8a03122c1be44fba2e629643309160895f06540c68385194506b60d691610bb2121400c8503016a104c2b08a17011d038625780e089ab0ce48cf91a1223e0122269c06322361042262c075079b0a041e6826504c6083c64982cb07d1129e649823104c50b5e06482d701a1071e03c81c682a301d48ad858f02e60da40a8819288ef01dc2c88cb483bf0ee40ef435187020d420e5c7290ccd02e62ea80b9039503c616680f088df0dac1d4826288d30edc39c43d787ae0322232c3031639117e38b8a2c82bb0e9c0ae4457870e0222222c3f507e6176c2c9413f801a179c2ef813e887718cc31782cb086f0d240444429859245a2213c38308170d940444407888a43e2202c1e11206067215fc5d3057d077e2f481de87fb1d143b4407f89c2)))) (q (q (ReplayFast.packedGroup 6 0x18ac216851f18b238a47c28d330b9e36ba35fc42f0d7d186629480212249173e23589dc843f039c79e8f3f018a087c7a2842f14d63d2210fc0cf07e2187c137823d0dbe1d6c3d6821f1c32007c69240e7819e039c3798f69018a1e047b885cf1efe11ac154817d176e38943768d2e8b9f03143c08f710536389424d866f055236ac5db886f0a051736341861f00162e7c30c85cd01120c442e7471988da4722379c14b01cd1bb6633907702c91b8e017802b1c0912e63898666896b01ac4cd443b8aea1a9c44e40e78876039c25c8f6a81cf10ec07380cf018a12d47ba86e31f0611ac0be8e2702ca208483a8c67099634c2371c0c51eea033c33782a9056a36b45db8503086a34c215ac499056a1eaa25ac6211eb622742ba82fd0452166c748443b896a039c06787671ed210ec7bf81ef055215d40be806b176e08a47128dab008634ba35fc0cf08770fc421d454b88ce181225ac42f215212d2266c46b030a472471344b98c423d9225ac4b91f0110ee30f826f84de2272073ca191e85033e06780a901ce033c21d8f4b0f023d344528e8c8877039c067814b1ea10a96341861f04b60a92198c02311e107265a1873906f9039e07380a9019d039e06780e7039109b68e584b50795072610383f104d9039e0e4843b09d2012c06780c501ce19f43698781099a15dc312861f00160cc47b9846b0dc60f12198c8fb001618e433b80d90e9e1afc47c8229066e388445680291446449483788690a960cc2266c78109991b8e47785072212293a073c78101cd1afe0dc82af184a17e439a836a8be70a1c302452185de0b8a21dc43b019d13363128f7688771e040a584cc8393033c0e486830ec209b20e4c0cf0a4217cc062843b0d7e1a0c3699107001618947b9846b05b61ca40e482690d8e147c132826310e6470c28381f312a51afe0d080ce88771ca421d465d8aa6167610b821b0b39154e8378215163910ee13d8395105a2562152c00b173e1a0c3b087290cee0f942fc82af055a0a842a9843b054a444a327c25500b917ce21780e68bd7008c5984521a15210bc26642db88d61974283871f226a1c0c174811e84db18947b240e78c4a3cfa067c26d1eaa033c06280e71ea228d47ab84ad05b610e455a85eb1c351226001842a81cf09b47aa82db019e039c05980ce84db033c3118f4704da3d840118e9705de23c2139c55704e50d56293916a84db34c4158848881cf10e428b80e7168e193c20640cf84da0d540628521019e3d1c7aa84891f0e15dc7aa8f610d7e34c411785f31f0611ac3a18e968d7f0f2c8e5851f09322ec22f9c5770046026c3ad82691056430c30240cf86aa148427480c50c4612b43108f4d1eae17ac70d8987055e0e8406745eb918e007c69383cb0882147c55c916a8b93184c83185f88b0312f415786128a4314847aa8f810ece1222290c6231ea21d9c16d42bb903208a413483970576181228ac46b02c90cc6876833089fb0d3c134826089cb03047af44cd8c4a3dc225cc6211ee112263128f7486ab10bc1aa8f750c4a3d521aac42f0c460b6e3108f4c851319dc37986ed102217e2137c2a9048b17e435f861284831794260423d8a0e09ea0bac13d194e0502062c175018a12e413741759ece0904062823d02ea3dba11ecf670f0209020bac26f02ea34b421a87cb047a1f943a685211dd90906062826f0f963df43108f6f02ea08f469686ab1c4613f474940c5818a02a47be8515018a3d042158e93003236a41208f7b04d6160417e8aa91eb909065a38439167a0fbc33b874f0b9213942448354818b3d047b380c51ece1e047b786e30cfa0a247bd826f0f961b4c2f9824504820b6c3e284cd0a0e18cc18880890bd6089a371c2290f023dbc2f9c26f0e9a3bb43e586d30c6a10c43ee852085130a2413787810da6091c1228241040e19dc3a785f3036e02244f687190ca50a2633b84f8818b3d040628f7d0512145416d87c30f961f7437187ca85b709bc0fe894d04d236a40358bfa851308a42ba826e843f091c2208396818b3dec7be80c51a5a09bc12382da818b3df47bd86211ede09bc7be80c50f5a388c00f82890b02087c38985f88b03227413742db84de1aac7118397051211040158f6e85130e5c21880d90cee18847b783f112761392062c42f0a29022e00982512396022c8708289018a0b6a137c26f1e9e1e042c047ef8a0e254a297c52f0d6d1f963e587dd8a1a3a4a32ac2811972461c247c6550b7e123a142c28504c11a163428b368fab006c21547cf845e0c042ce47cb94323de22c0c6251edd14563108f6e888f160428a4443888e110a099c13300bd1f1e18183011e651b1659a819d0d891ede17785fa8f6b29243aa47b3863202220e8c1d101951ec68e681948f5f0aac7eb47ab9c4e126c7be47a98c4a402235fc5e50d7d1e6e027805b0182406a39cc4670a0e116c367d0cd2239185659e8b47096b147c24c8c58894b0a3c302439185021852072c391231a0392251c4a30d9d03761c380dc834b0d6417240f5894a12d2067c4bd156a19a433584e3034a1ce406880cf07a6472c03380f4892b125405880e4807b00f40a24799803613123c5ced71d220d6475c44ff8a2e1a0427f408d86020232221c443011d1e1600290f881cf10e407347838eea419a2d2c47d0b49118603984608ef70a0444245378a2e) (ReplayFast.packedGroup 6 0x1894152443d87de1d0a152c173054a394c21e87b2854b42a40b982a5087e10f43a2443f82a2406a152c17304d20a9421e8623201e10fc80282b10136357221fc02916623afa21ec2690d062cdc3b082db1ffd0a96217900c837b18943bf82a503790e56841845883231c3c4ac83950ba2064432941bd8efe041c01d867700ea0da48b481730c1a0ab421b8a530e5e10f421f808f0b061c540c981bd0ca5200e13d870f1386194a3fec3ef21491f9631287e48fef1ca458847e58efe40241f890d714c11f4611a91ca820f2b6c08347b38c4639523a5cd950b563b0a083d0a9020d1bee07980a28ccb08c44cf80888caf0df43328b428be31ca434185790da62564363851f05fa13cc5d89095107612641a7884f218a099437d866d04d22f6a2d5c06b0e9514062338b7a820f189408343978c3e0e5c3a7800b06160d245cf808904621cc42fc448384f20222208c57913a5041e0838411051310bc73241078efe10440838289085e4114532881b10c219fc311904707fe120a144c42f2079041e20881070a020a243b0450194ca206c2f8827b08ce122c28384032049120e59b902488231404241877f0b5610bc733867f08222cdc72c44118af2276423583c10b46208428384310c46216c2088e688b5710bc73145018906041c3bf828705121d8473185790b56396400c848b0a0246ac26786568b5717c413d84670a0e2b1a241c10709061dfc21785aa8e970fc44cd45ab80521d2c1f780190b561eb639185070826119c1e3474b80521d6c415874b0af2188c892851f0f5a27643e890288f5b1f44825474ba046167c80481231e4e19fc199862320821ca436986c706261eca241c483020d0a26144894289070a1c241471788722af2332c5070cc9041e51a8106847b19fc2d441078efe08f408387171bae40b472e9033005200043b790691d8d1c5e38b8dd51ba636240148a248e2f1c5c72d8e5f08e214d4410876f20d237e238bc0290eb620ac2179023204e15e4238845a820f08f4083842f2049041e11e877f020e37546c480290e2d041e11e81071cb20fc486b874a820f08f43bf80290f5a28943d387eb0052400476280010f120664177810714ae2c7489481471e420bf463b902e8f5b00a438b9022886f0e5c21b874e847b10bc11e463b8eb618ea38bc27b0a0e1c8a11ec77f047a00a438b8e631cca37ec23686fe847b1dfc000876f0f121eb43f287f71bbe40f4834846d047a41123fbc5790a1a377484682ef20111f9676785791da11eb63ad882b0f5a1f942a9c2ef0aa51f967678ed11b2e276423687dd9da608f611e8c728f5b1eb401487171cc639946fd87cb88da204a3d6d0091b92402c75c846d0f711eae3128fae8cb31894805447781ee02763728477013a05ca058c019016219623afc04f13251d360398aba8e8703dc852473987e6188c1038f748e6b37ec1eec50d05de44d2164c6e522d205cc16483dc80ff12dc03f890e87bf2e7c044819b07bd1c7e7d281231ded1c2e0148cf68df3038471846e3840e40d235ec2071af9173e1038dce898f188480244618902118426344b1802a0efa20bc02319fd0dbe0168f1e86b7008c6b043558c4640a2190c623208d0ad6134824780e21c2a067c36f06b500ee06780a9007505a61378b36819f091c01d80cf018a0d5420b84b1056a05a459b826f06410ad60628f751f0e3e042bb82b482d3303c0418b3705520c54137857502d201ac3108f771a563dc47108f731b4e007c2f3432185522fd444e8c3f06420f3c1d3826715da0982258c03b0d022cda20bc17d019d0d56067803b053b10ac14dc00303dd091e51a803a83cb149489241858752011a073c52922d500ee06780c501ce13a40c2803b03ca20cc7b682471eca1444774852702fa08dc70f4247844a231c59f875e83cb00ec0c280e7019e031414d8e1f0f023d9424d85111dd2149c5d8856b0e520aa437081c5053a072c1af84d909820c442ef81e48077061407380cf018a091c25885cf02fa0aa401d86e30eaa1d6c84c84171f0a0d5477745cf81ce091c0c280cf018a0aa401d85cf113918be01586888b9f17e433b8613176e1af431784990862173c18b802f1a3112c61238415030a033c341829b0e520aa40e2829d0396136426085df0bb2079437c86e1070e0c42123c0e7018a091c38f87351ee612c47bb47358f02061238fc0cf030a081c00580d68c7720ac39f4247830a033c0628247085e0a6c7108f730a223bac013875b099b206c43083fe848f1bcc067418581ce061412386211ed5091e0628247019e18847c3857702fa0ad60628e270f562742123c0cf018a091c31084cd1f05091e31080c5056a173c69882470d560e5c713843100560c5a2e7c0250aff10d418b421f86be088a0c2c0e7019e031410f85cf1eca06142bf871f1ee611ac154817d1c42116c4128753176e18ea38fc2a902fa38845db86131a56126400f90ae896312c41e24185830a033a379c0d70ddb002c8834185818a061471086ed1ee611ac1548bb71a56007c58f89dd0eb6217c6d3882b00d611645fd849904d221744a346ed818a0614710866f0552369c5db861308da34ac24c801f1635173e07384e9019e03142e7842f10662a64694817d1c3e1afe00f88c68b9f039c21780cf018a1afc54c817d03de0aa444e857500d61c4c0e286670932)) (q (ReplayFast.packedGroup 6 0x10bc1e591cb0a3e1264329846d18b22a8c75b46b187e21d9c060803f1b8201d4236808b1f223ac41778c5b13491a9e75b89ef1f2d194e3298db08d430bc4045803a8d0f2a643b38fd907e20f2c8e5851f0932441c62c8fde87f711b433c83fb0a1a3a9a33cc57708da170c86791668cab1aac35389328ca727bc6c842f185620bc21dbc04d1c9d0bc63c083b705e2405c54c8ac885e31e0432983b705e219e421783cb0116195428f8fbb0606015a33cc0990796147c31190570af6015c10d91248cc71434146c3590519194e217865305e20edc1f88767018212d454c8dbf1fe20d64757850d051919560458fb88ca70edc54c8fd685e31d9c1db901315323fac178808b1f6d0bc63b3809920a6188c8288b5305e23cc2315c3150111033e06790068be3019c2d985b714150ede56083b6895309ec254823c876f1d9c21783b70da22a645be87671f9a17c472843b7885e2a645be8781076d17c601487d0876f1d9c2f883b70e8e390a1dbc3590afa1d9c8e5849908ba42bc41380290fd221e43588ff482f705ec1db8f0a8be31d9c7fb862320b90d9635c874e850b01ac0f7421f86ca0aa410f422385520c54111835f050917a611484fc8bab01c415e87f1067a1cec18f45c598522a32270cf1116523ada0d5c1ab032511a6009807104fe03a427043e58c2611a41f2424984921caa2e1c46d20f61cfa2ded19303b60ec436645a98cee195227ec7c30fd607f427e82e68b430bbc0d2459985de0d642fd458185de3aba2a8c1b506b215f443842a3850204844249186825f02241518222811704bc1f880130116003a26fc4df0cc5139633e8afa82c3013c27240e582c2039224ac495081d0ee63af89ae872717a41dc432d8726170a15fc38f0fe902660fb809883cf079c15f4273865a09ca28dc89d0e26071227ac3e7113a00ec17e84b986b221644024137855215d444e862b097102465528804809b0fc409b84bd156a01c41578669019a098c271804d0122146a0a8c0fb02a113b6283879689a701c413344c98eae1fca254c507129d10de1b4803a87fb3b440608ec681332b6c04c40cfa1ae401204cc09912e6033a144c75907fa16f40d840398a3e00e2116c02313ed06860788552813302640598625019e02640d083ef21ae11fc19040998c4a02620f4c67905250266067809907e201c41444099a15207a40d080cf013235b20f4c0cf158207a40d090a9204907a60678ac103d206841ef90a9019e08b46ef8437208a09ac31182db208d10de067877f045a01c45cf82af037219dc1318365100610da116c07101d2167c008822d1da21c1479482ef04d212a21efd0a920150d561778ed485ff1d6c415846d18f61cfa0f4c1e90efe033c03882ff07e20a260078071055e12f42c084d283d3033c0d0877f158207a20d0ca350c4a0a240d0877f0076033c0dc834f12ae01c42bc867f220e0f7c3b0825b0992409c2f883548993033c03882af04c609a43bf803b0af2026c27684c91add13b64ec846b10420f1c10b9164899301c41578c2504c606e4795822d1bc21244149846d11de19e437a866687bf19fc274827b0b520f7c283834f0d410a26312828887bf19fc038870f0b521a741b286d907bd0a260d0877f0076033c14484c889a7098c61287d30199132621782ff9ad6026603882af0132026a144cac12046048c264828905fd13260088399045a3c9a17fc42f1bb90a26767807105de143445c87f2834318943bf803b019e06841f7828921ae1c5c529428988fe40220d0c4d3051215e42768ac70c4611b417f87871aae06846ae42ff8af20bfc26444ed8a1a10bc75c42ff87323ae42868ac708ce0bfa264cd931b92143426444d39d762854800443f804610fa264c4410796147c276443f805a348217fc067002203a44c487c90b3202842de88f4854b094c2ea4289885e3ffa116c59f00e203a438282790456054c327422b8b3e102c26941bd8c4a3b3a083c62514a5033e56d8a35019d03c610d82170b35033e06780f1020e10bc3128e58820f1dfc083803b037a18940a88288837b06f43bf810700761894115842f02e646041348e6708d61cd2115c42f1b1611b40b982690e69033e07881bd0efe041c01d8e5b0db605447368bc9178a033c6fe41e9a15240f2078c77f020e00ec15281bd01e201a403d87a7087e1fcc68686250e9503c6078877f020e00ec0b98269054a46040de8623005241ac217862505de3b4c16d8ed481e31dfc083803b037a03c4177817302a209a410087c30f1a07a4311822b20a20684156422b85de05cc13482010f8620fc1b486db019e26543438cc8819f0bbc28682ff0f861fac4268201045a08ac06742ad8c4a40f2078c77f020e00ec152836922d205cc26482e90c463b6c37082ad038603c427a8952899309a40de877f14760bf41818edb0d061fda17fc819107e100c20084ef099213c2067c2e305ca0bfc067454983661542295c075134d0a960de82a50efe041c329803a899317142d08549099214aa329c7a70f860bbc53c8200854b00a4152877f020e00ec0b982690eae026c83587c319ca0ba40fe8623045236748ef895301e242a4226851c887f05cc134809a854b1dfc152877f020e00ec311862500521d6c415842f1d863b541b486870e7d0a9631186251db6068476741bd8efe041c01d87e5037a) (q (ReplayFast.packedGroup 6 0x188480e414997aa0c42050c5b3014101062ec8040824b00840a481248a071f2c7ff441f905220fc3ab841f1009055e074801102ad13be074801100b900f62ff86090a7a00f2247c48f0e1512f6641909e895f1434391448f803e008c715444180063eda05fc01f017d05b62db8592820b04140b6440d80322e5213cc27904c50f8e7dd8fc310c636da1e5cc0f0c55027604e82c8876f00ac0128cf681eb0bf42a0407380e603d486441fb86b207ea155c3590af6427a144c2fd0a71014e002800900a60f8a11ac2310e4907ee2bd8954813707ec086809b000608d4011825d8eb6097211ac09908a208d430a8d8084df42cc22d41fb8c4604360fd8451046a04346a8809b0912183c0018b4708561c5c75a8499003200ec1778dc504de11fc723426f963e09bc12f41fb876e026c001842f167a2d1c28f8499055631640018b3d0a3e2d1c24c842b0032103484b8f110912183c21c845107e21c5c0fd8bb1007639242b581cd05120f2a206cc591d6d0f2e257840c85570f2c177809b0556000a1e5c3b70136000c0868439167a2d1c28f8499097a37d40fdc01f0eb62e2441581fa876f026c0018451046a0edc08686151aa50ede51a809a855715a412ec841105610e459e8b470a3e126427781fb88b2141c233840c821b0a7404dc10d0006188c0fd81a104ba008c46786230046026404d8aa704d2119c235860520bd097622882351a2907ee08686230132000c22882351ace40ec01188ce821b07ec048842f00060aac1db825d009a043212ed12d04ba1afa1dbc00300d60edc2bb86bf009a27bc6fa43b780d61a9a155c451046a354c33c8ce900d627bc685425d88da15dc6e341fb8122114411a8d4700061d9c1f8804d1c7a1afc88382aa821b392433c8d848123000c22883e7055215d444e803b04520bf455e84fd167620a44b140378aee1afa001c0030ece00dc04880a91f7d024631180370ece000c14e8f90806f00dc1f882070ece2bf4001c25d00061d9c026809101521d1a048c25d000600a4086822f163e1d6c3e187eb1056188c054825d00060264228876720ba024476f803b05de0b9403a89a103f50b5e0df840c84bb000c026876707e209743118afe84bb084401487a70f8604341178623054e07f41348767154e119c23587610c0a19f412e42a78ece0fc4371410d88a208d43b383f10c461af2001c767006e0a740268e43154a0a9c00f80370c1e10e422887670eb60004857882b0f1215ac22c8467191e103400180191d62141c6e082ef0a9a043484681b3032e063401d4037854e1d9c02680371fb2390c00f82d7154d0d9633b848f0c090b5e233846d08d63704161c5f31fe50a9e22882350ece353414e82a6806f114401b42a78ece114411a8d4d006f0f9c01b40df86ca037a137c7eb1291097e00f854d0a9242ba09dc2ef1d6102be1ae825e806f1d9c17883b70076110401b8d4d1b820f2c29140378ece0bc401b8d3f1b6a02bc0be8e34815f11b43b38b2b10560b0c54a8fbd0de63f0201bc3f1015e09bc01b85030a7500de3b38a8b058611ac55387770f8a04ec135894d006e021a09dcd8d0d560a9c499807102760b5a29dc76702fa39ca137c76702fa340a057c3f1015e2cac41582c30a76187c1f8910704dd14ee3b383f11bd611b454a8880815f1d9c1f88ced015e35ec281c61f0de609ba057c46d058628fc1358aa70eee1f1442f80870c8e07f4057866d0452455c28144418ece0bc403582851f22353475882ef0882148e0268e4288832c7c00f89a2879711b489643b78ece3f647d4876705e2359476382ef0a46195472e42f18ece14ec01f901305e2013c158900085e314ec01f83f105e203143b3901300ea003c75d8015200214342208fcb0796147c2779099076e00a43aa4441807e0bc41f380c4807f0ac4045803e86cb2d8c359403f8ca614ec178803f06ca013c7cc89c9013200b4803857713c20f2a1b2c53b007e194c3b390030f360f2c2208623203a0d943b0403f8a76194c178803b0d0e00fc1e591cb0a3e12642e786a122e23a72350c09922e2316476045cf9f32026462c9006807f0fc401f86230b9d1a1e3b387810e89194e158808b0ca614ec343804f15323f1a067c577019d1a1e29d83f105e200ec01f865307ce3f1c6dc826d1d51194e29d876715323f3229dc08b07f70ac41fd82350a76154e31187811f7114ee11a83fb0aa614ec109c6230f02084c76d453b846a0fec329902f1d8a0f2c220853b1e420c042cd822923bd194e31183fa8aa71d9c7db8ed90c4641441e5853b064e3cc21fdc3fb05e208d4062807507ce3f5c7c789ef1d5d0fee11a876715323faa11ac2b1046909b6286892e846b022c2a982350d4210bc32983f10ece030401f826d07f636dc34384410aee2ae2136c1a104da11b455380290cf20134701426d84da367a343cd8f043a36da2a9c08b07e21d9c11a80c10d4200fc32985530ece1a1c0268e348d0f01343b38d8d1bfe11b4177859d154d154e0148767154e11b46da85531b3108d6045842f0ca608d434386b10796472c28f853b0932316476683271e491a1e3b38fa91d8e0f2c177853b14ae3c8a11ac42f0ca61a1c11a86b184da3eaa11ac6870c4640ec76591cb0aee03c411a46878ece1cca269c19b09a5194e3b3868701822a641f886a1007e1ac403a800f0026) (ReplayFast.packedGroup 6 0xc443888fbb1a7a174c18bc7eb016f0f9c05b431589661692188c01d00861c4431086611f710c362118c58853b126c148c02b0eb60fe48e442458936218a021c4cb008508f603a843c844f0bbc45d4225893618ba0e2c6211e35064620385a4831f19dc0c84149804a10d418b85f5083a1d92094c23d02921b1a05dc755213215dc8b5841d215d010e1f38042808b0a5405d40438252010c00e804519f61c44727818f2232392c0128c1d08d611b4729866f1b0d063e022801d19f600943888e4f031e394431086851ca9063e2bc873d03ca382c2888e548087011400e8711031e286401584150fae1d5441587930086035411282270a22071478e901f0da21f820e2c2a90e52072c0e284d909820e844ac4227893600ac2638435062e0c42112c4111ab5010e8098621202e144478b850f0085063e0c785cb03dd063e3eb882b031e035451a8411203d063e1f786210eb904de134834f05c1011602281298e2200ea022c01d008a1c440948a1906b204dc0128a2e826f0d646818d01113a107c8bb412986b220045074045803a1c440948137008a39c40c78a191ced063e39e85791c2e07942888e78826f1bb40f74129803a200409b40d58936201202bc57d213d011601580251a0d010e0158128803b0f9c1428043008a3e6c00e8fb51e7e0d6444e805705fa3eb417384b90afa1f9c24c888701a9060e122822681ab1de43744045808600743b380451f4638b47cf80e105e23e7401b8d36808b0a142a08043008a038444e83e701aa0bf401d8e331a7a0d6400f9072808b1d9c021801d1c723f046db8d4301c23eec070801f0aea0f9c114803b008a433c24f40d58006114444e83e705fa0c3401d40bb8ad6007c000876f0ea242b406a80bf0176114c0d98085032e063a048c1970319010e50c83e70086024475c801d1eb6402c80887112012012c0c19009044a0a146e442258af6020c28141838af639346ab801f216212640c182a9128e19cc26786ac82bb0fbc20640918086024421d8dfa816f00ec1ac89fc81232864021843b1da2010c048843b1d9e05742bb82a90aea22740f7822905fa01d427e803b0f4a1d5c1ac816f016e12e20aec01d008610ec76b410da092013c81540d787fa013c761409180ae01b41548bfb113a15d40ae919e80af01e45fd829101ae0a4c16885748087015c021810d00ae010c00e8e5701c2393c3b380911c9619e4728410d850a361a048c057008600740708e4f0ece394430a8e5680870384021828505e21d9c02b8d5b003e404c6e6829d13ee06aa021c0e1012204341428057003a089400f83f10eb620ac1f3803b040e15d4114889d0552146c2e48499100a372c0219014821b024407082f100ae0a74086422585e2356433c8cea821b400401b8d548123015c00e80e105e2357c00f810d200e02441788d5f003e27dc80c410da0321d9c12e901e81230a146e8405780ae03841fd822507e208440488207021902460488a271bf908961088315021a0894154829d113a15d467e8e0d05fa08a455b84fc862b0a7472d40918ece000c7364057803a0384048831500ad03d61ac857b239e03d41734137855222742ba82fd0bd1015e1fd8211064a015c001810d0aee089433c88c7004e0a1467340578ece0fc46ba83e7113a081c01d813705fa10b428f8056864b1d9c1fd8523144e345a048c0e107f60a7400e8325003e02441f3889d00760bf44f243258422358c6b4810d07ce2274112803b05fa154468e4045803e011218ac01f055222742ba82fd0452152207ac0f502dd0c3e174852e847b19fc1b0422380320c9210fc46d204d011606a8044838f39440278e4a825f356c0278d54803b00742178a3507be3ffc726877f2012071c6ab812f2012088c10f8dc8844715e42368ac70a1a3ae20e3c12f003e1d6c41589d9201a09ec33785070cea3722097cbab1eb502c6004919d090202c4231409d9cca013c72c401d8bee04bc2178a35003a3eb404e90a91f5d027615491691e7e3a7c7d2871f0a1a0f043918fb11806088c69d401d838e02747d78f3f0e3e0efc03c847505220f2c00e412f885e28d43bf812f047a3b0c72c86a91ac108f621d823d1b2e167c854853b02be0f2c1de423d825e08f450c830f1cc61aa46b5430f85de11b4187803b02e609a41ee906b0a7a3992187c46d05de1c34283850d04f639946b689dd208908f67678dfb1a1e11b400f89dd0fb904be11e812f038e158c6ef8d9709a2374a097c23d025e087c6e9412f847a1534097853b05de0c3c10fc06b0552087c133430f82be37746ef850d0af20f042548de0825f365c2cf853b02be0ef41878315025d15361fa84b50876365a11ec4750479134603c84d088eb0aa410f919e847b286411e8ec30a760bbc811902502be15e42548a33204d08f629d815f08ea40f4767850d05de42342e3878d207e1fac4a4823c88eb11d4177870d0a0e143413d8a33208911d6236867f1da215e4563850704f63b4c13589d9104220ac42d856908ea192221dc2ef087515263ab84fc87970ccc1e5454181c20bc229ec01f1ad914ee5d5803a835740b40019002817b160c05e81aa8a0320a441f80050a6a15e42804539893e107485840738b0a01ca186c30d144102468188091200d09be00282e5213a1fac283882904dd148e8298003203d11062208f9e8623))))) (q (q (q (ReplayFast.packedGroup 6 0x12f625e853489270fbc23ac5e70c4611d2024c071009111d61039107209d110e1f782070b591106312844084a3006c128437580360dd2220c3ef040e286419040498092082e13b830b04151016321824d009301c4024827d08090126024820e849b093487e443f8c720fbc3118625220e1104805843f20110946128851306fa2d0c224869709be18da1bac03518c6145c07c833521f2137451c849309fe18242df8a4f0a8906262f38ecc80e7045c13b827d020211f40c4807301fa10140a98442820b0d642bd83750eaa17ec3d181048887006c126844300c510fe21f847487f7008c1fd8d6d00e2004c1e6451b9ffe00fc6aa45118ece0fd436e81628a1f1d9c0a584d08a07369c6f28de1050a119c1c844fd804617ea27ad0d71d9510fe0b3901080cf019c3ec4373804610fc1b98a731aed13c60a586ba843f11c410f44db9b3e33c46f785eb1bb511d66ab8dc9004611d20b7c57902dd134e2f390388443169c11f822089a3188c3129028899f00c40148dfa898f00a40118cf2897300c40118d0e877b00c41de44a98062453a252c03122a10dbe018836e86b700c41ad44a180ce03a415b80c9039e1c12124c08903460922227c44f0c61127e1349066891f013c53e435786ae1902243c34501b1120668f8d2b0ed233fa23ad011201640342f3900888c3141c3da40c38cfa1d5c3f585fb05ce0ba417e895301861ada22ec6cf02290d5e1ab874888a70eec21d44418ece0fd436e900e887b00a40118d0687f700c41fd443b80ea08c41204437833602240ea80ee877701d413e856684330864471416d877606540c5873702d9109e018802d1e2903be03880d10192136c077424184ce090413144238062008c6b5441f8aee21f220ec02906e60bc4731441781c24002206c62301c240ba202c42709a50fee0148e6487f30ba428943e78a6a45b48d340738c0201ca1f1c48b09490f7e118834f10a10f2e118866a877b008c6b94285952a215c0d241d383a60a12024c04904c50ede03890d286e700a40118d0086c3184c2f285f8853b00a414e41638c4a058a192c2e903490c6e311862520950c5e128844908090c463129048853b00c420b42958c4618a2148c77d153902ce108862301663eca142c0790b0e0d8c0ca4245846201d42538267048309dc1b1808883cb188c312904e817b0f6405e41ab8ece06aa0eec3f70b8905863b3816081631184058409b83ee026a0c1c4510ca505f600885f082ef1d9c3cd4169803a3e4201bc0ab006d00fe228803e81831d9c060401d82fa007206ac0f906e502de05b801d1c56035471a87670bf9035600e80b71c5617f42178415016e00747158e3901aa38bc6f986f90a1a38cc88e884122160bc467b40d5816e38e420a801d1c561be471982b1091e233a05bc0b701aa00dc7d780e1088100de06a801d02d23e341f89107003a05a406a8f8d01c23e3c7cb85771d3600dc7c5899510820bc40bb40379f2e03847c782b1006e34d20bbcb2b1a6905a606a802902d2060c0bb81dd1f49060e7da81e503063eb20f2ce9f005215dc3ad8841132a05dc7d241dd8efe3eb43a9875b104a21040ee8fb108d6188c22d80bf1f65077613d85070e4613c479f81c98ad60da4204418387e6188c37e417781521a320b4c3f1220e05a4070855282d30fc401488cf0c46081c7e241678aee0722095c1dd0b79035605b801d10ca0074312812b02ce28d406a41678256189400e877f1f1d04ae312801d1f2e04ac24d857708ba209c84c81671f16265474d41678c422c3c59b412b803a189405989011f1d04a636a83130d8d048e1ae865081ab126c1488f8a817f15ac2bc84370dc102de0a580bf0ece007405b40bf87ea1b7400e80b2816f1a347c640b38c4a05da041cefb0ece3bda021c2251e710076021808301660074310814b1f4102ce02180831f3e007402180831c5a1c441f38f9d007618847d0851102ce3bca041c043016e0aa41428d83176e020c02180b70e2238cc236801d0bea33da041c0b7008638bc0418043016e38bc05f8e35016e010c67b801d0e2202cc2e983171c7102fe0418043003a0edc02180b70e2238cc00e83e700761cf42bc8e0703ca144471b40b7817e0fd436e8711055204a444e82850b9202da05fc01d00861c4409480bf1f823edc24d84f4817f035428883e70e2202fc0948043003a00ec2508123044a3c0206ac3e70e2204a400e802b008600ec417875b03ca20ac7dc80d51f8902fe02180bf1f52007402180bf02523eac11287111f4d04a650c8129003a010c05f87111f6e3ea4015875b105614547de86210b9a3efa094c169003a010c388818300760a74094812a830705a400e80430e2200ac091875b1082060c34187290da62564363851f0636214c77c4183853a04aa0b4c01d008602fc388816882531ca434186d3025105a61928fa6817f020c14280bf02d21c4405f80b7803a010c40087d70fd620ac05b8db71f7609147e140bf81660a14021831104820d8469f8db5003a126c01580430ea602fc4128295048a3ef40c18b3686c3007424d802b00860d843448db71a8602fc59b829503050d863a9882508a21a241f14241803a0c4424d845107de00ac02184150ea620941b08d3f1b6a02fc12282951f7a1bac30985f9090e09021b0c311003a1144192cbab082200ea188c01d0086) (ReplayFast.packedGroup 6 0x11fe3ea84799c7e02a423c447588ea11fa25bc8a51be9129e23b8e430aee092c33c8e3e892711dc72185770926361439f8827213226546fa44939bea120623b8e430a1a0f140908e4488ff2404723447581c211d223bc7671c7e052c23c44758c4238fa232c035013202da231c025003e3f840268e4088af3f540268e3c858f01341634351804a0d42229c5610a39113e037844105a62c5a225cfef088f18847f0444386860d1c10644418f9a462458b443f8c22180c2d280da884f09c471f42b3856642da20ec2f120211066164826683eb19f43698953023e174439386c9089607d2205c03108391016044912107950d863db856d20d50b262fc83ad046a095406c86d706c1031e063847705910fee7f2826b1b790f967e7826b1b710e7e7e68fe31c863ac40158842872f0d7c2054375862605d21b8c8b50226232a1b7c6770cfe09ec1b88497072e0a1c4e1418f8e52063a066c06f01990d861b0862686cb2ad405b435b809a02da0f5c035211224643f5850103d504de0dc8137048d01de25980770b0e43221a8c01f1c7d0a6608b810104d2119c89f4187806a3e9404c902a81030abc0dc8299096e02042cb8186818f1b942c886c306d245a40b980c713b50a461488f0701c20d6c78883351e0a3c1c3b38f0b1e120d442bb81211b421cfc50f8e7c86b70cd478380e106a204841ab43519e0e3c247828f0d0ece3c2c2ee8a0c866b3bc4783815b01c23c2417fc20701350a46783829101c23c22148c47f05621b2c3b3825d1e1501fe148801500fd0be63488462854f1d9c0018fea854311ac2bc887b0832168a12dc0a91fbd092e2e1841b0c750926177850d213a21f41a789431b7909162d08ffc807b03dc01e423384f63fa2116cfe9043f18847fe42098d8239220f4c26b227d0796283832a83a300541be8449066a163a0dec61303d219a20d8c0b70ece11fc7d441a384d2152c80641918a1a27e20c4c1671aad061601a803a80d3012c0be80690b2504e61c2806680830adc338403d839a00f40d880410b250356059803582b200d406a828123421fe407d82a103090396009824d0345035601a80e101aa062435d40d5806a038401a83f3220e03940c88625031203543118f751bc6413c3318a19208d039609c80e50069064609c818909a104e601a811704fa040423e847b00f2006c87f851902710626480803481ab00d407080d481cb0a741dd843b00260bdc36c824f01f6113c31a80e50465058e23d81bf032104e61e584b3094606fc20340d18336034206ac03501a72404083403581aa034c8e8828f006a1d84347804681a7035401a83f1220e04e201ac0d5006a034c35d40d582c60fc406a80351511058e01a81bd01ab056401a80d50ece0bc40b181891b363b2476e8d1308da442c4158115085e3b820c4c0d502c60bc41f880350c4607440c48623004600b42638d0914e634520c4c4710ece0fc45538ec709ea06220e8c2071b39058e3ea80d5806a03543128ed10d7619f4105820704b63b5c1de84e5053a15dc1a8804b0f16239a06ac4f1006b188c06a80350ece0fc40b1812105021e0480b8de920a21f541ab902f20ae198c06280750c1a09941b1861f01f60224125867b0d1608220b1c159006a1f5406a876702c641542068de920a201342868a811cdd058e3c0803481ab00d41f880d5220e048409cc7d5054503ee17b824f041103560ac8623006a0bc41f887d5220e03ec06a81390046081c1ba84d31bb104e61038d6681f7188c3b383f10d7a0a9c116876707e2081c6f640d58a1a24bc1cf84da806b056401a408793e64032034c06901d212fc0e840358416189401a808720464024288903d0a1a37748218663018a0a8c6ee903f1502058c1228e62810f082c01a82a3010d034e33e820704b60d92043c0350c4a03540438a1901f611b406981e52092081c2868ac700160be430540d38c46044482280d30026144c14e82e9050a3dc2069cd6d01a6411a07dcde51bc227cc6ef40d3a2161332043c0350c4a374c8159027043e03ec81285770bce116c014836f06b6208472c8013049a04e43b7807104d209f4833808703363d940698b1681f700d428740d59b923ffc808900d01aa27cc80540d588da03ec06a8a528347068c4f1824881f71a0423684270b1a0bfc07d8f5a841719fc30f800b000e43fc1058a670cc90be633e825b077610ec17c84a6848b19f412d824705f209121efc01308090d9600583cc85470a0433b860506ca0a8c30184dd0ba20f921abc28104f60d5c0f682810976111c2738640877b1874003800b0da643fc8de86c70a32129a1bac207220e40ea17cc2f70daa038a14ed0ff08a500d601a83ef040e058a01ac29d003600d4312837505021dec1e684c519260ba417c8071077a0fec1ef85fb05ca00a43f58e210f4a115a1fdc77b05d2006c26283ef220e140a1decdc91eb639342bc802907be25521bac29d07de081c18d403580360fbc1de862506ea07b43bd803505d20fec2328207208d0dd614e862506ea41121dec29d00361894806900b006a318c29b80fb01f2119c8088f5b084e163214ec3ef0c4a0a74311820720810916123827d04890a76312843f0c72006c1f7844104a20ef414e87ad08ea006c87f8da7077609121dec01b21fe0fbc055844308e201242498023005a0ef4240857706b2)) (q (ReplayFast.packedGroup 6 0x132c00683f107e611dc26081b50bbe05140ad405f8016048c199823110aa0222023c00b008e167c1998664808f011c02f804702a6028c19d833f0672004403183f507de02f42b0863e817b187434f40a382a60fd400683f10022050409e83c306fe18242f0405f8c3a0c4c36b8546808f167c0058047066619941a583430145011e2cf800b008e1994005801101d60c2c02e404780860fd4265815b008e11dc30e83f107e60f4405e805f007606d409c851f0a861b5c394858b0d8d04e61fa83f103860e6c465405f808e0f4405e83e107ea00341f7800b002246040b9836903160afc0d4805d00be114c1a481b6817b18740ed819d03c60da42c44047808e124c03480a304aa13ba051c3f507de055431f4047801604e413c822a8087010c023811f03720ccc1cb83ed02a602f4051411f855e03a400583d720e1032e00583d90272309205ec4ef04ea1874394862d0d8d028e07484cb001a13bc13a80a3237e050403083af063d028e00581d7027e032a023c04707e2041c05b83f100160a5435d87a70fe5021e0058c2504ce0eac0444061801a054c19d8140808f011c1e783d105f6011c30d8043008e0c64232861d0da6047c071864d03e9011e021800b017a018402380a3184a0222023c06107de002c1f98011010e02241c4838b071a029c04f80ed008e18ca043c0bd0086002c0a986d7068218c433b826304d2021a099d09d1ffd021e23283f507de0fc41f980330266189420e900b1d7240240438ffe82670ba405b8133042a28ea051c31302a6028a099c34111a6235c13988ae808f16e4023848c81471b5c1764061854a03ac05e801104a601841f7800b07e60b74051809f09c6170433d848c817b02f416582cf09f102f605e8089070e1942095c3e107ea0fbc30e8341036e1a742dd8708817b010c30e86d706261b242988465001a054c1ba8727017a05b42da80cd8b6226a205ec04302a60044327800d0c3a002c00880ed011e06a40c98259014e16e42df89a880cf187436240438022010c03380b9067a0cec031844d002202e419c83f507de1ada05cc6d707c20f441fa861d07e21b2439387070a7e157c2ac81b7033d02861fa861d07e201a425386c90e4e14fc11f86e680d30d241a584ee80cf188c1f8830907ea132c19183f10a86010c312900f1f660c04470812b09260d5446e404387ea132c1f880a10646019c0218623019a0de41fa83f107e61894807904f20820c042bb806911c5010e1fa80a100ce132c19183f10a8602dc02188e1026602e405e852d0a52402a05ec3f1017904ce311812b87e20fd4066837907e2002c2938e69188e1fcc35d40cd87e20c22021c3f507e20fcc02180cd06061f1c180817b1e5a385411b8f38819b0fc408340bd8c423c52021c3f507e20fcc18380b90f8e0c040bd8f2d0086385205cc3f507e20f5478d406788ca019c05c81390bb502e6033846501d20fd430e800b07e60adc0ec87310192272c380817d0b29019e23280e90016019c0e782b70191019e23280e900ce04e4066406788ca03a400880670c22135c099406788ca019c0e080b9001a0fbc00583f307b60fac05e848c8173119403382d10111019e1f783f3002225b403385c1034e055c2508089238a0b642558497091902861fa84cb0c3a0fc4005819b017204ac05b80e90192073c18e85e30e52132c18e80e9001a002c00880a0825702e40cd84cb001a002c0088099025603a406481cf063a028605082c506660222095c0990172066c1fa84cb001a002c1f9812b063a15bc1d983a7076206a40ca83a30b2504ae04c80b903360fd430e83f1001600443b6812b03be09e404440a1801605b40d480a082db0fd430e83f302d9077e1fa800d0c3a002c1f981a7031606341c180a70b6605b62c984450bae1b32095c3f50c3a0fc43b680990172066c006800b07e60d8c0b640b9833604ac23280b882570fd430e83f1001603a42ed80c9075e077c2f140b98336086430e812b07e20fcc1fa804b0d4a002c2418267184a0dac1d686c70d9a157429f85df0582236c46688e311fe23cc18080b884330fcc1fa804b00761b4446d84830431066e09c8465098e048c1184139801600440cd828302720992263c4c7050608c2263c00b04ca11bc1c3c381070e047a162c1a7058a019a241c00b04ce309413183a7090507e646f88d503f2236225dc46b1fe50fb61f684a7867a0cec27743ed874e00441f680890706019a1f4c0e900160e0424983e90ce20222249c343068213ba1d7c00b075e0ec40644481914a3aba168c2d102ad11fe6258ff4804f009c016847688f31914325820086ef0ddc8bf447788ee392415084791c7e18840c78e4688f311dc2178e4888ef38ec23c8e3d08ea390423b83f109260bfc05b447788ee390c23a8e410aee38ec23c8e3d1c7e37d44ca883b106e20943de873f1b0a120405b8191109a1884218822923be391a150ce3b1c8a129c03d84771c8611e471e84751c8211fc05b84bb1c7e0a84377887f1be912ee23f80b708ea390425bc3f105fd11fe23c8e3d08ea390425b8e3f07e2124c23f44b788f238f423b84b71c85129e6c284791c7a11d472084771c86129c72484bb07e238fc12586210ad615e472386e106d2386a25dcd8508f238f423a8e41094e11fe8838e4888f311fc23c80b708ea3904054809b1c75) (q (ReplayFast.packedGroup 6 0x7dc7e680e1054d0286099902480cb0d3c0c98195032e06cc03282df0249027e4ae8e7c812700cc25a408788da170c8678c2080fb2a4c03340698056019e040847680bb017406e4061848e0abc227405d80ba3e3c0348fd700ce044c6df8d4b08c6021c062807d1fda09ac030906a810f01a47eb81131a96019c6df80a71fe2118c7e581fb1d5d01f60348fd700ba0fbc1038fef0226111c30680750cee04d44b286d904ae0f4c11a406981d63abc286805d1f1e3f2c36f80cb0f8a1fb429580c480bb021c04f80a11b7e01f46a580931fd6006c1f7806912d213140f680c50ba61d6c3aa86210fd621043d18fef21ae01747f88fcb01ea3c22050c067010f3f5c06e8eaf017a022c6a580a31d5d01a60348eae80bb01747f080a1010e36fa050c3e3020501760458d4b0faa0172043c08700f60d5c1514087810e3fac0f680a080d301a47e540a180363f2c0898d4b00ce36fc1f78eaf014e3fc4052847700e20edc30b80691fc1019e00c80a100cd044e17880a11fc101f603e8250820712047eb40ff860a149c0178353163a040c59340eb81d63f82076c80108ed03ae24080dd94323faa065cfcb0a1a0bbc1bd8ff1085e02f64528fe081471d9c7f5850d140611dc00f875b1712206c28f80a30801027e3ea8fe080d322947eb807b013e0744034409f80f6352c04f83ef1a9602f403d80cb08ee091c1578207089e3fbc84b8f08817b031406e85070a1a3f5c5a1896903f602f206ec0c5051a3fc44528a351fad032e7f6802b044e3e3c03d80b91a96027c05280bd814e3fc205cc0130539029e1f7842f040e112a052c01b003e041414e80c4814710c421a842d1fc102860548068813f3f5c40385f481271d9c7f0862102963fba043c0870d0a3fba043c767088d01a63108fee80cf10ac7f0405f8066262202eceaf0ece3fac7eb850d0dbe1e3c1878a4680230044019800e80a312ec7f5403382b200ca023c6c70d9a15741d0853e8067017c023804307ea18741f8801100d200cc0288153067a0d2c0aa808716b61b22028c0330ad6010c265806908ee02dc02383ef07e2002c1f9801101260174031843100a2027c7eb405180a23f847e5887f1d5d0176033806900be011c02183f5099618741f8801106820cec02e88dd1162056c04381130eda230a049c04307ea132c034847700be0fbc1f883f300223f6404984310f3d019e03480b700860fd4265806702763f32033c3f30996010c03480b700c20fbc23b804707e2019c04fcfd5044a3f7a033c3f30996010c03480b700c200cc2b5847700be011c1f8801100a210c4031833b00ba02e404340618b023f2a028c5a300a23f2475682491fc9014601585328067010c1fa84cb00d211dc02f804707de0fc41f980110066019c0a987af00ba018c218809300c2100440b909900a2112c88e91b31fd214947fe40939fc63fac24d8b5d08ce11ac161406189d614347568eb7046e3aba02ec05f07a20d24095806080a3004402f86d70c3a019c18986c90a3e1c9c0a9804307ea132c0348477016e01441e88047001a0fbc1f8800b07e604ac1a68063033e0ba421880d90c6206a402e866d032609a41a782010f821fa404984790e061a6c28382f305ca3f1a049cfed1fe63f9411b8ffa80cf01a402f83d1008e010c1fa861d07e2004404386d700ce024c393853f047e157c095806281270fbc1fa83f10e0e1c24008805f0086011c03480870dae187419c869e80cf004402f8043008e01a402880870dae0fd400683ef0c3a002c364833b00ce0ce419e8063031a06a4229869e810f0fd426583f10646150c1cd88e107e20fd4265839b0a86056c1ec83d107de187436c808706820d0c45a80630226232c0f185ff08a6036438d89a8810f0fc41fa839b0a86056c1f7861d017a1a742dd851d0c0215940f1837080d3017c1f080470c3a091c0dc83e900d2024a019c05f008e010c1fa84cb07e200cc08f80a10a86027a019c043008e017c05b80a3099600cc1438087090e07e2043c3d107ea003430e83f106920cec09581410d92027a019c043008e017c05b80a300a2021c1f083d10c3a0044019805d03f20d240db80dd0d3901761fa83ef0c3a002c0088341068a017403180ed014a029c0d4814d08a61a6a052c3ef0c3a002c1f99109091a16e434d4033916e0ca41f083d1001a002c01982590196236c05281f3068a017446a88e311f60afc15c839d0aae063414b8b390fbe078c845810f029d032e30e86d901c5028e30e834b06860d1c0fc8093850e038a043c3f50996003430e83f1001600444a18265032a064c049808702a60cf4098876d013f0e6c47b40878c3a01741a4834101c5014602f83d907a2011c02183f50996003400583f30076012c256836b0372099c0438153116e05d4028833911bd021e23b815b03b61d02028c043008e0fcc1fa84cb095a012c02f83d907a20dac473836d016e0fbc4a1800b08de09a419483f1002201ec0198147010e22fc07f8051073e3aac75b8eaf078a3aca043c2e900160f6423783d106d618740d7832d00ba0d2434e405f86660fd4265804300be011c1f984ad009600ec005801100f600cc0438283184a032c13283a9016e0e141c088fd013e22fc46f81f90b5e0cdc02a88eb116e15541978376810f0224005823104ce120c04383ad119a0f2c33384d9113e) (ReplayFast.packedGroup 6 0x15ec05a40c98efe020473540b5810603e401b80b5010237ea05ac35905de16841bd87eb0a0e1e94851909f0102362a01bc5f7016a00dc0648fad00ba40247318ecf01320bbc82181a50fc61ef415a8200819300dc05a8083001a15e406480ed016e3e6c0dc834f03d61bf2076c00501321eb401180ed03124042076c125000a1eb42bc80f701da0bbc1374125800a1eb404c8ed702ce12e2076c09901e21e2a064c5f71f1a3f240628e3f122e09ba01bc0b5006e03242fb805d20123b3c04c8029020a410a064c0c9000a00a43d640c98af217dc7e480c504de28d41ac8fe8816b17dc0028009006a01747e48ead079a3f9403687eb012a083c174899d05c9025601a826904fe36f42389067228e14d2041c005012a020c01a80b503e23c1205ac04f010600d409a8621024a020e05a8095027604f40418f2101823c9a041c13d012a04ec06480831e3e06ac178801d0af234745a4813e8107032409e80b5009e03040418a8305de03b400e833481db026479783590b3a17ea064c13d016a0324060848e819302541dc813d02763c7c37882f1003a347409f80230132233c79240b5812a3c4c0278139016a00740a340b5806a17dc7814095812a1f6c0a28009016a07bc785814b047502d63128144812b001414e8141000a0024076824703720abc1c1817f0c0e032405a84bf05a60a4c04a81bf082503b600481ef028a02dc0a380ed0c4a39f20a3c6251e0503b600481ef0fe618940764125806a0492057c27d015d0516002842b0bee04fc0548144824b0014092813e828b188c7964141800a00241e6813d003a04fc002842b001a188c1038f2c827f0a44781413d803a18944de823a827704ec2fb813d027e188c148413f8bee188409ec0e11202141209dc0e11e2a24040e241399e321d9c78a41358bee3c2c0a58f0e8267020405b41319dae41340f48de48257183c7ec412583e2007208fc2071fb9016e7c58fdb1f8e047c02d8fd4823f13a42288f8b1f8e047c3d7812102470abc03a87e11e0a1f34755849909ee27fa08fc9730242047c7ea412188ee18847ee880d0936114434490af017e3f7a08fcfdb1f16016c7e34119882211da089c6db02be0424310805d1fba104423b867d0372091c1c1836b074e0eb4588410b8c4224047ee41099f8e0d6427481091f16020440687b71d5504261ac81090f4220ec8e789010a4a3f72084c57b02b236ec84f8eaa8207038402e40df8d7e115a02dc0df00b603d604d845103ee1d9c20a84570d7e02fc3d7405b83ee2834286805a81bf026c22882f11a8e013423580df0d962a9a001c76700063f32075c1f309a901b6414883f13b20f9c7ea406581ca3f547e481211f1a13ec02e80651fd215dc1248eac80cb01947a680e51faa01b4027807b01d6024c6a440eb858e0d42072c48b04460fbc2b885ee80db01b402e80eb01ca3f52075c5790eb621044ca8eac80db28647f1848500da057c27483f3220e117c17c40e5803206b4059c7ad00b9027e05986f30efe027a01fcf9d1a6e00fc7cd40b3813200d4217818f016503767e6804f1f8d027e8c0809f01ba18840c78dc481bb017406e818f146a17b404f40dd84f6141c0e4887c818f351c4978ce8813f10bc3798065946a3f540638f8d21523f8c0328dbd04060a3c02e8ead0c82119c0134065a1521b6c04f806500b9027e51a8fd5013e3f8a063c0c702a23f8a063c1f701ba031c02e40dd946a3f548c08dbd013f00e4756409183623eba043d1c908ed01961f98178807311b4013c50d08ba3f24013847700ca013c7f48075077605640b9916906d21ec46de826904ee0ed4549808908663522013c03900ca005c02784510a1a21cc563851f0ad60e546398499004e43c478381cd0fe20af44ae818106860b32032cf8d07ba044403240398a1a36f401c8f8d07ba107c032c26902e63fa201ccdbd00de114402783f709d2021c6a480391e0e009c84b863b1fce15ac03280c2807336f40438d4901223f940e6850d009e107c439803904650246037850d009e2b64598887d102a206c010856b0ee21e3c7838109039a0242043c06f08a214340278013013e003c1268fe515b22cc443e8873102a009c2b5851f104a056c3f88459039a25740c084990599009e02e80271e9a01bc087850d009e0fdc0108d4900be36f423680871f1a004c007809f049a1244476887322360464459409f809e017c6de846d00de04447f4823301ca0f3c0e783671936062a043c46d0a1a21cc201811910361e3c062810a804f143402786ff0e4611b401380211b7a017c6a4405b9d36021c73e805b01363aa202dce9b00b6364413582da80b711ac02d809f149a342a04fc399004e2a9a043c415021e021c74d846b1d52037c04d40879d5a1d9c758805b07e211ac2288aa705e2342c00f847721e23644043856b0af215dc7468eb706d2027a065c4a9005e2d0205ec0bd00b9031675682ef1f9102f67f28dbd1d5a27547c640a780ba11b402881211b81028e7588fcd01463f8c05e834f014d02f60dc8477239200ac02e863d227d029e17787b705ca00ac3f584770eea127c12340a58c423fd203ec07d146a3fdc1ac83f90bf501f66a6801b07de05646e087570fd601f410782e9034a3fdc86b8ff50faa312a03ec269014a0174080846700f902961408ff304d211c489f8eb08147)))) (q (q (ReplayFast.packedGroup 6 0x142158207020d020e2fb803709d2003400280dd085601f67e48621016900de558803680d300341038fe6806f26f4041807d0bee00dc0478069018202467d780351fc501a62fb806902563f8a047c031021e03f42fb8eb1006a251201bc07d000a023c01b8ec708563b42047c5f7010601f406083211fc5020e2fb87451f9901f631285f7137a0292034ca19006e00d43128090806f286401b900303ee00747e680050c4a10ac805403783ee007401b8fd903ee0074307800d00a9018e3078031021e001433e86d30e4e08843644041800a11245a184ed00c500de1938031810603e401b803100d200d40478069006200dc04180f900823af431283fc808301a401a8037010603e40208f9f01821eaa020c041010603e401b8069001a188c039c2072039010617780c1014201a404c807d006e020c07c807300824122050c069010603dc050407d80d200c401b808301ee03e403e8f6901430584312848e80fb01a401a8031006e020c07c807d011f01cc81280e1035501f6034803702ee023c0bb8069006e020c07c865902ee01a401a8031006e020c07c80731f5e0264177859d0b320432039c62500d300c401b85f7010603e400680dd1fb2030402acc4b040e3fd2020c5a106b21fac17082bb0d3100c604180f9006200dc02a81690bee010407b8f5112fa183c7f18117020202c413484671b8201a489f40558bee020c07c804100a600dc0188ff30c1e02c40408dc104d60e7a018c60f006e00c403e80548063020c07c8041006e183c01a813300e600c40788a8280fb020c07c80370c1e010401a813300e61dfc3128a830b324122039c08301f2183c01b865880ab189453e40418c1e00dc04180f90082015401a87aa80ab010401b85f7010603dc07c8fcd1ea201740b4807d0bee020c07c860f006e3f8c0158477108e03dc7a88fcd12fa001400483cd08d23fcc6e0847100aa3fdc1ac8a951906015a02ac5f7010603e401b860f1fc6211c01583df08ed010630780370bee020c07b80f9001207dc01d80551fc625f47e68073108e00ac23b81b9048e28d41a78383095a08141b587eb00821e94074909f1b8101ce01b85f712fa020c07c8fcd0eaa1fa42d08a351fed015601b808301f2183c32c8037010603dc0fb803b0c1e0154039808f8c4a2a0a039c60f006e020c07c80730132183c01b808301f20c42039c2ef06b20a143db846706fa129202ac037010603e430782ac806f00dc002842b00a9016601a835a80ab015401b808301c203e4027803506b6026407b82f1007620cc02c9001169204ba02cc03506b60bc404c804f00b21e7446387eb004634342d08d6880b302647628d6320620bbc1ac84fc80ab17dc0278037010601547c580f71e96002400283cd1fb605646dd8103082a060c34a8d47003e115a02ac5f7010603e406e8037009e03842a0805d01ea351a01bc04f0bee003401b80a1015601540898fdf21ae17b202ac00d010602ac02a80a1006e17dc07b800900b201742b987eb00e6104423b81b9048e0e0c51a820706d60f440ea80d1093230dc1228fd080e702ac2fb805900ba028401b80050f5a009432b8d0a80b302ac01b85f70c4201640548eb480b300140558055010603e4040849508ce00dc2fb8053054200ac05880a100b236e41f2913e80b317dc02a80ab010600dc07c8053010220d415040558012001406483cd015617dc047805d014200dc02a8411054101560648159001200141e680a1015617dc047805d0af201cc027808303720d3c02a8eab1fb636ec61484bc80ab091c13b81b9069e00241578c2502b2001413782e9041a060402a824f0111015600482af184a06e400283d10082075421b805900aa03441458142819302ac2fb808f00ba028401b804f010603dc0068009016e3e2c15781b90c3e30945878a35186e0dac24c81d50c0d023e04180f90266032401b85f70156020c050862101d6040423e811704ee09f40028009011e08c4202808904ce128c88f83ab0e5a101a047c11704ee047407b800507a2110c04781e1028612cc59c854f136903ae027800d02123f7486b8fde8193020c07c8080811f0014075911080e702ac05080370bee020c07b80f9001a03747548f89011e017408b8101016209a42338db920ce44fc3b98025005642646a2847500e63f4c3dd80b5840e3f42047c0ab0bee00dc04780a08157189401b40a1806e18942fb808301ee02844de8f548143188401b408f810603e406e80050f5a009432b8d44806f17dc04180f7006e3d3439c808301ee17dc0c28f4c806f013c2fb808301f200dc7ff8c9f01ae3f5401a81871f4a15ec1ac85a105de02843f587e70a12142c3d28829110e1ba404790230f4e0a140b7849d074a130c0f3408f809e188c4809028806f17dc04180f9006e014c05580351f923ab408b810104d209fc2338dbd20ce0a643b987a305563fa4040810108fa002421f811704ee09f401a80050542156c138812d011e16143ff824d011102ae04180f9006e014c2fb8005001204cc0558fc91d5a020405884950fe60fec6de84670f0502ae04180f9006e04cc05a802901561dfc0298005092a02c4233847b08fa04c43a9877101923ae48068dc904d6419a064c0290eae1fac041862306b2041417382891da902d604180f9006e02d40408e4c816b020c07c80370192) (q (ReplayFast.packedGroup 6 0x4e009871114320064009871114322404052401981c23f8a009c71100260fcc070807c8027038401680190082004c022802f000a045c13b827d003601e406d81591b7a43fc0b180891d5a074c14c8f4c808b006402080130f723ab200cc467005a01e400c82810cb6461c13182650cf603ec1d44019805a05642338101005e07dc00b80450c420fcc00c82071b8900661f98473003101166de84731fc90106002802d0082011401740418082001403c83f3127a00b2020c9010c4217d46a8402f805a07dc00b810b1fa9004e00284e9005a0efc00981f70036005c1388066805b00b42748132805b13a4070808108ee00bc274808108ee038403c802d1faa3aac40087f2805f07dc00e80a9143211fc0fb801d005e1d5c0548079008218843f98eb4808307dc00e84e9010211dc0178ead018a0d82017c005096209c2006c00d1fa900b6070802d005e3ab2016c3f7120200b201bcdbd10fe3642017c50d0ed6038427b8fc8805b18847fa8fd11fba21fc75a4019840e3fe2008c02d00ba00643b38fe9002200dc7ef401980823fdc75b8fdf003222947f440199fbe3fdc75b850d005a017400c802e805b00b4027404580f20fcc022402d9202087a00cc0050b5600640418767005a3fda037c06f088102ae1b984228127024c120408381060822050c40d09a1027604f8428812701d4057408f882a032a046c02306a1020e232843c80ff00cc1c94043806a010a03bc005012501a600e85d480c7114405f4011882a11447f4862100223ff2029d14908b5010602980410459014e1fb825a808b006c0074041808a01740208ff70562354c02988e91e22008412e4053808a01743ea8f9701363f4a022c045009f03847f4404587de081c10f40418ece3fa401bc685043d00c6002815c805f24bc6e340119fd200446e3802f005611dc0128d5300ba19f40dc824704d200c47fd82070da60b6c15280e31f2e07cc1de4031805e00ac23b8071055e309401284191aa500be02e846d00f618ec3ad82071056206c4308a1907fe002c003816508b212b47fd847709320f3430682af037a091a008c06b005e001401280111aa500be002805d0eb6206c017805f055e354c8b9843515f23fea017c75b10560ccc02e84770936059428a90af08ce3fec50c8207050e12b4003803301e6443a00cc019005e3f7a00cc0190ece3fdc0188f57037602ca018c005104500be75b876714263fda016ca031d6d005e006804d016e005c13f847704d20a04070805d05e20774016801f152636445988dc2805b33a41368d0a802f02dc23b8017005a038402e801f0eb621044158031005e05cc01b846d022a3adc59885a91ff500de6c8821d1b8d00c62bc863b095e3642017c05d0ece369431d842f095900b6081845105e2031c2868d0a802f001405b83f100d62812006c0e1001301743b38fd9082a00246dd82f11a8e00342bc87af1e9645a41b4804508ad003620a87671fb2037c6a34009800a01743b38fd907e201ac25a800f1a8e005c1ad80f51f8d001656d804f001a0014020842b005a17dc01880371f1a00bc41e8008806f001401b84e90062043c14e80fc809f0034020802d0bee00c40878f97009e354c28982f7062d013e2fb802d009e00c401b8005008210ac7f48527010613a408780ff09c2018c7fe404f8bee00b475b400d805a17dc01b804f001a014c12d8ffc80a718840294009806200dc2938041005a17dc002800900d10036018803700a6149c020802d0bee0014004800d00d346a48b584f30a0e01742b58413080e0c54864400d805a00c402085f7006e13a4087800d000a01a402e807f092a058c03b80fc80d321043f680370062003401682070a4e17dc04182370aee11dc0dc834f040a246475a4053800a0104215802d0bee00dc0188fe9011a014c02e857702ce352430c8068811b17dc0028041085600b401b80830062002475680c50fe620fc034830501ce27d451d805d0a0e428c1fd4041805a17dc01b804f09d201047ea80e1011a2b6c3d7408d806200b401b804f0bee01047ea85411a8e008407088c71fad01062fb802d006e013c0068621023d00b6046802d008218940418037009e13a406b87a7009a37e2046c02d008218940418031060200dc02784e90fd60b8c174862301ae14bc76540418c4a00d40418031060200b4020808d006e14843f5809909d22aa4134808f0f4e091c04e408f805a038441f8037009e0bc46b48d6322d61e9c28f898719f9023604182ef0f9e00c2020c037009e00c405b8fa50a82261c69c851f165100b601a803709d2001421586250082023c69d8449026600b2020c08300620234312800508560c0429082ef0b362aa43f587cf045209a43c680410f4e091c67f408f806a0014215803700620234312800d220e3ed404782070cbd023e0418031060200d401b84e9024e1e4441c916b02663eb2046c00508561894175402d80621e142838625000a10ac0418301006a00b47678fad0a420bbc3f587e3011a1e343de8d6b02360102016c005085600b4002840f08ce1e14283803708ba189401a8e9f01323b5a016c005081e119c3c285070856020c0188301005a00d401b845d0c4a2c74041800d05de441c7da406385fa018a041c037009e13a400680830c4a188c0478fff082e013428d81c7019e1afa047c083001a) (ReplayFast.packedGroup 6 0x43c080a08003000c01a843906ca038424480030c460bc4055875700021fcc688400185e2188c05580010f7a08bc42680a91db5006600184b700b1005e3128002802b19f412381871cb2081c0b880290016408c1328577069e118419540138aee41ac17481e512a500462bb82db0da640343a780d9086208a42e191451b92119c2f9400f81321894014821b042e16740fe82e90f861f0441f87e905ce0d3c0dc8e6b08161fbc88e400d88ce17cc18d400994320202003c7a9000500161038d7080070024001800504720aa444e8007041e07cc130400780060aa461f8005047209f400340098536000a003c089000a0acc0014005803a000e00780050012000c009805d000e126424d8477008a06e4157824706ba06f2003c00f000e28d400b8010800f0014004800f001a01d40038003002601743ad8689215e20ac008856b08b219fc4b98369013e1c04017812100fe0772007c00d000a00240038003002601740078477093600540ff86890022052404f8a3500b500560038003000a004c02e800f08ee126c0068689215e018c008400f800a00240038003082a2864009805d002a3e244b981b9055e0044007834f0aee3bc429389190ff642547ca8b0f0e3a0bf40234015801a002400380030026017400a897303720abc008834f0032006c00687b71cf9006e2bb852722d61fec41c883b10821c7440e88250fda19ac1028499095612fc21284551a1610c421a846705ae3aaa00cc5771a8a1d8c7814015800a002450c801312e6003e0e6807503720abc123804f06c603bc8b98b190f9a0ccc15f87d3097e0224016800f231a164c30e80cc801b0024001802b08ee003403d801500c2023a00ac003005611dc002800900ea001c50c801300ba017c00a8fc71f1625cc3d78122802b0034009805d000600ac23b8009000e25cc008857704950036001802b08ee00140048075000e1054006804500be36e46dd80371b610036001802b08ee00940028d351a1635141778136800b003400480070006004c02e8159002a11dc1dd802b093610ec21980190036000c009805d093600ac00480751432351c00290af06d21eba00dc01300ba000c003800d02b2005423b802b093600241dd843b08661c6400ccdbb0afe33a200ac159001201d40038003002601744b982af048e0044049828104ee15dc219806f011e1f8400a8da0801b002400d829c80130024006820b0021002600380030026017401d8119001a00440018013007619fc003805d00e206e4157824706be0064004872903960b5409486648013004c01d800d002219fc1b78007002601742bc80030a721884004841b08420a7c7fc40198d261264390815b220d003600380030026017436d8225001a11dc03881b9055e30941b583ad0cd612641864017800e004c0b3805c801b001c009805d0176000a003ca190006004c02e800700d601c46e08477239211b400c8fd8800f001c00680168033000c50c8018802f001c50c800300263f6400b83cd014e007c2fa8d4c803f28647ec8013014e000c02e84330172472423b8041008a012424884ad009623ba00bc01f002e286401080771b8100860018a1902d2004c02e846d010e000c50c801300ba06e4157824712e60d7413486211fea0b6c1648ff2802f007c50c81690006004c02e8f51002e370423680a2802f01140198016803f28640038003002601746a685f508ce11b40288dc106660a1c12386fa803302a405240079432001c001841500a9005e0af805d08ee274c88384ac802b004c02e800312e600442bb87e10bce3c32006c3ef001d00260018621166e3f72001c01300ba00340018015002e00ec00f8009003215e41f88abd0862064417f8ea8803f00640018013002a005c01d805d0af200341f8804d08ee0ac417f86bf1a89006600a835b0019005e00a800d06b600341f88075001e005400f801102e60da400b856b0032025c1c7809c802f004c02e800d0006013423b82f1002d007e009805d001a000c026847705e215dc00bc6bf0f3a35143f98d0a8007005400680130006017200ac00d002a005c50c804d08ee007c0458d4c802f00543ea8a19002600240538aa700b900560fb87d5002d003650c801300ba3f8c7568027001a00847f28039002200c47a6807501523f9c7e4803d1f1a05646de80150bcd00f62bb84f7108222348b586b50d5e2aa44d086e8806328647f18039002200847f28027001a3ab4009805d006201b404a8fc90fd60c9444240318026017450c8fe3007200442bb8021004e003401880bc8073009c51a800c8043009c0068a350072119c013800d07223e34009802100223ab40728dbd1e9a017401e80570f421f9c1028fc8807b00847a683591f9100867568027001a03940098a1900ea1e6404f8f8d1f9202a4264801587de003c00a8d49011a008401e8f0680733ab4013800d01ca36f4009805d14323f8c01c8f4d0f32027c008811522ce02a4415851f07361d6c034823d084d00e6009805d0af206641e3853500a6208441382690ede1e8c042909f02d60d3c05682f508ed009e7568a191fc6004c02e850d004e3f940328dbd08da00e437b8f4c804f143423583c1004e3d32002c00504bd017e00287fc809f00141214045800a017a020c0051539003e002800e805f00140ca402d800a063200cc0050325))) (q (ReplayFast.packedGroup 4 0x4c00c800f000a3722007c0050036001c2368eb9000e000c08887b90046003c808401b80060014069401994320056002900a802700147ff400f806a026401f400b806a02647d040058002084400140018006005c000800b0d7600144808ece8017002c00c40059432006400b8001000a3b44005c2ef003219740014005800a006400180990002005c0d08ed6800b000c00080050aee006400586bb09a203c43df400b8006000400b8019000a1144103800b00263b0c00a84cf056a003a00ac577006a005c31d8d970666010c3ad86d3002e210440d8861223a0ffc2838ed312a61a8c06c40138006000400b8019000a15dc07884f71082265400a8269002500160018001002e00641f78623040e1aec17781670662001200cc0170002000c01a80d5003202a47d240199432000c01a801700023a7c05b809100321d347d64019802e00040018035016e006c6d980451a76008c00c401b9432114400b80010122000c01a8e9f0a1a02dc236841f0dfe3ed44b98184803328640018035002e000474f83f701aa02443df8b31018615ac2bb8fb1069e10247da4001800600d41ad8003000212dc00d801901c2084a00dc01901c20bc431180351a7a02dc7508fb9130e29cc52e851f1df21e5418081268033038450c86230f024142000c0030032) (q (ReplayFast.packedGroup 3 0x4c0079016802715dc1129125215e001c28f84992171003650c800b000600d480e8fbf001a038404d90508003000c31180130006084400090048027000c01a8017000e0d6c00182110002188c0098017002a005c00383f101c21d7200ac003042200043118007002a000c04c83f10792081c810401587e2081c75f40139432000c00b800707e20844311800100e5004600b8761000d003e070800d802e001e00380a900060014083400b8c46000a003ca19002a003c0098003000a188c00d80070022002c35d904f022227cc0064011800a006c0038013000a000c01a8f9b1d7202642869011078a00440d18110801f) (ReplayFast.packedGroup 1 0x867d0021000600180350002002c00680051f420264810800f0012405c00b8615000d003e002800b000600d47d08099204200340008e550052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37554 : (runProg 6 (evenMask 217) (s37554,get4 s37554 0) p37554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h74 h85 h89 h116 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u122 (R u116 (R u113 Z2550 113) 116) 122)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s37554 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3613,(R Z7689 u89 89),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5132,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6238,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7051 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z263,Z3864,Z263,Z263⟩,⟨(R u85 Z1128 85),Z5287,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1957,(R Z6494 u89 89),Z1957,Z1957⟩,⟨(R u122 (R u113 Z2927 113) 122),(R Z7179 u74 74),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z472,Z4720,Z472,Z472⟩,⟨Z1374,Z5720,Z1374,Z1374⟩,⟨Z2133,Z6740,Z2133,Z2133⟩,⟨(R Z3157 u117 117),Z7319,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z657,Z4942,Z657,Z657⟩,⟨(R u96 Z1546 96),Z6026,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,Z6883,Z2327,Z2327⟩,⟨Z3394,Z7472,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R Z7732 u89 89),(R u1 Z90 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z5163,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u51 Z1784 51),Z6288,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7073,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z295,Z3883,Z295,Z295⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5375,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R Z2002 u55 55),Z6538,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u122 (R Z2997 u114 114) 122),(R Z7207 u74 74),(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z531,Z4763,Z531,Z531⟩,⟨(R Z1409 u89 89),Z5809,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2193,Z6771,Z2193,Z2193⟩,⟨(R Z3233 u55 55),Z7354,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z694,Z5013,Z694,Z694⟩,⟨(R u32 Z1579 32),Z6066,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z6919,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3445,(R Z7520 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z161,Z3706,Z7774,Z161⟩,⟨(R u116 Z1022 116),Z5203,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1854 116),Z6342,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2754,Z7099,Z2754,Z2754⟩⟩,⟨⟨(R Z326 u5 5),Z4200,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1218 32),Z5511,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,Z6598,Z2025,Z2025⟩,⟨Z3041,(R (R Z7247 u74 74) u89 89),Z3041,Z3041⟩⟩,⟨⟨(R Z562 u67 67),Z4850,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1450 96),Z5865,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,Z6804,Z2238,Z2238⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7403,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z741,Z5055,Z741,Z741⟩,⟨(R u32 Z1629 32),Z6130,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),Z6964,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3493,Z7551,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3817,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5256,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1920 u117 117),(R Z6406 u89 89),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u119 Z2823 119),Z7135,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z375,Z4492,Z375,Z375⟩,⟨(R (R Z1275 u9 9) u17 17),Z5677,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2071 112),Z6710,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3115,(R Z7286 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z621,Z4905,Z621,Z621⟩,⟨Z1502,(R Z5962 u74 74),Z1502,Z1502⟩,⟨(R u112 Z2279 112),Z6839,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3333,(R Z7442 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z774,Z5077,Z774,Z774⟩,⟨(R u96 Z1652 96),(R Z6178 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),Z7004,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3546,Z7597,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7697 u89 89),(R u65 Z28 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z5139,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1753,(R Z6250 u89 89),Z1753,Z1753⟩,⟨(R u112 Z2477 112),Z7055,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3870,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1134,Z5303,Z1134,Z1134⟩,⟨Z1967,(R Z6502 u89 89),Z1967,Z1967⟩,⟨(R u122 Z2973 122),(R Z7187 u74 74),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4738,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1383,Z5727,Z1383,Z1383⟩,⟨Z2140,(R Z6748 u74 74),Z2140,Z2140⟩,⟨(R Z3181 u58 58),Z7324,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z663,Z4969,Z663,Z663⟩,⟨(R u96 Z1556 96),(R Z6036 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2337,Z6891,Z2337,Z2337⟩,⟨Z3412,(R Z7490 u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,Z7739,(R u1 Z100 1)⟩,⟨Z989,Z5177,Z989,Z989⟩,⟨(R Z1812 u115 115),Z6296,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 Z2672 116),Z7081,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z299,Z3984,Z299,Z299⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5453,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2010,Z6552,Z2010,Z2010⟩,⟨Z3005,(R (R Z7216 u74 74) u89 89),Z3005,Z3005⟩⟩,⟨⟨(R Z538 u9 9),Z4774,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1413,Z5816,Z1413,Z1413⟩,⟨Z2205,Z6783,Z2205,Z2205⟩,⟨(R u119 Z3248 119),Z7363,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z706,Z5019,Z706,Z706⟩,⟨(R u96 Z1600 96),Z6076,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6938,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3451,Z7524,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z178,Z3735,Z7781,Z178⟩,⟨Z1027,Z5230,Z1027,Z1027⟩,⟨(R u116 Z1860 116),Z6350,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7106,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z347 u67 67),Z4224,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1229 96),Z5561,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z6623,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3049 u115 115),(R Z7252 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z567,Z4862,Z567,Z567⟩,⟨(R u96 Z1457 96),Z5872,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),Z6809,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7410,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z748,Z5060,Z748,Z748⟩,⟨(R u32 Z1638 32),Z6139,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2404 48),(R Z6983 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3500,(R Z7579 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,Z5260,Z1095,Z1095⟩,⟨Z1927,Z6414,Z1927,Z1927⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7143,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z380,Z4568,Z380,Z380⟩,⟨Z1307,Z5687,Z1307,Z1307⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,⟨(R (R Z3131 u53 53) u57 57),Z7297,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4915,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u85 Z1512 85),Z5970,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2287 112),Z6847,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3341,Z7446,Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5097,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),Z7014,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3559,Z7604,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7704 u89 89),(R u65 Z62 65)⟩,⟨Z936,Z5144,Z936,Z936⟩,⟨(R Z1762 u114 114),Z6258,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2481 112),Z7060,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z285,Z3874,Z285,Z285⟩,⟨Z1141,Z5308,Z1141,Z1141⟩,⟨Z1973,(R Z6514 u89 89),Z1973,Z1973⟩,⟨(R u122 Z2982 122),(R Z7193 u74 74),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z517,Z4746,Z517,Z517⟩,⟨Z1395,Z5745,Z1395,Z1395⟩,⟨(R Z2159 u58 58),(R Z6756 u74 74),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z3190 122),Z7331,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z668,Z4981,Z668,Z668⟩,⟨(R u96 Z1560 96),Z6044,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,(R Z6904 u74 74),Z2341,Z2341⟩,⟨Z3424,Z7494,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,Z7747,(R u1 Z104 1)⟩,⟨Z1001,Z5184,Z1001,Z1001⟩,⟨Z1818,Z6312,Z1818,Z1818⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7086,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z308,Z4072,Z308,Z308⟩,⟨Z1191,Z5479,Z1191,Z1191⟩,⟨Z2016,Z6568,Z2016,Z2016⟩,⟨(R u51 Z3017 51),(R Z7220 u74 74),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z545,Z4786,Z545,Z545⟩,⟨(R u32 Z1426 32),Z5851,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2225,Z6791,Z2225,Z2225⟩,⟨(R u119 Z3252 119),Z7370,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z723 u74 74),Z5031,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1604 96),Z6100,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),Z6946,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3456,Z7534,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z182,Z3760,Z7801,Z182⟩,⟨(R u116 Z1031 116),Z5237,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1871,Z6366,Z1871,Z1871⟩,⟨Z2780,(R Z7121 u89 89),Z2780,Z2780⟩⟩,⟨⟨(R Z352 u67 67),Z4248,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1238 96),Z5610,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z6634,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3078 u52 52) u58 58),(R Z7258 u74 74),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z591,Z4867,Z591,Z591⟩,⟨Z1472,Z5926,Z1472,Z1472⟩,⟨(R u48 Z2255 48),Z6816,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3319,Z7416,Z3319,Z3319⟩⟩,⟨⟨Z765,Z5065,Z765,Z765⟩,⟨(R u96 Z1644 96),Z6152,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),(R Z6991 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3512,(R Z7586 u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3832,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R Z1119 u21 21),Z5264,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1934,Z6422,Z1934,Z1934⟩,⟨(R Z2864 u55 55),Z7151,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z403,Z4620,Z403,Z403⟩,⟨(R Z1329 u58 58),Z5697,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6730,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3143,Z7307,Z3143,Z3143⟩⟩,⟨⟨Z645,Z4926,Z645,Z645⟩,⟨(R u32 Z1522 32),Z5990,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2306,Z6854,Z2306,Z2306⟩,⟨Z3375,Z7454,Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5104,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6206 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2460 48),(R Z7038 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3566,Z7611,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7711 u89 89),(R u65 Z68 65)⟩,⟨(R u51 Z954 51),Z5150,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u51 Z1773 51),Z6266,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2485 112),Z7068,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨(R Z1173 u55 55),Z5342,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1977,(R Z6530 u89 89),Z1977,Z1977⟩,⟨(R u122 Z2991 122),(R Z7201 u74 74),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z521,Z4758,Z521,Z521⟩,⟨Z1405,Z5785,Z1405,Z1405⟩,⟨(R u122 Z2176 122),Z6764,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z3202 122),(R Z7346 u89 89),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z676,Z4996,Z676,Z676⟩,⟨(R u32 Z1575 32),Z6052,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,(R Z6910 u74 74),Z2345,Z2345⟩,⟨Z3434,(R Z7512 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z148,Z3699,Z7761,Z148⟩,⟨Z1016,Z5191,Z1016,Z1016⟩,⟨(R u116 Z1847 116),Z6322,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2734,Z7094,Z2734,Z2734⟩⟩,⟨⟨Z320,Z4124,Z320,Z320⟩,⟨(R u32 Z1206 32),Z5501,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2020 119),Z6576,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3028,(R (R Z7239 u74 74) u89 89),Z3028,Z3028⟩⟩,⟨⟨Z554,Z4831,Z554,Z554⟩,⟨(R u96 Z1440 96),Z5860,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2234,Z6796,Z2234,Z2234⟩,⟨Z3260,Z7397,Z3260,Z3260⟩⟩,⟨⟨Z737,Z5050,Z737,Z737⟩,⟨(R u96 Z1608 96),Z6110,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),(R Z6960 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,Z7544,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z186,Z3764,Z7825,Z186⟩,⟨(R u85 Z1070 85),Z5247,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6384,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2784 u117 117),Z7128,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z359,Z4352,Z359,Z359⟩,⟨(R u96 Z1245 96),Z5652,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z6652,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R u116 Z3093 116) 122),(R Z7265 u74 74),(R u122 (R u116 Z3093 116) 122),(R u122 (R u116 Z3093 116) 122)⟩⟩,⟨⟨(R Z614 u74 74),Z4878,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1485,Z5951,Z1485,Z1485⟩,⟨(R u112 Z2269 112),(R Z6831 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3326,(R Z7434 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z770,Z5069,Z770,Z770⟩,⟨(R u96 Z1648 96),(R Z6170 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z6999,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3534,Z7590,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3860,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1124 85),Z5272,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1950,Z6442,Z1950,Z1950⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7172,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4696,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u122 Z1351 122),Z5704,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2115,Z6735,Z2115,Z2115⟩,⟨(R Z3152 u117 117),Z7312,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z651,Z4932,Z651,Z651⟩,⟨(R u32 Z1532 32),Z6002,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2313,Z6862,Z2313,Z2313⟩,⟨Z3384,Z7461,Z3384,Z3384⟩⟩,⟨⟨Z894,Z5117,Z894,Z894⟩,⟨Z1723,(R Z6230 u74 74),Z1723,Z1723⟩,⟨(R u48 Z2466 48),(R Z7043 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3578,Z7625,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R Z7690 u89 89),(R u65 Z20 65)⟩,⟨Z920,Z5133,Z920,Z920⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6240,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7052 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨(R u85 Z1129 85),Z5290,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1959,(R Z6496 u89 89),Z1959,Z1959⟩,⟨(R u113 Z2930 113),(R Z7180 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z475,Z4732,Z475,Z475⟩,⟨Z1375,Z5723,Z1375,Z1375⟩,⟨Z2134,Z6741,Z2134,Z2134⟩,⟨Z3158,(R Z7321 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z658,Z4956,Z658,Z658⟩,⟨(R u96 Z1547 96),Z6028,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2331,Z6887,Z2331,Z2331⟩,⟨Z3395,Z7481,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,Z7733,(R u1 Z91 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5164,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u51 Z1785 51),Z6290,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7074,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨(R u119 Z1181 119),Z5389,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2006 119),Z6540,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z7208 u74 74),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z532,Z4767,Z532,Z532⟩,⟨(R Z1410 u89 89),Z5810,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2199,Z6772,Z2199,Z2199⟩,⟨Z3234,Z7355,Z3234,Z3234⟩⟩,⟨⟨Z695,Z5014,Z695,Z695⟩,⟨(R u32 Z1580 32),Z6070,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6923,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,(R Z7521 u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3708,Z7775,(R Z162 u2 2)⟩,⟨Z1023,Z5211,Z1023,Z1023⟩,⟨Z1857,Z6344,Z1857,Z1857⟩,⟨(R (R Z2755 u50 50) u53 53),Z7100,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z329,Z4204,Z329,Z329⟩,⟨(R u32 Z1219 32),Z5537,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z6602,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3044,(R Z7248 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z563 u67 67),Z4853,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1451 96),Z5868,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2239,Z6805,Z2239,Z2239⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7404,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z742,Z5056,Z742,Z742⟩,⟨(R u32 Z1632 32),Z6134,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),Z6966,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3495,Z7560,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3823,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5257,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R Z1922 u117 117),(R Z6408 u89 89),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u119 Z2833 119),Z7137,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z377,Z4496,Z377,Z377⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5678,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z6712,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3121,(R Z7292 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z622,Z4910,Z622,Z622⟩,⟨(R u85 Z1506 85),(R Z5964 u74 74),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2280 112),Z6840,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,(R Z7443 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z775,Z5078,Z775,Z775⟩,⟨(R u96 Z1653 96),(R Z6180 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),Z7007,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3553,Z7598,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7698 u89 89),(R u65 Z30 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z5140,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1756,(R Z6252 u89 89),Z1756,Z1756⟩,⟨(R u112 Z2478 112),(R Z7057 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z276,Z3871,Z276,Z276⟩,⟨Z1137,Z5304,Z1137,Z1137⟩,⟨Z1969,(R Z6504 u89 89),Z1969,Z1969⟩,⟨(R u122 Z2976 122),(R Z7188 u74 74),(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4741,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1384,Z5733,Z1384,Z1384⟩,⟨Z2143,(R Z6751 u74 74),Z2143,Z2143⟩,⟨Z3182,Z7325,Z3182,Z3182⟩⟩,⟨⟨Z665,Z4970,Z665,Z665⟩,⟨(R u96 Z1557 96),Z6038,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,Z6892,Z2338,Z2338⟩,⟨Z3417,Z7491,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,Z7740,(R u1 Z101 1)⟩,⟨Z990,Z5178,Z990,Z990⟩,⟨(R (R Z1814 u67 67) u115 115),Z6298,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u116 Z2673 116),Z7082,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z300,Z4016,Z300,Z300⟩,⟨(R u85 Z1188 85),Z5455,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u119 Z2013 119),Z6562,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u51 Z3008 51),(R Z7217 u74 74),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z539,Z4775,Z539,Z539⟩,⟨(R u32 Z1419 32),Z5834,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2208,Z6784,Z2208,Z2208⟩,⟨Z3249,Z7365,Z3249,Z3249⟩⟩,⟨⟨Z707,Z5020,Z707,Z707⟩,⟨(R u96 Z1601 96),Z6084,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z6939,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,Z7530,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z179,Z3756,Z7789,Z179⟩,⟨(R u116 Z1028 116),Z5233,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1863 116),Z6352,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2774,(R Z7118 u89 89),Z2774,Z2774⟩⟩,⟨⟨(R Z348 u67 67),Z4232,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1232 96),Z5583,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z6624,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3050 u115 115),(R Z7255 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z573,Z4863,Z573,Z573⟩,⟨(R u96 Z1458 96),Z5879,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z6810,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7413,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z749,Z5062,Z749,Z749⟩,⟨(R u32 Z1640 32),Z6140,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2405 48),(R Z6984 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,(R Z7580 u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3829,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1114,Z5261,Z1114,Z1114⟩,⟨Z1930,Z6416,Z1930,Z1930⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7144,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z391,Z4572,Z391,Z391⟩,⟨Z1310,Z5688,Z1310,Z1310⟩,⟨Z2084,(R Z6720 u89 89),Z2084,Z2084⟩,⟨Z3132,Z7298,Z3132,Z3132⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4916,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1515 u89 89),Z5974,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2295,Z6848,Z2295,Z2295⟩,⟨Z3351,Z7451,Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5100,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),(R Z6194 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),Z7017,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3560,Z7605,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3633,(R Z7705 u89 89),(R u65 Z64 65)⟩,⟨Z944,Z5145,Z944,Z944⟩,⟨(R Z1763 u114 114),Z6260,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2482 112),Z7061,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨Z1147,Z5309,Z1147,Z1147⟩,⟨Z1974,(R Z6516 u89 89),Z1974,Z1974⟩,⟨(R u122 Z2984 122),(R Z7194 u74 74),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z518,Z4751,Z518,Z518⟩,⟨Z1396,Z5746,Z1396,Z1396⟩,⟨(R Z2162 u58 58),(R Z6759 u74 74),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z3191 122),(R Z7343 u89 89),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z669,Z4985,Z669,Z669⟩,⟨(R u96 Z1561 96),Z6046,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,(R (R Z6906 u74 74) u89 89),Z2342,Z2342⟩,⟨Z3427,Z7496,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7749,Z141⟩,⟨(R Z1013 u52 52),Z5185,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1819,Z6314,Z1819,Z1819⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7087,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z309,Z4088,Z309,Z309⟩,⟨(R u119 Z1192 119),Z5480,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2017 119),Z6570,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3018,(R Z7222 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z548,Z4812,Z548,Z548⟩,⟨(R u32 Z1430 32),Z5852,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,Z6792,Z2229,Z2229⟩,⟨(R u119 Z3254 119),Z7375,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z724,Z5042,Z724,Z724⟩,⟨(R u96 Z1605 96),(R Z6102 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),Z6950,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3460,Z7537,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z183,Z3761,Z7802,Z183⟩,⟨(R u116 Z1034 116),Z5241,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1873,Z6370,Z1873,Z1873⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7123 u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z353,Z4268,Z353,Z353⟩,⟨(R u96 Z1241 96),Z5624,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z6636,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R u116 Z3080 116) 122),(R Z7260 u74 74),(R u122 (R u116 Z3080 116) 122),(R u122 (R u116 Z3080 116) 122)⟩⟩,⟨⟨Z599,Z4871,Z599,Z599⟩,⟨Z1476,Z5934,Z1476,Z1476⟩,⟨(R u48 Z2259 48),Z6817,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3321,Z7418,Z3321,Z3321⟩⟩,⟨⟨Z766,Z5066,Z766,Z766⟩,⟨(R u96 Z1645 96),Z6162,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z6992,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3527,(R Z7587 u89 89),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1120 u21 21),Z5265,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1943,Z6424,Z1943,Z1943⟩,⟨(R (R Z2865 u52 52) u55 55),Z7153,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z404,Z4632,Z404,Z404⟩,⟨(R Z1330 u58 58),Z5699,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6731 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3144,(R Z7309 u89 89),Z3144,Z3144⟩⟩,⟨⟨Z647,Z4927,Z647,Z647⟩,⟨(R u32 Z1523 32),Z5992,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2310,Z6855,Z2310,Z2310⟩,⟨Z3376,Z7456,Z3376,Z3376⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5105,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6214 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2461 48),(R Z7039 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3572,Z7613,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3641,(R Z7713 u89 89),(R u65 Z71 65)⟩,⟨(R u51 Z956 51),Z5152,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u51 Z1775 51),Z6274,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2487 112),Z7069,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨(R (R Z1174 u21 21) u55 55),Z5353,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1990,(R Z6532 u89 89),Z1990,Z1990⟩,⟨(R u122 (R Z2993 u114 114) 122),(R Z7202 u74 74),(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z522,Z4759,Z522,Z522⟩,⟨Z1406,Z5788,Z1406,Z1406⟩,⟨(R u122 Z2179 122),Z6766,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3208,(R Z7351 u89 89),Z3208,Z3208⟩⟩,⟨⟨Z678,Z5001,Z678,Z678⟩,⟨(R u32 Z1576 32),(R Z6058 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2346,(R Z6912 u74 74),Z2346,Z2346⟩,⟨Z3436,(R Z7513 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z158,Z3701,Z7768,Z158⟩,⟨Z1018,Z5192,Z1018,Z1018⟩,⟨Z1848,Z6324,Z1848,Z1848⟩,⟨Z2748,(R Z7096 u89 89),Z2748,Z2748⟩⟩,⟨⟨(R Z321 u5 5),Z4148,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u32 Z1209 32),Z5505,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z6584,Z2021,Z2021⟩,⟨Z3031,(R (R Z7240 u74 74) u89 89),Z3031,Z3031⟩⟩,⟨⟨Z557,Z4839,Z557,Z557⟩,⟨(R u96 Z1444 96),Z5861,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2235,Z6797,Z2235,Z2235⟩,⟨Z3264,Z7398,Z3264,Z3264⟩⟩,⟨⟨Z738,Z5051,Z738,Z738⟩,⟨Z1624,Z6114,Z1624,Z1624⟩,⟨(R u112 Z2386 112),Z6961,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3467,Z7545,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z187,Z3810,Z7826,Z187⟩,⟨(R u85 Z1071 85),Z5249,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6396,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7129,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z365,Z4404,Z365,Z365⟩,⟨(R u96 Z1247 96),Z5658,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z6684,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,(R Z7270 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z616,Z4900,Z616,Z616⟩,⟨(R Z1490 u21 21),Z5954,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2273 112),(R Z6832 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3327,(R Z7435 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z771,Z5070,Z771,Z771⟩,⟨(R u96 Z1649 96),(R Z6172 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z7000,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3536,Z7592,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u85 Z1125 85),Z5278,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1951,Z6444,Z1951,Z1951⟩,⟨(R u116 Z2879 116),(R Z7174 u74 74),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4700,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5706,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2121,(R Z6737 u89 89),Z2121,Z2121⟩,⟨(R Z3153 u117 117),Z7313,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z652,Z4933,Z652,Z652⟩,⟨(R u32 Z1533 32),Z6004,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,Z6864,Z2314,Z2314⟩,⟨Z3385,Z7463,Z3385,Z3385⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5122,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6232 u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2468 48),(R Z7044 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3579,Z7626,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7695 u89 89),(R u65 Z21 65)⟩,⟨Z923,Z5137,Z923,Z923⟩,⟨Z1749,Z6242,Z1749,Z1749⟩,⟨(R u112 Z2475 112),Z7053,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3868,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u85 Z1130 85),Z5293,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1960,(R Z6498 u89 89),Z1960,Z1960⟩,⟨(R u113 Z2933 113),(R Z7181 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z4733,Z478,Z478⟩,⟨Z1376,Z5724,Z1376,Z1376⟩,⟨Z2135,Z6746,Z2135,Z2135⟩,⟨(R Z3179 u58 58),Z7322,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z659,Z4957,Z659,Z659⟩,⟨(R u96 Z1548 96),Z6030,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2335,Z6888,Z2335,Z2335⟩,⟨Z3397,Z7482,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,Z7734,(R u1 Z92 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5167,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1787 u33 33),Z6292,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7075,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z297,Z3885,Z297,Z297⟩,⟨(R u85 Z1185 85),Z5414,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2007,Z6542,Z2007,Z2007⟩,⟨Z2999,(R Z7213 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R Z533 u9 9),Z4769,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1411,Z5813,Z1411,Z1411⟩,⟨Z2203,Z6779,Z2203,Z2203⟩,⟨(R Z3235 u55 55),Z7361,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z697,Z5015,Z697,Z697⟩,⟨(R u32 Z1582 32),Z6072,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z6933,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3447,Z7522,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3710,Z7777,(R Z164 u2 2)⟩,⟨(R u116 Z1024 116),Z5213,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1858 116),Z6346,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7102,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z330,Z4212,Z330,Z330⟩,⟨(R u32 Z1221 32),Z5540,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z6612,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3046 u115 115),(R Z7249 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z564 u67 67),Z4854,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1452 96),Z5870,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2240,(R Z6807 u89 89),Z2240,Z2240⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7406,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z746,Z5058,Z746,Z746⟩,⟨(R u32 Z1633 32),Z6137,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),Z6969,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3496,Z7566,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3826,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5258,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R Z1923 u117 117),Z6410,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7138,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z378,Z4512,Z378,Z378⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5679,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),(R Z6714 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3128 u57 57),Z7293,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z628,Z4911,Z628,Z628⟩,⟨(R u85 Z1507 85),Z5966,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2281 112),Z6841,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,Z7444,Z3337,Z3337⟩⟩,⟨⟨Z777,Z5083,Z777,Z777⟩,⟨(R u96 Z1654 96),(R Z6182 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z7008,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3555,Z7600,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R Z7700 u89 89),(R u65 Z32 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z5141,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1759 u114 114),Z6254,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2479 112),Z7058,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z277,Z3872,Z277,Z277⟩,⟨Z1139,Z5305,Z1139,Z1139⟩,⟨Z1971,(R Z6506 u89 89),Z1971,Z1971⟩,⟨(R u122 Z2978 122),(R Z7189 u74 74),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4742,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1385,Z5743,Z1385,Z1385⟩,⟨Z2145,(R Z6754 u74 74),Z2145,Z2145⟩,⟨(R Z3184 u58 58),Z7327,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z666,Z4974,Z666,Z666⟩,⟨(R u96 Z1558 96),Z6040,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,Z6894,Z2339,Z2339⟩,⟨Z3418,Z7492,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3672,Z7741,(R u1 Z102 1)⟩,⟨Z991,Z5182,Z991,Z991⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6306 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u116 Z2674 116),(R Z7084 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z305,Z4032,Z305,Z305⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5459,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2014,Z6564,Z2014,Z2014⟩,⟨Z3009,(R Z7218 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z541,Z4779,Z541,Z541⟩,⟨(R u32 Z1420 32),Z5837,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2209,Z6785,Z2209,Z2209⟩,⟨Z3250,Z7368,Z3250,Z3250⟩⟩,⟨⟨(R Z720 u74 74),Z5022,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1602 96),Z6094,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),Z6944,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3454,Z7531,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z180,Z3758,Z7790,Z180⟩,⟨Z1029,Z5235,Z1029,Z1029⟩,⟨(R u116 Z1864 116),(R Z6358 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2775,(R Z7119 u89 89),Z2775,Z2775⟩⟩,⟨⟨(R Z349 u67 67),Z4236,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1235 96),Z5592,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z6626,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3051 u115 115),(R Z7256 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z588,Z4865,Z588,Z588⟩,⟨Z1463,Z5883,Z1463,Z1463⟩,⟨(R u48 Z2249 48),Z6811,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3317,Z7414,Z3317,Z3317⟩⟩,⟨⟨Z761,Z5063,Z761,Z761⟩,⟨(R u32 Z1642 32),Z6142,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R Z6985 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3506,(R Z7581 u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1115,Z5262,Z1115,Z1115⟩,⟨Z1931,Z6418,Z1931,Z1931⟩,⟨Z2840,Z7145,Z2840,Z2840⟩⟩,⟨⟨Z392,Z4596,Z392,Z392⟩,⟨Z1313,Z5692,Z1313,Z1313⟩,⟨(R (R Z2105 u9 9) u33 33),Z6724,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3138,Z7299,Z3138,Z3138⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4920,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5978,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2304,Z6849,Z2304,Z2304⟩,⟨Z3352,Z7452,Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5101,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),(R Z6198 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z7020,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3561,Z7607,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3635,(R Z7707 u89 89),(R u65 Z65 65)⟩,⟨(R u51 Z945 51),Z5146,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1765,Z6262,Z1765,Z1765⟩,⟨(R u112 Z2483 112),Z7066,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z289,Z3876,Z289,Z289⟩,⟨Z1148,Z5310,Z1148,Z1148⟩,⟨Z1975,(R Z6526 u89 89),Z1975,Z1975⟩,⟨(R u122 Z2985 122),(R Z7195 u74 74),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z519,Z4755,Z519,Z519⟩,⟨Z1403,Z5749,Z1403,Z1403⟩,⟨(R u122 Z2168 122),(R Z6762 u74 74),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3192,(R Z7344 u89 89),Z3192,Z3192⟩⟩,⟨⟨Z670,Z4992,Z670,Z670⟩,⟨(R u32 Z1573 32),Z6048,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,(R Z6907 u74 74),Z2343,Z2343⟩,⟨Z3430,Z7499,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z146,Z3688,Z7752,Z146⟩,⟨(R Z1014 u52 52),Z5186,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1822,Z6318,Z1822,Z1822⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7088,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z310,Z4100,Z310,Z310⟩,⟨(R u119 Z1193 119),Z5493,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2018,Z6572,Z2018,Z2018⟩,⟨(R u51 Z3019 51),(R Z7225 u74 74),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z550,Z4821,Z550,Z550⟩,⟨(R u32 Z1431 32),Z5857,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2230,Z6793,Z2230,Z2230⟩,⟨(R u119 Z3255 119),Z7381,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z735,Z5046,Z735,Z735⟩,⟨(R u96 Z1606 96),Z6106,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),Z6952,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3462,Z7538,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z184,Z3762,Z7810,Z184⟩,⟨(R u116 Z1035 116),Z5242,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6374,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7126 u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z354,Z4296,Z354,Z354⟩,⟨(R u96 Z1242 96),Z5638,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z6646,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z3082 122),(R Z7263 u74 74),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z611,Z4874,Z611,Z611⟩,⟨Z1479,Z5946,Z1479,Z1479⟩,⟨(R u48 Z2260 48),(R Z6829 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3323,Z7421,Z3323,Z3323⟩⟩,⟨⟨Z767,Z5067,Z767,Z767⟩,⟨(R u96 Z1646 96),Z6164,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6993,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3528,Z7588,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3858,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1121,Z5266,Z1121,Z1121⟩,⟨Z1946,Z6430,Z1946,Z1946⟩,⟨(R Z2866 u52 52),Z7156,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z405,Z4656,Z405,Z405⟩,⟨(R Z1333 u58 58),Z5700,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2110,Z6732,Z2110,Z2110⟩,⟨Z3147,Z7310,Z3147,Z3147⟩⟩,⟨⟨Z648,Z4928,Z648,Z648⟩,⟨(R u32 Z1530 32),Z5994,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2311,Z6856,Z2311,Z2311⟩,⟨Z3378,Z7459,Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5110,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6216 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2462 48),(R Z7040 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3575,Z7616,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3644,(R Z7716 u89 89),(R Z87 u74 74)⟩,⟨(R Z957 u17 17),Z5157,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u51 Z1782 51),Z6276,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2518 113),(R Z7071 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,⟨(R u85 Z1175 85),Z5362,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1992,Z6534,Z1992,Z1992⟩,⟨(R u122 (R Z2994 u114 114) 122),(R (R Z7204 u74 74) u89 89),(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z529,Z4760,Z529,Z529⟩,⟨(R Z1407 u89 89),Z5806,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2184 u74 74),Z6769,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3211,(R Z7352 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z680,Z5002,Z680,Z680⟩,⟨(R u32 Z1577 32),Z6062,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2347,(R Z6915 u74 74),Z2347,Z2347⟩,⟨Z3437,(R Z7514 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z159,Z3703,Z7769,Z159⟩,⟨(R u116 Z1019 116),Z5197,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1850 116),Z6330,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2749,Z7097,Z2749,Z2749⟩⟩,⟨⟨(R Z322 u5 5),Z4156,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1215 32),Z5507,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2022 119),Z6594,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3032,(R (R Z7241 u74 74) u89 89),Z3032,Z3032⟩⟩,⟨⟨(R Z559 u67 67),Z4848,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1445 96),Z5862,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,Z6798,Z2236,Z2236⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7401,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z739,Z5053,Z739,Z739⟩,⟨(R u32 Z1627 32),Z6118,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),Z6962,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3488,Z7547,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3813,Z7832,(R Z188 u67 67)⟩,⟨(R u85 Z1076 85),Z5253,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6398,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2821 119),Z7130,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z366,Z4424,Z366,Z366⟩,⟨Z1250,Z5661,Z1250,Z1250⟩,⟨(R u112 Z2067 112),Z6686,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,(R Z7273 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R Z617 u74 74),Z4903,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u85 Z1500 85),Z5956,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2274 112),(R Z6837 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3328,(R Z7436 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z772,Z5071,Z772,Z772⟩,⟨(R u96 Z1650 96),(R Z6174 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z7001,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3540,Z7595,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z261,Z3862,Z261,Z261⟩,⟨(R u85 Z1126 85),Z5280,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1955,Z6446,Z1955,Z1955⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z7175 u74 74),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4704,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1360,Z5707,Z1360,Z1360⟩,⟨Z2125,Z6738,Z2125,Z2125⟩,⟨(R Z3155 u117 117),Z7315,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z654,Z4935,Z654,Z654⟩,⟨(R u32 Z1534 32),Z6012,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2315,Z6867,Z2315,Z2315⟩,⟨Z3392,Z7466,Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5127,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6234,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2471 48),(R Z7045 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3589,Z7632,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7696 u89 89),(R u65 Z23 65)⟩,⟨Z926,Z5138,Z926,Z926⟩,⟨Z1751,Z6244,Z1751,Z1751⟩,⟨(R u112 Z2476 112),Z7054,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3869,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u85 Z1131 85),Z5298,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1962,(R Z6500 u89 89),Z1962,Z1962⟩,⟨(R u113 Z2936 113),(R Z7186 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4734,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1380,Z5726,Z1380,Z1380⟩,⟨Z2136,Z6747,Z2136,Z2136⟩,⟨(R Z3180 u58 58),Z7323,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z660,Z4965,Z660,Z660⟩,⟨(R u96 Z1549 96),(R Z6034 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,(R Z6890 u89 89),Z2336,Z2336⟩,⟨Z3399,Z7488,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3666,Z7736,(R u1 Z99 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5173,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1796,Z6294,Z1796,Z1796⟩,⟨(R u116 Z2671 116),Z7080,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z298,Z3886,Z298,Z298⟩,⟨(R u85 Z1186 85),Z5417,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u119 Z2009 119),Z6544,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u51 Z3004 51),(R Z7214 u74 74),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z536 u9 9),Z4773,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1412 u89 89),Z5815,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2204,Z6780,Z2204,Z2204⟩,⟨(R Z3236 u55 55),Z7362,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z705,Z5016,Z705,Z705⟩,⟨(R u96 Z1599 96),Z6074,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z6937,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3449,Z7523,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3715,Z7780,(R Z165 u2 2)⟩,⟨(R u116 Z1025 116),Z5217,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1859,Z6348,Z1859,Z1859⟩,⟨(R (R Z2757 u50 50) u53 53),Z7105,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z346,Z4220,Z346,Z346⟩,⟨Z1224,Z5541,Z1224,Z1224⟩,⟨(R u48 Z2039 48),Z6622,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3047 u115 115),(R Z7250 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z565,Z4861,Z565,Z565⟩,⟨(R u96 Z1456 96),Z5871,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2241,Z6808,Z2241,Z2241⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7409,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z747,Z5059,Z747,Z747⟩,⟨(R u32 Z1636 32),Z6138,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),Z6970,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3498,(R Z7578 u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5259,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1924,Z6412,Z1924,Z1924⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7140,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z379,Z4536,Z379,Z379⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5680,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6715,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7296 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z634,Z4912,Z634,Z634⟩,⟨Z1508,Z5968,Z1508,Z1508⟩,⟨(R u112 Z2286 112),Z6846,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3339,Z7445,Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5091,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),(R Z6184 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z7009,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3557,Z7603,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3620,(R Z7703 u89 89),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R Z934 u81 81) u114 114),Z5143,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R Z1761 u114 114),Z6256,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2480 112),Z7059,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z282,Z3873,Z282,Z282⟩,⟨Z1140,Z5306,Z1140,Z1140⟩,⟨Z1972,(R Z6508 u89 89),Z1972,Z1972⟩,⟨(R u122 Z2979 122),(R (R Z7191 u74 74) u89 89),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z512,Z4744,Z512,Z512⟩,⟨Z1394,Z5744,Z1394,Z1394⟩,⟨Z2158,(R Z6755 u74 74),Z2158,Z2158⟩,⟨(R u122 Z3189 122),Z7330,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z667,Z4979,Z667,Z667⟩,⟨(R u96 Z1559 96),Z6042,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,(R Z6903 u74 74),Z2340,Z2340⟩,⟨Z3420,Z7493,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3675,Z7746,(R u1 Z103 1)⟩,⟨Z992,Z5183,Z992,Z992⟩,⟨(R (R Z1817 u67 67) u115 115),Z6310,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7085,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z307,Z4060,Z307,Z307⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5476,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u119 Z2015 119),Z6566,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u51 Z3016 51),(R Z7219 u74 74),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z542,Z4782,Z542,Z542⟩,⟨(R u32 Z1425 32),Z5849,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2223,Z6786,Z2223,Z2223⟩,⟨(R u119 Z3251 119),Z7369,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z721,Z5028,Z721,Z721⟩,⟨(R u96 Z1603 96),Z6098,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),Z6945,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3455,Z7532,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z181,Z3759,Z7796,Z181⟩,⟨(R u116 Z1030 116),Z5236,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1866,Z6362,Z1866,Z1866⟩,⟨Z2776,(R Z7120 u89 89),Z2776,Z2776⟩⟩,⟨⟨(R Z351 u67 67),Z4240,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1236 96),Z5603,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z6628,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3075 u58 58),(R Z7257 u74 74),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z590,Z4866,Z590,Z590⟩,⟨Z1466,(R Z5887 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6813,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3318,Z7415,Z3318,Z3318⟩⟩,⟨⟨Z764,Z5064,Z764,Z764⟩,⟨(R u96 Z1643 96),Z6150,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R Z6990 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3510,(R Z7583 u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3831,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1116 u21 21),Z5263,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1932,Z6420,Z1932,Z1932⟩,⟨(R (R Z2862 u52 52) u55 55),Z7150,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z401,Z4604,Z401,Z401⟩,⟨Z1315,Z5693,Z1315,Z1315⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6726,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3141,Z7302,Z3141,Z3141⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4924,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),(R Z5986 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,Z6851,Z2305,Z2305⟩,⟨Z3372,Z7453,Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5103,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6202 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2458 48),Z7030,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3564,Z7610,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3637,(R Z7710 u89 89),(R u65 Z67 65)⟩,⟨(R u51 Z946 51),Z5147,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u51 Z1771 51),Z6264,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2484 112),Z7067,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨(R (R Z1170 u21 21) u55 55),Z5312,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1976,(R Z6528 u89 89),Z1976,Z1976⟩,⟨(R u122 Z2988 122),(R Z7200 u74 74),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z520,Z4757,Z520,Z520⟩,⟨Z1404,Z5752,Z1404,Z1404⟩,⟨(R u122 Z2170 122),(R Z6763 u74 74),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z3201 122),(R Z7345 u89 89),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z671,Z4993,Z671,Z671⟩,⟨(R u32 Z1574 32),Z6050,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,(R Z6908 u74 74),Z2344,Z2344⟩,⟨Z3433,Z7500,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z147,Z3697,Z7753,Z147⟩,⟨(R Z1015 u52 52),Z5189,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1846,Z6320,Z1846,Z1846⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7093,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z318,Z4104,Z318,Z318⟩,⟨(R u119 Z1194 119),Z5498,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2019 119),Z6574,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3026,(R Z7226 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z551,Z4828,Z551,Z551⟩,⟨(R u32 Z1432 32),Z5859,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,(R Z6795 u89 89),Z2231,Z2231⟩,⟨Z3256,Z7390,Z3256,Z3256⟩⟩,⟨⟨Z736,Z5047,Z736,Z736⟩,⟨(R u96 Z1607 96),Z6108,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),Z6958,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3463,Z7539,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z185,Z3763,Z7817,Z185⟩,⟨Z1036,Z5243,Z1036,Z1036⟩,⟨(R (R Z1893 u5 5) u33 33),Z6382,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7127 u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z356,Z4304,Z356,Z356⟩,⟨(R u96 Z1244 96),Z5649,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z6648,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u116 Z3087 116),(R Z7264 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z612 u74 74),Z4875,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1482,Z5950,Z1482,Z1482⟩,⟨(R u48 Z2261 48),(R Z6830 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3325,Z7422,Z3325,Z3325⟩⟩,⟨⟨Z768,Z5068,Z768,Z768⟩,⟨(R u96 Z1647 96),Z6166,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z6994,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3531,Z7589,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3859,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u85 Z1122 85),Z5267,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1948,Z6432,Z1948,Z1948⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7157,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R u65 Z443 65),Z4676,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u122 Z1348 122),Z5701,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2113,Z6734,Z2113,Z2113⟩,⟨Z3150,Z7311,Z3150,Z3150⟩⟩,⟨⟨Z650,Z4930,Z650,Z650⟩,⟨(R u32 Z1531 32),Z5998,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,Z6861,Z2312,Z2312⟩,⟨Z3380,Z7460,Z3380,Z3380⟩⟩,⟨⟨Z883,Z5116,Z883,Z883⟩,⟨Z1712,(R Z6226 u74 74),Z1712,Z1712⟩,⟨(R u48 Z2465 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3577,Z7617,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3651,(R Z7717 u89 89),(R u1 Z89 1)⟩,⟨Z967,Z5160,Z967,Z967⟩,⟨Z1783,Z6286,Z1783,Z1783⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z7072,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨(R u85 Z1177 85),Z5368,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1999,Z6535,Z1999,Z1999⟩,⟨(R u122 (R Z2996 u114 114) 122),(R Z7206 u74 74),(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z530,Z4761,Z530,Z530⟩,⟨(R Z1408 u89 89),Z5807,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2189,Z6770,Z2189,Z2189⟩,⟨(R Z3232 u55 55),Z7353,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z693,Z5007,Z693,Z693⟩,⟨(R u32 Z1578 32),Z6064,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R Z6916 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3439,(R Z7515 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z160,Z3704,Z7771,Z160⟩,⟨Z1021,Z5198,Z1021,Z1021⟩,⟨(R u116 Z1852 116),Z6332,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2750,Z7098,Z2750,Z2750⟩⟩,⟨⟨(R Z323 u5 5),Z4172,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1216 32),Z5508,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2023 119),Z6596,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3038,(R (R Z7246 u74 74) u89 89),Z3038,Z3038⟩⟩,⟨⟨(R Z560 u67 67),Z4849,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1446 96),Z5864,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2237,Z6799,Z2237,Z2237⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7402,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z740,Z5054,Z740,Z740⟩,⟨(R u32 Z1628 32),(R Z6126 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),Z6963,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3491,Z7550,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3816,Z7848,(R Z189 u67 67)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5255,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1899,Z6400,Z1899,Z1899⟩,⟨(R u119 Z2822 119),Z7132,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z374,Z4452,Z374,Z374⟩,⟨Z1255,Z5671,Z1255,Z1255⟩,⟨(R u112 Z2070 112),Z6688,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3109,(R Z7276 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z618,Z4904,Z618,Z618⟩,⟨(R u85 Z1501 85),Z5958,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2275 112),(R Z6838 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3331,(R Z7437 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z773,Z5072,Z773,Z773⟩,⟨(R u96 Z1651 96),(R Z6176 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),Z7002,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3542,Z7596,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z262,Z3863,Z262,Z262⟩,⟨(R u85 Z1127 85),Z5284,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1956,Z6448,Z1956,Z1956⟩,⟨(R u122 (R u113 Z2924 113) 122),(R (R Z7177 u74 74) u89 89),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z471,Z4708,Z471,Z471⟩,⟨Z1371,Z5712,Z1371,Z1371⟩,⟨Z2130,Z6739,Z2130,Z2130⟩,⟨(R Z3156 u117 117),Z7318,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z656,Z4939,Z656,Z656⟩,⟨(R u32 Z1535 32),Z6022,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,Z6876,Z2319,Z2319⟩,⟨Z3393,Z7469,Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5128,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6236,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z7046 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3595,(R Z7688 u89 89),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37554 ok37554)
