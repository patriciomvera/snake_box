import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31831 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408201) (lf 9003056040948131495986) (lf 90117)) (node (lf 368651) (lf 6198817663272125448220) (lf 368651) (lf 368651)) (node (lf 131405666967755) (lf 9372026973210245202010) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090799) (lf 137448081276936) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112160656195725) (lf 3482023) (lf 1126015363751706706) (lf 112160656195725)) (node (lf 16241836211) (lf 7600959365160463040542) (lf 16241836211) (lf 16241836211)) (node (lf 52232641470487) (lf 88520753250326) (lf 52232641470487) (lf 52232641470487)) (node (lf 9150688575524852891828) (lf 5682272792713718054926) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282224791) (lf 1080980466318344259) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 7896026213243641315372) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 11946434610) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 801723201607843862) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270367) (lf 9371657641756916432920) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 9372026952319524274228) (lf 1515697) (lf 1515697)) (node (lf 2900034) (lf 141303753916524) (lf 2900034) (lf 2900034)) (node (lf 3277079) (lf 1107975676206022692) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368215) (lf 3195219) (lf 1126010965704917060) (lf 1368215)) (node (lf 846773498580074636) (lf 7600815248872875294748) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 1157536164036034568) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 7748308127873434304524) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 3539321) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025317) (lf 9371927861033094037534) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 1157552657918656538) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421719) (lf 7748371179367729233934) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2080612379) (lf 7895909104260166680592) (lf 2080612379) (lf 2080612379)) (node (lf 1007643) (lf 9298140892434703007788) (lf 1007643) (lf 1007643)) (node (lf 14832804045) (lf 115454224400417) (lf 14832804045) (lf 14832804045)) (node (lf 140204310388927) (lf 135249997512726) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99517413531813) (lf 6715398552731947221016) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953868503918561476612) (lf 9372062982216054931510) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911015) (lf 630578719186059272) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 1044925280752042020) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13490069641) (lf 3375457) (lf 135253487173706) (lf 13490069641)) (node (lf 855780697969049742) (lf 9150485866255372320796) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399313) (lf 909815644810723340) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 91268860657676) (lf 16443662515) (lf 16443662515))) (node (node (lf 97316511015053) (lf 3539327) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424633159703) (lf 7822239234749645635624) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 1157536165915082788) (lf 14564368537) (lf 14564368537)) (node (lf 66528440295481) (lf 909805195021025294) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10478164982626875817996) (lf 7895990169053459496976) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980091053) (lf 8855337970971087274030) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 14093918290) (lf 14967070935) (lf 14967070935)) (node (lf 3195139) (lf 8781397861293667696666) (lf 3195139) (lf 3195139))) (node (node (lf 11745435815) (lf 7822239225953552613400) (lf 11745435815) (lf 11745435815)) (node (lf 12175202411205714526218) (lf 9298276015816687157320) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835899593) (lf 9224047651573859532808) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195179) (lf 130853024677926) (lf 3195179) (lf 3195179)))) (node (node (node (lf 221195) (lf 3309929) (lf 16778215532) (lf 221195)) (node (lf 11879702673) (lf 8043537107742221467678) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632900) (lf 1157536164438687758) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1675407238955171892) (lf 127552744914956) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 116560313417880) (lf 981879282807103532) (lf 116560313417880) (lf 116560313417880)) (node (lf 9076626847213796245654) (lf 9371864816135868874792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 138003542139091) (lf 11141390374) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578857179) (lf 945833994321805326) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 52231030431767) (lf 7600761203478323494936) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325151) (lf 9150666020136072118318) (lf 17114325151) (lf 17114325151)) (node (lf 106390194915959185433296928) (lf 1157559258209747018) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3383707) (lf 137449289236506) (lf 3383707) (lf 3383707))) (node (node (lf 92919941079177) (lf 9371864807339775852568) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 9371909873022863589454) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 9002812823478508863496) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 127555295051826) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 872488965) (lf 3162443) (lf 13556596804) (lf 872488965)) (node (lf 7315267629) (lf 6715326497336932417564) (lf 7315267629) (lf 7315267629)) (node (lf 122609439694991) (lf 9372081028500401651824) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407411798191) (lf 5682236762817187397644) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1171471) (lf 3228021) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 9150485867354883948574) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804250415315) (lf 1157560354231730198) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827109511223) (lf 7748308128972945932302) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386419859607) (lf 1080983764853276739) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416524441) (lf 7896107278036934131756) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 1157552659529269298) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609204125884) (lf 8560090973405255712790) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319071) (lf 7379454317788934766616) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 8855337975369133785142) (lf 2105521) (lf 2105521)) (node (lf 1925351) (lf 1157560360137310318) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 11006738468) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541129293829) (lf 3342675) (lf 1108000964973576260) (lf 22541129293829)) (node (lf 4228243495) (lf 8043555121041219354652) (lf 4228243495) (lf 4228243495)) (node (lf 5436448785) (lf 1157559253780561928) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279994892218925104) (lf 693631312992616460) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 16443154597) (lf 7379472340983537303592) (lf 16443154597) (lf 16443154597)) (node (lf 5973385289) (lf 1157560354500165658) (lf 5973385289) (lf 5973385289)) (node (lf 140204310323383) (lf 91268994875406) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 2080595979) (lf 7379409277394614468624) (lf 2080595979) (lf 2080595979)) (node (lf 499757) (lf 9372062976718496792620) (lf 499757) (lf 499757)) (node (lf 14832738461) (lf 141302814277700) (lf 14832738461) (lf 14832738461)) (node (lf 9445881518900173848766) (lf 9224281846451064619030) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 98967590600869) (lf 7822203197156533583896) (lf 98967590600869) (lf 98967590600869)) (node (lf 12101460473106039078920) (lf 9298077857433082495048) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 66528037642313) (lf 9224002615577585745928) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 801731997700866086) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92919001391241) (lf 3490145) (lf 130855977467986) (lf 92919001391241)) (node (lf 8781505959783715618958) (lf 8043708243428550230044) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12470404365078758056002) (lf 1157555955514064908) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16846315731) (lf 97865930522636) (lf 16846315731) (lf 16846315731))) (node (node (lf 114910844559501) (lf 981870486714081308) (lf 114910844559501) (lf 114910844559501)) (node (lf 135802102669479) (lf 9150404808059149271080) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1157552658589745188) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 1125977980356034574) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361549) (lf 9150485859658302554128) (lf 10537361549) (lf 10537361549)) (node (lf 516143) (lf 8855355985369596788782) (lf 516143) (lf 516143)) (node (lf 14967038159) (lf 1319020) (lf 14967038159) (lf 14967038159)) (node (lf 3260675) (lf 801725403315453978) (lf 3260675) (lf 3260675))) (node (node (lf 12282355879) (lf 9297978751853001097240) (lf 12282355879) (lf 12282355879)) (node (lf 129206509478091) (lf 9150512914241415659596) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789159081) (lf 6567779555349635563528) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440941) (lf 8781596026274342125606) (lf 3440941) (lf 3440941)))) (node (node (node (lf 24740957921293) (lf 3309933) (lf 135256305746036) (lf 24740957921293)) (node (lf 16174686381) (lf 8043555122140730982430) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262711230532) (lf 1157555955648282638) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 134706483601589) (lf 135249326424076) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447000599) (lf 1144008871808360492) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 9150548923247225389096) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066955) (lf 1157540564095877158) (lf 122610245066955) (lf 122610245066955)) (node (lf 1144052860663447770) (lf 9076870019049658892302) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 87421577519247) (lf 6420178589958019465240) (lf 87421577519247) (lf 87421577519247)) (node (lf 499761) (lf 9372080992216517935150) (lf 499761) (lf 499761)) (node (lf 2105567) (lf 141301337915474) (lf 2105567) (lf 2105567)) (node (lf 3244301) (lf 747687702660694052) (lf 3244301) (lf 3244301))) (node (node (lf 97318121808009) (lf 8855364980474223640600) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114897932) (lf 9372026966613175435342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441600868428) (lf 945830694041976840) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3375425) (lf 135251876560946) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 4630618117) (lf 3342667) (lf 15972810820) (lf 4630618117)) (node (lf 7315234829) (lf 7822131141761518780444) (lf 7315234829) (lf 7315234829)) (node (lf 999913480378728590) (lf 725156514947497992) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140203773255855) (lf 7453124193896525578252) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 25840603750411) (lf 3277175) (lf 25840603750411) (lf 25840603750411)) (node (lf 11363716799950966136868) (lf 9371864810638310735902) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804116164759) (lf 1157515274522755098) (lf 135804116164759) (lf 135804116164759)) (node (lf 1684415537923153974) (lf 84671925010446) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10330573028833030774792) (lf 1144046255204073539) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094058523) (lf 9150503889449974857772) (lf 4094058523) (lf 4094058523)) (node (lf 6241820701) (lf 1098976176418750514) (lf 6241820701) (lf 6241820701)) (node (lf 69826975227999) (lf 945838390623371286) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1351717) (lf 7895963151853741735960) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 7896134305132256542774) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1126034058066739316) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 137449960325156) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666230281) (lf 3473749) (lf 137447141638212) (lf 22541666230281)) (node (lf 7449600047) (lf 7895990175650529263644) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 725164211797442572) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731804368) (lf 6125057699778824273932) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 26939175854089) (lf 3506557) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508531) (lf 9150368779262130241576) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973286937) (lf 801730896981164065) (lf 5973286937) (lf 5973286937)) (node (lf 9372063017957968363702) (lf 7453286324582622838798) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 120407194837147) (lf 7600815242275805528080) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074909) (lf 7600878309163263246382) (lf 4094074909) (lf 4094074909)) (node (lf 6376087631) (lf 141303619682372) (lf 6376087631) (lf 6376087631)) (node (lf 1056889) (lf 90170288537626) (lf 1056889) (lf 1056889))) (node (node (lf 125356406571173) (lf 9371729699350954491928) (lf 125356406571173) (lf 125356406571173)) (node (lf 127557309112456) (lf 9371873840927309676616) (lf 127557309112456) (lf 127557309112456)) (node (lf 1621361844068098088) (lf 7453124191697502322696) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3211559) (lf 11140628518) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900812294652559497) (lf 3195235) (lf 15570141288) (lf 900812294652559497)) (node (lf 7583703087) (lf 9298140883638609985564) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 1157507577135939598) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 9076599801972504543244) (lf 2007157) (lf 2007157))) (node (node (lf 12147990681) (lf 774711499381112872) (lf 12147990681) (lf 12147990681)) (node (lf 135801968418983) (lf 7822320299542938452008) (lf 135801968418983) (lf 135801968418983)) (node (lf 50033349713947) (lf 1157559255659610148) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302006923448) (lf 9530343438) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14832345229) (lf 7896134284241535614992) (lf 14832345229) (lf 14832345229)) (node (lf 4228309023) (lf 9150512897748741242926) (lf 4228309023) (lf 4228309023)) (node (lf 14966972575) (lf 17248977012) (lf 14966972575) (lf 14966972575)) (node (lf 3326211) (lf 1125984577425801242) (lf 3326211) (lf 3326211))) (node (node (lf 22542605918217) (lf 7822320290746845429784) (lf 22542605918217) (lf 22542605918217)) (node (lf 128656686547147) (lf 9298140910026889052236) (lf 128656686547147) (lf 128656686547147)) (node (lf 8855486620552901755048) (lf 6567788562548890320904) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277107) (lf 909824986230325298) (lf 3277107) (lf 3277107)))) (node (node (node (lf 80999653353768227677749252) (lf 3260783) (lf 945866979670638666) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 7600842271570151194654) (lf 1466419) (lf 1466419)) (node (lf 16443416787) (lf 1125988427059118094) (lf 16443416787) (lf 16443416787)) (node (lf 136905641074869) (lf 9002920912068589207564) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047979033067543) (lf 1135007169977540662) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825639449) (lf 9372080988917983051816) (lf 3825639449) (lf 3825639449)) (node (lf 138003676356763) (lf 1071947979437228070) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727732084845) (lf 738672806824542230) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122606218076303) (lf 7526983234382605828120) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564857) (lf 7822320306140008218676) (lf 1564857) (lf 1564857)) (node (lf 2105565) (lf 141302814310504) (lf 2105565) (lf 2105565)) (node (lf 3293455) (lf 97867541135396) (lf 3293455) (lf 3293455))) (node (node (lf 6789194545579406164104) (lf 7896161310237346398232) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 990906280989769868) (lf 9298239993616737894484) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 1125974681821151240) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 909824988512075826) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1237129) (lf 3490125) (lf 1044946171204288580) (lf 1237129)) (node (lf 103915460010125) (lf 9150296715071022415900) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978770998050958) (lf 1157516372826439688) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9372026984762365821102) (lf 5682272791614206427148) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9961593105863934074890) (lf 3424633) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12148170917) (lf 9371909846634584522782) (lf 12148170917) (lf 12148170917)) (node (lf 1108004270019068054) (lf 10805788698) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775538359) (lf 6567779558648170446862) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12416393353) (lf 7895891089861657165840) (lf 12416393353) (lf 12416393353)) (node (lf 516123) (lf 9298086849239174463532) (lf 516123) (lf 516123)) (node (lf 14832853205) (lf 1157562555134066738) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711701987074490430) (lf 127553416003606) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1315079681447624741) (lf 9297915701458217795608) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 11953868503918762827842) (lf 9150548930943806783542) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16040927463) (lf 5239505895649074839560) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 9224281854147646013476) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205152083120300036) (lf 3359067) (lf 127556905664586) (lf 9740205152083120300036)) (node (lf 131403519221927) (lf 8043600157037493141532) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432137) (lf 747686058225090572) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 9002749775282748817420) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 82209907429036952849072140) (lf 3408255) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 7896017203845363302440) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 11006148641) (lf 16711885015) (lf 16711885015)) (node (lf 9372058511608756486326) (lf 8781451897892126474254) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14631010459) (lf 7822194185559232315408) (lf 14631010459) (lf 14631010459)) (node (lf 12685058221) (lf 7600959373956556062766) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 13557309514) (lf 6376054815) (lf 6376054815)) (node (lf 2105593) (lf 9076536759274302636058) (lf 2105593) (lf 2105593))) (node (node (lf 161631296618535) (lf 7896017195049270280216) (lf 161631296618535) (lf 161631296618535)) (node (lf 1663051) (lf 9371909869724328706120) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 9224011622776840503304) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326247) (lf 111061815083046) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5033271307) (lf 3342691) (lf 137454523727976) (lf 5033271307)) (node (lf 7583703081) (lf 6641584558137745408030) (lf 7583703081) (lf 7583703081)) (node (lf 133055538430163) (lf 1157522970298957838) (lf 133055538430163) (lf 133055538430163)) (node (lf 68727329169461) (lf 1107962482066489356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12080873624) (lf 1144006672785104936) (lf 12080873624) (lf 12080873624)) (node (lf 135801968320663) (lf 9298059825442386935848) (lf 135801968320663) (lf 135801968320663)) (node (lf 104575551798932480008470554) (lf 1157522971909570598) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8523849851) (lf 137448483930126) (lf 8523849851) (lf 8523849851))) (node (node (lf 34636696870927) (lf 5829873772398985314328) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 9150548926545760272430) (lf 12819292319) (lf 12819292319)) (node (lf 761945) (lf 17249026170) (lf 761945) (lf 761945)) (node (lf 3449251) (lf 10335649818) (lf 3449251) (lf 3449251))) (node (node (lf 57727112224777) (lf 9150485864056349065240) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162635) (lf 9298276018015710412876) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846282987) (lf 97865662087176) (lf 16846282987) (lf 16846282987)) (node (lf 3391797) (lf 1107983372787417138) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112710479126669) (lf 3375473) (lf 9003056054142271029322) (lf 112710479126669)) (node (lf 12215287987) (lf 7379517371482252951582) (lf 12215287987) (lf 12215287987)) (node (lf 1761367) (lf 17248206870) (lf 1761367) (lf 1761367)) (node (lf 134705544077493) (lf 9076743917160580661260) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171548823) (lf 981896874993221699) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639513) (lf 8855220876281263800364) (lf 8120639513) (lf 8120639513)) (node (lf 138003407790235) (lf 1157562554328760358) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 8781388851895389683734) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843104918) (lf 8043492068447412797464) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548473) (lf 9298077846437966217268) (lf 1548473) (lf 1548473)) (node (lf 1777825) (lf 1126027460996972648) (lf 1777825) (lf 1777825)) (node (lf 3457297) (lf 11006410788) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034123400) (lf 9298140881439586730008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535523139599) (lf 9372026971011221946454) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438094895) (lf 9127690248) (lf 69826438094895) (lf 69826438094895)) (node (lf 3227973) (lf 945853785531105330) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3457353) (lf 1098976173398786098) (lf 548869)) (node (lf 385035) (lf 6346391615862070296604) (lf 385035) (lf 385035)) (node (lf 114912858300559) (lf 9298276025712291807322) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735759) (lf 8781559980984648679432) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112161729937549) (lf 3506545) (lf 9224471042715391262824) (lf 112161729937549)) (node (lf 1482805) (lf 7822320294045380313118) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 141297311383574) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040562678857908) (lf 6567716508253387145230) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429708439) (lf 1144030862041055299) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 9371765739143089799212) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 17248436274) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975676) (lf 97866601611286) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270365) (lf 6420223625954293252120) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 7822320307239519846454) (lf 1515681) (lf 1515681)) (node (lf 1892581) (lf 137449758998636) (lf 1892581) (lf 1892581)) (node (lf 3293463) (lf 111061680865316) (lf 3293463) (lf 3293463)))) (node (node (node (lf 91269532598408) (lf 3227987) (lf 1044950569250865220) (lf 91269532598408)) (node (lf 1433647) (lf 8043537106642709839900) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 945844441561317384) (lf 5436465169) (lf 5436465169)) (node (lf 62129722695729) (lf 9002686724887965515788) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892837519) (lf 3187075) (lf 13892837519) (lf 13892837519)) (node (lf 16443187381) (lf 9298239963929923944478) (lf 16443187381) (lf 16443187381)) (node (lf 5973401673) (lf 141297579819034) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 738668411462385678) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 50029859676187) (lf 8043483056850111528976) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104751533025017882) (lf 9371927868729675431980) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 16980353237) (lf 115459526115396) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106334) (lf 137449020801046) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905692598437) (lf 7379481339386699038744) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 9372080996614564446262) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 76974940848136) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 1071946878650515492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342651529) (lf 3408225) (lf 137452510462026) (lf 11342651529)) (node (lf 1071961176731410598) (lf 9371846795140289593372) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948497) (lf 945844441829752844) (lf 16174948497) (lf 16174948497)) (node (lf 16846348531) (lf 747674511205515276) (lf 16846348531) (lf 16846348531))) (node (node (lf 114908697059469) (lf 774698305241579536) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 7896026211044618059816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 1157540563961659428) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950812216) (lf 945833992576860174) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164998020239958042) (lf 7379517363785671557136) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091037) (lf 9150485876150976970798) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 17248698450) (lf 14967070927) (lf 14967070927)) (node (lf 3219847) (lf 801725400631099418) (lf 3219847) (lf 3219847))) (node (node (lf 127005338443943) (lf 7896026202248525037592) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175256454401242972170) (lf 9372062992111659581512) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 128108474212521) (lf 84671522357256) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244331) (lf 134151559610406) (lf 3244331) (lf 3244331)))) (node (node (node (lf 5033385995) (lf 3342697) (lf 134156391448686) (lf 5033385995)) (node (lf 16174686383) (lf 9150341752166807830558) (lf 16174686383) (lf 16174686383)) (node (lf 12544200349672429731908) (lf 945844441963970574) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641320629) (lf 9396125708) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237015) (lf 1080958476085649452) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8855364989270316662824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 11141128230) (lf 121510733439131) (lf 121510733439131)) (node (lf 9372081034555501134042) (lf 9224317870850037137422) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 86441664369572614550798358) (lf 8043483061248158040088) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1144019320927797406) (lf 9298239972726016966702) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1827037) (lf 1157560357721391178) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 9224317877447106904090) (lf 3211529) (lf 3211529))) (node (node (lf 128104447402149) (lf 7822347312344609701912) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132458639373) (lf 9371927887421373104206) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930605) (lf 9224173752363426136072) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 11946262578) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 2483101701) (lf 3195211) (lf 14093533252) (lf 2483101701)) (node (lf 3020201997) (lf 7379409283991684235292) (lf 3020201997) (lf 3020201997)) (node (lf 131405532717199) (lf 9372081032898448162936) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 6567680478356856487948) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 25840603766799) (lf 3277173) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 9298059819944828796958) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 1125988427595989014) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440148023) (lf 6051225688587089690638) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253401) (lf 1144034160575987779) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9150485875051465343020) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 97867340283954) (lf 6241869853) (lf 6241869853)) (node (lf 2089087) (lf 801723204292198422) (lf 2089087) (lf 2089087))) (node (node (lf 1319069) (lf 7527028270378879615000) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 9150485880549023481910) (lf 2105505) (lf 2105505)) (node (lf 1990887) (lf 1126030759531855982) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 130852890460196) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133315338245) (lf 3375445) (lf 1126015363751493700) (lf 40133315338245)) (node (lf 3154436111) (lf 7379481341585722294300) (lf 3154436111) (lf 3154436111)) (node (lf 7583965257) (lf 1157560353292206088) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074449) (lf 84671790792716) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 7379481348182792060968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901717) (lf 1125988427864424474) (lf 8120901717) (lf 8120901717)) (node (lf 140204310192311) (lf 8781397854696597929998) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6107160603) (lf 7526983229984559317008) (lf 6107160603) (lf 6107160603)) (node (lf 499741) (lf 9372080991117006307372) (lf 499741) (lf 499741)) (node (lf 16980353181) (lf 17247862852) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 9224317875248083648534) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682631073957) (lf 7895990173451506008088) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12101532535098593320968) (lf 9371864833728054919240) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66528037642281) (lf 6567680476157833232392) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 97867675353126) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 134154512400466) (lf 110511187435657)) (node (lf 1071961176664227982) (lf 8043735265026314502172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1522263958689046594) (lf 1157559254048997388) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16846315699) (lf 7748434228663000907788) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674638256168252850316) (lf 1144000075715338268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642841255) (lf 9371765736944066543656) (lf 105015642841255) (lf 105015642841255)) (node (lf 51133398278219) (lf 141298250907684) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 111060204470286) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12684861595) (lf 7600977371862391160848) (lf 12684861595) (lf 12684861595)) (node (lf 516127) (lf 9298077843139431333934) (lf 516127) (lf 516127)) (node (lf 17114587351) (lf 2105452) (lf 17114587351) (lf 17114587351)) (node (lf 3285391) (lf 9224173762259030786074) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981531660455) (lf 9371765728147973521432) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129207314784459) (lf 9298086866831360507980) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835670185) (lf 738665110243147784) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506477) (lf 9003083055948826001446) (lf 3506477) (lf 3506477)))) (node (node (node (lf 42333143965709) (lf 3342701) (lf 137455329034356) (lf 42333143965709)) (node (lf 11879653521) (lf 9297933719155262193694) (lf 11879653521) (lf 11879653521)) (node (lf 134704738771155) (lf 1157559254183215118) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028053) (lf 137448349712396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447049751) (lf 1080959575597277230) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 9298239969427482083368) (lf 3825655833) (lf 3825655833)) (node (lf 122610245066907) (lf 1157552658723962918) (lf 122610245066907) (lf 122610245066907)) (node (lf 1135045111048913114) (lf 9224470993237368012814) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 105014032031895) (lf 6641539518842936737816) (lf 105014032031895) (lf 105014032031895)) (node (lf 466993) (lf 7379517383576880857140) (lf 466993) (lf 466993)) (node (lf 1826977) (lf 1157559258746617938) (lf 1826977) (lf 1826977)) (node (lf 3326221) (lf 91270471270436) (lf 3326221) (lf 3326221))) (node (node (lf 128104984289445) (lf 9150512885654113337368) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082829) (lf 9372062995410194464846) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441600868396) (lf 1044909887320522760) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3408193) (lf 137450899849266) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 4630814725) (lf 3375437) (lf 16375513156) (lf 4630814725)) (node (lf 59926672416781) (lf 7895918118056491204636) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071971074416656526) (lf 1157502079175065608) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9372026984762366017742) (lf 7748272099076415275020) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 43433863667727) (lf 3309943) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 8043708244528061857822) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568621101266) (lf 801729254693158938) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1684412239320891446) (lf 7748326143371455447054) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10268893321) (lf 1135043453861691459) (lf 10268893321) (lf 10268893321)) (node (lf 499739) (lf 9298077842039919706156) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 1157559256599134258) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634747966) (lf 1125982378402545686) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 29140078370853) (lf 8043537104443686584344) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 9150512902146787754038) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1157562559563251828) (lf 15638241445) (lf 15638241445)) (node (lf 3195163) (lf 7748542328248197529636) (lf 3195163) (lf 3195163)))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 1126030756914511940) (lf 40133852274697)) (node (lf 7449468943) (lf 8043564128240474112028) (lf 7449468943) (lf 7449468943)) (node (lf 14027448521) (lf 1157509776025010188) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731804336) (lf 738667309266403340) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 44531361898505) (lf 3539325) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508519) (lf 7379508369780556333096) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901657) (lf 801730902282879012) (lf 8120901657) (lf 8120901657)) (node (lf 9372063017957968232630) (lf 7748434229762512535566) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10604478619) (lf 9150341744470226436112) (lf 10604478619) (lf 10604478619)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 8523604059) (lf 141303753916484) (lf 8523604059) (lf 8523604059)) (node (lf 1056881) (lf 8560027925209495666714) (lf 1056881) (lf 1056881))) (node (node (lf 1368103) (lf 6715425574329711493144) (lf 1368103) (lf 1368103)) (node (lf 127557845983368) (lf 9150539933640156676168) (lf 127557845983368) (lf 127557845983368)) (node (lf 1621357445551554600) (lf 7748272096877392019464) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227943) (lf 1044926379994939430) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006739467) (lf 3228003) (lf 130857453863016) (lf 1006739467)) (node (lf 3288702993) (lf 9371927859933582409756) (lf 3288702993) (lf 3288702993)) (node (lf 133605361361107) (lf 1157509776159227918) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 9224173754562449391628) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295474329) (lf 900812289283219496) (lf 14295474329) (lf 14295474329)) (node (lf 135801968418967) (lf 7896107275837910876200) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072694811) (lf 1157560355171254308) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854496202495295672) (lf 130851414065166) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8117414157133615939724) (lf 9372026932528314974224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 9298086850338686091310) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 16510099574) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 111061009776666) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 7896107267041817853976) (lf 57727112241189) (lf 57727112241189)) (node (lf 128657491853515) (lf 9150666036628746534988) (lf 128657491853515) (lf 128657491853515)) (node (lf 9150634525732254580904) (lf 747672309497905160) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309875) (lf 945853783786160178) (lf 3309875) (lf 3309875)))) (node (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 9002956974950468698186) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 8043564129339985739806) (lf 3691421747) (lf 3691421747)) (node (lf 16443449557) (lf 1157562552718147598) (lf 16443449557) (lf 16443449557)) (node (lf 139104664461525) (lf 9076707888363561631756) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1252047979033116695) (lf 1080973869248479299) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639541) (lf 7527055302971760164908) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 1157555957258895398) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019293) (lf 90170020102166) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122608365592731) (lf 7600770210677578252312) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564849) (lf 7896107282434980642868) (lf 1564849) (lf 1564849)) (node (lf 1810593) (lf 1157555961688080488) (lf 1810593) (lf 1810593)) (node (lf 3326223) (lf 7453286336677250744356) (lf 3326223) (lf 3326223))) (node (node (lf 8560118009301034123428) (lf 8043744270026546003992) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990906280989769868) (lf 9372026969911710318676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574799) (lf 111059801817096) (lf 69826572574799) (lf 69826572574799)) (node (lf 3522881) (lf 9002920932959310135346) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1368201) (lf 3359055) (lf 111057922768964) (lf 1368201)) (node (lf 846773498580074636) (lf 9297870667660967264284) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 88519813398536) (lf 1712209) (lf 1712209)) (node (lf 9372026984762097385646) (lf 675616914483101708) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9961593105864873598986) (lf 3449251) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134702322573477) (lf 8855419026968287068190) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568621101206) (lf 17248239642) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204444672215) (lf 738668408778031118) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14563877001) (lf 5829873768000938803216) (lf 14563877001) (lf 14563877001)) (node (lf 417819) (lf 9371873825534146887724) (lf 417819) (lf 417819)) (node (lf 14832853197) (lf 557089) (lf 14832853197) (lf 14832853197)) (node (lf 140204578889967) (lf 10067214358) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1315075283132653572) (lf 9371702677753190219800) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 97926090784102505085681668) (lf 9298122883533751631926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 5534653800828964536328) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 8560235096289913225252) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205152083657170948) (lf 3391835) (lf 13556875338) (lf 9740205152083657170948)) (node (lf 131403519221903) (lf 9371765730346996776988) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948557) (lf 801729253753634828) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 9076536751577721241612) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072136) (lf 3441023) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 8043591156435308150824) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384921) (lf 11007172644) (lf 14564384921) (lf 14564384921)) (node (lf 2039929) (lf 9002812826777043746830) (lf 2039929) (lf 2039929))) (node (node (lf 14631026843) (lf 7895981161854204739600) (lf 14631026843) (lf 14631026843)) (node (lf 12685058205) (lf 7822320302841473335342) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 17248632906) (lf 8523604047) (lf 8523604047)) (node (lf 2105585) (lf 6567788572444494970906) (lf 2105585) (lf 2105585))) (node (node (lf 161631833489447) (lf 7379517368183718068248) (lf 161631833489447) (lf 161631833489447)) (node (lf 50033081294923) (lf 9150566955237920948296) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608430249) (lf 6051207670890045292552) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424553) (lf 115459861659686) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1812062219) (lf 3178857) (lf 15972810860) (lf 1812062219)) (node (lf 7583703057) (lf 6715371534432717832222) (lf 7583703057) (lf 7583703057)) (node (lf 133055538446547) (lf 88520216051726) (lf 133055538446547) (lf 133055538446547)) (node (lf 1675407239156768852) (lf 1125976880844406796) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14228357272) (lf 783720897659125804) (lf 14228357272) (lf 14228357272)) (node (lf 7010591510958326464662) (lf 9371846801737359360040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 91264028819489) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 7748542316153569624078) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882915343) (lf 6198808653873847435288) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325175) (lf 9371909855430677545006) (lf 17114325175) (lf 17114325175)) (node (lf 761937) (lf 1157552661139882058) (lf 761937) (lf 761937)) (node (lf 3482023) (lf 130852219371546) (lf 3482023) (lf 3482023))) (node (node (lf 89464347826477860678565896) (lf 9298059816646293913624) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551710789) (lf 9372062994310682837068) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 7453286321284087955464) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 1125997771565334578) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112711552868493) (lf 3408241) (lf 9224416983027188301898) (lf 112711552868493)) (node (lf 133053122248883) (lf 8043600158137004769310) (lf 133053122248883) (lf 133053122248883)) (node (lf 65426915254355) (lf 1157536164975558678) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298276040563618513108) (lf 9224317869750525509644) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282175639) (lf 981897974504865859) (lf 12282175639) (lf 12282175639)) (node (lf 12416639157) (lf 9297942734051098345516) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 141299190104114) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 91269531746326) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627843104910) (lf 8855148807692109463576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 9371864822732938641460) (lf 1548465) (lf 1548465)) (node (lf 2105553) (lf 1157562558757945448) (lf 2105553) (lf 2105553)) (node (lf 3490065) (lf 909817289648930852) (lf 3490065) (lf 3490065))) (node (node (lf 8560118009301034107016) (lf 9372026936926361485336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 52232104534031) (lf 9298276023513268551766) (lf 52232104534031) (lf 52232104534031)) (node (lf 1648386740367253550) (lf 130851011411976) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3293509) (lf 9002956961756329164850) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548875) (lf 3490121) (lf 1125997771565662258) (lf 548875)) (node (lf 163830319906826) (lf 6420178592157042720796) (lf 163830319906826) (lf 163830319906826)) (node (lf 131405666967695) (lf 9298276037806919712880) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 9224470989938833129480) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112161730035853) (lf 3539313) (lf 1126034055449444460) (lf 112161730035853)) (node (lf 31339638579237) (lf 7896107270340352737310) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317907479) (lf 1071945232067444758) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023543) (lf 675618013994729486) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 1135024762163740739) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 7527172396562072010796) (lf 12416622745) (lf 12416622745)) (node (lf 6241869909) (lf 1157540564901183538) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345000124) (lf 7453286328980669349910) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270361) (lf 6641584554839210524696) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 7896107283534492270646) (lf 2105529) (lf 2105529)) (node (lf 1925349) (lf 141304022384748) (lf 1925349) (lf 1925349)) (node (lf 3326231) (lf 115459727441956) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122313) (lf 3277139) (lf 115455969345604) (lf 1122313)) (node (lf 3288719399) (lf 9371702679952213475356) (lf 3288719399) (lf 3288719399)) (node (lf 5436448841) (lf 1157540562082611208) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991998988336) (lf 9224047653772882788364) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13892968591) (lf 3219847) (lf 13892968591) (lf 13892968591)) (node (lf 12685058213) (lf 9372026940224896368670) (lf 12685058213) (lf 12685058213)) (node (lf 8120901719) (lf 1157555956453589018) (lf 8120901719) (lf 8120901719)) (node (lf 135805995245751) (lf 8781388847497343172622) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1946378251) (lf 6346391609265000529936) (lf 1946378251) (lf 1946378251)) (node (lf 1548349) (lf 9298239971626505338924) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 115457378631748) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 7748542320551616135190) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229469349) (lf 7527055291976643887128) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 8855355999663247949896) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365787996326) (lf 7453115184498247565320) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3178789) (lf 1098968476817391652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490135177) (lf 3440993) (lf 127557442535506) (lf 13490135177)) (node (lf 1071953480082833550) (lf 8043699236229295472668) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1728595) (lf 1157540562351046668) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 9076545758776975998988) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316510998665) (lf 1143997876692082712) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107957927) (lf 8043600163634562908200) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564270233) (lf 1044925280483049505) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445145505848) (lf 78072573886478) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280076) (lf 9371765723749927010320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 9298059828740921819182) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 15570575464) (lf 17114587355) (lf 17114587355)) (node (lf 3227907) (lf 97866870046746) (lf 3227907) (lf 3227907))) (node (node (lf 12282306727) (lf 8043600154838469885976) (lf 12282306727) (lf 12282306727)) (node (lf 12175256455500754599946) (lf 9372081006510169096264) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803273) (lf 9224065665972369047560) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309867) (lf 135251071254566) (lf 3309867) (lf 3309867)))) (node (node (node (lf 614411) (lf 3178861) (lf 135255903092846) (lf 614411)) (node (lf 11879686313) (lf 7379472335485979164702) (lf 11879686313) (lf 11879686313)) (node (lf 12544308438262711230546) (lf 1157552657113350158) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664576213) (lf 130851279847436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650343447) (lf 1116987273641484332) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 9150512894450206359592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 17248337958) (lf 138003542139083) (lf 138003542139083)) (node (lf 1144052860663513322) (lf 1044913186124136462) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 86441664369572614550798350) (lf 6198817661073102192664) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516153) (lf 9372026949020989390894) (lf 516153) (lf 516153)) (node (lf 1827033) (lf 1157562556744679498) (lf 1827033) (lf 1827033)) (node (lf 3293449) (lf 1125984577426128922) (lf 3293449) (lf 3293449))) (node (node (lf 128104984289447) (lf 7896134288639582126104) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551661581) (lf 9150666037728258162766) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 9127362568) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522875) (lf 130853829984306) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 4630585349) (lf 3244363) (lf 15570108484) (lf 4630585349)) (node (lf 7315234853) (lf 7526983236581629083676) (lf 7315234853) (lf 7315234853)) (node (lf 131406606491791) (lf 88520216551438) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773452463) (lf 639588117464072204) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 43432789811215) (lf 3211639) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363464596172608782372) (lf 7600977379558972555294) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804653068499) (lf 1157562553255018518) (lf 135804653068499) (lf 135804653068499)) (node (lf 69826975031351) (lf 6567734522651896659982) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028833030774806) (lf 1117024657037197379) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622809) (lf 7600977387255553949740) (lf 16711622809) (lf 16711622809)) (node (lf 6241820749) (lf 141299190431794) (lf 6241820749) (lf 6241820749)) (node (lf 69827243729007) (lf 10066886678) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319065) (lf 7600815246673852039192) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 9371846809433940754486) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990891) (lf 1157562559160598638) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 134151425392676) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541666164741) (lf 3391829) (lf 1126027458379579460) (lf 22541666164741)) (node (lf 7449468967) (lf 7527055294175667142684) (lf 7449468967) (lf 7449468967)) (node (lf 5436416017) (lf 1125988426656464904) (lf 5436416017) (lf 5436416017)) (node (lf 132507192074417) (lf 7748326142271943819276) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 26939175854093) (lf 3441021) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 7600842277067709333544) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 1157562553523453978) (lf 5973385241) (lf 5973385241)) (node (lf 135805189939383) (lf 801718803561332750) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6107127819) (lf 7895918111459421437968) (lf 6107127819) (lf 6107127819)) (node (lf 1024061) (lf 7379508373079091216430) (lf 1024061) (lf 1024061)) (node (lf 1826911) (lf 130849266237473) (lf 1826911) (lf 1826911)) (node (lf 1056895) (lf 9224470997635414523926) (lf 1056895) (lf 1056895))) (node (node (lf 125355869667493) (lf 8043564126041450856472) (lf 125355869667493) (lf 125355869667493)) (node (lf 127557846040777) (lf 8855365006862502707272) (lf 127557846040777) (lf 127557846040777)) (node (lf 62129453998121) (lf 639585918440816648) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 801732000385220646) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261177481) (lf 3539297) (lf 135254024044626) (lf 110512261177481)) (node (lf 1450033) (lf 8855419025868775440412) (lf 1450033) (lf 1450033)) (node (lf 1522266157712302146) (lf 1157560353560641548) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16309182643) (lf 8560090967907697573900) (lf 16309182643) (lf 16309182643))) (node (node (lf 7674638256168252850312) (lf 981871586225709086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322675) (lf 7527172394363048755240) (lf 135802505322675) (lf 135802505322675)) (node (lf 52232909905995) (lf 1157555957124677668) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854497302812360888) (lf 115458251046926) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14832345243) (lf 7896125277042280857616) (lf 14832345243) (lf 14832345243)) (node (lf 1040447) (lf 9371864819434403758126) (lf 1040447) (lf 1040447)) (node (lf 14967038111) (lf 15973228654) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 10335322138) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 7527172385566955733016) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 9371900864724097204300) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579048063176) (lf 90169080578056) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359023) (lf 9224443984833743274022) (lf 3359023) (lf 3359023)))) (node (node (node (lf 42334217707533) (lf 3211631) (lf 137455463252086) (lf 42334217707533)) (node (lf 16174686377) (lf 9371720695450234617886) (lf 16174686377) (lf 16174686377)) (node (lf 14564368595) (lf 1157560353694859278) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028021) (lf 7748542315054057996300) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252030385236410391) (lf 1144009971319988270) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639543) (lf 9372026945722454507560) (lf 8120639543) (lf 8120639543)) (node (lf 138003676356811) (lf 141298385125414) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052310303654106) (lf 84672461881366) (lf 1144052310303654106) (lf 1144052310303654106))) (node (node (lf 122606218076311) (lf 6715326495137909162008) (lf 122606218076311) (lf 122606218076311)) (node (lf 96718788214909369626001440) (lf 9371765743541136310324) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810649) (lf 1157560358258262098) (lf 1810649) (lf 1810649)) (node (lf 3211535) (lf 747687705345048612) (lf 3211535) (lf 3211535))) (node (node (lf 128105521160357) (lf 9298086838244058185752) (lf 128105521160357) (lf 128105521160357)) (node (lf 121509793849485) (lf 9372081009808703979598) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639371844329504812) (lf 1071931485487398920) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3440961) (lf 7748542335944778924082) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 9592613182895642705925) (lf 3391821) (lf 16509747268) (lf 9592613182895642705925)) (node (lf 90673421238059478307602444) (lf 8043492070646436053020) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297806) (lf 1157503178686709768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017710) (lf 9002650696090946486284) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9961448981879765196810) (lf 3375481) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12416622771) (lf 8043735266125826129950) (lf 12416622771) (lf 12416622771)) (node (lf 999917878962176150) (lf 1157522971104264218) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1684415537855774774) (lf 9002704740385986658318) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12416393367) (lf 1144052852273938499) (lf 12416393367) (lf 12416393367)) (node (lf 1007677) (lf 9371864818334892130348) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 1157560356110778418) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634616894) (lf 111060741341206) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 24741763391493) (lf 8855193843688383250456) (lf 24741763391493) (lf 24741763391493)) (node (lf 46734412161093) (lf 9371900852629469298742) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 1126035157578367094) (lf 16443547813) (lf 16443547813)) (node (lf 3244315) (lf 8560199067492894195748) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 1126035154961088580) (lf 40134926016521)) (node (lf 61026049777679) (lf 8043591149838238384156) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948559) (lf 738678858970333196) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731607728) (lf 90169349013516) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 44531361882121) (lf 3359103) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638307680279) (lf 7600869298665473605672) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384981) (lf 90170758561828) (lf 14564384981) (lf 14564384981)) (node (lf 9150697582724241866934) (lf 8560090969007209201678) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119857371906203) (lf 6420241635954756255760) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107757) (lf 9150404811357684154414) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 137449758998596) (lf 6376087583) (lf 6376087583)) (node (lf 2105599) (lf 738675008532152346) (lf 2105599) (lf 2105599))) (node (node (lf 30239724216359) (lf 7379508360984463310872) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766045320) (lf 8855401035659521736776) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621361843598065704) (lf 639585921125171208) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3260711) (lf 91266713419814) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1812045835) (lf 3260771) (lf 134155988795496) (lf 1812045835)) (node (lf 7583703085) (lf 9372026939125384740892) (lf 7583703085) (lf 7583703085)) (node (lf 119861130461395) (lf 747686058359308302) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867061) (lf 9395798028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295670937) (lf 1080956277062393896) (lf 14295670937) (lf 14295670937)) (node (lf 135802505322663) (lf 8043681228427855724584) (lf 135802505322663) (lf 135802505322663)) (node (lf 67626072629275) (lf 1125990077601628196) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056315) (lf 134149948997646) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 9372062961325334003728) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 9371873826633658515502) (lf 8523341855) (lf 8523341855)) (node (lf 778329) (lf 17248993398) (lf 778329) (lf 778329)) (node (lf 3375365) (lf 115459056353306) (lf 3375365) (lf 3375365))) (node (node (lf 57727649128487) (lf 8043681219631762702360) (lf 57727649128487) (lf 57727649128487)) (node (lf 128657491869899) (lf 9298239989218691383372) (lf 128657491869899) (lf 128657491869899)) (node (lf 9150666052579047833768) (lf 91268592222216) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326259) (lf 1044932977064706098) (lf 3326259) (lf 3326259)))) (node (node (node (lf 81000834017453136196747268) (lf 3309935) (lf 9224317903835385970762) (lf 81000834017453136196747268)) (node (lf 168228903354419) (lf 7379508364282998194206) (lf 168228903354419) (lf 168228903354419)) (node (lf 16443482325) (lf 1157509776696098838) (lf 16443482325) (lf 16443482325)) (node (lf 139104664461493) (lf 9224281840953506480140) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671562903) (lf 1117002666804314179) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 7600842279266732589100) (lf 3825541145) (lf 3825541145)) (node (lf 120410684874907) (lf 1157559255793827878) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 7453223278585886048278) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7010483411371519295630) (lf 7822131139562495524888) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564833) (lf 8043681235024925491252) (lf 1564833) (lf 1564833)) (node (lf 1777873) (lf 1157559260223012968) (lf 1777873) (lf 1777873)) (node (lf 3408145) (lf 7748434241857140441124) (lf 3408145) (lf 3408145))) (node (node (lf 8560081976655523119240) (lf 9150548914451132366872) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 120960239378572) (lf 9372062998708729348180) (lf 120960239378572) (lf 120960239378572)) (node (lf 69826572574767) (lf 115457848393736) (lf 69826572574767) (lf 69826572574767)) (node (lf 3547567) (lf 9224281861844227407922) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1237135) (lf 3539279) (lf 1071967769371164740) (lf 1237135)) (node (lf 103365905588388) (lf 9371657643955939688476) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436465229) (lf 10805641224) (lf 5436465229) (lf 5436465229)) (node (lf 9372022478413690945710) (lf 82472767504396) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671497359) (lf 3473785) (lf 10671497359) (lf 10671497359)) (node (lf 16443154611) (lf 9150566932148176764958) (lf 16443154611) (lf 16443154611)) (node (lf 1108007568553951382) (lf 945844442769276954) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672183) (lf 90169483231246) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7969822190145161576584) (lf 6420169578360718196752) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1007667) (lf 9298113870836938735660) (lf 1007667) (lf 1007667)) (node (lf 16980353243) (lf 1318980) (lf 16980353243) (lf 16980353243)) (node (lf 140204578889919) (lf 130851950936086) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1315079681179164676) (lf 7379472332187444281368) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 11953832472922519257092) (lf 9150666024534118629430) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257831) (lf 6051162634893771505672) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 945846088949710884) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10268844169) (lf 3490139) (lf 130855440597066) (lf 10268844169)) (node (lf 131404458746023) (lf 7896107269240841109532) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432081) (lf 9395511308) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 6567788564747913576460) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849055752) (lf 3473791) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65425170161703) (lf 7379517376979811090472) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368585) (lf 11006910500) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393833) (lf 9076599803072016171022) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1286173) (lf 7379481334988652527632) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 7896107279136445759534) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 14093533217) (lf 6375989279) (lf 6375989279)) (node (lf 3162371) (lf 747682205102555162) (lf 3162371) (lf 3162371))) (node (node (lf 161631833538599) (lf 7527091320773662916632) (lf 161631833538599) (lf 161631833538599)) (node (lf 50032947060747) (lf 9298239987019668127816) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803301) (lf 675614715459846152) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457321) (lf 127554489745446) (lf 3457321) (lf 3457321)))) (node (node (node (lf 122891) (lf 3211625) (lf 16375513196) (lf 122891)) (node (lf 11879702701) (lf 7379454321087469649950) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 10805690382) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768820) (lf 111060070252556) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14228553880) (lf 900814488306475052) (lf 14228553880) (lf 14228553880)) (node (lf 9076653869361651925158) (lf 7600977385056530694184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 91270270189606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523833435) (lf 9002920913168100835342) (lf 8523833435) (lf 8523833435))) (node (node (lf 34636696838159) (lf 6420169582758764707864) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 9298140893534214635566) (lf 12819226783) (lf 12819226783)) (node (lf 1056857) (lf 111061479817290) (lf 1056857) (lf 1056857)) (node (lf 3514795) (lf 134150754304026) (lf 3514795) (lf 3514795))) (node (node (lf 97318121824421) (lf 9371846792941266337816) (lf 97318121824421) (lf 97318121824421)) (node (lf 42336231399437) (lf 9372081008709192351820) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 8560090965708674318344) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 111062620389426) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552966797) (lf 3441009) (lf 9224471026222716846154) (lf 112711552966797)) (node (lf 133053122248883) (lf 9371765731446508404766) (lf 133053122248883) (lf 133053122248883)) (node (lf 48934106587159) (lf 1044923634303172630) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298276040563618513076) (lf 9076897039547911536652) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429659287) (lf 1135020364117164099) (lf 14429659287) (lf 14429659287)) (node (lf 12416639145) (lf 9371729710346070769708) (lf 12416639145) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 11945787425) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 7453232285785140805654) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627843072142) (lf 9150296712871999160344) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548449) (lf 9150548929844295155764) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 141303216980076) (lf 1712289) (lf 1712289)) (node (lf 3522833) (lf 945846087204765732) (lf 3522833) (lf 3522833))) (node (node (lf 385069) (lf 9372062965723380514840) (lf 385069) (lf 385069)) (node (lf 61028197556239) (lf 9372081014206750490710) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648379043718479918) (lf 134149546344456) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3342661) (lf 9224317890641246437426) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 141841429250052) (lf 3539273) (lf 9224471013028577312818) (lf 141841429250052)) (node (lf 1417261) (lf 6641539521041959993372) (lf 1417261) (lf 1417261)) (node (lf 131406606491851) (lf 9372063014101892137072) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 5534662810227242549260) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 918828892453732493) (lf 3178869) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64325255864371) (lf 8043681222930297585694) (lf 64325255864371) (lf 64325255864371)) (node (lf 12617996333166656897046) (lf 1157559254720086038) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 69827109511255) (lf 82472901722126) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429905047) (lf 1144031961552699459) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 7822320301741961707564) (lf 16711622837) (lf 16711622837)) (node (lf 6241869901) (lf 1044932980890206258) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606779068) (lf 7748434234160559046678) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270353) (lf 6715371531134182948888) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 8043681236124437119030) (lf 1450145) (lf 1450145)) (node (lf 1990885) (lf 1157559260625666158) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 127554355527716) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271621) (lf 3293523) (lf 1098993765584617540) (lf 13745036271621)) (node (lf 3288719375) (lf 7379472334386467536924) (lf 3288719375) (lf 3288719375)) (node (lf 7583965261) (lf 1157552656710696968) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991730552880) (lf 6125012663782550487052) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 927837191354318991) (lf 3375485) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702859460773) (lf 9372080983420424912926) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401625) (lf 1157559254988521498) (lf 5973401625) (lf 5973401625)) (node (lf 140204310323415) (lf 9224110705267177717774) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6107144219) (lf 6420178585559972954128) (lf 6107144219) (lf 6107144219)) (node (lf 499765) (lf 9372026947921477763116) (lf 499765) (lf 499765)) (node (lf 16980353229) (lf 141301337702468) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 9002920917566147346454) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229502117) (lf 7600842268271616311320) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532535098593321028) (lf 9150503904843137646664) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1908841) (lf 7748263089678137262088) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 9224480012531250675748) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490266249) (lf 3473761) (lf 14093746258) (lf 13490266249)) (node (lf 1071961176731410574) (lf 9371864809538799108124) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 50033618231379) (lf 141296640294924) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 801717704049704972) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697043081) (lf 711654507528044572) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669491) (lf 8855256902879259574312) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711884953) (lf 1044925282161328164) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955257345633878072) (lf 1071934784022282254) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10478164998020239958028) (lf 7600959357463881646096) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516151) (lf 9371846805035894243374) (lf 516151) (lf 516151)) (node (lf 14967070879) (lf 17248878696) (lf 14967070879) (lf 14967070879)) (node (lf 3252619) (lf 7748434236359582302234) (lf 3252619) (lf 3252619))) (node (node (lf 15503532199) (lf 9150404799263056248856) (lf 15503532199) (lf 15503532199)) (node (lf 120410416455883) (lf 8855365009061525962828) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803241) (lf 6125057697579801018376) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326251) (lf 137450094542886) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1155085) (lf 3244397) (lf 137454926381166) (lf 1155085)) (node (lf 11879686289) (lf 7527046288075924013086) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262509879364) (lf 141296774512654) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576181) (lf 134149814779916) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836387863) (lf 1135001672419401772) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 8855401018067335692328) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 1157536166049300518) (lf 121510733373595) (lf 121510733373595)) (node (lf 1144052860663513306) (lf 9224416950041839468558) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 86441664369572614550765582) (lf 6346391613663047041048) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516145) (lf 9372062977818008420398) (lf 516145) (lf 516145)) (node (lf 1827025) (lf 1157552661676752978) (lf 1827025) (lf 1827025)) (node (lf 3178765) (lf 9224470999834437779482) (lf 3178765) (lf 3178765))) (node (node (lf 128104447402121) (lf 8043708241229526974488) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344237589254090412032012) (lf 9298239990318203011150) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 909801896486141960) (lf 68726792233005) (lf 68726792233005)) (node (lf 3350935) (lf 134152364916786) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 2483134469) (lf 3293515) (lf 884804) (lf 2483134469)) (node (lf 7315365933) (lf 7600770212876601507868) (lf 7315365933) (lf 7315365933)) (node (lf 1071978771065200842) (lf 141302814277665) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 131407143362735) (lf 78074720927756) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 43433863553039) (lf 3252619) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950966136882) (lf 8043699237328807100446) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976631447) (lf 738678859909857306) (lf 122609976631447) (lf 122609976631447)) (node (lf 1684415537923154006) (lf 693632412504244238) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 84628054252200188107210760) (lf 1135039055815114819) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499763) (lf 8043699245025388494892) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 1157555958064201778) (lf 8389369941) (lf 8389369941)) (node (lf 69827243663455) (lf 909809593067536406) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1319057) (lf 7822176175558769311768) (lf 1319057) (lf 1319057)) (node (lf 565315) (lf 9371864823832450269238) (lf 565315) (lf 565315)) (node (lf 133056612319460) (lf 1157560360539963508) (lf 133056612319460) (lf 133056612319460)) (node (lf 3490073) (lf 135250937036836) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134925950981) (lf 3424597) (lf 130849266565188) (lf 40134925950981)) (node (lf 4228243471) (lf 7600842270470639566876) (lf 4228243471) (lf 4228243471)) (node (lf 7583965201) (lf 1157507577001721868) (lf 7583965201) (lf 7583965201)) (node (lf 132507191877809) (lf 9224065668171392303116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 44531361898509) (lf 3473789) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772796951) (lf 8855220874082240544808) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901705) (lf 1157516374705487908) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957968363734) (lf 97866064740366) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10404368998033204142090) (lf 8043492064049366286352) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094074925) (lf 7379517380278345973806) (lf 4094074925) (lf 4094074925)) (node (lf 6376087639) (lf 141303216980036) (lf 6376087639) (lf 6376087639)) (node (lf 1056893) (lf 738675005847797786) (lf 1056893) (lf 1056893))) (node (node (lf 125356406538405) (lf 9150368770466037219352) (lf 125356406538405) (lf 125356406538405)) (node (lf 118761216090248) (lf 9150512912042392404040) (lf 118761216090248) (lf 118761216090248)) (node (lf 66527500509225) (lf 78074452492296) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162407) (lf 8781451911086266007590) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261243017) (lf 3162467) (lf 137453047332946) (lf 110512261243017)) (node (lf 3288719377) (lf 9150566931048665137180) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846519874) (lf 1125988426924900364) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9224480056519836713138) (lf 9002812825677532119052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7674638256168252833928) (lf 1144001175226966046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617327796375) (lf 7600959370658021179432) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 1098968476816801825) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812229816) (lf 127552879132686) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12684861581) (lf 9371864802941729341456) (lf 12684861581) (lf 12684861581)) (node (lf 4228309039) (lf 8855364992568851546158) (lf 4228309039) (lf 4228309039)) (node (lf 17114587343) (lf 17248927854) (lf 17114587343) (lf 17114587343)) (node (lf 3318163) (lf 945840589646626842) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 7600959361861928157208) (lf 26940786663461) (lf 26940786663461)) (node (lf 119860593524939) (lf 8855419052257054507084) (lf 119860593524939) (lf 119860593524939)) (node (lf 9150666052579048063144) (lf 7748371176069194350600) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195187) (lf 11945934898) (lf 3195187) (lf 3195187)))) (node (node (node (lf 42334217805837) (lf 3244399) (lf 8560235117180634153034) (lf 42334217805837)) (node (lf 16174686353) (lf 7379481342685233922078) (lf 16174686353) (lf 16174686353)) (node (lf 14832804051) (lf 1125977980355747854) (lf 14832804051) (lf 14832804051)) (node (lf 136905641205941) (lf 8560199054298754662412) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1252047977422454807) (lf 1144013269854871604) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825639465) (lf 9372062974519473537064) (lf 3825639465) (lf 3825639465)) (node (lf 122610245001371) (lf 1071947978161569825) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072701) (lf 9224065673668950442006) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 7379409281792660979736) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564861) (lf 7527172400960118521908) (lf 1564861) (lf 1564861)) (node (lf 1810641) (lf 1157562557281550418) (lf 1810641) (lf 1810641)) (node (lf 3244303) (lf 801730898189238308) (lf 3244303) (lf 3244303))) (node (node (lf 128104447385737) (lf 9371873814539030609944) (lf 128104447385737) (lf 128104447385737)) (node (lf 120960239378634) (lf 9150666041026793046100) (lf 120960239378634) (lf 120960239378634)) (node (lf 1639378441399271468) (lf 1107960283043233800) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3473729) (lf 8560199075189475590194) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1171593) (lf 3457357) (lf 16778215492) (lf 1171593)) (node (lf 97318390243469) (lf 8855148809891132719132) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065200782) (lf 747686057956655112) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 8855513644349823500462) (lf 9224011624975863758860) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9961593097067841052682) (lf 3408249) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12685058227) (lf 8043744273325080887326) (lf 12685058227) (lf 12685058227)) (node (lf 9076798002144061571222) (lf 88521021358106) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775538391) (lf 9224065669270903930894) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14563877015) (lf 7379382255796850196496) (lf 14563877015) (lf 14563877015)) (node (lf 516147) (lf 8855364991469339918380) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 1125997774183022642) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186097745982) (lf 115458787917846) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 29139809902597) (lf 9150341748868272947224) (lf 29139809902597) (lf 29139809902597)) (node (lf 46734412128261) (lf 8855401025763917086774) (lf 46734412128261) (lf 46734412128261)) (node (lf 134155989721252) (lf 1157562559697469558) (lf 134155989721252) (lf 134155989721252)) (node (lf 3375389) (lf 9002920925262728740900) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 115462277578826) (lf 40134926082057)) (node (lf 91277957943850287122137102) (lf 7379517370382741323804) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448465) (lf 1157515273583230988) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 8560027917512914272268) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 44533509398537) (lf 3383707) (lf 44533509398537) (lf 44533509398537)) (node (lf 30239992635415) (lf 7822230227550390878248) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 141298250580004) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957162926262) (lf 801718806245687310) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 119857371906203) (lf 7600833256674315042832) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107741) (lf 7527172397661583638574) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 141304022384708) (lf 8523604055) (lf 8523604055)) (node (lf 2105597) (lf 8781388854094412939290) (lf 2105597) (lf 2105597))) (node (node (lf 1324087980348211239) (lf 7600869289869380583448) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1044953874766045320) (lf 9150548940839411433544) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 132506789404873) (lf 9002650693891923230728) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309863) (lf 1125991174495567910) (lf 3309863) (lf 3309863)))) (node (node (node (lf 106507) (lf 3309923) (lf 135255500439656) (lf 106507)) (node (lf 3288670225) (lf 9372080982320913285148) (lf 3288670225) (lf 3288670225)) (node (lf 133055269994707) (lf 1157516373229092878) (lf 133055269994707) (lf 133055269994707)) (node (lf 66528305913909) (lf 945832893065232396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295670941) (lf 1116985074618228776) (lf 14295670941) (lf 14295670941)) (node (lf 135802505322647) (lf 9150485872852442087464) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961290) (lf 1157562554194542628) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69827377979483) (lf 135249460641806) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 17044242358287) (lf 9372080975723843518480) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 9371900848231422787630) (lf 12819292335) (lf 12819292335)) (node (lf 778321) (lf 16778535034) (lf 778321) (lf 778321)) (node (lf 3416479) (lf 127553684439066) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241161) (lf 8855337958876459368472) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9372026965513663807564) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 801715505026449416) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375413) (lf 97863783186482) (lf 3375413) (lf 3375413)))) (node (node (node (lf 95118293082253) (lf 3342703) (lf 1044946171472969802) (lf 95118293082253)) (node (lf 133602945179827) (lf 8043591150937750011934) (lf 133602945179827) (lf 133602945179827)) (node (lf 1098999269854716114) (lf 10805755926) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664330421) (lf 8560235083095773691916) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985504407) (lf 1144024264971190339) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639529) (lf 7895990184446622285868) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855771) (lf 1157560355305472038) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366077) (lf 738672809508896790) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191075032088930599054) (lf 7895918115857467949080) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105535) (lf 8855355988668131672116) (lf 2105535) (lf 2105535)) (node (lf 2105561) (lf 1157560359734657128) (lf 2105561) (lf 2105561)) (node (lf 3440913) (lf 801730900873592868) (lf 3440913) (lf 3440913))) (node (node (lf 8560118005452542083208) (lf 9371909843336049639448) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1695823) (lf 9150666042126304673878) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 127552476479496) (lf 62129856700463) (lf 62129856700463)) (node (lf 3178821) (lf 8560235103986494619698) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1368207) (lf 3162451) (lf 1098989367538040900) (lf 1368207)) (node (lf 103365905588364) (lf 7379454319987958022172) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465225) (lf 17248092168) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 7453160222693544607756) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 3506553) (lf 11745239183) (lf 11745239183)) (node (lf 12416622757) (lf 9298140884738121613342) (lf 12416622757) (lf 12416622757)) (node (lf 1777753) (lf 1157540563290570778) (lf 1777753) (lf 1777753)) (node (lf 136905775308983) (lf 7453223274187839537166) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269787) (lf 7600761199080276983824) (lf 1269787) (lf 1269787)) (node (lf 8254808091) (lf 8855419034664868462636) (lf 8254808091) (lf 8254808091)) (node (lf 14832853149) (lf 2105412) (lf 14832853149) (lf 14832853149)) (node (lf 140204578824383) (lf 134150485868566) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1315079681447600132) (lf 6641611576436974796824) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 11953868501719538221060) (lf 9372026953419035902006) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577847527) (lf 6567671468958578475016) (lf 16577847527) (lf 16577847527)) (node (lf 3359007) (lf 9224317882944665042980) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11342585993) (lf 3318163) (lf 134153975529546) (lf 11342585993)) (node (lf 131404458745999) (lf 8043681221830785957916) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948553) (lf 10805673996) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 747674508521160716) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724190736521) (lf 3506559) (lf 79724190736521) (lf 79724190736521)) (node (lf 65425170161687) (lf 7600878305864728363048) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885013) (lf 17248321572) (lf 16711885013) (lf 16711885013)) (node (lf 66528440295513) (lf 9530015758) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10478020867438799962124) (lf 7527055287578597376016) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12684992669) (lf 8043681231726390607918) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 14094180434) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 91269800181786) (lf 3187075) (lf 3187075))) (node (node (lf 100617059377319) (lf 7600878297068635340824) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175256455500821782594) (lf 9372026963314640552008) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 132506789388457) (lf 82472499068936) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162411) (lf 11140956198) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5033287691) (lf 3228009) (lf 16509747308) (lf 5033287691)) (node (lf 11879702697) (lf 7822176178857304195102) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158341) (lf 17248141326) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675405039931916340) (lf 115458116829196) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14228553884) (lf 927836086473351212) (lf 14228553884) (lf 14228553884)) (node (lf 9076653869361651925142) (lf 8855355982071061905448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 11140382753) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140459) (lf 9224281842053018107918) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 52228882882575) (lf 7379400274593406222360) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 9371927869829187059758) (lf 17114325167) (lf 17114325167)) (node (lf 729121) (lf 141300801044554) (lf 729121) (lf 729121)) (node (lf 3547567) (lf 135250265948186) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335525) (lf 7600977376260437671960) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625469003) (lf 9150548944137946316878) (lf 59929625469003) (lf 59929625469003)) (node (lf 137454927306954) (lf 801715507710803976) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359035) (lf 115460666966066) (lf 3359035) (lf 3359035)))) (node (node (node (lf 94568470151309) (lf 3457393) (lf 8781695129655400267858) (lf 94568470151309)) (node (lf 16241819827) (lf 7527172388865490616350) (lf 16241819827) (lf 16241819827)) (node (lf 65427317907539) (lf 1157552657650221078) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298276040563618382004) (lf 9224479999337111142412) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 118209782161559) (lf 1144027563506122819) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 9297969755648862617644) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 11946696754) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 8781397859094644441110) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1318945) (lf 9297870665461944008728) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 9298239976024551850036) (lf 2105533) (lf 2105533)) (node (lf 9445732885817342951584) (lf 141303619682412) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211543) (lf 1044925280483311652) (lf 3211543) (lf 3211543))) (node (node (lf 3154485259) (lf 9372080980121890029592) (lf 3154485259) (lf 3154485259)) (node (lf 12322920488879407095822) (lf 9298239996915272777818) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1648386740299874350) (lf 135249057988616) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3375433) (lf 1044932977333436466) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p31831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54c281851f0a5214ac4bc897112fe0c9c39786590db61be445688af0eb21d6c417881708ce13441f340ed82ae009c0ba8025001600340c380b3016200a4015811f01de0cbc8ba897512de038c10a8cb51f3e023c4b9843306ee25640c5800102a201f44b8850d22fe26041b1872d055a03b43bf87430f2604bc29984a112ee12dc2a4857e89431284223856108c6460e4219181915620b28bfc43306ee0d141ad854f12da15fc54584c30e6225f2424c75d109215828bac21506ee055c0138025001600340c380b3016200a4015811f01de0cbc0ba8959031625bc4b280e30112149425e8cb51f3e023c4b98433004615fc0e2854f06c532d61a2835706be25b44c087cb8e5a2a2a10ac157004e00940058009001a061c05980b1005200ac08f80ef065e05d44ac87cb0676062c4b7896501c6022406b8975196a259c10a838d04be3e7c047897312f710cc01181e507611f262b28410842b1cdc39c873b12fe25f44bd850f066a194c25585e308d20854417889b0f9132d619d8265034232d240cc59503611f2e0ab8027004a002c004800d030e02cc05880290056047c077832f02ea25ac4b7896512b245d4192833f0686053c4b3897f0f9625c421c88191c660edc2e181b09033127c25b84c3097a25dc4be897505e6195c28784848f97144c2f3821507d21f2c4258818a2eb061c058802702ae03bc012800b001a02cc014802b023e0cbc0ba896b22ea25640c5896501c60e34132825f12ce45f60fe8f9ea2f71fa48bcc8b7116945de25e80dca2eb002c39587350e6e1ce44c0897f12fa0ccc32a82f305221f643ab87eb069a0db28b9c8a50efd05d6012800b001a061c05980b10052009c015811f02ae03bc19780e3011206240ba817706ba15942b3855122e6273e4d1808f139d45ce01283aea2df1a2434689f495170c9c174827306da45bc14649b19362023c4f74a859342023c4df4a7f876a29960f1802292c3267c04789b692bb25740478960865f038c044818d227e127c2b2856d0aee130426284c7097605dc52e8a8515062a24505873101a229d432b82f3196e1214286850f14fe2a2c1a1838d02a60d1403e8a65065e45c6148836d22df1f6445587ea890b1cc4234882d0eae210c44b8561090a1b0a65bc26504be29947cf832f05221f643ab87eb045e0db23cac88f0f2903be19080ee996b32dc65a838ca2db172431c42cb859645ae3258280a2d3172c369516784ca0ce40d0821aa2cb335466b838ca2c7063489f8577071945860a382910f36226c3ed515f8c86163a8aec1a122b70ce41555159860603628abc59d0b1d45561b783730439454e0c48174a2a31e741b6875d0fe1453e2ec85a1047a1c7c30e514b8e3e1852077c00d01de451e18d8fcea1ff0a7c0ef81ae9f4f03648a380de9f3f29bc8a0896881df049c09e815701c6009c00580250006452c2c386470c9619348a78fa71f3e120c077844f21fe1dfa8a7c29901b2037c0d7914d8612451a8a5d149001a002c7bc5149853209fa8a3c4c1227d451614c80d8a28716840e55141831a131408e513f831a04723b6c76d114a202a89ec5a3004544ee87f87b0a27320344115137866e44aa89ac59f0b1d1206447876e88fb120423e8560a2670a6413e51318e36167c35c512f916e1f7a896c5d90b1d1c663968718a2571cbc28b836d028e1fac4558798a2531ccc313836d10fe22043f751278e5e1ccc2f551258c8a116a891c561107222dc42051218c8e163a41bc8b7106d447e43c911d916e206a88dc2790502191c32582991f4d44663df88659146219288bd0ad0409445615481b0a227438c0dc511190a21602851c7b50f0321cc3c04be78e761cdc39a8bed0bea2f9a5a5c73721462d2a3a2c745000d1d4e3dc844f0ea620a2887d0cb0f5d443600b81f897ef1cec39c8bf68f8f1d4c3e3510b8e6e1cd432586e4a2131f14883c0070e9f1d3c3a651058ea61ee2881c8a50ed9440618d8c9a973b1cec39c85ad0b5e2e725fbc5ad0b5e2fda87fc8a510412036447880ca1fb0e8439fc7f70e7e1cf639e8006a1f7004c0cf50f98726117c87047ad8ea61eb287bc58b0dc943d61c9844ca1e7432c3df481fa14e207a84ec007213a067a878c01903f143be41f8826a1db01b462350eb8cae4382874c8731049439e1c98580a1cb06dc871c5810f62229442850e1889a1d2e412874b2199437e413883f0fa5437611a81bca1b7363c22f8d32a1b322943e750d783a606ea86ac57b0aee0ebc2eb50d384ea43463e787430f6206ea867c2b71911433642a8580a197228c3d2476791461d9a857c391215d4246848880ca19321cc3e850c787864316003880d2187223c3a250c18082033285fc68d16cd42f61c88065078542ee3458bea91d7188447550b98e721cdc14d867ca14b1d1c1e250a38e761cdc85290a2a16f20fc40750b587220f6c1e148eb8e7623ac2c050b380c642c61c883db215f1d1c1e150ad8f821d0c3d881b88e8f1d1c40650ab85020ab40de50a99012429e45187f6a14b1cec39b85e50bce2d8a610c0171841428e57d85e115f1428614e867ca13f0674003909d8f4a228c39e509b911e1f0a3a3c7472133214c2c05097845a353a84ac5e50bce2ffa849c7c32123223c429508f837a42363e0908b914a1ec2844c3911a7511261c98448a10f10ac12c85ad0c4d) (ReplayFast.packedGroup 6 0x23443c898c9377097410f49a788660eba43cc0e3228221e24d0c5430afd26664cc89729027097c409899d838207c231cc73b0c712666047808d1f3d25fe21c854302e525ce4b9808b134d259e3f5836c92c31604849820490f310cc06d84bd075d204e53281c103f11c160d0821c8d6f18842fe450b81d626fa23ec96d011626820a0c0ef01da0034004800b004a05020b9c3c70821053622a84570c9214020a0c0e3015204cc7978fa71c52068403f41318262023c0468a6e82632a040458b3881df03b40718027005202c4059818701120034004800b031203bc09882e706e205f429685470a9a15442a98141029a266c4c989910e5a0d3436e817306020bec4cb89850d0e0c9c157c71502ef45ec1b6417393361cb44c884a1131e261c1f380d7130905361c0837101120c0c17e830b14560afc0c3896107ce2a120a0c0e3011206241b8817d0aa615342a385630a5a0e141bc818722b2256c4cd899313221cb428584a10282263c3cb87990ec21d5c41c88430ac211f425284db132e1b5436b897f133104c607780e30056009c0148089004a1adc1ac835d026226244c1808f131a154421984172286008a098c2af0d6e0d841ae835906ee0dcc1b7834501de0624071802b004e02c4059818701120034004800b004a05cc2a8817702621c144ee89a31376259c4ea872d0dba14cc0a688130afe127c43c89d90d120bb44fc8715116a1d843f4889506da1b0c194865122ba267243cc4bf0972274425089d2902714cc39684350862275c4e685f50a0e1c5c45a8761102621e41f486270bca169c4ce89b1834207ea382c4330822105c2ed8023038e45b430a41738d6e0d841ae835901de03b4071802b004e02240058025150a273c4d887050aca159c2a68173146e45bc3598a4194fe3ce2382c02701de1adc1ae800b030e02c41ac8a8506c226c439683e712c200ac4e7802506e60abc1bb818901c60224006800902ee04c438284b7098645bc35981491cd11c164d88a8501121c1452089db0d1225724edc6b3227a26063588645092925760a48e588e0b172c8b481f90da219c433185a30d72116424a42af8d6e0d841ae835906ee0d14077818901da00ac01380290162061c00487051312256c4cd898713061cb4195808f027e26343cb87990aa210cc3b087570fbe1fac1b682ed055e265c19184c30dba1b642bf89930a3a2662382c6b706c20d641bb836f068a03bc0c480ed01c600ac01380b1030e0224004802513021c144ae8551156e05da4aec36106ba0d641bb8373068a2572382c95f13ba26ec396832b027e1e5c3cc87610eae1f7c3f5836d05da0abc4ec83230daa1b7436c89d513b619b428e8704956f2adc25e80da956f10cc2bf81390a32036a4aec187150a273c4d8895d0e5a0cac09f87990eae1fac1b682ed1482172c0fd84c3055245a2520c9eb011e26ba4b3c96713b928f620884170bb6185235bc0ef0312038c0158027005202c4059818701120034004800b004a454c0be85630aca159c2b485470a9a15442a98a3d14821adc4cd899313221cb425080d7131d1ade19d838d01c6022412f89cf0d6e28dc55d8277156e2b0689e86ae8d6f097c4d8833b150a28dc8b789f902922b04359c6b30b161ada560ce511c760adc0ee8e4493f30a0488d86410c961b7436c870513f129060c38a41130a266c4c6872d011e0f9c4c1898703922ae616d82e314bf191c13f4a419482297a4b8cab912e1297e0c38a5f04be25841f38a8515722aee0e282da957309fc3238ab7838a0b8a52fc14b071929063968a2b146e277251ec0e30112454c0c4817d0a8e04e251bc5cb076928ae396873113f9289e3af884c930303bc06c497f8cd61c124b3c72d12cd25c60df82da92cf26ec1f389b481df062407680e3005600a405880b3030e02240068009001600940778371060a0c2417f830d22a605f42a3854d0aa6259c09c80d312e20f9c5628ac309422b024b8cabb156e128455c49678e5a1cc45774817a1b21dfa3c9c75911311d0e0a081758ac21e64455884281df0624071913f093e15942b685770982131426384bb02ee05f41a2835906ba0d840ba813101a2140c077872d0e622f0a077c7430a0a03bc5b98a8b17091d0e5ba8a8b170d140e5d98b7117061cc454544a18a0a03ba0bac34502ea2b5c55e8a1f06561cc41768463a2a204fa0bac0df06e605d45158a37147a29043458463034207f4513446383e207ec2ce86b71f0105d61b7832b027e1e643cd87570eb2210c4178f7903420aa40ba851108c611a425081fd0e122d0c3298b4489432c24585873108f905d658381fd167503be29784a081db061c0588029004e055c07780ed0112038c08f837122a605d44b2830b12fa002c181896b05fa25b4233c73107cf0d1c54542bf838209020bac2e700160c1418482ff061a280452d8a5914c6034c52f865709560c9c39882910fb21d5c3f5889706da0afc36140ed82ae009c012800b001a061c05980b1005200ac08f80ef065e05d44b280ed07ce259c0718089004607048be43e783423de210ac18b0a5201f40a940ed804a002c0068187016602c401480270056047c0ab80ef065e05d4071821512d632d47cf80ed03fa259a076c21506de055c0138025001600240068187016602c4014802b023e03bc197817512b2062c8ba897501da)) (q (ReplayFast.packedGroup 6 0x311c1058cca86c7186c2c486188663161c140432f9afa08b467643258b2a190485c42e9889e0b9e003882510e61d22157c59f0c250a360a481690269097e87181bc83870e241bb8021003a09020bac20712c1057e13281a103e1054e39884a50a5e15820a6c439075d05060ba8146827f07e40fb8265103103be2b48735147903b61bb856902f500ae0158027005202c4059818701120034005802501de04fc07682e70282054c4b28989011602344c1898d051a05344c789a7093e12dc2618991132e03ac250898713260bec4c28657090a14344bf898a829b10cc1c2818b01c6149425e857f0a9205320a9c0e30112054c17e814110f211f44b9815f011603ac4d189ab096e269a0afc14105fa11f41858303030e25ac233897c8283061c182830905fe0c340a0808d02be2acc55e846715ad057e18682ff06120c1426289a715ca2ad42338abe82830c3417f8309060a296452d846714c503b609f80ef0056009c01480b301120034004800b004a03b40a089651312022c0468983131a038c4d384b7029b264407589870392008a0a0c18b01c6061c044913f22820344069849f0aca15b42ba8577098e12ec52e8ab315a22b5c569808b011a195c39882f301d612845558acf090a2af456a850f0a1a0d5c56c8acd06860f1c1c68415029a09743088239029206a417182db1c72190456040ed827e03bc071802b004e00a405880b3011200340058025028203b44b7808b1346054e0e0802281db00940058009001a02cc0588029004e00ac077813f028203b40718089055e054c0af84b71026022c0718089135603ac192847c82bf02340af815d01c6061c044863703861cac39b873901ae097c30489eb13da278c255850a84bf0d1439c87350d66097c4e189f722de25a212fc7390e6a15ec07180eb1396271c343895f1481070e12f833b0316038c1c6835f06ae070c51582e90c1227bc4df89eb0d120bb406b89e309560d8c4f3851f0a8215fc21c843f13be27a428685611082210c42287610eae1d6445a881511321c6428183e885d30cec0c5825f071a0d7c0718357038628ac198843305d2035c19789c313ea27dc4f889f3095645bc1b1432f81d6270425089c48387172c8b4867103861b44328866d0c121a144f689ef13c61cbc197463781c6269c4cc450b8ca6143c231c561230611a20a9c0891026054a1b1c72d0a0a1b742b083630e290cbe19686d90a1e0cba1b1d1791081070e12f85cb22d2198c36881f903861ae20a9c187015202244cc89a70aca15b42bb84b7098612f44bb897d12ea1cc4250897908c60c944be897712da1a2c0a9836288c70cec0c5897b0719054e219815312ba1c8420b415388660cec0c58153029a0f1c041841703421c8479c4325838a008a174c18b12b50abe012800b0012003405980b10052009c01580ef027e0504076818701120ba40ae815f011a18dc157849f096e130c25e874306620d1419280eb138e270439882f30cae128424289c50a1a25fc4de433193ca0d1428542af84be038c45383310866118c3048345055e0c964e1846713e90abe07589c7064a0abc39a89cb0d661a1c4b4cca912bf052462642af83160e341af89cb0d0e0abc4e2895b8a3e2682192c2f30e620c941a1836d13921fac32a87570f971f64148433184be0d144df87cb0662119c4f547cb86be1f2c4f748a781c626dc3048743937203ac4d9834586ae0d12304c4330a92125424d83b5082e19142cd85c30c12163a31bc08b01c6061c0448999133e269c24f84b7098612f44d589af13521cc41798657094212144d6850d12fe2692281c6210d890abe1798731055d118e2198a3685d30094005800d016602c40148027005603bc09f8141030e02244b582e904be32d41a2896d08c625f4261833088c702c40c3800b08cd0d1612f81bf04810cc60c587390b9645a41c681fb0b2a0cfc0d842e981c60ba44cc432f8e2a1be445a88b7114d0ba68bb89a6855f0c9c36e82ae8283038c0c3913f22820344069849f0aca15b42ba84c709760504045815d065e118c198834505d20bcc5c5446386ae25c21a2c331068a1cc45db80eb17150d165458503064e2e2c32b917086632dac0758b72865f061c0988b3b167a2cb45a1865705e61cc424284a10a1a2cfc59b83c7029a05241f9414d829a13f20a0c0e3227e131c06980d1228204f4541832f14ea2a2432b814b05e61cc465b9163068a0c9c8b8413f81de03b40158027005202c40c3800902820b9c09f83311312297450f8305061a0574559896915ad0cc6173830306120c2c4da896f12be27344ec413f82820e041b882e701de03b40718027005202c40c380890012002c0128743027e25944ad808b02ba02344c1898d051a118c198898505f60c1c4c3824701d618444c884b70a92276c24d428d88660e141c0872d0e621ccc4cd8997132a18442e28636827f0b9c0c384c5060a0bfc186813f02ba02344d3828c939f164c0d742b58c9609f2146cab515ca25a4510413f940229645318a5b06621cc409f87990f361d5c3ac87eb0fb60db415a828c939b05744b4c3310e62118a43cc08f011a25a23a1c141061245620a0c0ef01da038c0158027005202cc0c38009004a050443c898914ba287c89f815f093e13042638ad115ae1444398874290f3050407780e3004e00a4012914112ca) (ReplayFast.packedGroup 6 0x162c33e44a1809a1cd439c8bdb0e6e2f7425086550ca62dec5e681a10eeb035c04244a1809a019c0c887390e6a2f6c39b8bdd0942253c3ba8a47010a145c19b81a116f60bcc0c191608eeb013439a873717ba1cec5eb80771029128639a873717ba1cec5eb84a103422c542f182a91afd128639d873517ae10bc12d8187009a019c0c8873917b61cdc5ee872b16f60ccc179896b13c20a443ec87db0eae1d643ba87eb0f3602e41b6896f0942291a4b7c0890e721cdc39a838b0292034c076816115220564653496b8e721cd45ed84b305e61cdc5ee83330e762f5c217825b030e013403381910e5615a41c5837705221f643ab87750f121fac05c810d06da0224071815d02fa2a42026c38906fe087c02649698af615dc02383b4809b013439a873b17ae1cdc5ee8815962a178c6bf867f8b2a4452026c7350e722f6c39d8bd712d216a45d585ab15c201344a7873717ba19543298b7b179a068458a867f102901362bd838b0712013406749698e721cd45ed873717ba1cec5eb896916f625c44b581a112de2c5452385e31afe035c3298bcc92d725ac2c9838906fe087c0d649718e6a25a41548b7a92df1cd44b48b7b12d61cdc5ee873b17ae15ec1c58389034207bc58a80cf0cfe253a4b6c5930e761ce42ce81e30b9d25a64b585930e721cd45ed873717ba1cec1c28377050619544b48d7f064a19f4686858b0c76173c6c081e312da33b24b4c7350e6e2f7439d8bd707120dfc4b4496d85ba0ae40a2496b86fe0e2439a873b17ae1cdc5ee8d7112d3178c10f8b14928b11f41d048b5909e160243ec58121220f0243ccd870e6a0e241bb824319ea08b45a648258c32066a40ac0d7148d200e3cc88ab0f111f2e3ad887e8f23007c066475f8966204a341c38906fe087233fc13d040e178c0348087188d18a639d87390e6e1cd46058c071652178403d8bda8baf175c2c185d484ab220440141618d06161c33f415f87120e1488641458e761ce439b87350e562e8c5cf8ba110f22e3421584af0b5205144e5818505f21d7c58182550bc618a443e87590f1604440af80670e6a05144e58879171a15ec1c58389004a00cc067894482bf1cd439d8b9f10f22e342158739174216a439b8ba30ebe2c0c2f1872b04aa18a443f875b108e1fbc43e87590f1621ec3ab879902be35fc32a8b6d028a272c17c8185104a12bc06b810d02c228ea3afc7350e762e7c39c8ba110f22e342d4873717460e241bf87910caa2db43af8b8f0bc235c410e873b0e72069c0d085d68ebf1cd439c8ba1028a272c17c818510f22e34257873b173e10ac3af87cb00ce01f403d8a3b128a096c40a87750eee1de43ab87590eb61e643c587ef108e058408747cb8af615c41fa47918e6a05144e5815f0e762e7c39b8ba30af615c46bf85e1171e1d7c4b583f48ebf1cd40a289cb10f22e3401280330ebe25120a2c8250e6a1cec5cf8739174221e45c685a9095e1cdc5d1872b07120dfc45a879101aa034c5b68a3b06660bcc3638145112e08843ab81910f951e4641287350e722e8439b8791174522d60af88250e6a1cec5cf873917421cdc5d18b030bc635fc3c8c6551169057e41287350e762e7c39c8ba110f22e342d4842b0e6e2e8c395865112d216442e6858b0cfa057c58182550bc60cd4314887b0eae22a437e851701ae28ea0afc9690b221ce439b873b10f217342c5867d0b3a175c32888250e6a0e241c2837f02be068401282210f2225ae03387350e762e7c39c8ba110f22e342d484af08561cac17c86c711321d640a281850eee28ec03b894504b602f20a2c0670e6a1cec5cf8739174221e45c685a9095e1cdc5d1872b102605142f0894500f62e3a4b4c651104a1cd439d8b9f0e722e8443c8b8d0b5212bc39b8ba30af615c46b885e30bc22c0c5c783f500ce01ec03e89451476051417c82f3139622d606a8b6c904b1cdc39a8ba30e722e845ca86530e762e7c43c8b8d0b5215ec2bb8571070a25745c783f500ce25a44b28d7f0bc62c0c03d807d128a28ec45a82f705f20bcc56589cb16da010c41249698ae215ec39a873717461cec5cf8879171a25745c783f500ce1ce45d085a907120e146b885e3160601ec03e8945147622d417b82f905e62b2c4e58b6d0342010c0fd49658e761ce439b895f8b2219ec2c585cc92bb17841ca8d2a90f321e4012895b8af615dc1d741458e6e1cd45d183370a2e1cec5cf842f04b6061c39c8ba10e560e2c0a248b58e6e1cd45d183370a2e1cec5cf842f04b6061c39c8ba10e560e2c32984ab028b1b1c44b88990eae1d643cc8777108a051405c8561023e056c04480ed14f9229e05e87770eb21e2c088416181c61cdc39a8ba30e5615a41c583770a2e0cdc2b0814506da058408f817914f921e639a873b173e1cdc5d1857b0ae2352c2f185e116062e3c1fa806700f601f44a28a3b030e096c28b8337102a1dd43ab8799028d20960af8021227d20660d085ce902b019c03d8945030e10bc05e4813866e145c36386fd0ff7225c3fbc8ab11511e4606a89ca8ebf15ec1c5838900f6033a3a1c6530956143c363871988ca460444b46378ffa1eb40cf461ba21e06ea30cc7ab0c1320fc3fd451f8ebe1e42285cd09063a35ea281c58d0b0a1ce439b82a90cf9128628b8146893f364c18e8d12890b0e7423ec5810fee119e451884e87d3))) (q (q (ReplayFast.packedGroup 6 0x1cd4409887918110d3e39c8737069d09660678952827f16bc576409f8b2a06ba01bc09f01a2257409f8259009a0e241c28503006e0aa40fd4503827e257404f80d112ca0964026873b0e721cdc2bd85770ad20e2c1c4838506ee0584238803703f607e40e381c1038a140c2ca8021003e163c0778145092a05f431d83d1129e36044bacd3307b6358a01bc57b0aee0edc39a897f006e17844c18d7112d716ac56d40d18e721cdc06980d102c125962bd8577076e1cec39c873513f627f44c189dc92bb027c09f857b0aee0ebc40a494f8e761cd44ae8a9917f203944a7495d8e761ce439a868b01d2301c4a7c5e11905096639b87350e72302c39d8c090af615dc1d7881513062f1209fc04d0e721cd42bb8569070a0ddc00d8019027e160c2c3895d05b60514358825912fa126c3af425984b21cec39c8735129e1784603495d8e721cdc39a85770ad20e141bb829d04fa0584171847112ab1254357494f8032006c39d87390e6a15dc2b4838506ee0b6c12c81450d6217844be849b129d04fe00c801b013e013439d87390e6a15dc2b4838506ee04fc31d863f0c82124c1718259028a25f43af85e1180e253e3458bf88ebf1ce439b873518161a2c5fe413f8e721cdc33e80d70cf5027e39d87390e6e1cd409f8c0918161d7c57885ab1a8e1d7c04f86790e6e1cd439d813f1812013439c838906fe175c020804501020364110829d04b221e62f28b2a8ebf027c33c801700361cdc39a813f14ae1cec604804d0e7215ec2b48389070a0ddc0f98791008e16442e6887912ae16640358249082e31245b485f717d919e6154859501b2010c0d7409f827e1cec39c87370af615dc1c48385013e0aa42ca8fa70cfa06bc010858b03f218a61d785cc813f013404f80810c51027e39b87350e72302c39d8c090af615dc1c583890f220334578809f014216ac1d78b6906c62fb42eb85f71ae518a639b87350e7630242bd838b07120dfc067822112ae2cac03685e5188d04fe328804d0e761ce439a857b0aee0e2c1c4838506fe0ddc09f80db01be19a4154829d0c52458c0f8801d01fa03ec1d780cd028a259433c8c07178625745fa4629809a0e241bf803d010209641108812827f013439c87350aee15a41c4838506fe0ddc238862901b219a409f8019008600f424a80810ebe160c2c385950442204c357825905c609f2409c73b0e6a25aa3afc73b0e721cdc39a838906fe19f40d7864112e904fe334873b0e721cdc2bd857707160e241c2837f06ee458c00e80fd01f60ebc0668145027e16444a7413f8aee15ec1d786510e721cd41c2813f0cf22f0c5778955006a307a33cc5770af60ebc39d873505da19e460f898315da00d44a946798e761cd43958bbf15b6290c5dc85e10b561294409466987120e141bf8377003600848b1462988e2194402687390e6a15dc2b48389070a0ddc1548679053a0354334862912f6008400f849515820b7c0a2875f0fb207ea3afc5770af60ebc39d87390e6a1cac2eb897f0bc200dc176898315b6290c3af89dc930716a46a340378e7215dc2bd83af0e6a2f0c4fe8aef006e307a4bdc73b0e7215ec2bb8389070a07c44bd90d5076d25ee1c2838903e21cec39c87350bae25fc2f08983178627f457785ad12f5260e1c2838903e225fc39d87390bae1cd4395898315b6290c4ee82f70ebf16ac3af4983870a0e240f887350e5612bc2d48cc919d6309c0e88a2513360be4409497f8e761ce42eb8735180e27ec5768bbf0b5e25ee01b8c268c53013439d873507120e141bf801b12f618a40f9887912e918a600d8019070a0ddc16d81450aee15a424a8017071605f4026857b071201440658085040e18a412c497d9a2a433c67b46298e761ce42eb87350bc218a45fc8aa515da2efc07585af18fd25ee026873b0e6a0e241bf8041010225d612c822112d717842f38b2690f315ec2bb87910102205402383ae902b164439d87390e6e25942e680d710291f6639d87390af615dc1c4838503e20ebc2ce85cc8f2315ec1c58389070a00fc3c881f08def1954199828f0d8e1f6445588968c33052427f404d8e6a1cdc5ee804d0e762f5c6a585e30d062c52250c3a10c3206720f3c73b0e7216740f385ce869f190485042599a1a0e141bb801b003233b416d8c83056e0512118c389009a1cd439b8bdd0e762f5c1bf8221162a178c1f4404d8e6a1ce45ed873717ba1cec5eb84a115c216ac0268b15035a178c2c98d70809b0134154896a809b25ac0d3804d0e721cd45ed873b17ae128457085ab04b20bdc033873717ba21e43298bcd069e35c460786f10dee35ec4b78231169a25cc2ec858f0c96342406b8a47062e44aa4b9c38906ee25c6121801f048d08c639c873517b61cec5eb84a115c216ac11885d91ae608cc1168c65003e33aa118c2230e721cd45ed873b17ae128457085ab181e25ac12c82f7009a019c39b8bdd0c2a35cc11880d72256291a4b7c7370e6a162487b434f8e6a1ce45ed873717ba21e43298bcd12d6069c026873b17ae1284570825905ee019c1c4838506ee25b42e785990b36090c5a6832f0dee0a6406b82dd148e05140c1834f225521e64b581a70e721cd45ed873b17ae128457085ab1aea25b42e7859910f125ae39c873517b61cec5eb84a115c216ac39b8bdd16f606bc32a85950b2635d24a7c5cd102b) (ReplayFast.packedGroup 6 0x1cd439d8c09066e060c03b8739180e1cac2bd838b07120bcc21489fb0a26155425284af17f22efc05680f901fe2a940a2835106da059c04480cb12a6013c02540ad87120e141bf8377008a458a027c73b0e6a15dc1c2836704ae02b45768167009e2a9407c913e80971cd439d8739180e144c2578bbf094a2fe42aa8789085227ec17987eb0f421cdc6048337030601dc3958c2f01f203fc552814506a20db40b3825701622bb40278c1280930124025813e8a271cd439c873b180e0bcc39b8c090caa1cac44b86c70f1210a428989fa8def2fe434581448a271cdc39a873b18121ce4603865500ee15ec2b88513190e156e1fa80368a27169c39a87390e76301c1c483850226144c09f802103f1144e2bd8577076d10a6179818309660432213c7390e6a168c16886470d610da644087bc866b226c3c542bf8fda0db210ac24116c9057639d87350af603bc1b141418e761ce439a8389070a16642e685850b26267430a40b787120ddc15f40778e6a1ce439d8c07016e27ec17c84b300ce1cdc604837f02820da419b8333066a29545c08b270292085403b804d12a610a43078025006600c45df8aed12d206842e187d882831cd439c873b180e02dc4fd82f90966019c39b8c090e560e2c0a0855b0a2e143c2898a5517e601340a480d700fa01e45c08b2712a61954129842701da2a940ae86c70b4e183c0198031177e25a4576460f830a229a0aec1851132227c3ac875d0eee1fb43c780b906da057408644278e6e1cd439d8c090e72301c06b8b810caa27ec2bb8017003e05342138bbf102a00cc61441418e6a1ce439d8c07016e27ec17c84b30e56183c0a08017003e109c2d386f70d8a1b1c34286510776268237bc7350e721cec60380b713f60be4259818500ce1cdc604872b0aee15a41c5838506ee225c44f87570eba1e643c78983021a29540a48179154a039c0728bf9028a125416d844504e21d0c37b871997e6035c5c044278af615dc1c4838503f20ed44bf43bb8e761cd42bb8569070a0ddc24d82e302b32fe407481448283183c39a87390e76301c05b89fb09660614033872b0af615dc2b8856907160ddc0be8aa51326056438c80e717f2104424a8be9115226442288c0107de01341dd84271abe31840a08503011a295403b8952932302dc39b87350e76302439c8c0717e6036c3298149194e055c63548a98af615c41f780368e331cd439c873b180e02dc4fd82f909660614033873718121cac2b8856918f604344d087890ca21d5c3cc88a913061be452a86d50292140463a84d51801056639a873b0ad2183c1bb838b02fa2a9439c8c07016e27ec17c84b3030a1cdc604872b13461c645fc80e718a204343c4878b0eae1d644c887ed14aa052403e807918ea2c9c4a9815904a60db238cc7350e7615a439c8c07016e27ec17c84b30e5615dc24a849b088a1a144cd865108e21b0c38c8bf2933715a42bb87350e7602dc4fd8377071605f4552849b0d0a12543228739180e0be4259818500ce1cdc604872b0af62684072814513361ab422c89a501de072401180250222263c3c48655133d269639b87350e7630241c4837717d20f542ee85db048e2d940498c6b18ce1bc463949a38e6a1cec2b48377071605f455280b713f600dc4d080e717f2268c4cd83ce934715ec2b4899b082e176c1e949a18e6a1ce439d8c07016e27ec17c84b3030a019c39b8c09190e043432986550f122fcc4cfcb810eae035c3cc898314a9266e39a873b0ad20ddc1c5817d154a1cdc6048739180e15dc24a845109ea2fcc3298ca718d6055c64349938e6a1cec2b48377071605f4552873718121ce4603857b0aee14d429e853918022fa45fc84950822114427a83c717e600dc3298ca702b631aa307c7350e721cec60380b713f60be4259818500ce1cdc604872b0af615dc2b4838b07120e1407180210032007408680cd0f121e2c4a987570eb21e643f68845130629540a480ed154a264c2b0853d0a722fa45fc8417020e05141a8836d075e093c5df897f16ca204c0f8860f0b2617324c9c7350e7615ec1c4838b019a254c2bb842d075e2efa05bc0670e6e1cd439d8c090e72301c395857b07160e244c9897b003203ec07e801d132a2a940a286b317f2033452a818105da0d4425285390d16254c28b8337226e050405b8c2a93331cdc39a873b18121ce460386530caa2fcc06a8b80932f08cc67947dd916e1f724cac7370e6a1cec6048739180e034c0688bf30ca626524c9c389070a0dfc1bb899322c5265639a87390e76301c07d80fd028a1acc5fc868b1b1d264e033873b0e6a1cdc6048739180e010c022897b007a005c57685d7027e2a944a982f7181e31fc632825702ba055c89b8ca1029229524c8c57b0ae21e644c1806707e9263e17c86c30222227c4c5c84b0f1d262684b8ce4930f1cec39c8735180e2fac5b385f71a9d261600f824293070cdc0a344278e761cd4213841d17d1204e4098d1e92d71d740c2878f022104fe39d873512d616a409f496b8e761cd44b58bbe92fb0e241c289b08ef3158405c88470eb71d6c3bc497b8aee15a41c5838506ee03d489f801702f91e7e45b879e92cb011407a913e83f707cc00d81fa92bb2294446494fa1be09d2173c2e708951d263a4800690f31ce439b82a90b2a19f2409cc1f074a351a281c73b0e6e)) (q (ReplayFast.packedGroup 6 0xddc2f885f716d2092433481c90042006c4ff8ba313b602b212cc57b0ad2105a118c73b0e720e2c2bd8389019a010401f85d6842b096c21780b882b3039c24d8bfc815b126c056414d8c76164407fc59b0b1d03e61068cc881a3083466140cf841a3242056c7370e6a1d7c0568bfc816b212c3ce40b3871e1212057c63b0b1d02b60748c888097012c529812b143901de65286211941013e027832106363462027ccad063a3252025c12702422a82024c1b519d500de39a87390e76301c0248a55009e012c06889fb030a00dc012872b0966263c34285770ad20e141bb801b00320b8c24d86f6809700dc027807707161cd439d857b0ad20e241bb8017003600640658c6b02fa254c552808b042900de03b8571006e15ec1fa40378e6a1cec2bd8389071601dc0678953009e012452a8577070a00dc614804b15da00c44fd8995227d013e39a873b0092295439b8c090e72301c32986550e31012e39a873b0af60e241c58077019e254c025873718121ce460391671702195401b8d508097013403b873b0e6a2c9c28190ec809301dc39b87350e76302439c8c070af60e2c1c4838506fe0ddc02480e30096033c8b1895313f6013c026806b182600c45768037189619545c091670a06311a027c57b00ee02b42b883f280971cdc39a873b18120cdc28b8739180e00940598bf3015e012c4fd84b30169012e05780ad0e6e1cd439d8c09066e145c0c180770e72301c395857b0ae20e241bf899901aa2e040a1879b0f3a1d643ae87db1162012c37e81910442013a057c0ad0092038c03b873b0e6a15ec2b8856907160ddc08f8179154a048c60080af13f626644548c4b1a6235841f883dd009902ce056804901c61cdc39a873b18120cdc28b8739180e1cac2b8856907160ddc32984ab01f2047c0bc8aa50246300428084fd0daa111437c88ad0eb202ca07cc7350e721cec60384ab0e6e302432980ad066e145c0c180770e5615ec2b881430f361e743ac875d105e22c423486fd07e2013401b83e5189502d60c182f90222200c0a140ad8e6a1ce439d8c07016a2fcc25587371812194c07c80ad023e0cdc28b8183027a1cac0a180db0f32010c022875715da04fc44b82f70d8d02d6056873b0e6a02d460084f500ee15ec2bb85710ab611da07cc04901fe053439d8735015a047c07c8739180e0e241bb837f070a0124071916313f60be4259857b071601dc0678953016a300427a84f90e6e302419b851703061cac2bb85690062050c57687990eae225c4b485a70d8e1b1432886550d0a2e04327849704ee056207cc7350e760e241bb837f070a0124071916313f615ec1c58077019e254c05680b5180213d42bb856901fe05340188aed12d216ec24a80f917f2039c552414d8e6a1cec2bd8389071601dc06789530aee304c035814d046103fe39a873b07120ddc1bf838501c6458c4fd857b071601dc0678953177e00cc60f40b58092038c39a873b0ad20e2c1bb80b50a6214d45f48aa5014605f205ac4c9015a04f409a811f0772012439b87350e76302419b85170306050c3cb87611072136422280b50b12163407cc56901c60ddc1c5817d0e761ce439a857712f6007c4fd84950d5e0eea05ac5690092038c1bb838b015a04f409a817d01460f52058c38506ee0b6c2d182de815b012407180770e761cd42b4838b06ee05e455280ad1802048c29a8c33016227ec39a87390e76301c17c84b30e6e302419b8517030601dc395857b07160e240a187990eae1e2442181110ac2009405a825881631cd439d83770ad20124071838b02f22a9409180770af615c407c40ad8e6a1cec03b857b0ae202c405689fb01f326642ad8ca6815b02c439a873b06ee15a402480e3071605e4552873718121ce460385770ae2039c0728bf9028a02b45f9845109fe125c2ee86a50dc902b617c84b3066e145c0c187390e6e1cac1c2837708ba194c653814302c20a743cc80ad05bd02ce417846481631cd439d83770ad20124071838b02f2048455240af8e6a1cec1bb85690092038c1c58179154a1cdc6048739180e1cac2bb857109660be40738bf908a2125c27f86850daa02bc3288476815f0cdc28b86f90ff61b0a056c7570d0a225c361404980ee15ec2b883f50e6a1cec39b8c0900921d5c02687990a2e060c03b838906fe260c037821f164d013e1f985030099012e32a82f30521012639a873b03061ce46038789009227ec25982f90219012639a873b00962e0444b8739180e0e241c2837f06ee013c8b1899901aa321c5f982a90956012417b804315d901261c2899900ee30bc1c4837706fe458c39a87390e76301c39586c70092254c0348221164d013e03b87350e7615ec1c58389009e254c08980ce809f1cd439c873b180e02b45fc84a510861e8439b8c090a2e060c03b872b009e0d94176814501ee044c55285390ac2059c05980af1825013e44b87350e76012c5c08739180e02b45fc84a5009e1fac39b8c09066e060c395836d13321b0c345814501ee0d2c552404f8e761cd41b5825704a62bb459387350e721cec603872b1332044c02786c6815b1cd439d804b1702225c3f5873718120cdc0c180770e72301c395857b07160e2407c80ff154a0514176835106da266408980d5019e2fcc4a984ab04ae094c3638aed164e013e2d3897c80971fac3d087890e6e) (ReplayFast.packedGroup 6 0x2eda4a3c6ad176e16ac5694467833e160423387a4927f1cec39b80370db22ffa475c73b0e6a144a437c88f10dd22b645187a5033522a61d181cd0bad21b639c87350aee15a443648398e761ce441c48a7837a1d3e003874f0f6d227e68c82b7191922662c080070e9e215a44bc76f1aa921b605884950d651e765c8868917bd1dee5fb8ae88edf350c2418c788d5b1cec356410f92de043a3afc3f704460d8a3a3c13f0db21d0e39d87390e6e1dea356cae717ee2ed2087c10f003e317a09fc7390e6a00dc09f879d0b5a2f0a087c75f0ede1d0c3a3810f18be21b415686ad0f362624440cce51a8621fe1c9825e90db162c2c487390e6a15dc2b486b304fa007424a84f507aa21b422c48758b5616b45a1486d8146035c09a483996c22abc2d78b40821f0ddc1c2810f05c6007462f410f87120ddc3af82430ede1d1c2bb8569021e007424d8989023a35523cdc58b09ea116a087c5890af615dc2b48c6918ae31b420b822d023a043c1ea47438e861e6c00f831d18b11d0e3af83770712090c6a78d590e86166c41c886d0e761cdc18e887f0db221d45b1487f806e21d63108d0c90db1d7c6a788071ab120e618e8d088e871d1c3af876f06ee0e241218d591a9e0e1416e88070e8620be18e8d148e8715dc2b4870d023a043c3a14807845a0c7466c478982d204ea3b7c75f0ede1e244038d4f0b4635543868037102b18846a548078f121e6e00f8c728f131dbc3af875907120ddc1218d8d19f21e6c0278807055a06f43dc87e710b223ac6c2476f8ede007c3c4859b1a8d1e263b78789009d201e2c582808edf31cc1908c528ebf16842cf859918be1d7c672474b8e96113a3afc75f02be351c6aa876f0582007463c476f870a0ddc3b788038e761ce44018b9d171216ac5c54805904e113a401c73b0e722b1c56485a915791fee2cc87db8af615dc00c83b48f7b16842cc879787120e14878477da1c606ea3a3c7470af615a41c483770efa166c2d18243081e317c3de815f0ebe35643ed8d471a9e1cec39b87970be61fae36c8b628fb71cdc39a8b550db22d4a3eccd59063a340a3dec5a313111e865718ae50b522b3a3cec7390e6a04fc577479b9b1a08b467c477d98be007c3be47998e1a17fa08ec7390e6a04723cbc13f130d1df63a38c5f0e721cd42bb856907120e141bb8243003a126c17189891aaa047608e877d0d121a1c599477d8e6a1ce408e81450d162d6a3bbc8a510d91d1e2cc85a10a2a42243a382230eee1df4673478b8b522ba23bec78b22251dde3a38223211214542cf85a10b321e5c3b0875f02be019418e878919b234242c0885110ae214c452883f111e1ec440787c3037a42f4102877d0eed1e5e2d08cf90b3e365c84487971a321e262c5838506ee1e223cbc2b904bd1e3e42c85808e8f1d1c69d478b9ab6075c610478985021dbe00e82e28e8f1cec39a836307ee4224032876f0e8d1df639d87390e6e179c2f2877b980a2bac2d78bbc8ebf15ec2bb875e8eef33b46c082b91a191dbe03290a50ec31b7436d80468e8f1d1c1e08d8507b634da3afc01707691d766ac87598642326a3abc06510f91d0e39a80470db62d7a395caf90be62bd237bc7350dee2c6a38cc22b12c11bde2bd83b90ae20fcc39d8b0d162e2bd42fa86f68dfb15ec2b4851508291bde62483e11af91a962fc85f7006d19a665283211b1919961c887468c4f24fc4a580931255156e046808f14e514e65e88bcf0bc62c3a29ac04d0e761cdc5e385f3161a178c5e545158b1215ec2b484110949144e59c8bb10bea2eb2281c131128d13660ab809b000e430c3b744a58e761cd41c4837706c6184c2d08240892f1994339858e8197099c06544858bfa0f0485b887488cb1514394411d966a42fc5ac411982320372021c04302390ece221826f01990ec61d88575076505ce2188172886710e428d857e88531ccc31343bb8e6e0c1c33686ce86d7191c22d42f7866e1bea148c733069209441b64259896e1524219857e821b129c073810c828f061c0358515028d02b631f847108b1011e02387370e6a15ec2bb838906ee005c00f83af178a204c056824313122da20acc2f703b505063be87f5100d043e27a8492808f1cdc39a8739181600dc0238bc50b52351c39b87350ad20ddc0a0801b004a00dc39c8c0b008e2f142d4842b0e5615ec1c4823112ae096c0ac86270be2105c124810e82b31cdc39a8739181612bc01b85a90856220c42588050755050601b87370e6a1ce46058047178a16a46a387350e6e15ec1c4838b019a255c023873b0e7215a41bb85d7015a105c08781c10491043e39b873517da00dc5b485f7077502b639d87390282175a023c95b015a09642f880370e6a1cdc1488957085e096c0c3873918161cac1c585770ad20ddc0128019008e01140be8af113fe2a9c2d582f70966189c43f8881113a1e34362810f0d0a0562056c7350e6e0a444ab8bed015a0dac0e183bb8e6e1cd45f6873b16d20d8c0478c6886d71cdc39a8bed06d602b414889570e760e2c2bb8569070a0ddc08e817d13fe2a9c0468c1518d200c41b180b715e10dae056803708421cd439b829112ae096c0c3873918161cac1c5856906ee009400c804702fa2bc455385ab011a189c05d836791060bb6425877a85230e2c2bd8389218102b639b8735006e1ce42bb85690712)))) (q (q (q (ReplayFast.packedGroup 6 0x1d561c8844f0906007477c401580ca0e442c08853111e1f0c102822310ce2144452888d0f62176400a84c90e8e1c2c34886bd037616ac2f586ef0dd618f47c647478bb21ba437686ef0b1617ac30f8614883b3bcc3c48f30802b08ac1c8858110ae20fc413880f0e9a214445287b100ca113c85e83c508fe10741f083db07fe206c45b87550376001c0eb801483b70ae437e8f9b05721bf41c8858110a2215c42a830f062e0c6c452883f10e63ccc3d8874d104e1f4413a81bd00ca0e4411281bb0506331466382ef000e0db43f6889b0f76076c0048e370292037c09c845d0992113237ec06507221ab62c0868d90a2215c42a88a5107e21cc3d8874d0fa206ec13a8197000d10660328391217a113c1e28413083a11fc1ff911d1055104e1c890bd089e11341ef83db08f611a2125c4190ace104a122c24506e6092a26cc05b09b105162b4857b082e362463487b902891a260ab8a70823b0514352811c8d0722dc3e645d587b6347a2d2c4790e950b6635882d912a905160a287390e6a1e7228ac58110ae20fc3b08804894b1bc46ba438b9a9e35546a38d59102a1c3401b42498cb22fea0e3c7e70ee5043e41f877081db012439d87390af615dc1c4838503e20ebc2ea40b18726350a024c0ed038e0924024810f011216242bd856907120ddc120896f0716169c25285150162105c3b786830b4a1ee2341c7370e6a2d545a98b310db2227c67c4515849225bc1c585a7094a012408780890aee15a42cf851509361e6c02744a58f2e03b2124c0ed038e1294024810f011216242bd8569082e09243dc88810b4b24b43ae4249821e12943b785690af6022420b873706ee0e241248b530e6a2d544b785a50db22bd43bd8d848b4b162c13f80ed03421a0a252c0ed0b160e241c283770b3216842cf879703e60b8c89941458e721cd425290bb02891296343868d172503b607685690af6043c04485a1082e167441c84a511021ee43d08d46894b03b441c838906ee043c04485a1048e167441780ed0b42167408784a5046635ca252c0ed009220e42b4857b021e02242d084170b121e843dc86a5125a19a21c5c10f07161dbc2b4857b0112105c1c48377048201242c487370e6a0e14027892d0f722d545a98d470db2166c6cb82dd112103b6024810f0112162c2c487370e6a15ec2b480ed082e129449685a509ee1b8a2d2c10f01120e241bb82410ede1ee42b4857b021e022420b87bc894b162c2c487370e6a1b943ae40ed81da0e2e2cc8d46827f0ab414040ed87120ddc0878089048204fc076838b0ede1e2c2d389468717043c044859f0a2a3454440831d1b2d03b6024838906ee043c04482410b1215ec2b480ed0716105c3b789330d590e2e09f85a707120ddc0878089048201242bb85690b3e145467b879b0456126c3ed878a81db169c1c48377021e022412080ed0ede252a076c10f0112167c28a888101d904fe342813f0b4e043c04480490aee15a42d285151102013c3cd84f50936040c09d413f8d0a169c08780890b1204fc25285a4827f043c04486fd1102012434285a707120ddc0878089048215dc2b480ed0f36126c3ed878b10b2041c02485a70ad21a142bb879b09361f6c09f84f510061a241c5801910250e2e39c873717821b5c5dd40ed8b4e0e241bb810f011209042c5838b0af60e14076828105c61f6c3c588590e8e00640664859845633e23a3c78b0e721d1c4a485a90b5a21624a4c747027e1ce439b89571291205640a8d4e907316742bd85771071255e2d586d915b1254e35e86928f431cec3d089530b5e16ac5d649538e761ce45f285ad175d252e41789478af615dc1d649338f7224b627a83d491232cc439c873516aa1a245a848818092162c2c488758e6e1cd427986e290db21cc448485994c6022c49946ad8e761ce45568b510b562d3a024c0490b461ab401088968d5b01242b485770b46124c0e3857b0b3a351c2bb86ad1073006c1da479d8f3a2f823fdc08f012624b2024c10f0ff6167c3b7808906ee0e24124804910da166c3ed8797105f351c3c5c7390f151e8639d87390f411fee0248377070a0b742bb85690926043c044858b0b121cdc39a838904821b946ac8ce504560474417475389f21b8a024c10f0aee15a4024859f0b361dbc3fd8479092a1e5c41c8ce50b1215a42bd810f0112105c3dc83d50992351c6a183930ea606e40eb8019183d20e6087876f01120ddc1c482490ad215ec20b873b0e722d3c5a88aad0b56351a3fdc10f0092167c3b787390e6a1acc15688808f7b1cdc39a8b5516a61b646ac47b99296353a024c0491aa91e2e41c8875156216a455540498aee15a4249810f01120e241bb824100921dbc08e82ad1a9e339486e87b90fce21648738d428ef71cec39b8b4f0bc62d4a3b7c22b132d012608785770ad2124c2c5876f00920ab4672822b037a1ec445287c12292043c02e8d4b040a083465f46ad8e721ab44a340498ff616641c48377021e0224120811d0f7a1e2c401877b00911e2e1158cea8edf15dc2b48493070a0ddc171876f0b1609f414c83890b321cec39c8737070a07cc341878b16022e5c5cd8b991586178c2d58d7092970ff469d478b99ca0b0463c46ad8e721ab45fb878a92932a245a1808b12911dee39c813f0d121a343bd40498e721cd44a5813f00922b6a4a5c6890d1a) (ReplayFast.packedGroup 6 0x1941e090ef0302132445a879d21321e94888895d061e0c5c3c482b10d7a1a4c34782730e16197437786e88563060426584cd0992338c66f8fc31d5218f41fc86eb0dda1dfc377870b056217a434786230d7e0ea240dc1490109200e7e08803102f3eac407c2990fc1200e2ec8393116a1e7484c87a50b0242dc888895d10063f0c35e8801217a1324223865b0cbe1bbc13986e90e161a42401c0650c7a200c26486eb0dde20143468e40900b08441f085ee90070f0c400c3db1f61054e0a98f6a8fff43bc22547f5a2720f0a3f9c44b103e0e823f8c275102e03c23f7c3e10781054e0a98fbe8fcf45ac156877e82a7054c3f382ad22d63eaa3f3c20d02a601941c991110b0242644ae90ef21361e9410282231f7a1f9c34986bd051e3ebc7e587ed8c961fa614e827e8fcf08341c984831df63eac325827f0506119c00587e5803237523f0c64b04fd1f7e141827e8fb713440c0415382a63efa3ebc14901bd1dfe34a877f0301054e0a982bb041a0e4c45a90cb04e6067c0058dd50fab006477d4153841a01941c986d502a625823e8c4c9050912161c8848481df012407740438612010a086c18502190bde39782f68f9b1ce48b44399871e0e621d0c38f07411b1e39886c68d8b1cc436241438306050a38ac72d0e291c5e39687168e271cb4389439b871e0e6a1cfc38f073d0e761c7839c8d871cc436140bd830e02f205cc187017104460c281108df31cbc37c46fb8e5e1bea1e0c39107810f0e1c883c2877f0e441df43c587220f12312c7330c491f0e425883c8f47212c3d140078fce001a3dec7e70fa91e163f387848ed71f9c3b54783907e1e0a3b2c83f0ec91eee455883a8f6322ac3f047af90e6222a3d2c88f10cd1da644787688f43229442e4763914a1d8a3cec8a3110d1e6e451885a8b03215c2c04561909a15823b9c8470ac11d4642285608e8f210c2b04741908215821b6c7f106d91ca63f7836c800f1d4400347278e82001a227c73b00921cd4309444b8726112a0c0c393089d058e0c0816282cb06040b240bb830e02ea0b3c18102cd05ce2a1817288cb1cd423240cb831e032a10ac18704290576024815c86070c0c8ae47258d4a2f9a066c18f019905f60c4817c82f306240bc46358e7618d2319c73b0c6518c639d86308e471ccc84347098e6e1c22369c7390da51c1e39a87288da31ce436846cf8e721b3a366c7390d9905ee0c4817a8e071cd439347018e6a1c92286c7350e45113639b870688331cdc38143b38e6e1c02148c18f07650a1637786ea82a708341c8858110aa0c3c18b88730fa209d4142828b0522054c7de42918722160442a88730fa209d41418853111e219c42b883f104e203c42888a5111a0c6c18b830f1e823f2c31e829108961a54349844f08ba1c2c35d84c90d02104e2c286ec852333c4677847f08f6120c77f82910992132c3c48eab044e0db420987f30bde1fd445986f885230e4422690bd08321434113841282a70e442c08853111e219c42b883f104e2144452888d044608342ec828f08f6120c3b982910992132c3a3870b0d223aa411381528e9b187c1fb861688270f641ed8cdb07530db42b08a270fe5054e39884c91f86337c31e836d0dd61fcc37787f50bde21341ec815285230e442c08857107e209c407874d10a2229442e8065217a104c1ec83db106620b4003884b1156002c0cb87f110020ea42d98cdf05211dce00e8efa8dfb1324346c1490271005600a868d1fda3fbc7b98ff10726074c106858110a2213c45288a30f621e9486b819b0582002c78280191bb51a3615c868d0dfa21fc838906f041a074c3b981b700061e5e45687ae8dfb1a3415c887f1f251a3615c8f830d1a41c4837820d03a61bf4001861b03351a3615c83930b02080c346428f8d2a113c38584c90e8d00561c88015051e3ffc7bb81d322260e442c08851114a1ec41158eb703760b0400e8f0a851f01941c8828f1fee3dd4106858110a2214c452888f0f621f0c10290d704560b04759801d1e0d0a3e0328391051e1e5c10689608f2f01941c88cb11966160442b8853107e223c40788270f860814104820f08560af4159836d0fd21fcc45b87f50fbe213419184d1089e113485e847f08f614341ec856088570e4412f428f80ca0e44114822b1ee208342c0885110ae213c452883f11461ec442e888d101e209c3d2879705660b040da819b0332004c005828f1d6a0074784428f864e0e44215844f099a134419187e50fbe1fd445b88c10fae0a3c35e85b10d1e1ccc38b442b872211fc23d868b0b6a16c421583a90ffe22dc40d87df07fe0c8c26883c48f2f08ac86b81bb1d6a074400b8ddc8eff1c2c26486ec83b71fa41b64015802a1ab40ed477383a64392356c39105720194356477186da1fd43f946fd8572074c3be41db85720e447d18fa11f3a097c2ec822b1d460ae41c8858110a2215c18d88a5107e3cd4446882703b613243c48ef709061a54349870b0d7a1bb431e8fa483b70e442278483003a3bda00ac2b907221bf40ed858110a222943d88015037a0e442c08851114a1ec41158ea10376075c00b8dce802b0e442c08851114a1ec415c80150eab07f40de401587220c6c15c858110a6223c3e18857107e209c42888a50efe1bf40328205045600547528f370eaa13243c48ef9090603cc3aec1550275)) (q (ReplayFast.packedGroup 6 0x4ac04d48a38e323daa420c1bd0d2a088c420489f83ae06ea44dc45d08b1224e23784588e33019436a820d11260cce00983db072242642c088b5101a1e9430490cb078617bc2f6839d0742067c0cd85050666196438c480387ee200a449c20d00ca0e447d89099213608141158893002e3afa449c8b521960f7c6f2487d8c9217643f1c5990b1d1d36324912c8d8317ac35fc86511690266324845a802b00543a6809900ca1d343f18015003621f4360859d07223e2c6e685d9001a0f640038f8d10521afa448c73f073921f63a68f78908701941c88898905f0a0c13a46658cca0f02413c4350c6902661c88065003e008400d8e9d1de602646e647ffa27243d23f1c0150e9a008442147b18c4216ca3a6c74d00291e260b18dfa8e9b01941c88581220e132e00984478016107600d8de487b318f4191c5910b1d0ace0108f0c8453043c3e241b580423c7200ac22907b206d400a841d1f1508a60da83db1ef1089616080f2836b0f6400a806507221b5410691110b02426445a895d216e426c3d290cb040a449c1168229044a1d341e185ef09921344377832d08f61c2c223869505720acc0da8323033644bc0098d2d03b5111e1ec83910b0242dc032874d078242643d2820d0bda10841e184cb21360814116822b224e182422387888e9b083403283d90722426484d8205045a08ac45a90cb07be00541ed8ec7002e37b220ec22d0722444484582bd00ca0e442c090b707820f0c1fe84c909a2107474e46e980ca0e4431091110b0242643bb90b70f4a17ec1e185e90dcf1c2c26486ef08f511fe3e3820488f71ba42c686e687f73b4c1fcc01d1e390f7e0e8883887b300541ec8f6a81330ff411991110b02440c883802b01310f660328391041a160484c909b040a3f041198ea9002e058c6ea428f803a3aa2107c233040908261198960830b0f042fb85ec82c7002c883401587221b542f880150b320fec3d891110b020a3c8458209041e0f640b182c1037a08ac114818482c720bc032822b02c50f6685b806508f611fc4218f79197a32e400e83db0efe3a741e183f90456132c43e81bc851f1ec42ec85f100ca0e4488885812132257485b90ef21361e9410291270e9a088c11583df07b60f6474d8789003a0a3c77847b18bb217c40328391041a44442c0909912ba42dc877909b0f4a0814893874d044608ac1ef83db07b21e24147887a8f1311ec241847f0f110fee00a8f6b0b321764106806507223ec41ed8013104e1d121a8c22b057b0b040de41638722160487787db22222574845910306a206f41fd82b9057a0acc19187e30f621e8c45c81630e2e025434781870e62259a0c2c391222216048b9895d21de03c407986950d261f6c0c282f90a7e059439687a306d913363ff889286a30e4488885812206422c85b809b037a0f141a882b90582133419181630f461f8a447c22b0379221e847820490fb0af415983a890f73afc419c01d1e190a3e160828e8f133afc68d8f0d0e8244741ff83c5099213443c48f4c8e9b01943a647e78516067a3bfc39107b621f2391c4b90d9d1c6639186f90fee21ea215c0130016374a0a9c28b04e900562ec85f1088a0ee436a8153002a1c643258391222222d484590cb110e1f9c3bf8833085608ac417cef3003a3a723bfc3910b0243bc888895d0bb20b043bf47e79086007400c8e9d1b9a08ac0eb91128e331c643258391222216044ae90ef0fcd1c660328391105e3e1c00e820d0e323b3a446c1d12225222e2d781ba910f074c10690d7033209ee156828304f52206106819e90ff08ac1024873839a06b2433c3a51b85217635e865e90b71ffc2c04859801a441a42bd1070fa609d242ac63d0bb21bb4375871f0dfe0e32429c2a103be027a428c43d0199213e26380dc909b0a940d8484b86b205f2423c3db001a0e72422c0ab00e51b061c986c10036414c45a90cb1bf63e2c41fc20d107520b61ed90bc8d8320b4010801b108a083c104883f10860e4c2c090ef222225742ec80650d820e4c423878e908b0e4c41f909921360194102822310860e4c84c87a50b0243bc888895d0f1e2114423c2ad22d63dc41c982bb000e36ec0068ef0908b0e4c147484389063bca360c6950d260d3435e8181099a1b02420c70b0c391b0636a86950d261dfc39687170d8218f44608ccf0ee120fe1c988b5219642643d2909b0b0243bc888895d00ca08341028223107620fc010801b072636fc14782ad057645ac6ec483f872622d4865820d090620ec010883d803636fa41dc1d91073002c0cd482d9f0e083403283932132426c1028223116a432c3d2858121de42dc304911112ba20b4010801b105e441c1c9800b051e3774419c2ad22d520be2418f18905b16841c9882d051e4034223c3db00260e8422383c2905b0ab413981cb039a0662415c73d21961f7e3ef819e904f019484d880d0f4a1d3610283c10bda088c3a64817929e112a401c7a5040a17b4111861f0c2d1da605580090e8a1da403948018f4a17ba0a9c1531f7d0c3e35e82b1a222257434941539f7a054c158830e8d7f117c225430f8726160485b8801217a134479f42b19f82200c158830f102d0c5e42488be861f0e4c888895d061e1af434982bb1df50c3e1c98581222243bc4ae85d91df63f0c15d863d0efd0ac640b85d9100620041c98581216e) (ReplayFast.packedGroup 6 0x9fc2bd85710712006408383d1019a115c1fa80d70532087403f45d58b0a21d42c385770ad20e141bb801f003a0b8c24d845b09ea0cc4027438b8be215ec2b885690772103c1f785d5071526ae119877a90f308cc23f481580ca0f5c332438b8e761cdc40a8d4f17aa2f1c37886a50dd2356205bc0b71a9615ec2b883ef0aee169c1d6838b1a7635442ea873b0e721cdc1c4837f174a2ea45d3875f0caa16ac58289fb16dd0e2e1c58d4a8ebf1cec39b8ba50bc62ea21c5cd3b0ebe0e2c1068879197d0e2e032908900921cec39a858d0c7618f484c880d0716184c1fb89b507890e2e2d3838a8ebf34ec0329089016e012439d87350af615a43af858d2132426c10282230c2a103c4d58d4e8ebf1cdc69d90890e6a27f484c89f7213620343af84c908f635624fec7390e6e19ec22e8d3b00ca422405b857b0ad2103c4d585810c1234bc1ed83989357169c2bd85772132426c102822313560ed447549fb8e0a2b323b7c76f18d10ac615d82b092eb0e241c2837f06ee3614106916487d30fa41068211186d02de05b89751ab126b64d68d5092eb1cdc4ba84c90e6a11ea4fcc38906ee090c39d8d3119ea361c1ed822d169125d64ba8d4a93d70f5c857497592ea175469d4975872a34ea05bc9f9006e1b6405b439580ca42ba05bc9f90daa1cec39b85710ad202dc27d876117fd02de39b87390e7627e4602890f1a9601241ca80b70b1e18fc45a88650bd225d435e8d6107b634c205bc58d13f201242c786d50bbe0e8c3a185a71026005c05b815c872b1cdc39d890f0daa012439c87350c8a1abc3b088b517fe21944f585e917e20e5468f49f993f2352c2f086d90af615c41f7804c93f334ec2d487390e6e15ec2b889f91a9617941f78bd893f31ce439b8735181627e44fd89fd1b021c344fb8d7c93fb1b5402486450b1e27dc2ef49fb8daa1ce439b85710ad235a427d84cf180527e61c8862113f21afe35f85ee93f30f6c69789f787221e3c84c87c7101a1d843afc73b0e6a0194102875f078927d63ce88b493e7004c1d049f183a606e24f7c1e103591efe1ce90a70f7d2096009882493db029420849eb8ae215a422884fa88ff019423f4863a20a218a44dc1cd113511fe23f83c093d31ce439b86d91805279e1c9909893c7012439d873507120ddc12182410816184a347c6bd0d1d21d6324887493c3055c04d49df871e1ce439b87350b0222d430490cb0742067c22f86570cb2271460549dd9856006c67b49db88be216a4ecc45f0891275e23e839e939708b40dc47eb8e761cdc3f5493f8e6e24fc2fa89ca84bf08b412f49d5899e06024e9c5f316c51a46348886d21991d5e1c8875693a301941e049cda27e03724e5c6d916b927261e384fa908b014c42249c78026066a3b4c0530ed127166b6870d1add270e6bd870d1aed270622f89bf874218241c78580937b117c4a249b9a2221e842da49b78e9e06ea4dac7611ab126ce1fe8c5e936308cc1168c568e571cec39a872a92c308b44b049af866a04424b5c96b06d926b635e8d54935708cc00b8c5e8e5726a43958afc93531a9439d8735162e17d458d48eb8e761cd447586a5168217cc5a349a780ae08120afc01f02bd26964d28c2703a630624d2c1d103b233aa4d1c389070a07ea4d0c6110e0d267e18086d0933b0cfc10f499b8c421afc2f6499987fa08cc44549978c9213dc22c45b18d7a16c2445c0650722426484d880d10de222a4cacc7f18fa0e324c9c0750ed620424b3c6f90fee259a225c48308952646437880d213601941fe82331117222c102498f87b60e841e1898788ba132422c4175845605d24c1c2c1037525fe27b809890e7081c439497d867209741c648418dda1b9428e884092f73114621838c92df327c64e838c92b7176411e914a92af132485e4955a21208124a7c45f0cc1252e15c827492931af432e4933840a081c0d681cd037105d64998174928f10ec31c4933839a0e44889417580ca0e440ba81ac916f0f841ed8e4691571cf48538788914709a431a489b850606ba417c2b90376073441747b590da1ed2417c82f035d044e08980dc89b7448c26d4225890608920bbc1770e2d211e1d28846854307b4150809e8667117426490f4819710f40654073842201ca00ac333002a01941c890992222426c406886f2116226c102888b07fa3a7400f801d1ed60af4779489b845a08cc74e801f1ed511fe23f881091170f042f285fc90ef00346e346938f8e21da199c01500ca0e441069099213620343d28205045a08cc0c283db05cb3ec400f8ebe802b0b9400a869300ca0e4400d85810c1219246e68f7907b6003419987e791360e823c4c3db07410b96349806507220b942c0801b0f110cce1c884c9218d0b9610680150c921a4c03286d50b42176417283d900360ccc032839120263794005873d1056432c3f38fce90830cf4384483f86021b3a172c693041a01941c886d500360ccc45a90cb201a20fc6f24015802a0b947c24825904a0e7238cc1630f550b9610680650daa0ccc80542e185ca0dc417046939156192445183912132203403288b707b60f0c264877f07ee44444ae908b0b02182438c8f8b126621042cc8f870c92026422c847908ba1a4c445839892670ab415c82811ee12106888895d2116176404c8479108122de38c8f7891571c6400a8f84914b))) (q (q (ReplayFast.packedGroup 6 0x34c4614862107b60e945d2475993460b623a9c4d121e914d6009839c85b30b641bf8389043a013c2bd8569081e352c6a78535198208344b9872a8e871cec39b87528a6b0b646a58d4f0a6a1a9465f8065041a081484d87428ea7011c2f98b248e87013c84490988a6b0b641bf8389043a013c2bd8569081e352c6a785710e8626a439285e707de14d23a1cd4b1116353a197c233065e007c633461988be0e7a2ead0cd0b4b432413a42d99a96013c2c98d4f05b2356c31085a51ab615ec2bb83ad0e85169602785951ac2161c2c287370e6a1bc43728d6485b3353c16c85158b26351a16cc59505b20f6c1c58d3085b318842bd804f0ae20fbc2c9873b0e7215dc5e98adf0b5e0eb45d241c988fa0e620e1c75f160905861ed839d0c120e442c040d187ae021a067d0cb033d013e067804f0b0e1614024873b0e6a353c30a89e302c2034444b85850e761cd402480cf1a9e070c30a40d181a2161c2c2873b0e6a01240678d4f0c2a184c2058c5f00ba088c6a583930e6e4264866909b21d208141068cbf0dca16546ac8d1f1aa21d844ec416180921ce439a85770ad20b6207cc0f91ae103b62d28d8081a3013c6a140cf809e352c067816101da034437885151ad5034607681611a96013c0e486211ace164c06841c9819e03b402786d5039205841038d4b0b0a15c42b48389070a0dfc1bb85e907ae08444bd83d30c32021228ac59501a103b60b08d4b0b0a0e4c07686210a2a42643d2886f0bd20f5c1e883f703fa17f228ac0cf1a9603b431080370e1a058437885151b1e16542d2c20d19a5145631080370dae1752076c0cf02c2352c2d285910b2603b4378820d19a103b606780470e1a15c42d285910aee013c23b8593072605846a5873b0e6e14546c78d3319a6117c0098bf1116a17940764515819e0e4c2c380490e721cd428a474b808e1cec39b89d316a5169606783931a96161c02487390e6a169432884a50e1a14546bb45a582c2352c6ba859501f10586067804f1a96169401b8621008e1bc43a583930b0e012439a873902c2145635784790a291d2e6b385911ad516960278d4b019e16940e4874b1ace18842f586f11ad616546938cc3071e22d486589c71076074c612801b19d11d2e0278d4b019e16940e486d50b0a15dc2b8856907120e141bf83770b22164c23b8d271ad6330c1c786f1002617bc45a83d707ca432c1e9897b033e13fc14187d68393013c3d281c88b4b05840678d4b0b4a175436b85ef0f4a279a360c7a50bd917562c380490e6a1ce4357847901dd16962c283d707a613241c9858700921cd439c81610b4a1aba0b0c0cf1a96013c36a8161066227141c9870d0e6e15dc2b8838906fe17546c786f10cd2164c699847708be087458e46699aee188436045d58b2216546998d7719a622d486589c71076074c4ee4331806e178402341618e761ce4198870d008e1bc40b085910b2634c4668838f002622d486590a7138e22a41ce4161806e188439c8737094a359c2ca83931a52332400988b52196429c0cf83a1050611740b043319ada0e4c19844a5806e011c31084a4866322d44cd88651aee17bc2c886f11b1d033e6a5804f0b0e161439b8735019e1b8c1e9866907ae365c1988cd712ea1752334c7350e6e161c2c280cf0dc6013c6a580490e721abc23c83d307ae19a44ba8cd71ade0e4c3a58591133635ea3a5cd37002635bc1c989bd1b2519a639a87370b0e16143718d6f0726165469b89db1b2517566b78393133635ec2c88d371b26004c4ef43319ade1cec39c85770ae216542c98d3708ee364c6bd845f0c421af45f741c9a1320e3c69340cf809e161c2c287370e6a15c42b480cf0dca13fa067c0cf1ab103be1c9874a819f161c2c287370e6a1d4a03bc4830e95013e6a5804f02aa01dc3ac858510ea356203bc5850af615c427a89b50f15013e06785d50ad20ddc07781c9009e0cc42c288750e761cdc551807709ea2a6c36b8d5880ef1cec39b8aa30db232b2027c0ef009e17c42c288750e6e0e241bf866913fe32b403b85910b26329c10e8c910de2083453549ff8cd227f627a813a8cd3033c2ea856906ee0cc20e4c0ef009e17c406785d50ad20ddc01b80470bc201341e381c90663028c0be41c9806e011c2f0804d0bc61cd41c4837f14da087410f807d0b2604d403b40ef8b0a21d41908d58809f1614077878b10ea27f4044866902ba278c02781c9066127f62c280ef0f16033c43a86690816317a3c5c4f507a503be06783c70f1603bc051857b0ae226d61fa88eb829204d2077c57b0b0e033c1e3845b0baa1614024873b0e721cd42bb8569093603bc35881c913c51e2e2c288750f16012439d8735009e109c4f186150cd11e2e2ea8569019e0f1c2c385770936116a076d0a70741033e2c2892d10ea161c027827f0662161443a892d089e19a41c48377136a033c076881311d6072412140ed8e761ce42c980ed038a175a067c9b50b0a113c334838906fe0ddc00b801b048e26c43c5821d019d1e2e2c981a51ab21e2c1908ca0936b161422786690af615dc1c4837f06ee0eb41d78593002e087412380cf8e5625d419080cf194517562c288750baa24b402785d5003a26d22eac9fd092217524fec58700921ce439a86af0ba927ee23884568bab161439d857b0baa00844f180ee936b16141bf83310b0e) (ReplayFast.packedGroup 6 0xe8c1ce8cfa83cf05140df86410dee35620dfcd5901da011c0df80370e4a0e4c02780490e761ce41218d7f0662178c25285cf0b9a07341d190990f1e22d484d87ad214e0b641168cf512da079c668883918510b661028001073a34c2121cd5901da011c0df838906ee090c4b880ed008e1c9422287390e6a15dc2b88b670ca611dc5ab424381da011c6ac86f1065d06fe29c8d7c81db35640a280ed0c8e1bdc6ac86d9037e11e46ac876101de1c920dfc0b7028a03b432384270e4a0e4c2c681bf0a16188484c87a510de17a42f583d707a20fdc0fe86b6837f03b439a87390d660514323842706ee15ec2b48389070a06fc12182db0c52007420b41bf8e721cec024804f0b9e03b439a86b3028a18ec323849f1ab21d84213837f0e4a0e4c05b873707120e144b681bf043a0aac314893f078e2d2c16c85f521d63012213c14501da191c6ac81fb863a343a076cd4f1ab21c340a280ed1b1e190421340ed9ab21c346c087250726013c39d873707120ddc378872b0e8619a459280ed03fa11fc0fd81ac8cd3360402780490e761ce41c4837f040e087440c86688e871c9422286511b02356437885770ae211dc3a1472b9ab2051439284450ca2193c3868d810de20e4c02780490e761ce439b838906fe17d43959111116a173c845879d039a1d2c13c82ad036e33dc4b681bf043a03b457d474b8ca236046ac86f10506436c33047438e761ce439b8c0516fe195c5f847258e4a05146a186451ab21934213c31d084d1cae31089c2884f109c6874725808e35640a287251ad21bc46b58641063a3412392c1451ab2193437b81450c9a18fc0238d590de2127a37bc31d1a1914e63788d8685b31cec39b82d916f1109e3868d148793014c883434f8bb6163a0a2c1451a950c9639a87610db22c8a0a2c145016e013c024858f0bb6353a0a2cd590ec217c46ac80b7009e012439d873707120ddc3ec858f07920d3c2138243028a0c9429c8629079a2d742fa8bfe8c531c943a545399ab21bc46a841458be20e241bb87d9069e109c12180491ab2013c2c783c906fe08740a2872b041a32bc11686d90e950d3e6ac87d9009e01242c783c90e1a0e241bf8539043a03b40a286290de20d3c6c746298e6e1d0c58c45399ab20f2438685f1016e1cec39b838906ee0c946c786f10a722ffc1e6872512e21d2a29cc5f1016e1cdc1c483770c4217d42f989c312da090c5a983cd16b90f262f880b70e6a0e241bf8377006e011c02685e307920f2c5f18b230d4a08745af8325048625b425245158792163a23fc7eb006d051605b83c9079a051220ac64d08b50fa610889a687170d5438b41f188be1fca0e2ca4502422a3a0e1ca03024e29a20afc3bd113105764588143816a050a026c3310099051639d8737028a2c3c59085e1163d0516103873b0e6e42541c5411d83ae06e207cc2b704e902de0a280f91a76013c1c48377016e047400e815d0446090c052844f0bb216340328207040a1f0484580490e721cd41c4838506fe0ddc0af8ceb132a06f415682c10d6235da0afc065040e08143e0908b009e012439d87390b9e07340dc815e82bb051407c82071a76012439d873502ba18542ec89f71ab1057e4fb8cf882bb057469d8d4b0af615a420789890e761cdc0af8b5282bb013c05b8d3b00ca012439d87390e6a0fdc1b18d470b9e07346728989222d04760a280f9040e34ec032804f00921cec39c857b0ad20e241bb8241082205740f882050f82422c08e85cf039a10543a589b31a96057e23f85e1169d0476027811c828b0dfc1c480f9043a013c4b6811d816e351a07cc04f0af615a40e1815f07d202dc20880f9035a25b40e08c651ae205743dc89ab1ae503e602783e9016e00840af81c300921cec39c87350aee15a407c85cf038a070408e8981093504760ae857b0ad2104439c87350d6603b408e814487d3057c1c483770482070c2bd8569082205740f88d4b18be1ee43bd41f193621dba0afc1c3009e007c00b80b702be013c024873b0e720e241c280f903e2173a0afc57b002e15dc027873b00921ce40af81ac8387013c024873b0e7215ec2bb83e9035a070c00b815f8c52057a20ac1b919e50fa61f481c3009e012439d873907120e1400f8017016e07c42e78cc887d3013c024873b0e7215ec2bb8389070a070c00f801703e2173c1da89a510262aa2118c71907bd070e02780490e761ce41c48377016e070c0ae82410382173c6a341c38af615a4208804f016e34ec1c483770386091c6348d730f7208c437b881501050eae320858e8347016c4f0404f8b0a1cec39a804903461854309804f0af615a44f6438b8e761cdc29c42d995fe17945bf41a383460b642e189688347013c0d18d3a838715ec2b4838906ee1054123872a83470b640e6804f0af615c42b4838906fe0ddc0d185910b260fbc6a5821d03861e44041840f07d21cac0fdc1c10485070e1bf8389043a0e4439c87371b0e333469783db041a2c4c0e18b10828305041d541c38026195432984a083470b641c48385034616540fd41a38eb2145416c8759034a15ec027857107de068c3af838b1afa34bc1ed8875111616a40e1488b8e721cdc5ec85e316210e2e6a5838b0ebd21d639d87390e6e2f545e9865516ed1d7e2bd804f0ae21d641f782d91afe361c3af862103c227e23afc73b1afe)) (q (ReplayFast.packedGroup 6 0x1134384863d0ca2062450a834b031e248c0bf857d070e169c21385910d8e18d44508a4d04b61dc41948327145228d412986ed0b121c142e742538ad60dd436f814d136103960c4818b142a0d2c0c7892312c615f4377832d01ca293c17c84b3058611ec1b585a70956094c127825b145228cc5268605114512ae377847b09660be4397818b031e248c0c48a150ad605fc1ba87711142207444286c50d0a1c1c2f889bd225229343018a490a7a02341ff436b8dde0be425982c308f61cbc0c5818f124615ac0bf857d070e0dd431c8a4d04b610bc3b888a106d61b1489486850be21c1a1b5c18b070e15f431c8a4d0b5228fc2bc857d07590b0e397818b031e248c0c48a15064215ac0bf857d070e0dd46c182c30e02012c29f836b0b4e18e4526825b0c4205da1b5c1890316285429f872f031e248c0bf836b149a096c21787710752228437a86c686d706240c58a150a7e1cbc0c7892302fe15f41c386350be21c5c45d88bf11821e4c3b886c7049e1bd451988490c0e108c52442c38e5e062c0c78923064206240bf857d0d0a0b0c2d386c5112a22848bc877104a6093c12d8a291466293445186050be21c4c02542c38d0a0c846c1872f0316063c4918579031205fc2be8573070e18e46bc8a4d0c42096c2d585e30ee2288c51488c111421c4c36184ab05e6012c3288a4b146a0c0c23b864705021aac1b540e5865a1cbc3778189031628541a5818f1246258c1908579070605fc2be838701ca11ec0258d83058618e436886d31af2293434286510c42096c38988b911821fdc3b886f905e2143c51a867114950b0e190818b031e248c0c48a15058630b40198031147e172c51142c3802e006463881571915039637785790ad60e0c1ba80e50e0e1c0436785d90c7a1baa072c32d0e5e06240c58a150696063c4918963064205fc2be8387031a1a1434e869b1472042407282eb19161c6c31a8a4d04b60c6c0ed87dd058526f62f8818f0316248c24c8423149a180c52449798242145c54f49638312062c0c689790242258a2e3c57d070e171c31c472981761d6c39449b785a226ce323828090ff0bec171419b8416066a3cac05d10fd194e2a08494825f1e5409744ab8956194c36149b18e02109c38349ad898211da4d5c05b000d26a60308006934b43cc0cf49a387a610c41ea49a1871e22ae03288aa932b117406f485d88be21724c4c92d09ea163422d498584fe0bec14049818bba1bb229cc4310c9206fc32480990a7211624bec46d091611524bbc5db07a90b36166828092eb426443786b692e70e4c870497183c617424b6c57d0ae60fbc43849679152259a4b4c71b055d259e0308c98927f063c0c4838706ea26140534919892604223b0c0010ec122a60c581890265225e2be857307e9222e69f84f5193121d60c7818b00fd21c60c7818b0101218e2cf86450b1d2186032805718810d5637886be82cb14fc1aa816490ab0cdc37c48398c8209f240fc45d01c120661d28c1c8fb30e9435e839f0fb216d240ac299139d12761c0837905f6087c0d4449984b610bc2144353893a159424c416781160d4c0b3481385f21b0a2a9c55302f9201e1c78391201105ee32682810c9a0d64082817b0a8e116a269c4d321e91fce10b8219008d1fae1ed84848fb3182443047cd8b46457a3dcc5db08160f423c8c14902651dee7578fe507fa3f723b7c45d01b91db60f18593060e06ba365c6cb0bad1d8622f85768ebf11ec376863d0e110d6e1ad87008eb3184c3a5c61d04c618e2334c5410cd11d0e31085ec8e771dac4354739874a0e7239bc4b509350b6615282d88e6b06b419c81ae8e571ac435c84b90da51c962a789a08def123422d46a589e60262334c4b7009d199e1fe83c48c5321b4438410586b204142a6817c8c030ff41e2876d013517ae0f1859d0ba516de0f181ac8aff062c0c691448aef15dc1d0457b80ba001a2bbc81f21e915c60c5818d01b515a60c78189031a279448c808d12ed157e32684568a7312d4285c549009112962cf871b0d5d127e1ed89d088ff0e44852444f856e26da219c4b90da1109e2ec859907b10e362ac855d0abe1b641a68966871312443228456870b0c2c3e642f385e61954361437f8a960d6c355870086ef0d04226433183ae16d443181ba865f180431a43258c7218d422685b70bb20f6438442d9829e036212cc4c70da506ae2c981aa8487199c19e858f0bb211320fdc4f307a5079e3219134837f146c2908458828b02140408267019903b62b6815108de02de06f80db060a44fa01bc03712f902c601b8854809f00dc219404d806e0962024c0370afd011e1c68037808e340c05b80370e6e1cd423d84f92201011e05b80370bba442a01bc0b7028a163439d8735009200dc30a89e30e72013c02381c10b9d011e6ac831d1a0605143208d51028a163405b80370c9a02c432386411a9635643b0873b0e6a012430a8223089e102c39c87370de2011c84c909b1a8e317c4d6805d180a27a410285e5078e081c4454037828a35640df864103f606fc0768047006e356405b873507120dfc16c81e7009a18842f18243065e087458d83c706490cbe0a286410a1635644b6880685b31a94121c7250726426445a909b214e079c0a281bf0c8203b402380371ab2013c024873b0e720cc431085e3040a0c7428580010b9a) (q (ReplayFast.packedGroup 6 0x360c6c58d9106da0ea42f085f30cb21f0c253885b0cca135a070c111031602d4095818f0312049c48d80e5142e10bc12d8733031a2564190817f0ca2038450d8509065a1be44588849095a129c2598a11142628643388159140e012c178838c81c304440c580b50256063c0c481271236039450b842f04b61ccc0c6895902fe0df42b9844d0c7a038433686770cea2864508858f05f212cc28286df1092012c1a6831306d903862b9837d089a04440c580b50256063c0c481271236039450b825b0e6606344ac832102fe15f41c38375140e0c9c17880e100961d7c1a685dd06da1dc417688c10e2e17d450282470112085403383f3043e283403681c281c3062c2b9837d089a063436f849701c1044605a812b03160624093818d0ad60df42b983750a5e14cc2988a130096283c08887070e061a8435382210bba163c37587090ce619d40704111831602d4093812b031214c4507853300960df42b9860b02220cb41938a1b140e1c2433a8242822302d409581270312062c299804b0a62283c3088a05069217c40c689590a5e284c0ac8a1905f215540c7891b01ca285c217825b0e6615e40bf857d22520db42d385a91316282c1da80250221039605a8127025606240c5857d070e18d407285330a62012c3018a0e81cb02d40958127049e076c0c4818b0afa0e1c31a863901ca286c19685090e5e063c48d818d12b20c842bc838302fe21242b088b10a3e1be432881c5141600cc11b8a190b8e1b3c0288c2d04a71c6c23d4237831206340c5895905f204420e2c24f0312062c0c7891b031a25640e282371432280417c80310221093e0c4818d0316256425884b31416071450c41db831202d40958127031615f41c386350c72039450d832d0e5e17c40c7891b031a2564190817f0aae108c2168a0f1416076c30381c50096281450c834d049e0be40bb4027804e2262110c56b0afa103a0edc57d070e180c31a41c58afa0e1c2e2863882b70df42b985d90ebd051e24b8708824b14fc1c540e586fa15cc22684270e1102d6190818f031205fc0c5896301ca0484195892f016a15542ae8559095a129c25884b3152a2a5c5438a9d028e0564025812502b61dc412b825b14c208dc54d415b8af2062417a82f114c229dc3388384824b15e41c18189118222cc38a86850d9e1944335812482b315e42b5838306ea1a6c36889b10d9d051e0c4818b068e0d3453d8167009502d60c480e50242063c497832b12c605fc0c580b514c200c412b82f5038a012c0a38a9b0e6610bc0ad834714f6059c54e85ab0c1e0bd412b80310312062c1be838700ce01a40e1811104421e340c8836902b1056e17a815a828f063c0c4892f02fe15f41c386350c06051c54980a714e6108c2ad8349181a1ca20e2c96305ea063c0c48121125e0cac0bf872d069a056a05ac18901ca04840c7892f12c60c840bf818b06fa15cc0e280b506ca0bac17c82f114f62a7453b85c7153610bc0b3804b03b61a1434f8a970a6e1c5445f884912f219b438441db8312062c09081670096063c497842f065615e41c1817f07761b4441f8979153e11ec2d386511b2a1be445788b10f962124388849882cf15e42b5838306ea1a7436889b1107d02d618c80b4828f15f41c386050c6902d60728121038a063c0c4892f064205fc0c5837d0afa15cc1c380b5049e096c5398a9b065e18d411b85f10c0e18145438a9300961d7c216853b089a1c5c4bc8316816b039409081c5031e0624497832b12c60c842bc817f0ee20afc459833503b62a1c0b38a77016a2a741c286510cda25e4092c6f9153d02d607281210312059c53b8963031e24bc0bf81c506560afc19a836d03b62a1c11b8a9b016a1dc441a88b3119a04941be857304a61c243288677152a14440a3416782fe039409081c506560afc19a896302ce04420a3c111028e11a4013889084a703941958121064206240c5837d070e25e454f82f70df219542f18a770e0a070a11bc57d070e172431c41db806604420e2c1890e661cc454d85c71539059e0c480e50242063c497896306fa15f42b9838700662a1c0b387330e5e2a6c1928a9e82cf03940c48121119a258c0c7892f024a009c00387fd00662a1c012828306560c842bc817f031615f42b9836d016a051c0e28129152a0e6c69a83b707de170c2dd85dd0b1e0f6432484768253062c0c6881e81cb062c1be8573031a03945288709025219b433580e082b700c412b896a825315cc1be818b01ca2944384865103122854094834b031e248c4b1857d070e293c17c84b304a618e4526825b085e0b0c0ad8329064e0c445148a3502ce288c01885ab0d8e341c44e829b0eb6088403380bc82cf0df41c3870482b7062c0c78923085e096c25982f90e6219442b5817f06ea1dc40ed836d114222143cf868305da1b1c40985a90b561a1451f87070be218940b3818b031e248c0c48a150af215f40ad80bb004a0ed20b3c18b11921e3c2b583750d0a1c1c2f8818b031e248c12d8189142a44143e381671466081439282111492023410a416782ce022c4c182368587062c0c78923070e15f40728a5112c6293c17c84b304a618e4526825b0e6215cc1be844d0e1218f43288189142a04a41a5832102fe1bb402585dd0a7e0c4c3b888c111421c5c36386210be611fc6ae42538316293c398857306fa) (ReplayFast.packedGroup 6 0x51218cc2ad0ba90c46042843d00fd0ac61f5831882bf1af4158404d82be0c9c0108587009a116c264831106ca3a8c74f83db07290c462c3845708da116c24c849d0b0a13a402483eb07a210dc041820703860e3c2c2831100261e3c3d6819f07123b52026c499093a1614026846d08a2103c256c3d51346142a026c597093212742c387d701ba116425d84c90a82126c024804d06ca3a8c74590b31d3d013625d858507d60f4400d8043009a10d4365913e8957161c2c2836b0a02129638d86e489430d740be449d88de054406f4499831a062c06c449784c20332234c08504ce0202226c19d0b4a1ea2217c35f0e0510a631584390bad108e20885430a9210521f6c01b1b5d0ed62c385830d6a1ac425d854b09290e2e38d832486930b4413e432787160c9c1f68e9c868f08b415e43279d3a0c9c7548ed5088a11742c3834904e20d1c1da43279d3a004c22e838f0f1e0c9c009845d071e117c3eb89a91d250e2e1c5840f86ca3a721c5c15f07163a721a4c1c31d5d0c463c581fb1d163a9c18f81c31d31057e1888e9d02be3b6c1a48ee082bf057c765431186223a721f9c5190a420f4a1f6c01308ba0e3c76580df02923a440318898877b018c00343bb858206ec1dbc7b512a50ed622e85871daa117c766845701ba116425d80fd09d2126a188c3111d990ea62a28612871716141c7878f04b60f5c3c5838b1d210e36245846d08ad0e2e009838f13510e261458eae870b042c06e437781fa03721b6c4f308b10dae20083eb07a10da627981fb0a720f520afc013071e096c0af897286cf132420a43659d960d2476843479d5e3b341c48457068e3a1a1b0c3bd21e903e614580f886971ffc1e1433580260cd21a4c3db04b50d1e06e8479056e0a2c08587f0866b0e3c0328898865f133c4b9432d863a3b62195c5870b0a160c30985bd0d610ca618d8e90864f26a43eb8e94864b161c4c0431987da012218bc4ff004d0c462c283108627117c179431192e6096c17cc4c907ae0f4a17bc8d713710bd600687d885e70e4c42d42ed871e224212dc013137d01ce02b80728163009c0584251871e128205cc25b0171056612881588337003c0cd42eb85fa1272161c0091089079e2ec81e683ef145c42a41f583ee0e040fa42bf8bb225a212ec645059909662c985b684af164c2f541fb8bba07ea127c6432261090e32184a4846f16844ad42218c9a4522021c18d008508561b0855283e70c3412c41db8a4e0dda0e2c64d0501070e326827e82ff00341d2839e824f0d04291844c817310bc05c8367024d059e32382d304f9056e12e824082b317dc21441478f3a19820a1c47701b504de2058976825b0e1c1ba82410b42091a093c25b0c490446168828081d31c3434a40e58c821fa2070c2070cfd02f688489a6816b1ddc2fd40278312062c09b80271931012e1fe88788063050c1b640278af20e0c0c7818902fe062c1be8573031a0c8405a812b024e256448d80e5142e1ccc12d842f022200c42f880270096056c1a6844d0e2e286c45c88bd22f2142419687f70f961d0437c8429096619442d386d31431009e01885f10222062c05a812b031e0624093891b01ca285c217873302fe0df42b98159017a009c24c8883109214242828a1b1422113438486df092d009e05a812b024e056401881110316063c0c4891b01ca285c217825b0e6606344ac812d064215e41c1817f06fa15cc1c385a7004e1a1438d844d1b06286c284832d0bc61d1c3a8884903861fdc3c986f90ca21b4c50c82f90b560bcc1b68a01140e0d1c0d0830314120b440f940278b4e02f40c58189031a25642bc856b07060df42b983750e021b442ec8a1905f2009c07085090a0a286c0a38a1081c305640c5818f0312246c2178733031a25640bf89af0ea1009e0c5818f0312246c0c68959118e009a05ec18b031e062448d860d0c1628140538a0f011e3172018c189031602d4095812701ca285c0c689590ad60dd40708589006202f438386a7029a1aa40848a13141203a46428c810c4231f205ec0e10b120c841be85730ebe355a018c0e10b161624088818b016a04ac0c78189024e246c0728a17085e096c399818d12b20c842bc838306fa15cc384803114361bac0258509065a360c6c5834d0c4202f46bc84b30b361b3c50c40e18222062c05a812b031e0624093891b01ca285c217825b0e6606344ac83210af20e0c1be857d0ae603843848a1b0a120cb4018804b08f60d346c18d8b0bc217cc3108a0d141e35e405e84a7096212cc5098a0b14321b3c2e086970a2a0fba05ec189031a062c4ac857902fe1d041d4917905d60be438a8a0914321a1441f4031831602d40958189024e059c503857306fa1c2450d832d0a1204440c7891b01ca285c217825b0e6606344ac83210ad605fc2be838706ea1c1c38181590c861bac3a387730bba1fdc3ad86fb0bc2178c50681c307e6087403381a1017a00c45004167831202d40958127031615cc1be870914360cb42848111031e246c0728a17085e096c399818d12b215ac0bf837505e20714383868502b21d441d48793068e0bcc5048167143105660c58189031a256425384b31426056450c41c5816a04ac0c4818d0316049c4ac82f10ae60df43848a1b065a1424088818f1236039450b842f04b61ccc463812d064205fc025847b069a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1c2be8639114d140e40c8d4485bf0f2c01342778afa15e444e801b075e081c1c1838706ea140c45186390b42078c12b858f035e072c010869904ee0b7a281c57d00360f5c2b583751142105c6a685030b3a168c38388a79a9235142be8579075e20643108513168217e45df45038afa15e400d83af071e25c46a4899b1a8904c60988503127a024c4944503831e062428148a18b42185c0b98026913b0df41c3821c912b1324857489180ca43144e84885822e11cc06d47bb8002221a3a3c64704f91b36185852384ca07e2149c1df0526148c0d7452b853210dc36682c521fe148e2c3827c8503193414044e185322142257c2d1038911f620a884f096a152424d441988321c242708523109d119638384650a9610521a4c4bb0982115a1a1c4b908f905063238348817714ac1a18708806b12bc01a85af028202ea26ec7470f761372441c26106c521fe132899c90f3213c3b7c0d70271054643a8049056205423b2c393220d0b1e163829504f91a5e34b820480771d94304803b0ede0e7a427c64d08b10fce1f9884e90b7071443f81c290b3202c3bb879890af04cc140c359050121567db86f11f692146326827c8537190414d827e886f078c4e740a1810210dc0508144909f12d425648498a3212d42a080489077213c340483580b20f741e143ab8b220eaa388c1ef10290e2e409800d0636038c0d9883b0716008c2058dc3063a1694700438b856e0c6c1c78017071619cc748438b871e0adc00b884909f20e3c15b8835002e20ec42491110d86422c2ca85930716223c38848498ce60cb241dc813001a0c6c41d8849002e0c746e187cb1c01212615b838f04be0adc1c786731da520ee4098011001a368c18d881300220adc00b883b063a39ac422c66d09f21694218813b0aa2105a41dc38f0ce6382241ac8130026004418d8e351e620c7434684f91f2120c622f860c813f0aa404f482f814604ea412c9a30a520fd240fc40b0a2120760a4808490270e3c3ad467180be19c23ffc3910f1d0ef61c883bc85d30e4c17443698bba0da2128c01304a113fe2c884fe8fef19141a44159884205621b5c5db06d51fd6845888e8fd3026c264875c8fbb08ac02e86a0870b03c41c282748fb3052406c47cb89f21a323b7c10b0edd1ca60d8872903591f0e00d8df28f53005c6e647a7863a38021a0c2650682087a388ced71d9e1c4476a479f887e228a1c2c28307091e4e2ce87928f2f006c6ff47938bba0f62306c8290ffa18323c6c1ef139d1e1600d8e008ee70ae44474771a20a20ba3afc3d50dc2184a336c5dd0cd916962ee85a48eb70adc88888992116080e10181bc86c30e3c2c0836111311d4e2cd915e8ea306bc0d881df0fe510be2a5842e81231e1488280908e97174c33dc26d0c6902be2ed859f015d16f61c780110b7913fe31d86c90cf50ea61e383a909fd1d062ed86348777120c1dd426b84d60332399c54b0a191ca614181cd21a51c9602b8e108e2f0e3c42c45578506155c3404715899e43e218bc573062d1c4e4cf8680868f016c0ab87130e910896888908b068d024611282bd0122001a389c78101e51c4622f84cc8a2b003428a47058c761b2434046fb845a24ca37cc45f0c1d1bd636486ae8dbf192c89646cb8d9206c43408127824e19f2361d0e30d851b1e29383f48d8b0f6c34e46c3856e175444d81ba8d830c1c21946a78bba19242c746a1856e229a26cc3fd09b1181630285950b26415234fc2b710ad1a76006869b874a0bb234bd1190bd91a0e1068204893f127c854878887bf08341ef44d98466136233ad0510b2241721b0c0010c1243bc1b083a08ce7438c447467187fa11fa336c4f907a5156e02e91070ab519ae33a86e48a7714ec1d0465986821b92242c3fd0909195610686368713004c1c440bf817e020231bc23312a918961c790fc8c37134485944cd89060aec266895286af0d5c120460d8c1a0e82308c2830ba9183e24182f28c1b0be487a4607856e4372302cf870b223e32301c0130abb0e3c2ae45f580c6134485a45e387b6178a180c3010da517ae2b2817c84ab095441845cb8b96164c2ca90788bc7018c26887f50bc3117c3a945cb9f2e16447ca45c9a04e16547be45c7801e171602b820b2139170e38d86ec8b83074c3cb89f08b7b015400345bb87ca25122dbc2690c7116d615b888e8b4b13e41ea4577856e227a2b8c2b70ac3074430d819c8abb017444c455b8f8a1e522acc4810135155e35d85b4850b132414286608aab3d4418d8fda8aa7428c112453f8de2253a29ec05b113114d61d281d91049143e41d850f0a6914ee36087f88a6716142c1871b0e960afa28fc22d12a9145639f817e8a230f541e884c907ae15da287c5e50b65142e26887ff21790c9e1c783268a13052406d44d7802612ce1c789d6896311dc2b844ab8ade14840a2408384d209bc041408580fe2144042449d8672087223ec3070da50cee18284bb227d0c9e23e817e86230cec19c831106f60cec19c80cd00fd0136193804c881f067c2f787a50f4d0c9e141838f1d3a004c76888b521962202094c63713e501361938129009905460a8808487130e3c44c4129825211742c387d70712115c22c80df01ba12740a787090976150402485830042006c021849b227e12ac1b883810592091c0e543899daa117c766436587de) (ReplayFast.packedGroup 6 0x17b43d2885e870f1b6c402438380ca221a1bec00d002236720b2c8bf0f4605921bacdd906d33f841d28fce86973c3478c83a51b7d02f6105800f017902e6115822d01710c5e27283d285eb13dc43c87e085d3151c2a6841485bf0ff442c83c4816b188405a911085a7190c2ec85c285633d8c18e8f4684eb036406d828308ba205a123c36b09ca012210dc1d705e9009e01383f28393009c256418f804e21220c5c0270ea10626013836882a3009c158414d804e1fca0a1c0270cd104c60138538806f009c01b404f804e013a024c0270091011e0138046825b1d8422f834a81d7017c003408785a626ca037c59f0bb64482013c06f004e34740e485790ad615f42b9815107e901be0138d1d0ae615f409683f080d7203485e4069839a015611590ad0f29009e68e805500220034034806b029a304461d8027003630e415b838f093101ae0c7818b0e0d01a6098827500aa00440098871028630d202ac02706fa0e1c03785c100ce0154034815700d6086c0a18275026101a6098806f0cda326202ac13100de19b464c813100de07ec69f806f004e0c6c09885c100aa0e3c04384831aa6317467f87b91a9a1c9c845811119c2147c116806901d606f2088c6430221021e03781310bba0f4c26485c100aa0ba2037c38f031e062c16f808710c22262035c06900d501b6181805080d3063c0c4818b00da2834034892a80db063c0c4818b00de01b448d414d802605320c6c48305d101ae0c781890316299c501806b124905362bf8c34819f033c404413182620c5c0e182830312062c09988710afe05340c6838f0026091c2e28c30848f0c842e38c4e831b325c1908d34829b33541908c8e825f055c0978744826306240c581330262345c1908c9282630c6c18e8caa804f009c63b412185161132084c0590fdd041e02d8764811b1d3c0dc408b8b321b7a013c027003a108c045844509e6222c1908d5681170084670808b003200840468109020e3172084c12d1a39041e0c6818908f2006408482ad0726223c61f8c1d0f6e00241e4408d870e0dd41208c23115202340968d22811b0e0c0c7818903160df41c3837518c625ec4b7822b015624740908926811700846708019183a091c0108423031a15e42b5818901160ab448c801902ce0e1c1ba8241026231740c7857d187e08ac055808d075e24f2046c38706ea0904046408b848e0084211810705a6059c00c8c5d0af215f41d7838706ea0904045808d8262023428183cd0299022e0c7818912862cbc0458a78829b15e42b9814d096102361be8387187e225c10f808c826315e40c5857d028a21d409683af113a0f1c1e581a718b604c4890859b0a05041e1c383750042090421185790ad6063c0c4818b0afa063448c84fd0102006409683c7020e337462d8c1b075e15a411581310066250227ec387048e0df427e857f043513f60c685790ad6062448c838706ea00841208423031e062c27e8c551872189c1e38019020e305c0558921127601bc4a646278042063c0c48019020e305c3cc80ab0ff6254227ec18d0af215ac0c484fd123102360c781890316023431387cf15e601a451647cf8116023c54644fd870e0dd40108241020e13f462e4799831e062c518894100d22bda27ec18f031608ac518894115ee01a461f44238ad606240c58573084604cc27e44239a72007412382df004215f41c383750846090462e8ce10992063c0c5873f217a0f5c0468087187d1cfe405908b111e184615681c48753004c0ce4247848e33fa096c875025a21c213ac4f3004d091e0108ce1048e007462e82750fea1f3a13acce104ea091e1238189031a0ab415c83a9021109de228810884eb09dc13a44998c221262383c2df010d094600581d1213d091e0c5818d01b61c1c1238cbb1a7e347424c801308ba0e4c0c7818b0506008400e801919c2317460e81d104a206741eb87ab01020f2461f47078af215cc2584317915215ac18b43a98922354a049c22b222502360c7818907520234383806f124a024c49a4707831e06240c5891d0126246a046c189031601b4046806b14050ea6383806b07511c1e0c7818b126e01bc48f46a987fa08cc3cc45038a06347234cc1e30b3a072a198c6bd0661198e3ca908d111d17064388c3e875306240c58a2f0116283a1cdd08b06a10b7e1be838712da087a16ec22b0b8109de1418498848f0aa424c41c9825a0df41c3821e8263063c0c48130825b0e3c1eb818f0316063444e812d0afe126406d86790606117402883a3039104b61eb8207113a25b416f812d02860e3c0c5818d0afe126406d8027034e0aa422e845112ce0f1c27984530b1e091c49f85990a0609dc6888d0b06aa345a13bc277063a30b213bc38f001a1cfc1cd424786ea056c1c1818906ea0634011810905ba218c2cd86a90d31050e2bc818b0ae6063424c80db055211da096c01f113a09dc40c870712da0e1c1ba82470afa0b7c09681430c7206240c585730b1e009c0b9875f02660ea20a1c01b0af215f41d781e30b2606bc2c78579031615cc0c682570cc6050a40cc277025a0e1c1ba8247113a006c4b682df0af20e0c2be88190b260ebc2c7886304ae18fc367481984ee22744b6812d070e0dd4123857d0c721c1c16f856b06ea1a9c4318701004e05cc3094277913a25b416f82770e0f069c24c46999a9a)) (q (ReplayFast.packedGroup 6 0x201a15ec22d057904861c783932015000e1c780030ba6095c0e681211ef107c640881f09107441409f4817802200346cd46a39106205c48c81d91f650d6e351835a923f00440068d9883ff444c45a81ff11590e1622e83848f7f117c24a47b580220f943df44df89d2137a1afc35f0eb115562aa870186420c747a1435f86be1c0430b8373128d0af616087b50579247616089830f6b1ed434a47bf8f7e0fa248dc91b001e00246e5491b9c66002c6d0491983a2205a48bcead04563ea2466c1d1075123264dd821f04d2185a153c1dd03be011a0c5c1dd03be16540c582a7008d17be1ed85ee918f3c7c22f8f16918304a445fc283038522f687d81290f56117485b8957109d1bfe31e86ff0cf917062c2864b0b82210245dc70d016922e625f855e9127224c024409383a6024a173c45f09060b9a459c39100be441a458c2b7070922be00d81a4915308ac08e44198b0e09fa19ec419067a1f8209fc13f111d1cc6313806e8403004c1c787ad000e080487d472f8e5e1cc432d41f18ffa263a065c48303e101ee03d80ca914f0c7475b455d801a1572046c05d04560232348c2110d2d104e2c3841286871af4348424f8e36093c0f383430d612296204804891430e441f082110ed122760eb89ca90bf018402b8e2a8453101c02441a3907208a40d140eb81d61ffa142c5870b0a0a1487a41538572054a38cc4c9026d18be1fe862e8cdf1c64337474b8422217a0a9d0d102a5158615c85608b9b1d2c2e640db81b6037a26fc4df0091158600585609123384c1058ea0907710fc1d7469380b20f7434e466f83b2002c0ce43438cde0d0a05ec057017904be02d812e8d0711cc41d463780ba18da24ac011092918be02e86928c03167c31745bb80be1802216c3911121108e185842285bf017c16f4035885a00d228ac58b0b75124e1c78514866f159c249415d866e0572295c0650d05091e27682468283050429548198b3a25c2261c81909850dee31d837a86db19241b6420f80ba083a1bec01306f91d7e03282048e0b164438244c38a36130a27ec4bd09f904a600981288b77176c3af44d98722136224ac38f0b750b9e1c982e6831f12540c74165802e05ca03cc07907e904960b28124886b10d430e472b8e361caa249c575092a0b5c249447f80ca11fa2e1c4b50b85145e6da8ee5074a3b120fbc74f1f4d05760fb851702b9225e009875a91173bec7e284831f7500ce567893100662632443c51b0a82012203bc39300ed220e40b8deb03a6374a161c211058521e627580488fbf193440490cb041a1f7a43ac4e308de115206dc0db08ad21c614e847101b9219e1fe88a50ccd218621d88a290bf0e441f0899a83d3011c0a681e9035121661ed812c899b0ab42664849829201fa3d8c9cb211a1ec241cc05d0d051ade36e85fe8d2708cc10786930d6d20de3b390a700ea0e8409e89948f0f20dc3c348198aca15b44e448179b963dfc0eb8f6890170e3c7bc41778e5a05da3fdc44304de18e42cc8634892b159c2ba84948feb016485747c9872622d211ac23512e91c8627485670ac60fd41e746cd855219fc04f86cd0d01183e14b87e0894b1bbc2ec864309491336141883886af0a7441c42638bb20afc30e826306ad0ed614c8a5e86331c8416a872a834b004c00681a51b99098618181ca834b00343e487fb08be205c0d28dd90282183c6ff41a58ff6003416288170fea37dc01087c908be1114328831b099a370c6ff8149034a3e9c1da90fe834b00343fd82c5102e1fd46fb87c908be13346ff85a30636370c0a4800305060a7c405807f1032069400f808504c20c6240cc1ad03ba007c042480b8b4606840a687a306ba072a3fac593086e096487f8299029a376440587f4876b3e9c06c82c903e60ed20a0c2990281205e010800d1b7d0a9687f82a48ff700343fd88170442376240bc00d0f4e205c27b87f4902f0034162868d0fe90c6618c81ca901705241ae869906b30d64099435d86ba04ca3fdc00d1be91f263e482a9058a214c006829b00423e9c0a48dd90feb0c6c6e142a583160a9402347c9801a37f2162c00d0022368a149c2c505251e062ba87c88ccf017c33345438c72109c31a44c38a8610c4024402f89861b3a016c3930e4d00a60168029005e245a1c2c78121920e1237ac59322ad0dee2cd86f484830dbc1bd82408af3167c2bc47f387ca08442f747ef8c8a116422b84df091201223f3c54d0aa226223e7c6bd13711ec611689a68f470b2416a814c8f330ae444f462f8e36176415f87590c5e251a0fcc30903f11d864338f5686630e9415c83308ea313243f3474f86f60e041554707873a1bde1d28df48c4f161c27a862708b519ae06180808cbf27d432f4669a082124478a433b88e2265a06dc33b01b5189e2c3858509ea171601384588b8712ec06d40a1829202822e0c5870b0a19aa2bfc415004e213a2bec39107c20d522bcc71b0bb2185218bc5dd062d110600c817c8083110402080cc87ff0404425430d803a0c320acc4210bee056488f83fe86bf0d7c38045738c7e27ea2b5c26f110515a600c82148a730c7480b430d861a131c89f4045808a4502281c0f5042913f62908439009112c6263830d0d9d12b624c8f89042238d224cc20d0416398a226c6450ded108e36981f503f2099433f43f3899e42ba1f8c6210f62) (ReplayFast.packedGroup 6 0x2c217819d84f606720acc53102b112f674880171b8512e6106806507b6004c3ef88c1078612de22e84c9109d129e7a98f31066a3d3212fc2b904bd125e0e98460891f0ae423043a980061e3c45a84d70f5a1e6c22e85570751122e001875a8913000c3c744878582118223ec1d708c111ae001846111361752231c3791f4d1186001877c885f000c0e8877c8377000c0e89111116a422c86581bb099a233207fc59301fd108600188968837000c2ea425f8006097a201c2ad06ad10060f18814878f000c36143ad801615c21d3c00312c10e4e235822887230e8c11987b4871f000c866437f8b3e1c6c12184bf02850d7e1e989a30d8d0d6e18e8fcc85bb082c00782dc86473b3c82983fd20710c0626787f485e3151435c42af8006444a140cdd9056e36fa013c64508b2009c892426d84da0c7418d8f6484db40141908f4884ab000c339424d8006117c32f400387220e3c001900883cb0c747e841438d5e0c0435c41218b56235a001c121000607940a184f5085e1e2a114c6450fde13a422c414382860e3c47a901683cb050c001838f202e079418e83211f9e3d340e284f5027604e422d83cf020a149425a81c883f7100411441e5871e050c80b80030b1a19343c587008393100c4524179897a12dc2af4143800607ea091c5db07a20f4c20084de821b162c2c6861681e73fd43788ff081cf005c6f940038006201a069c46d09bd02b6053801d050205e2002c43d092d000e0018005071e04843529017131223d201ac03506360c847f540359e8a0c747b04005800a15442a784070a5a0f1c001838f20220e3c1c9900b224a405401a86a50e1a405a01ac38f0726402c22a890b120e233c01a88cb026a048c7a640358726035c06988ef118a0bc407384a7021a1e1c2434005871e403c1c9900b078e10c400186a5224a116c22a9017202a18fc29090130766012437884bf120a244c345868711e20d6c48a4003815a1cb4385848f06be24641c783931a36405c805800320221c343879015091a19142448005006a106c218843901e6076c0a186f10de60724809845109fe403431088f3120212a423140f391c603cc46f41c98dae0794484414384da243a01ac38f0726402c4438892800b10ec43088870092238429386d711cd000e1c783932016246480b848f06be0f5c2ed80050006187c21d85ed110e21ac09b87c71d7e0c843ca831d1e9a3ec47e7892d0042072423e40038bb602b438580030b32184c2188142800700141c785db0726402c48c9017015a1c2c001900d006a234c0a18401055e267c36088510381050e1c78005110e176c1c9900b1232405c2bf81c0806b10e41d6400580060e3c25b84b9000a187c0a1400580060d7c1c78575096e12e41c9900b09163c342449015006a176c48c9017015a1c2c24783d7000a1a5c111861d078e11f40e04035871e16642d0900d1f62234c16089470ff616dc331824d11a2239446e80351185050e46985d7201902b6056838f0726402c48c837f202d02b6247835f12320e3c1c988e903b624540568911087616dc13488610e82166480b900b0de2404c31f8322815b24641af88e903b62454247838f0726405c80586f1202602b448c835f11d2076c48a848f071e405c37986f10726402c00188d9078e050c22888ff11ee240c21085ad09520e9c12a8460891f0e3c807435f840e000c48c838f0726403c805848f08a20f2c1e38541028608341088f791caa0fac0a881ad0fde12e42c1859306be403431888d2891f0e3c1c9900b201e081c001820d1ef206b42c285870b8910be2c6845884db24542f988fc83cb1b5c2f988fa8373188473040f3923217cc2fb88e9085e236a001c38f00063c34010838f0726402c0018f0d0916123c48c9017201e201c0e68fb101e6176c0f281b906421ecc7a6909b0f160fa40a88e5483cb0e3c115801d1d7d03ce1c78fb10726402c0018f0d0922405448c90170e664044386822d11da00741224003900e073448c838f000a0e4c001900b201e405c246848901e60fdc0f28fb104da40444e5822d0f66426c437832107d208142fe85ff1e9a39542f286dd09ea054447c426d871e0c747e7839320161cc447a40f3871e03cc7d881e5800624641c7901703930e3c1c9900b063a12bc7e740f380060e3c1c9900b0912123448c9017201e201c0e680f31caa07243d890108393201c1c78919202e0e4c80585db121903ce1c78393201605441e784f511e9000e1c7901512320e3c80b80e3100e03cc13680030936158c2b385410e820722001c0e301e60d4c136880712320e3c2b68575096e12e433d87410c7216642df81e50b1e18fc32690131f9e0aec00141e581c60e3c7d882c10b1e0e3c807863f0c9a0ecc80982e10de223c2079c91901e61ccc07181cd071e11e41a9900f20221c3448e89111f62188480681e303ca202c1c7900f041a23a418e849d03863f3a079c0e312320e3c1a980f306ff0dfc0e281c1863a3f3a079c38f100e038c1a985db039a11e4492840b1d7e03cc7d885a103821852079c98305821edc3c180f302aa055c4fe8f4c924b176c1c7890d925a23d61908f4c91af41ec83b86f120f1235610680548f6308443d848d391a6243447a85ad11ad234e49288d30b522352492c5af0b5623ca491c01b1f7124860c4900892330e3c1c9900b0312))) (q (q (ReplayFast.packedGroup 6 0x26c76540538346014c131c013001637920d1c31b078905ee2ec871b0b3e10d42bc405386360f140098fcf00a600b444d811f02f606cc00c90091e1a08ac0ab85c110fa166480781a30a560fdc3e0908b06a2405438d826306551706804824b048a40441fe8a708b7f1afc7f145598b82070a1e2c55900a504ae09583c48ab3218402d864911850e6e89d898280a70e6c029853d80263afa29ac8b5055d149684d820e8a3b1c6c32185d905a610be372851d0e110e6e27680530026451a098c5250485014e29e80531d99026e03184cc80a7210c0168ecb005a014c04d831b10c1026e325805b0b7e43a43b287c5115a403c2f0827f053a4172029c05b0eca1f14456903a805b0624029802d1f09014e0298499031222940168f5480a706240168ecd005a22940298f550b4a13e41fb8131204a0834115805d040a1f04881809b02aa23aa098c02d114a10bc7aa4053805a14d41cd85a50cda13e4098855900a6384c00787490032122c74447499c26015c4484053805a14d41cd84f90b4a19b40988e57005a14d41cd80530ab313e42d2866d026204047e94053801e014a29ac02d073619b427c85a502623b34217c5a509f20fdc009842e8737229401681891d261fbc716408b83a2002c00184cc805b00b43e5853501163d3400985590112022c2ee84bd0f623d6c2058f59110e08347ae839b084e3d5a2acc08b0ab2004c7a6455981161ccc748454f80ae0f2600884cc805b00b404583c909323cc21e4c02d1d3a00b42a7855904560f2425688cd056e1eea2acc1011ee1153e016853581163cc21e4c5a507ee13e421741978836065c230402d879200b424cc4f9105e16921e4c08b046238aa1cdc7b907ae14d47a6423180ae1d22080c4f90b4a1774080839a80a7015c10583c904561edc0de82730cc500b6118802d00a6395475f8f0d001e19ca029c053005a08c40098813002616941fb84f9085e3a1a029c08b1e9a00b4118808b0026204c7408e1900a61332016c2310bba00b42d284f909320e6c7e744998b4a0fdc27c85dd00260e6c2178eae8737192c1cd854f0dd910be3ae8558873745ac425813a805b08c40458f4d0116004c7488f4510be3bb4016839b085d08c604582311e9a3954336820b07ae3afc29382dd80323792118c01905ba368c707805d093208c216ec20b00ae0e9c10580570462004c2ee8daf1bf615ec16e88311bee109c6fe455980ba08ac2ac85c4820313e48b58101027510be715885f085e3d7a222c0571c11022e222831b0115233671a8ef3001200646e648bb9b9a0064779408b914a3dc4466808b1175233e00484cc917722947bc46058f6e233a045c8a501163e1445280170c0a3e1c6e68f8b001a01843dc83d70d35181600b8f8711763732045c64b114a17742d38f85002e373400680610eca001c3db88cf011620c430248cf845a42aa466c8a5119a3a7245dc00d03ae22ea466c8a509da3dc2045c08b1f15232e10886c689db192c204c557211604fa18bc1d7101507262ee81c907a20f542768150839310240e48151062d231600b8dd68a670dac29942cd8c960b322d9c22d017902e63dc840b0c0100e62d980b90071093e2cf824e918714b445fc7b7027d22f62a58980832b06541d34891912208c46d948bb80c21d943db89ca916b065436348ad845620e2452c7cf0016004c43588a49157005c6d148a58f9e004c44c489ba01a403c0e988d491333afc8078897841a1b1a449c28b04a110be105842f0cc521867f1820d10c122360038830910f117c288486b802e3792430c55b1d5d21462bd88309057004c0078e54901708b41574807802e37da3fdc0171bf91fbe11580bc8fbf083445685aa8fbb006478647cf80c213323d9c0191e2d1ec611686a48f2b005c766478f89e617742bf4787841a14d2363c6c70f291e0e79f85a11eb5095615c82548d0f019411686868efb082c2fe47778d9e20fc183827c8ed3002c0ff475b890627523a4c00f09991d161ee87f48e83133c03b473d915e133235bc01b1b8519c62ab8777046619c41fe86b68e6715ec244473180be0e22396c29d08311c9e1ee820b117e22f2387c00b09991c06323827a8de71eb424446dd8a8a050a1e2c3c5101a171236bce97002e3712363c7c709110e5e03283f3099a0e5c19746c3a1d216fa360d0a70b551afe00381f08d7714b43db46b9800e1ff20ffc20d0bf9000e00181fe8127000c0494231800608c2357c00311750236001808c8687000c1a14235800608d2352c00311191a8600190e28cdf000c33740eb800603aa0afc00302bd0c3e001830e8413000c104469f80061f3a05ac003016902f600180bc825f000c09743c980060f22343c0030d4119ee001869e8ce7000c3ee409180060242112c0030449156e001855a868f000c1a3453d800614f231bc0030c6d195600186548cc7000c84e45c78006171a28fc0030a3d197e00189a88c63000c4d5435580060d52309c0030d7d113e001844e8af7000c2bd45ff8006266a0b1c00302c517f6001882a8bcb000c39345d580061cf22e2c0030e8916fe00187488b57000c45a4581800642622b8c0030b01155e00191108a5b000c88340078006001a293c0030ed1119e00184668a4b1aec32d44ff8006117c45544cd80062262217c28314bd0946001825084f7000c3c787ad03a2) (ReplayFast.packedGroup 6 0x1a4610087e71d960194266800b07d919b600a8df885db403c4cc901085170174119869084030bb474e82011daa1e4c767801b1d7e36bc18d8e910cda0f5c3c38ed084031774145818900363b346d7800b1d7e0804418481386363d32176c05d0fce204c3c98f8700363de46e681a5074a0bb41eb866d102f0c6c79848138bba3e340c4801b1f0a3de40d288508fcf006c3f347f987ae106a3f4c7d709821f623f3c2630e651f262ee84f90cda209409c407380ba01ca337cdfd0cde41523c5c16902651d362d0874c8eef00742de46c18d82106a39bc01520b517e64638f0c8297052c02345f78026002c6f3414b829604e22f9d05908363802017c02f0ba1144e2fb8b41168e17cc28945f78446144c2fc85f7177d01ae42383db00d61fe215ec48305791cb67c780151f111c864cc8f8888fb0adc23e46c389ea24b43c589a3082e158c3f389b48cc715b42b284fa8bcb0ee427b86628b9b213c39b84148b7b13d422c845b096a126c2a48720875f0ebc2e6459780ca001c2f288112206199a2a6c49122490e360c7849b0a9a04d21bfc80d0ccd0c5e02b852c85ef018436184d282ff015c467413f80ae1eea069c3171f063dc47b580d31f0a05fc09f8f7921f207d209fc489220a191c2648137027e3a720bfcf7101a63e147c38f8f1ef20e3c3e490e9214e05fc22f81f581ca3e320bfc44b02fe22ea069c0d300de165c396806e81a71934069847106fe0d2443840d39f0e3dac2ed857f1e623de47c784891f1a07d477982c10b7a0c3c71a847906d61054069855e83eb3e3c7c38f8d0d7a3de4326838d0eee00647c38f6b1b9a07d40eb83a505ed0e4e2ed836b004e0e4c26f422989be11b411443179f063dac7b88f871f1600b47c8822d062e373400b8e9d1f121abc2448f8f0c8e220a0cbc00b032e37ba3dac45f1025018e03187648ccf019433383fd04661fa234bc3e5045608443da86970b5a01520aec15d00e9065e0cb84cc81bf0aa406f481387ba00444df4383856e0e0a3f7c011108501ce2bd88b30baa20443e2876700e517fe1f285fe8d23188434847718f7a1dc23f0c2110af90af638682bc8fbb0f7400889bf096e1fd23e0c1d7055d1eee10883a68e530c6c7a94625802218921c1c729040e0e0a3b9c06500c23d4a3aec0570e2d1d260088e248e73035c29b46b9853e011a1cfc45d0d720e7a2bfc4f50afd00be01785ce8e273bd40078efc8d530f5c44a467b8d5219ea235c2b908d51c263848013001a3722384cf6f0016375a32ac42b0ca91b3648f8e0d001236b2365c8171c3600246de46a9801a00446cf46a19ba200347d4467b9bae002472346738ce637c40088da88ce700240068e5a8cd318fc2388288832f0ae40cb46078d42181a32ac8771ed118a629685bb8f6e1f1437d4523835e148c0d840df81be14de0d7887f0361131614f89ce8933193420444578de217ba1d4c2330b750dfe326872d06ae0a74389408f83b20e941d4407382120f841f4808f00e50d9e38b857085bf19141bf845681d303a4119847906ce0b7a150c5930c7e0aa415084710d06273218cc63b06310dfe321837e849f190c12742878b460a1a03cc52900f10df61be891a8837003439c418f88a2063a1b2c4c512c90d362c988188203126408042c78c8e0b1a007c191001d060e00888368077003401d4031830600c218cc5930d950a262ca86cc850f0dc418c420980ba19520eac05d041103a630880e90c521aa208ec56706c900e60eb83a5108e00e408e41778572106c187834308c20a24143834d0a6e07540bb423587fa08d22b0c0191b4d0d4600e8f18824b120c48e812506a114d62438fe8875b120c4c1913b0fb503be26880ee8347007478040c1803a005c6df409b802e3762007c09b001e00b429a897f05ea005c19d83ad0182007419d80170ac2002c03281a300ca19a22b0c0651bca37f4009828b0cf600746df43ad9fba37cc81f828b075a1582334c8931e3d15866f985610cd1183e79081e71e3914f63c8809d109114d604d802d0a6a004c005853d1bd2379c009891b02920004307838f07ae43a440d8081036e099c24e460f8dfa42ba060c5350016004c000800f013600b429e891b1bce375c0a4868d0c961f84307885709920a5402380c113d6020229ac02d0a7a14d433946e58cd6012229ac53509991aee00e8f148ce7379419a8df28a6b074400140bf829202fa04dc00f0a6a026a32cc01d1e4918162968604813700b4253809b0cb11896003881107ba20d44c386248cb3196401686638636129a32cc02d094e01847ee864b0b8307fc81d41958002065229ec017001d14d6005801310d506560ca880a886b081c3af400f801e14f400783ff845614d21dbc2b9076e1dca128c6bb0ee5003e016800f0327210c765400f805a003c1ff8335045619cc459855b0f6e064c12887dd1bc9094602e825087ff08ac02e852d0f8a20e481d433389ee1a320dbc7d706661a320c9c19304e606da029cf0d09224052007c435001e004c7e7400f886a00b402984a709da45ac1ff800f1c1d0ffe346879109e20ffa221c44301010a1622f82848aa71764321871b0cb2147221ac843086914ae295820d134910d60168ecb005a3f743f0828300ba198c1e2c20d20750d462a98982865705cc30041a383a2113a029c1a300a614f20d1c053005a)) (q (ReplayFast.packedGroup 6 0x3cc408f863d0b3e1c6c08286c7040e206c195868c820b1b241bd86b1020a1e42075c02d1f06017c0728f7104a215ec7c7881105a613247bc882d1f11034607280aa80e301c40168f8301a23dc40758f8b0636071c79840eb81a201c47c68f7101d600b47c1822b06363cc47bc801104aa38d47c7881908be04b487a83d71046206c84d8434823f09547c740eb805a03ac7c1410f801a0d82068c4ed00e301c47c68f911ef23dc422f840909120e3c323910521d21ebc7c7888f055a09e4141824d129e1a2c36d8448819712b41d3408788be0e3c17987af094a11e4098406f809a032c7c582451ed608cc0378f91005a3e0c0688f8f010e3dc42f2854d0c0e3bca043cf8b009a3dac0168f8307fa092c043825d05ea3bcc8a986891e6103467c580d104aa3dc2068c06f1f2200b47c1864900ba0bd439f88bf1e62043c43340cb80ba013406886451ed63de47c480cb005a3e0c08f8f710d7e004471a8333102d047e02680cb01a2079c38d855881973e4402680ca8223079c279822e81a33dac7c780cb1f22192412a84091ee1032e7b5806f863a12647b8405b8bb615fa026c0311d3a00c43c98f78806300c402684af0062013402d80cb00de3afc76584b91da101be32684f5082a213c01084b500de0e32065c05b1d7e3a442b880610e2e0fb2037c1490b79016e018804d0042016c02e864d1e36006c3b48dbe80b7013401884af0062013402d805d00de002c3cb406f8196417a02dc05b00be0e2422380eb00b700c4026806f0c9a016c08f805d0221032e32681fe80b700c4026805b0c9a132c065805d03fe3d62065c4cb0195016e17a8189094e016c09580d10d0a006c00583e281a3016c32681ff0efa17f47318611040e016c2e284810c6220440ab834708f207f420a8095099202a409783c3027a0342095c1890223193420385c080df0444398806e822301bc0188111025606d40ec86711e3a021c83241d9a0da021c79141b5825606d4095811100de00c4026802101d23c8a095d01100de0ee408881d9094e04ac338806e83b30764190906683b3055c26c800b0f0a13541d4413b803637ea095c5970f090446026806f006204ec0888457010e1fdc00d8f1d050636fc1198f1b001614aa088c031009a01bc09d81b500620134037813b0222002c09581c4822301bc02683b900620bd434282cb08ca0444253412b859e20f2088c3fd00be04ac088413b87720bd425382cb02ae04ec257906508ca044209dc3b905ea129c0ab82cb0d0a119439b81118752132442781c308f619dc19e406f8c060acc018804d00de04448048031009a076426580cb0275076601884f5109e40543b787f6827712bc7af4111806201340378111080e1cca088c68501c6044427a85cd05d204ea088c11100161adc190901682233d34065c05d0c9a07fc190906080df1e3c81e83c503a9013622280cb009a3b6c032806e8197111401889b71dae013422280cb1d960dfc76c40ef890603ba065c031022211140268ecb1dae11141a7406f87120f52026c4451d9a0ad419683d5088a3b6439280310bb6004c0ec8ed508be0bdc74888310a22001c02b8e0f003601340378ed70806032a0ecc5db0b420eac7688ecf003607646d745a7841a004c2fe440387ae028215ac32d07aa00c4080864b056a3a44030801303fe3b4215ac021056a004c02e864b03fe3c6a15ac0130202168402e86df0c9607fc20182b51eb1100e00989b700ba192c0ff905e856b004c24182e7068e19d415685a706ae0ad4141801b0cdd0cb601889b707aa00c42228ed71da60cb476c870d0e4a0e3c436848306261a542018ed4865b004c196445780423c82222c60307a9101e00d85f687ab132c1ea43e39bfe19b46f943d58e663afa1bfc38f21d21d6c392434f802a3b42196c1010f9e3a4218ac54702f90bbe2a384fa848f266478d422f8e36104a114c6d10dfd089e2ee824707a60f542038150842b0f941aa420b8bba1f32104c06108890806240837e833708543c8411f8c4e047a0b1c1831011009e1148026823f16841a7403180620804055cf7100e30c747c8403184020cb47f58eaf00ba01c408f8fdd006202ac00d81491bb2008400588b31f9e21a40b18fe703ee207410384571fc5058e31f85be823f0cb4038820100621a447f580bd86423d12018c32d1a023abc1008feb1c9202ac08f8fcf003600c46ec40ab840200d2038c32d00e23f7419a8fce80e30cb4100801b1d5e01747ef8d011fd6376400581630af61eac7e78035023e00c472480711fca176c306845d0fae3f8c141888080e308247f1403180ba002c2ea876702c61eac055820b017a171c0cd852700e2089c117831505de0f8c018472580423a1a196c2010fce0cb22cbc00b0b2d1a6e31f847101b51a4627a868c88c7087424e846283ef0e040fb450f80ca1c920ecc1d9074a15c424485ab0c121eb43cd850e840308043488f708ccf00242bd41c7891215c40e390b70ccd1a461008eaf0ae2006c6ec805d02c50a2e1f2828a84030804348872d1f063a743c3805d084e3de47c483db1f0e006c6e681a50d351e1e3c38e9c8e431c847c1479380ba1cf2396c6910e5a3e143248e9d00ba08047c18f891ef222bc35f472d8d2208047c68f831f121cb43c98f7907b604b440cc4c905a51e4e3488e9d04021e1e7c187211f15) (q (ReplayFast.packedGroup 6 0xabc10382ad039a06a41418841016a093c7f08fe710ba3fa205ac70b04563f847f180b51fc90b5e041825c859b020c1664069835e01a40d842cd901e3f3a0f4c2c7059a07a215fc1b3122e375c3e08fd4856b04ac76d41d787b60f74731403b83ae0e9401d42859e1e406423e8de684e7017402b8e068487017402b8e0c845305340d6422786363d62089c2a902260a220c1c0110306175210fc0191b5d02c61a280b083db002400340b18c8602c20b4c01d1c2902c62cf872a814b007470d4083810619fc04f8265039a081c15485950c7a0294058805510160f1c1fd868302d2089c10f8379045105a60418595055219fc10380a50162027c0e6805503da0c6c1e3880b07f617642c087a50c7a0ffc12182531eb205a478d425380ca17bc3e890b084873c540b48f528163027c0e6867f040e165402a83c710160fec05882ae83db015405cc3c710f502c6111857902f616da041c0a50106155c84580b90162412c82690450662095408ac7951be902c61c790e909121ef42ab908b01620ae412a894b06360a0c08a879903da1fec76a41ed8b561e7422f86bd21f20d0c373865a822b41548288f570f7e06dc73040b1a0d202c482b905f08be43e41938dff022a41041c580191e4104562648581101a17d43468f5e8173403480a84030f3221aa043c29f022a1f62041c083014a07b42ec859f0e3602e41218273010e40dc823806507b642c433284c907ee094c30082bf0eb202ec2214087817216ac04390a720ba415481f88470ff509ce1399037208e043472f427383de021c82e810d1ccd090e052900d0aae422c00e80171e1a15dc6f241ed814a020c2ab908b0486007400b81ed056e122c0de800d045a37ea121d00d2022227443541f39cc2398c16b8e6483df40fc81d87bf1cb907ae8069009201e40443a58e54810702940d981f304861c6c0f381eb03de0dac19285330af2020c31c41eb8ae21f240f5424383e60294422857103d60ea419485572116223c156827306363d341428f5483d70c6c7a681eb1c5507ce05281b303e617642cf824183de050a0f9c0a503e6090412182b51d9e3b447658ed305af0f6c11686e8856b090c2ab908b0b02223c156827306360a1482490371322411a142c38f21d216ac3ce814b050a3d72121cebf05da4022120c12b07da3b2a0f9c11f07aa0fb41f181f304823b3c7688e0f0e963b4a120c38f21d216ac3ce85572116223c1e48273050a399a0f9c2ed1d7d020e0b9808283df090428e41438e36190c0bd861d0f0210442a4814283d7004418b41c9885e1bb20a5c38f21d21e4434684c912e6060422e84790a1207cc28186b2816341a4734905f0f7e4132052c1eb0296027c0e680a5091e164c33f809f0552072405881ef208237fc0328447084e4192052c14b03d6109c05241c98c7a17741ec85b90d0219f423981c9068105a60b4878b0f2214da0f5c14b0162109c04f81cd0cfe081c02a848f10163ba2058c09f03d607bc154863d023a164c2cd87050d920ad423982430dfe1c6c02386b105ae194c05842b58c7a166c38286c908e61bfc023871d06f61ac419b83ae829704742c982b50bb2166421a814b0f72102c09b858f09ca1b8428a861d0c5a18ac11f83f5008e0534426414b886a164c1fc82b5086a0e0c2c9844508d60474820906920be0c6c22f88591ebe132423283f708ae08fc11d814a88cb127c00680171bfd115e2cc85d90c2e1874316871f029511162359014886b0ad42c9838307fd100e2228ebe8707164c38d86430bb221042a981b0856b164c15a838307f30f1c20143ab80ca1bea1c1c0a507060eac1c583f8875702941c19063207a0c6c7ad905b08be216424a84348707164c1d583830bba0e2c00e875308d63c821d5c0650755111e00686288757164c1d543838b260f1c35d40a58b2609c40d99011201608b41c190090bba1d4c00e901506a60b8478682b90636120c7a68b33014a16921c1c22d0b2601941c18f0d06363d340b480191bca16ec29687910012395215ac593056a17743a983fe888b095480a42b58b260fb415a443589921a3473242b58b260ad2203c12b1db90e161c2844a8807007478b43ff891204ac3b88ed687db12243e38557211601940ba86fb1da508d67ad8e911eb208d47ab43e3a092397c82380650f750f5672e903d1d9640ec02e87ba821b12243e383e9044617642c087a504220f843fa8757100a17b426483f70dde187c08686ea878b05340b58790875716042ab909b21161bea1d4c31b02563a421c6c1b300450dfe30a861d087610421b0c5611c410d3e00e8e1e868f007471242f780ba0bda195c32b1b710cf600b8ed082b3056485e432d9fc60c74830432b803a370217bc3ff09990b4e7248dd91fca002431442cf82563ac2165c7291fb90ad60958eca84bb04ac7574251899e42f2122c01d00dd07b678c8dbf113a3c720eccfe11bb222747f241c786121f620dac5371f4d061e79183c71fd504c61908f46825f38bc4678dc4825b11841568278825708ac3638873055d01a61038068823f01742874079887a01e208ec1ed098900c60c88030820b007c02640038002000a038c1870ef101be74e806f00e23e12075c5630239034637e90b080e301c40268f6a80e301c406880eb1f1600b439040eb80e203440758f79002238d40728f710636) (ReplayFast.packedGroup 6 0x5a4842861b1ecd05a62f08f60825b03cc0328039017e02942aa8125824a069c0ba40f3807203cc83e831d1fe503ce01c838f0f5e43a4052810f08be410c2698f53024a0a0c330831d01e504963eb87d9098211dc28c868c821f00e47e8831d204102fe05f8299025a06ba05fc1c7017e05a40328125021e02947fc90b10dfa04c20e3c31d021d05d634686a9103505a609282351fd9049605f810f072e04942038ff3078e00747934125817e043c052845f024a3f72087c0a5017e00e408790751ffa42040328039078e0c6c0ba90b11e563d8c0f98ee2821f029405f81690072043c8038175078e0902087c57121de17840ba845f007225cc08784c90d1a1b5a0b4c03920fa00e47fa8039063604ac1e390f91ea63b7c0f98f28824b0c7c4b986fd1ea502fe05f80a5024a05a40c885ab0f361e740e390271a42349481190250de20c747e98299076a06bc81481cd0b622524230862307cd071e01c857121de04ac03281b307e6071c14c81af064209e40db82fd1d1e005c29141c787ae079414f81af038e15520b4c125014a07bc0958ec3063a3f4c14c81b102d20c847a741f389920a320f7c1ef05322054096c1cd025907be05f8125023a019401c80a502560fcc1eb81e5863a3ab42aa8791103605bc0a64125807204ac764812500720a641da81af206a073424381c8824b04ac7648fdb078e072205fc0a50072408480f81b3203604ac7608125035e06c4103835506420f5c7a987d902d2085c05f81f882d31f5c3ec8149023a1e340a6816f1f4e045c23b85190269049614c81e4814b00e405285870b2604940b481d70fde398c0f78e771cf615c430488471b4e005c709831d0812392a0f7c06507e639aa0b4c5930b0e00e40b48e6d1ce239d4737845f064e369400b8e110812063618e8fdc82d300e40f7907520e641c41088214824b00e40528191024a01940b4902b0b92395c3f0902482d3161c01c81691cc6396c26790af063a452445b41698b2616142c1803902d2161c18083e1063a45247eb4169a06240b410883e10e9616043ab90332136200a092c5870072408418e91491fa102961408299076a06bc0e680a5024a07cc03282b51cf21224882836713060d82092c0a505020a640d781cd076a00e40f9812502d20b3438a8e7d031a388a166ce25090e39fa0b4c12503e601940528281053200e400c82cd0e2a01a40b442cd86ce36a215ac2990362081c1ee80650532060a0f9c281053206bc0e683b5024a39cc243806903e504962a780a585020a640d781cd076a029481482cd090e3c42052c03905020a640d781cd076a40240928e5b1cb201a470680a5031b0e6c3ad4125a0120a0415a82cd00ca0a640d781b1040e0ed40348039039a04942679015031a3c32092c51f02490b36140801d053201a475f42b580120b741da8299035e07340348009202a21ac2438e84824b3c4c81a83ad02490a0601c81e705020ad48038ffb1fe6393c165c4cf0e890ad614081e7056a392c3f78fec856b3f743da8e4885030a0418e803920d50a060f382811cbe079c14087ef206d0a0601c845f05021ed41978e6a8503153c72e42419dd600747964235878e196415a4225868e385a0f9c34f1c21079e7e7831d0072405a0e4c01d1e2505de7f08e491d5e1a5c7f14119913e00ec3db40c18c1242dc176408380d23ae201cc083031200e204cce0f092a3b42029c8071d9d00e604182210072164c2ca85850b06020c0d980531f9e3f9c7ee8fe11fc601941b390b10efe155c264895d0132104c23c870b01361a3c3bd82411fd1014e01c80830b021e942ab908b0232030402985850c9205dc00e801700ca0d9c6fc82810eaa094a0bbc083007204641998329010600e408c83330b2603042ca85850b0606cc0bb824104aa0c6c7af4177863608d2029c0650b2a020c8098593201a1604437838f201e346c2c286490daa08948088177202a0b7c117847900a6114445841198b26165408c81c90ae219240f390b703ae1b540f58c3d03e6399c85e85f1099205dc1178e6883d7016431241e7a16e18241768e608393403c72a810d03d504668048e5d20760044465848b05990306199872881731c7c0e440398106192416b887d01723f847e78fdd0aae15c412e876321161e8430490b705da00e404d40b98106192416b887d03ce02e408c81750aae15c418d83c72116182485b82ed0596265c22e8317064e03041998e0e862f0d4476742cb9ebe3d5c3cc84bc8233020c16b887d036619240f38119017240e481f9041066237cc165897f002e11e41db8eca817304ac05c42ed80220f743a88834823311c42b982a90d020a2408c843285af155c244908b0f8e0b5c7ee83ab1fc90b5e24487c70aae422c09583c7059a0eac1fd42cd8d763b2a127c97f1e99020e4078082844b188411683a7101617ec10381cd0e1602d642081a8810702d40418fde8073003401c40b5901e02d20ecc16f0f2102d605a82cd010607640328367013507667f18eaf00ca186c4658f4501a2392205ac2cd010602d4112859303b1089605a82cd010608940eccfdd002e12242d59105214e3f840ec8dd90ff21ee2112c0b501060e3c874824f0bba00743a98fe91e06120c11281810e323f92127c0831fb902d6166808305ae16142c385950b263abc1c787af0912441411586c7111e))))) (q (q (q (ReplayFast.packedGroup 6 0x122c05e406b803a017a034c03900be007418e818680bf01a42c9803900be0afc757803500d201543138593015e1a342648fe11bb23f8c0358fdc815f01740bb405f807200d403480550072189c06c868d0992017c057812f001a064a057c31d1b71017e29c80af00be42c419640d980d20154313811f0072043a034c06902563afa034c25d00d20ea204cc64501fd01a602a809900d21a3427a82cf00ca036204cc06900aa1a3427a809900ca01a406cc68d099242c401c812b114e418204cc039015d01a602a81b30132047c03440af863a410a052c47105520ddc2b9409989ea008c4be809912ee048c0fd88750a52040c09a409989ea1b0c2c6845b08b2040c39c813480fb0ff480840758aca150436e4069858a133202ac0992016015403a8099076a0a6c14c8039014a404c80b8f0d202a0af4160848300d240441878ebf00fa4032052c09900ea0a6400e80691d7d026604c8075053202bc00b80a4815f026403a8299015e03641da8df5209a411478b82c10231036603a80990532015440a81cd00d23b34405807d209102be03a829901320074052c0691d99026603a80550132005c00e80af08be15c487780a501b2112c1da8dff064e415a06ccdbf064e3c62052c017003a0a6c0d98815076a0734405846121f2029416084c9026e4192057c01705360a646fe80af20aa00ec2b840af8536007478f803920d60a641da9069057a418c03ec5db00f9026603a829b053200e40348ed91daa117c2b890ef09a63a440db809880d309fc2c3806880fb005c00e8593023a06c47d3833f0f72102c2cc807d119101d603a8fdf00ea00e418e904e814b36fc78e85f900460034041c5db103d01d60f38075013e0734154859500aa029406c8019002e202c04180af00d204b206cc09f039a00e40d9812701b214d4781412d9d06121c75e41278552165400e80691d5d029603a82a90b2a015401c838b024e006400b80a50cf201a418d81491d01049e02a838b00ea027c0e680390366049c06c848f1e410366154809f0cfe165431d831901b1049e03a803903660074093859507fd049e154809f0cfe165431d83190d06044c2118126824b015c707407580ea3f3c03a8125025a00e42449105002e0c7478985b51d9104b6092807500721224882831d1e2637c415b83c7113e164c816408d825a0234245412d9c3636f402b81ec824b006401c8075003a0494096812f863a3b22096c489220a00e418e82550256223c81a8593055a052c2aa41258486043e266808d863a19ca03ac075002e00e40468fe71d5e0e3c3d7822b0d8e0abc10381cd03520a0c4a790f90db63faa046c05500720e2c04680bd863a3c8a052c48904e602941e48e06814b0c743a4857a811b006403ac05500ea02942b88609011a3f9c1c6810f013502360528593011a3f9c01c818721f21bf405e408d8ae2182433d808d024a117c1d083d70f72392402b82d2824b393c3ae8de0814b00e400e838f091215c43d791050c123abc115812b0d8e0abc2c98207039a06a414180a5021e378c29f8dde821f00341b48618814b37844549000811b0e3c2b887af0c1209742c9808d08be18641d080a504561b1c1578207039a06a4141824d129e16bc2f38ffe814b3ad41938daa811b400c72788cb1d7501d602a8075011a01541c580390636029487c84c90d1a0c7477740a5863a3cb2046c075003a02342c28593091215c48828609014a117c87c84c90d1a0f4c1eb839906361d82052c039063a420c70288a91dd5023603a801d02563b5487c84c90d1a0ea203ac38b00720234052801d0716122403a845f063a19cc2bd8ee7064e0caa03ac07500ba0c741b38e04811b0e2c046801d014b1b2c26680571c3902362c983b900720e3c2b8812b06361ebc30486cd00ea117c87c83130c321cbc1d0852f0a0e128c212831d18de137203ace151b6e015c1b34055814a0a6c03a8039014a19fc10380551fda3f4c7fe8ff900ca0f6c85886db0c25015603a8039014a0154154831b011a0ac206cc52305120c2c09340758072029402a82a900ea16044068fdd011a155413683db0c3609447a5408d8fae1a343c8847505dd01d601c82a9063a0c6c1c790e9036e3d8202ac0551fbe0c740874055811a01d4052809f039a19fc10381b300aa043c267812d063a036409280171c150496032867f040e0aa409240d9813e19fc10382a90b2a148c33d830901b2037409e845d025e39341938d9e825f01941ee8993106904b60e0810f811a0194052867f040e0aa401c810f1ca604b47ed410f814a023401c810f1cd619fc1038065055204b61ee8182821f029404f81cd011a19fc103805500723b2400b805500ca00e4339844f021d049641a83dd02c501d60468075063a04941658e48824b070403ac08d00ca00e403a8e5307923f6a03ac039014a0aa43c68673013e0734046867f040e0154245810f06360494195822507ba19fc103806503da17544088767106a01d4264813d02710496032812e821f00e40e48ec8811b0634052809f039a043c01c8e751fea004402b844f011a3ca400e8ede817f015c72e40a5817e161c8a480a481e70a6420c40a58072029405f80f3025a01940928169063a04c20b4cffd06363d8a096cfed063a41d2079c0bf014a03cc0968065007204940b484cf216209b20b4c38f21d2) (ReplayFast.packedGroup 6 0x9c4001415984e2054c0018ea882a70a6c026414b85761fc20a3c4210005050e0e181c505060ab44a486d9068504f66d78ebf064e3b3a096c12d1d7e006c09681a51da2062476587ff134211744cb83bd1d2104c6310821107ca004429d412f8bb208bc431412d9d5204ae01c800f00dd046600f8126822b07740d6410f860a0c240d740b583220412058c5a1009a190c37a810f0226050c05a804d03be02c205ac6430dea043c08980b506f2147205ac71b0c86053405a41138b2a214c0c58228821f190c1b9823d046e0a1c0bd8542805b00e40164091834a15ea029c0530122038404d805281c300e47bc800f202d024604880530072167c7c7800f013641b2048c09100a50316009812a812303140098090818b00e409580918aae000c84582b904061332047c0391f0e003c82c40538122014c2cf85990b42162c2c185f11f6203143c1810f01c2132404740e18b423f1c2cf8fc51f62044c7dc85810f4a3efc2c58589002a038412941138b1616242d2860b0dc61a341af410f8b42167c2cc858b0b06023c26484cf1f7204dc75481390e6605240088e40811f3ef41c790e912e6060422e888b02263dac04787e4818b1684029858b1f7e018406280e786363eaa062cfb1053602862d38f6a812316847dd40538b42014c7dd85a100a6167c7e285991f7a3ec47e1845f0ae20c9c8778dd508961f52029c03900a63de4007809b202d014e02980391f1a003c04d906a80a7014c04880a10b3e026c0e9800f08be41b410d83bb1c02006479140a188be00e42cf806f1f1e086c3d440918122014a04dc31d0005024601c859f1f0a41340e98489220a1a7c4c187b30ded014e2cc90450b32167c01c8f8708be004c82b805303a2054c00140539bee014c00c8f1908960244414407789e6192422d836d096a22f424d405f8f8e083c7e04003814212243d6800300be3abc44b8fe280bf026c1ef8fe28007028403b80e700be000a041c21f1d0d01c600c80171d0d017e244910500261ccc03886410376020c02f8357053a0ab432f81bd097a08b409780c480bf06ec32084890f5a004c02f810f00a5020e03881bb027901c6009848904621ccc2c087a50f5a020c08a825b09ae02944b982f307ae109428383a30b1216142c685db0992128c29783cf04f604b410687df224e067c0e681d3039e0a0c029807104fa17442e9883f104e09a425f826f12710456009873308be3b5400b8389023237f2041c08300261224399864704f6197c0a384bc8107004c11887331c1e399c0418e650f6222aa001c0770142004c07384890e6604c41c4865f0006074425e86910229051e0a484890f5a004c32382c7025a08340cf82830e8e059c06280171f4d04c6050807701ce04c4323827b027b004c39982311156383a098c0130e660e24118885f1cbe383c326877681cf01dc0508389066a000c09381d101cd04be00b8dfa825b0cf46fc40a1807201dc7b8812d1f0a07d401c80a1025d020e22f8082814304c471a806f002e117c09584cd21f226fc03084c907ae3cc405083ce8263117c24a8f88825f00e47c181311f1a1fb4097413180721ed471a90f9099213443468f30825f00e40328f91099e42c47c4412d807201dc097802d025904be01c812f1f2104b60968f82825f00e403b8f71025604b47c1812f00ae018471a86911e6104be01c8f830c9a18147c585db0afe0c84798412d8072210c095c06f001a1ea2093c06500ba3b2a091c05d00c23a3207dc149002e007434d40c5807206cc3ec87d701f6117401189bf07ae052440d8081018a047a08ec09d018621e409a410f83a6067424b407780ee036601c889900dd01de03b80d90116231206cc07700723dba03bc10f01b201dc808822d002e1a946f240778246405408e900b026e132400e80771e19048e380886a823b402c00790172012047480a87411065047680480650239047e24e827e823b191c00b826303fe403a08cc1d1000502fe03280be821f046401c810f1fb23dbc2449105118a07444c181a2821f005c06c864d021d017e2c8805e804f176c0134119802e00e47e78f790c8a043e13d8de481ff027404040d980723de2068c21107c201942ea85c5085a219484d880d0bda05641f4404380863f9a05cc05d041102be32585d9017102964df82f912e5023655c827880b3016424a84b7216101d61f085ab0fea21941c3406b80ea1132034c6f1028e16aa02fc5db0fc5015611d856b014d010e7f18e490fc23faa01cc055044200e201dc595008500e60f3806900be00ec02a80391fc601ac00b8eaf00ba00d431380d11fb901ae034803900be3fac7f1838f0f5e16547f385931fc216043d285710c121bc46808cfd0322392400883e5073a0d542f482130b5216b432e83e708c101a602f803b002e0972021c0a50085017e01d8039002e12248828019017a0adc18e888f1db1010e23882a9013e18fc341804301b9009e1b58026807700ec7e781b300aa01ac02f803b00723f9c6ec800d0b5612242b888650cbe42dc7a28fe31fd61bc43f98e490d1a1a44264882d1fb9017e15086688077017c01c8069007612242b890b7003a02342aa805501da017c2c985870c4e1a340a48285099213ac06d8065078611b41eb86e4807701a42c9805f007201ac2b880af063a00d429e8e0120b2069c01d40af858a)) (q (ReplayFast.packedGroup 6 0x434684ef02a2132401c802301e200f401f8509035a117425f817b071e43a42248fba80a3206c0d9821900a203342ba804100d90146064805f10361a3410380390002052400c801b0cf2031c01e80f10a121f6422e805108ee12fc0c781a70aca198c034819b0d6501a675484c90c9e01a41e885db0b02149403ec9731f9101a61e6841700a6163a02fc14900be021c040405f8292017c28d813880bf0f5c03e820700d2052433c803900363aa400080f3053e05341ae868d0f221f2c26481650ad20fbc7dc805d08760f0c1b1805f1021021e03480190192006c07881490cf200e477d8001007a14240288477097e170c3c885690d66038a03ec0690292206c0b3810b0a12014403e4069829201a42ba81450ada01f63e583ee80d301a40a4806d010e0f1440d81670092148428d8509010a04d2036c001029202dc09c851908ee0aa404f87d906123e9a034c14909e204d42a885a501d5014628c8138809f15b429080b6809701ec27e805080031a44346814901a611bc2368001023a02041eb807f003e007400b8471099203240a4802900720e547dc402983ee118a000c0010032012c014814922aa04ca025c0d308da11bc0b3804909d61a32014c0d308de00a440d816707dd00a601480391f72000400c833301a611c4236846f01920524103868d09d60124063808102ca013c21d87910942012c03687d8800300a4069846d08de052401180eb0092059c0008217043201063c880f502d61ae43ec400181a611b42378149005203ac0248167040e008c1998471019203dc3ec82830e9e456c17d837100fa040c183806906060004214862b010201042eb400180de1c0c35986f321f6067c000842b032e1c22034c46d08de01240b3802301ee1f64141806f040e01a203ec277026901a624487ad006743ec35181988053008400d804d0666034c238846d08de1174064814901d60ecc09c80490992114c0b38207042e053c09980fb06e218cc89f8fa70da60a0c181802900d201f423f8033207101f6191803302420c9c03e8ebe8243048403e8dac82430f6c6fc403380660c9c6f940698ae218242c0880d049605cc0348bcb17920efc5e3812115b900a62c0880d07620f5c21e802902e742f46d881d51c0500a62b886090b022034125802900d30c8c20d90bd00673b040ea901c80530efc01980290742406c8108069203d059e424843d1035053e2d080c9029204cc1b88359047a09847d340fb8bbe1bd2069c7d70a120c1406980850f21034e3eb8509060a032406980fb020307640a640d381a61f5c28483050292040402680210342053406d835906ba162c0e5410181a6142401180f781ea1e42069c99701921f5c19c868d09c613ac10385090292006c00b8019007a046c040804902e610ec099837306ba087401c8fb90f22012e04083d71d52140c1b1804b06b63eba064c271029e032406a86910192053c13880d504e2000c069879081e71f5c4d687d881a7034c072816681a704040a780f305060a747e180f70a1211740698849103602741eb806f0b561e7412d88550cc1034e07b850908ba053c14e8fc3052e0a0c08080c901e609c4103821d0d1a06cc133826504d2139c2a383d708ee13f425f80510bae19540de80d281ef053c0798297052a0a0c0648271029203d41b28085040e08741b9826504d204cc00b830d0caa175c23380d2810b03d40a4884902160274042913f06e617aa06ac0031f71032606481c3077206c413f80c98772052414a829701aa06c442b804703661a341dc80d5019203dc07ec5470f2103de28d84fb01ee45aa06ac0c901aa052432683490abe213c42b80fd09d605f43c840c9852e0a540a481b70c9a215c02381b307ae142423782f508ba053c0b1829d1f860a0c1dc80f307de032421c807f040e09940288655037a3da44d08f6c837b04a47da8fb70de2103a0dbc509037a0a5c0798521036e206a0dec50907720a7414b8295029206c423b88570aea011c0ddc3ef036506de0d9821c82fb06dc0be40f781aa052434687910a36151c07b83ef109615d40dbc017016d06ce0a4808104ce206a0d8c64b02921a343c8854709f615b428c851b0a12020407a803d016d053e079810481f71f5c284830501f6456c29e414b8a7e1bc44008888821700f4424408d86f20dbc0858fab052e0232085c14f06de0c6c0998f3e81e305241ac82db05fe0bec3ec40e39f763f0c0718fc506a6222c0788fab0c9645ac42b898505c503c6071827105760b8413a810b0962052c0788b9922e6195c410844a8347164c7d8869d1f79063672081891f8e06340cec4f503270c8479f418d909e117424a8fbe821f043c89f418b802e0602097c4f7025d061e0c48fb883031ccc75440f382920a6407981af0fb206c4184814d06b209e20bdc5870b0611e435a888a826704e418a813282f33ee41fe8fc0827b3afc22f813c82ef15d4367825682eb3b34026801b1d7e05d40a98ed508be10dc09e4175853201320a5c483029505a639a82eb008d02e605c84cc82cf05243eb87d9098211dc273813882b30564257816682b3056400d816682b305640b3c1631d5105660b3804d052605642ce81e30b2600bc0b4825702f220ea0b4c72311721b3a0b3c1631d52056476a812d1db23b3c0b382d11dae050e2d5879d0285059e270804c82c7) (ReplayFast.packedGroup 6 0x41480a901300e201dc806815f063611e412740778046096201fc03f010a248401f900f010a001c00f812d1142107201fc0850c9200fc03b8593020501de042864900ee06240f5903880ef015c0428649000e02d403b80f90c4a1f0a081c18903d63e0a05ac057010a001c07c813b003602d207cc4930d3a1a4c22e83e506da40ea05acdf9014f08442ff4085863a001c00d817f1c0100fe05a800780e2001c01f80730222029a039c02d0072026c7c8403f800e0c740814007810a3ee40038f6b0242390401f8dd5002e3aa403980111f6101ce0398fbe807f00fc79f80f900ca39044cb84f71f7e0f840d18739027100fe01f864906423f1a01fc03f1f6104860008085023b0c6c79f4007810a064400380c51f61001e04280071f7103e618e8fc6800f019400387fd10220c747e386491f62263c7df4085807203e404280f48223003c01c80c50a7103e60388039017e02f4003852d10221ff43e9831d022203e47c18e351f223de432482ec822300e4088800f00da3e32088c06d20d502f601c80c510563de2044c0cf002601ba038c0891df6007c743805d00e20124786408981123c5401680bc80ef044403b407180e200e408e40719e1a03143998070822f3ee4081c1891f8d0226081810501123c3478d83db0b263c64360883c8113022408b8efb063a3c8c3a6801f1e3a091c743411d80363bea08bc0390d5a3bca044c08902073bec7868039018a210a044c089003e3a1a044c0890c1e02f2044c2330112081c3af87c502063bec01c855b018a3c32081c01b1166069478640899e1a022477d8039018a1cca044c08900ca01344f781a5063617141008eec80db00ec081806d108603147bc8001105502760018fa880db00ec08181171f72000c036831d013a0cec0a38f98813b3dec007902080db045c7dc809d00d9045e01d8104820700ec08b804d0205046e18d80e50009045e00f8103894e0214081410b90864102081c4a701ca039a080c27100063ec207fc1631ed103ee138800301f503f67b580691f6203ee3938e4081ef056475740f58002129a079c0011ccd03c6226848d05e103ae21f863481c7398c0dc8e648047008c2c981e30b3a00bc3cf81771145034e2ba86ce8047164c011876d0f3e095a067c0170ca9033602780c99f72178c7df40c7809e390205bc6bf1f5902be1de81f08047077c2ce8022815739041f28fbe815308440ea40a78916000a051c36f015d02760408712810f03940a040858636000a040c0391f7101fe0ac817480fb1ed47e1407b9e8a142c7ee406d81363ca2034c0171baa002e005805f80021f3c79f405187123ec2027c0011e7d012e03080571c4d01260d284cc808b000472a40418d82368a01fc1eb1c8100f60008e40806f04147b540338576120c874838480530004720801100ae00a47e384f90bba22347e1867f013e18f41a086ea805300047208fbf0422000472083e500520a0c154814b1f8500a60008e4107ca015c0c140238eda173a002c0031f550006346802302ce000440d851b009213bc1f7400180460014064856d0aca1fa4019879100521424239874f0002110440e40298f22008c01487e88067008c29e4029860a0212000c37106de001400080c9055603ca011c00522aa05240118133004600643c88029062200da014c00500520014082803f05061e44011815b040e03240a482ab008e22140d9826902da054400c81490066012425580f50a1100ce1eb800500de0004082856f086200cc095803d1f723aa4215806502f2033c1e04033800200ca01fc791006f03d43ec403389f61a32014c3810439008e00e8791002e0524011804f01fd008e0b88001000a04140118283040e03240a48029007e00cc0be804908ba030c23b808105460f5c218843b006e00f4020800f02523ec2020c1051ed63e0c7c58f791de63dc40628686807b176401e4033805200fc0118575006500f60298616806700140dd849c805305c40008005020a03240118283002e081c0a4868d09f6027404081db02a200a424e8473054609a42848045098e257c24487ad006602aa011c017000a052400e8fa707020de410e40058d1a03f400280170292008c2b68519003a02da011c03d1036001401180490fd20a7c080403d804600f428d83ee8047001400b8001029215bc2ba80c30102007421880b7004611dc3ec914d013d00f600281490d1a13bc01e83eb0cd500f601e868c807f028c2d2403d800a05242738049007e00f4040403f800a1fa427c80010986008c01ec09d0f21008e0a4807f000a0a7c0a6816f06ba029a002c0010292017c002807f01021a3428d803d07de008c277867902a203cc08d81a10096142201ec51b0ace0fac27d40238292001403f8219042e01040a48005010201fc02f868d0a360fbc277800109860f5c10b8207004604cc1b883591f4e0aa40d0835d029e072c34c86350b4614342c087a52136014483185710c1200f401f81a5137d01461d8820f0a263b3c3a18516807f00f40d2845f0e0e41fa01ed02f06aa40ca002c00500a21a3428d843d07dd0016028843d02920014010801b02660dcc066400580a2017c03d80010d1a13bc0a883cb0986132421e80a900723aa401e8019022e0014148826b0a1206b422e85830f22185c0aa858100fa1204119805d012900f602880c900f6))) (q (q (ReplayFast.packedGroup 6 0x408e401d800e3ee47d88fbb0f6a033472040158536203c7e18fc70f6a0c840634007800e0074095801501363b6200ac01505ee007600e80231f61007600a80130046001c0c04015800e01bc110803900463ec401c8023002a00fc0038ea900ba0d9c3f2401580463eaa003c0d1005e008c0038085003a009c01880ff002a015c32680cf03fd00c62a78015800e021400e864d0046009c06780151c7e38c407d8fb900b6012c0ff4027810a009a017c0231f7d0076011801d1f51009e0118015004e3ee408b813709ea00bc1908f3c805f008c0138fb9000e06347d54027800e008c0138fad1c861f747da40278046005401d8fc3000e009c71f82110afa04347e34027803a008c02c8e40803b008c2a78e3c800f001c00e802f002a193401382e9081a00d442784150a9600c201ac015081a0ba432685410a8a157c018c055044209fc08f8774804f009c2e6802300620054072801701da000428080a310b500be01880150c9a009c01181bf07de159c20280c3000200ba018c027002e008c00a81370f72102c1b584e909ea137c00e846d000e193406d8079005f02b411f885a800f00740034027802a009c01780230102007401c8645002e00041da803f00463eb47d486a10ee602bc79d40078046001a017c001002e191400e802f007e008c0018fb90046007401f800301f900be01f80230e121dcc001809d016e3ee2011c01f003600bc0188015004e008403685a10c8a013401187a304b201ac16482d5006a040c07682d9054e011c28e8229035208e42808585224a116435580d706fe11a2011c04d005e0054010803100da191400d802303c6077c0ee8287008e040c16c4023805e008401f80150062008c322804d0b42006c076802701e200d409181cb047a08e415285850b2602c41ba85010aaa11640d2839e806b0004018c01f00460054018802f004200fc097801b0cf602e2018c021007e008c026803b003600d2017c023002a041401d802f0b26006c43e801f006201c401acfeb1c9237647f38fe301ee3f3c1f286f105861cec3f94031802a008c082802f0b2621f403b402f804600bc0c4801b004200fc07c83751f9e3f8c0d28160805f006c0108023020a00ec01f802f1fd63fa47f38fe31fc21af437885ab0f3a197432d828308ba116422a80dd0b0e12ec087402f8046041401d8031004200fc07c80431fd60c84017403189ea00d4011c2210209005601181c5002a017c0828259003e0084103803f1fca075407b402f80023d12011c05f002a008c4db802105920b5401f8fe51f9e3f8c082859303c608a4724825902d2007c13480f707220d32011c01500be04140f1809f020a078c2c9859d004604540d582fb005e00c40698634806300bc07585d2802b00547e0803900063e2c007831d20cd0056018804f002a00e4001803f048a065412f810a802b013c7df8fb9002a001401f8999051d00560188fc5009e3ee404c80691f8e3efc110801480d33f140748ea900d208847b5404f813206240508fc70642013a050c1890072000c01f8019048a1ec43d340998062028404c80a7007200b40548f890b66398a054c003027e02d2053c63f1f7e390410883b903aa3aa408b87770325026605083b901323efc7e18e410b56219408b831d0de200143f98100813300e400180bd095a00fc2ad809900ae007470740a1817e026405f8fbf1f72390410883e10ae216ac2c090b710ca426c0c28204813300e4065403180be0284002803f0a9a029c05480ab09ea021400c85df024e0264256837d00de0e9c31b80308157029c05080348153028403b80a78142001401f849112fe0074095811c8143058c05080a7076a3daa053c1631f7e39041088271020203ec05580d511821174427836d09ea064c7e340a182c63efc1388645076a3dac03480f700ba169c7d8405f8222017c05380a11f9e3f847f28fe30c42007c07b805d046601dc0c48fdd0ef61faa050c05f0142088402640a780be044405080f7018226dc053900d201e404480a8e55042208cc357862f1242405a053c05f018226dc08880a101ee01740538e611cca038c7318e6904661abc735818902523972053c05f0182044405080f700ba0044053905b04220f94054906702a60d5483140a9a0b6193417a81891eb640f431881f0814f004402f80c10142044407b80a920a2046417a818900423d6405384d91e3504664db905f20c2054c0a1905c8183044405080f71fc63f3c7248fe505163f82053d03b014e40e2050c01f00bf0444001800502023ef47e08fbf0c9a188402f8e410156084409885ed08ba21a442780c101aa067408b405f8006028400b8dd5001a017a050c003000a03dc110805d1f7e19340504111807e0074088812b02420462094c3db09090486096812b007e00847df8999030d046601f80211f81044618e803f202e3b6402e836700323802018c0311d51040e1a4913e81071ccc04140f9807e3f72068c0850005001e0038004810b007401f4071804200fa036c39300d900fe01f808500e2062405ac31d1cd502160388271031201de000803480e3001c01f811900e23954003811900e200044094071800e006c0248006807f153c042803f06360cec7a6403f810a001c01f874d202201c42d1801b0d4e403c6f29009001222843a580d080e30214003803f0e9a) (ReplayFast.packedGroup 5 0x43a4406801f0bea1f6c80a84831e19007e0198f5d034a13fa00ac29b0032005400f80231f9e3f847f283db013e19fc0e681e1040e0dd41f8402380320194033831b0e7a00ca00fc01505360064089806500ce006c00f831d063616ac01990a707b61dfc2f983f7229d007e7e78fe10d8a376200cc03900023cfc7d880070072004c7dd80c900323f0a00ac007002600e400f8fb91f763ec400a80231f55007e009801f024e078c00d80490b2606bc03380330532451a012c45d01bd004e01283b9000600e40098f3f1b86007c748805d06ce3d32009c039002605fc013801f0079004e00985950772000c01c8dd510a60aa400080210369009e0bf8001004a383c02e83670065004e00383b90006004c6fa80251eaa00040bf8e5e8027009400980271eb9004e1dc80030026009c6fe800901e5004e009801f004e1ccc76a40278052004c01083b90006007c01684890772000c0138de5012236ba013c489004a0ee4001817f0066069422f80a50af616140138e90806701147a6402d9bb23abc2ae8fce804f0e3c0008027099a002470e831d006639ac1058e68802700941dc80030072375479f8001002500a6014802d0772000c01a89b71bfe00040bf8e68805300b401c8029007600fc1c7804321d2112c15940438772000c0d284b3071e43a42258021069500fe1dc8003007e404c00f81a50e6601fa01fc03b005a0ee4001845f1bca007c0008489027a199c72a403b880200d60168039005300a47d8402d800e009401c8f3f136e3d7c1498f5d0772000c14c808700423e9c21b8eed06a602ec7ab84830d7a0bcc1248b7c804b00941dc8003007201842b8802b06ce37540d287648057001c03087171be9009601c80070772000c7d8900b1bca403c030801f0aae3afc2c0857122061e9408380211e1a055c0158097012a0fdc11182332022014c2ed861707a2187c1eb81fd0bd9004e0bf8e40801f000c039808b005a026c70040038006004c00780250136023a012c02d013600e47c88093002e3b62007c01300723e0c007809b2085004e491801b1f62004c7e180250112062a012c0071f7600a479f80198536039a009cfbf000e3eec22f801709120e3c24a8ea921d2390400c83130af6222c0448001011a3cfc18d84d3000a3f1c14c81e88007006c00b80031f72006c7d88ea900260224399401380363aa402e80130e220012009c00700363eec1c48f6b063600a479f4003800e005c09580030136413a001c017000600e4037802501b2004c3998ecb00720e2c062808280631dac0ae400d8ae200e40378f83002e3734006800100c63cc2017c29b00f9009e02e81248047)) (q (ReplayFast.packedGroup 4 0x6c4678de4803309c4004c009002a398c01c8fbf002602fc00d88cf1bf10026003801500123f7c7248fcf00321efc24a80251fcd006600480151c9200642c185850b0e008a004c019002a00e400f80090b0616142c385930046390472a8e610036075c02040238b021e94406909b0026005405f821107c201d41f48109100a17b48578223030a0fdc377861f0992185c3759066803f001c0098015017e350469e8e5f20160f8424a801121621dfc05980750a0a14c418d841f0952136a004c019002a00e40048e411caa0f6c2b88609003e399c06f809f08ba07840d28788803f22bc4e04009801205fc01c801f0f7e37f400d8fc2801300641f082110026005405f86510012007c008861b0ffe01d40188612803f00e420e8fb0801300641f082110a4e007c0048015004a268200fc03905c9006600380150026064400190371be6397480483e50f7e1254360903f0b96009200ac0190036001c00a801f00023d5200fc007002a15c4015900a802b007c26680150006004c00c81a52011007e00980010ee5005600a801f1fc60004113401f803226dc010801500023d6482f80ef1e35005600a80190026008c01380670002007c18d8032803f186c00d801e804f3f9c7e7845f00020f6c03d4023802a006403389b70042000400d838f0b02) (q (ReplayFast.packedGroup 3 0x600183b9000a0414000801d094e046c7e140038022001408280031baa002c01b4011800600140078f830bee1f3c07a40099c8200240078e5c8013001471a882b108500160048005002a39540038005002a00e472089b71cd2397c01080e51c3a1be47334005800e004c00c801f000a004481b8fdf07ba006c6fa86c108024112008c005003e004400c8013002a02fc0118fdd136e008407290411e2a0b9c81f4023800a007c00883dd0012006c01289c10045009600480e50012007c1ee800500220a6436089c1086e4152011c29b1bf90016003801f0032004c01c8fb91f7600bc002401f80723ec40098015017e) (ReplayFast.packedGroup 2 0xa04140008009000600dc02b805080070014001809b1f22001c082800100123e24086813f1f15001e0018005001e3e0a001c005020a0004004805701360e240704001800e000400183b9000a002c7c2800d1ef1002e000800300ca002c06c80170e1e3792005c3350005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31831 : (runProg 6 (evenMask 217) (s31831,get4 s31831 0) p31831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h35 h50 h51 h53 h57 h67 h74 h85 h98 h99 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u93 := (R u29 Z1466 29)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s31831 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,Z7720,(R u1 Z4 1)⟩,⟨(R u29 (R u21 Z1050 21) 29),Z5057,(R u29 (R u21 Z1050 21) 29),(R u29 (R u21 Z1050 21) 29)⟩,⟨Z2006,Z5865,Z2006,Z2006⟩,⟨Z2817,(R (R Z6855 u35 35) u99 99),Z2817,Z2817⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3830,(R Z7826 u118 118),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u93 93),Z5269,(R (R (R Z1306 u73 73) u81 81) u93 93),(R (R (R Z1306 u73 73) u81 81) u93 93)⟩,⟨Z2202,(R Z6274 u118 118),Z2202,Z2202⟩,⟨Z2996,Z7053,Z2996,Z2996⟩⟩,⟨⟨(R u67 Z555 67),Z4659,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1446 96),Z5448,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2345,(R (R Z6499 u35 35) u99 99),Z2345,Z2345⟩,⟨(R Z3205 u118 118),(R Z7343 u98 98),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4936,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5649,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6684 u118 118),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3427,(R Z7529 u98 98),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3699,(R Z7747 u98 98),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1147 u118 118),Z5080,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2038 48),Z6000,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2841,Z6925,Z2841,Z2841⟩⟩,⟨⟨(R u67 Z333 67),Z3864,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1348,Z5306,Z1348,Z1348⟩,⟨(R u48 Z2243 48),Z6328,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3037,Z7088,Z3037,Z3037⟩⟩,⟨⟨(R u29 Z621 29),Z4762,(R u29 Z621 29),(R u29 Z621 29)⟩,⟨(R u29 (R u21 Z1486 21) 29),Z5501,(R u29 (R u21 Z1486 21) 29),(R u29 (R u21 Z1486 21) 29)⟩,⟨(R u112 Z2385 112),(R Z6541 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3255,(R (R Z7368 u35 35) u99 99),Z3255,Z3255⟩⟩,⟨⟨Z920,Z4967,Z920,Z920⟩,⟨(R Z1737 u50 50),Z5706,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u113 Z2614 113),(R Z6721 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R Z7552 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3758,(R (R Z7774 u35 35) u99 99),(R u67 Z174 67)⟩,⟨(R Z1195 u85 85),Z5154,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2074 112),Z6070,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2928 113),(R (R Z6962 u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z382,Z3886,Z382,Z382⟩,⟨Z1380,Z5356,Z1380,Z1380⟩,⟨(R u112 Z2281 112),Z6372,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3061,(R Z7129 u98 98),Z3061,Z3061⟩⟩,⟨⟨(R Z693 u10 10),Z4820,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1560 96),Z5547,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R (R Z6575 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3319,Z7419,Z3319,Z3319⟩⟩,⟨⟨(R u67 Z968 67),Z4995,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R Z1894 u53 53),Z5786,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2668,Z6778,Z2668,Z2668⟩,⟨Z3519,(R (R Z7601 u35 35) u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3799,(R (R (R Z7790 u35 35) u99 99) u118 118),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1235 96),Z5203,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2157,Z6140,Z2157,Z2157⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7003 u35 35) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4351,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1410,Z5389,Z1410,Z1410⟩,⟨Z2327,(R (R Z6414 u35 35) u99 99),Z2327,Z2327⟩,⟨Z3143,(R Z7153 u118 118),Z3143,Z3143⟩⟩,⟨⟨Z743,Z4913,Z743,Z743⟩,⟨(R u96 Z1608 96),Z5581,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2471 48),Z6620,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3341,(R (R Z7460 u35 35) u99 99),Z3341,Z3341⟩⟩,⟨⟨Z1018,Z5028,Z1018,Z1018⟩,⟨Z1934,Z5827,Z1934,Z1934⟩,⟨Z2748,Z6836,Z2748,Z2748⟩,⟨Z3591,(R (R Z7699 u35 35) u99 99),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3661,(R (R (R Z7733 u35 35) u98 98) u99 99),(R u1 Z36 1)⟩,⟨(R u21 Z1099 21),Z5061,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2018,Z5871,Z2018,Z2018⟩,⟨Z2829,Z6886,Z2829,Z2829⟩⟩,⟨⟨Z300,Z3845,Z300,Z300⟩,⟨Z1314,Z5274,Z1314,Z1314⟩,⟨Z2218,Z6288,Z2218,Z2218⟩,⟨Z3006,Z7061,Z3006,Z3006⟩⟩,⟨⟨(R Z561 u73 73),Z4695,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1456 96),Z5467,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2351 48),Z6512,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3210 u118 118),Z7347,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4942,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5668,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2511 113),Z6696,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,(R (R (R Z7534 u35 35) u99 99) u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z153,Z3706,(R Z7752 u98 98),Z153⟩,⟨(R u21 Z1159 21),Z5097,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2045 48),Z6020,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2866,(R Z6936 u98 98),Z2866,Z2866⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨(R u74 Z1353 74),Z5317,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2253 48),Z6344,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3043,(R (R Z7098 u35 35) u99 99),Z3043,Z3043⟩⟩,⟨⟨(R u29 Z632 29),Z4774,(R u29 Z632 29),(R u29 Z632 29)⟩,⟨(R u32 (R u29 Z1521 29) 32),Z5507,(R u32 (R u29 Z1521 29) 32),(R u32 (R u29 Z1521 29) 32)⟩,⟨(R u112 Z2389 112),(R Z6548 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3262,Z7376,Z3262,Z3262⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4972,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1840 u35 35),Z5759,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2645,Z6730,Z2645,Z2645⟩,⟨Z3493,(R Z7578 u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z184,Z3762,(R (R Z7778 u35 35) u99 99),Z184⟩,⟨Z1199,Z5167,Z1199,Z1199⟩,⟨(R Z2105 u9 9),Z6088,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u113 Z2936 113),(R (R Z6983 u35 35) u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z395,Z4171,Z395,Z395⟩,⟨Z1395,Z5360,Z1395,Z1395⟩,⟨Z2295,Z6380,Z2295,Z2295⟩,⟨Z3080,(R Z7136 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u74 Z702 74),Z4865,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 (R u29 Z1574 29) 32),Z5555,(R u32 (R u29 Z1574 29) 32),(R u32 (R u29 Z1574 29) 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z6582 u35 35) u99 99) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3323,(R Z7439 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u67 Z979 67),Z5000,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1900,Z5793,Z1900,Z1900⟩,⟨Z2673,Z6795,Z2673,Z2673⟩,⟨Z3530,Z7614,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z261,Z3816,(R (R Z7794 u35 35) u99 99),Z261⟩,⟨(R u96 Z1242 96),Z5217,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2162 u10 10),Z6156,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2982,(R (R Z7007 u35 35) u99 99),Z2982,Z2982⟩⟩,⟨⟨Z522,Z4367,Z522,Z522⟩,⟨(R u32 Z1414 32),Z5405,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2332,Z6424,Z2332,Z2332⟩,⟨(R Z3155 u93 93),Z7168,(R Z3155 u93 93),(R Z3155 u93 93)⟩⟩,⟨⟨Z761,Z4923,Z761,Z761⟩,⟨(R u32 Z1633 32),Z5586,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2475 112),(R Z6636 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3375,(R Z7491 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z1027,Z5032,Z1027,Z1027⟩,⟨Z1950,Z5834,Z1950,Z1950⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6841 u98 98),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3614,(R (R Z7703 u35 35) u99 99),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3670,(R (R (R Z7737 u35 35) u98 98) u99 99),(R u1 Z42 1)⟩,⟨(R u21 Z1105 21),Z5066,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2025 u99 99),Z5954,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2833,Z6893,Z2833,Z2833⟩⟩,⟨⟨Z314,Z3855,Z314,Z314⟩,⟨(R Z1333 u10 10),Z5284,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2231,Z6296,Z2231,Z2231⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7073 u35 35) u99 99),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z591 u10 10),Z4719,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u29 Z1472 29),Z5478,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u48 Z2361 48),Z6522,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3228,(R Z7355 u98 98),Z3228,Z3228⟩⟩,⟨⟨Z883,Z4946,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5681,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z6706,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3439,(R (R Z7538 u35 35) u99 99),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z158,Z3712,(R (R Z7762 u98 98) u118 118),Z158⟩,⟨(R u21 Z1163 21),Z5109,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2058 112),Z6042,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2887 u118 118),Z6946,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z359,Z3878,Z359,Z359⟩,⟨Z1364,Z5337,Z1364,Z1364⟩,⟨(R u48 Z2260 48),Z6357,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3047,Z7120,Z3047,Z3047⟩⟩,⟨⟨Z648,Z4791,Z648,Z648⟩,⟨(R u32 Z1531 32),Z5524,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2403 48),(R Z6560 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7402 u35 35) u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4978,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1867 u98 98) u99 99),Z5767,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6740,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3500,(R (R (R Z7588 u35 35) u98 98) u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3767,(R (R (R Z7782 u35 35) u99 99) u118 118),(R Z193 u66 66)⟩,⟨(R u32 Z1210 32),Z5185,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,Z6108,Z2110,Z2110⟩,⟨Z2946,Z6990,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z497 74),Z4255,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1401,Z5375,Z1401,Z1401⟩,⟨Z2313,Z6392,Z2313,Z2313⟩,⟨Z3103,(R (R (R Z7140 u35 35) u99 99) u118 118),Z3103,Z3103⟩⟩,⟨⟨(R u74 Z715 74),Z4877,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1578 32),Z5563,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2436 112),(R (R Z6592 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3327,(R Z7452 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z992,Z5014,Z992,Z992⟩,⟨(R (R Z1920 u69 69) u97 97),Z5809,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2677,Z6807,Z2677,Z2677⟩,⟨Z3559,(R Z7689 u98 98),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z268,Z3822,(R Z7798 u118 118),Z268⟩,⟨Z1254,Z5227,Z1254,Z1254⟩,⟨(R u74 Z2172 74),Z6166,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2988,Z7013,Z2988,Z2988⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4507,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5417,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2337,Z6435,Z2337,Z2337⟩,⟨Z3163,(R Z7310 u98 98),Z3163,Z3163⟩⟩,⟨⟨Z765,Z4928,Z765,Z765⟩,⟨(R u96 Z1644 96),Z5610,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2479 112),(R Z6656 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3388,(R (R Z7513 u35 35) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z1036,Z5036,Z1036,Z1036⟩,⟨(R Z1972 u98 98),Z5848,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2787,(R Z6847 u98 98),Z2787,Z2787⟩,⟨Z3618,(R Z7707 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3677,(R Z7742 u98 98),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1138,Z5070,Z1138,Z1138⟩,⟨(R Z2029 u99 99),Z5980,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2837,Z6917,Z2837,Z2837⟩⟩,⟨⟨(R Z323 u3 3),Z3860,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u74 Z1341 74),Z5302,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2239 u99 99),(R (R Z6314 u35 35) u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3029,Z7084,Z3029,Z3029⟩⟩,⟨⟨(R u74 Z605 74),Z4745,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u29 (R u21 Z1480 21) 29),Z5486,(R u29 (R u21 Z1480 21) 29),(R u29 (R u21 Z1480 21) 29)⟩,⟨(R u112 Z2375 112),Z6532,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3236,(R (R Z7364 u35 35) u99 99),Z3236,Z3236⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4950,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1733 u50 50),Z5695,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u113 Z2602 113),Z6713,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3452,Z7545,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3733,(R (R Z7770 u35 35) u99 99),(R Z164 u3 3)⟩,⟨Z1181,Z5133,Z1181,Z1181⟩,⟨(R u112 Z2067 112),Z6050,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2892 u118 118),Z6956,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z377,Z3882,Z377,Z377⟩,⟨Z1375,Z5346,Z1375,Z1375⟩,⟨(R u112 Z2274 112),(R (R Z6365 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3051,Z7124,Z3051,Z3051⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u93 93),Z4806,(R (R (R Z669 u69 69) u73 73) u93 93),(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨(R u96 Z1556 96),Z5543,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),(R (R Z6570 u35 35) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7409,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4985,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1871,Z5778,Z1871,Z1871⟩,⟨Z2663,Z6747,Z2663,Z2663⟩,⟨Z3506,(R (R Z7597 u35 35) u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3774,(R (R Z7786 u35 35) u99 99),(R u1 Z201 1)⟩,⟨(R u32 Z1219 32),Z5195,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6128,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2965,(R Z6999 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4311,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1406,Z5380,Z1406,Z1406⟩,⟨Z2317,Z6408,Z2317,Z2317⟩,⟨(R u29 Z3109 29),(R (R Z7144 u35 35) u99 99),(R u29 Z3109 29),(R u29 Z3109 29)⟩⟩,⟨⟨Z738,Z4904,Z738,Z738⟩,⟨(R u96 Z1604 96),Z5574,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2461 48),(R (R Z6600 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3333,(R (R (R Z7456 u35 35) u99 99) u118 118),Z3333,Z3333⟩⟩,⟨⟨Z1005,Z5018,Z1005,Z1005⟩,⟨Z1927,Z5814,Z1927,Z1927⟩,⟨(R u113 Z2718 113),(R (R Z6830 u35 35) u99 99),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3564,(R Z7695 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z288,Z3826,Z7805,Z288⟩,⟨(R (R (R Z1301 u73 73) u81 81) u93 93),Z5248,(R (R (R Z1301 u73 73) u81 81) u93 93),(R (R (R Z1301 u73 73) u81 81) u93 93)⟩,⟨Z2189,(R (R Z6260 u35 35) u99 99),Z2189,Z2189⟩,⟨Z2992,Z7020,Z2992,Z2992⟩⟩,⟨⟨Z545,Z4603,Z545,Z545⟩,⟨(R u32 Z1432 32),Z5427,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2341,Z6448,Z2341,Z2341⟩,⟨Z3181,Z7316,Z3181,Z3181⟩⟩,⟨⟨Z773,Z4932,Z773,Z773⟩,⟨(R u96 Z1648 96),Z5623,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2483 112),Z6670,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3395,(R (R (R Z7522 u35 35) u98 98) u99 99),Z3395,Z3395⟩⟩,⟨⟨Z1040,Z5049,Z1040,Z1040⟩,⟨Z1981,Z5859,Z1981,Z1981⟩,⟨Z2807,(R (R (R Z6851 u35 35) u99 99) u118 118),Z2807,Z2807⟩,⟨Z3635,(R Z7713 u118 118),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3656,(R Z7724 u118 118),(R u1 Z7 1)⟩,⟨(R u29 (R u21 Z1056 21) 29),Z5058,(R u29 (R u21 Z1056 21) 29),(R u29 (R u21 Z1056 21) 29)⟩,⟨Z2007,Z5866,Z2007,Z2007⟩,⟨Z2821,Z6859,Z2821,Z2821⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3831,Z7841,(R (R Z296 u66 66) u69 69)⟩,⟨Z1307,Z5270,Z1307,Z1307⟩,⟨Z2205,(R Z6276 u118 118),Z2205,Z2205⟩,⟨Z2998,Z7057,Z2998,Z2998⟩⟩,⟨⟨(R u67 Z556 67),Z4671,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1450 96),Z5453,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2348,(R (R Z6500 u35 35) u99 99),Z2348,Z2348⟩,⟨(R Z3206 u118 118),(R (R Z7344 u35 35) u99 99),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4938,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5665,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2506 113),(R Z6686 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3428,(R (R Z7531 u35 35) u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3701,(R Z7748 u98 98),(R (R u67 Z139 67) u99 99)⟩,⟨Z1148,Z5083,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z6002,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2853,Z6929,Z2853,Z2853⟩⟩,⟨⟨(R u67 Z344 67),Z3866,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u74 Z1349 74),Z5308,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2247 48),(R Z6332 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3038,(R Z7090 u118 118),Z3038,Z3038⟩⟩,⟨⟨Z622,Z4763,Z622,Z622⟩,⟨(R u29 Z1489 29),Z5502,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u112 Z2386 112),(R Z6542 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3258,(R (R Z7369 u35 35) u99 99),Z3258,Z3258⟩⟩,⟨⟨Z922,Z4969,Z922,Z922⟩,⟨Z1818,Z5707,Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R (R Z6722 u35 35) u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3465,(R Z7557 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3759,(R (R Z7775 u35 35) u99 99),(R u67 Z175 67)⟩,⟨(R Z1196 u85 85),Z5156,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2076 112),Z6074,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2930 113),(R Z6966 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z383,Z3991,Z383,Z383⟩,⟨Z1383,Z5357,Z1383,Z1383⟩,⟨(R u112 Z2285 112),Z6376,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3075,(R Z7130 u98 98),Z3075,Z3075⟩⟩,⟨⟨(R Z694 u10 10),Z4839,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1561 96),Z5548,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),(R (R Z6576 u35 35) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3320,(R Z7434 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z969,Z4996,Z969,Z969⟩,⟨(R Z1896 u53 53),Z5787,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2670,(R (R Z6784 u35 35) u99 99),Z2670,Z2670⟩,⟨Z3521,(R (R Z7602 u35 35) u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3800,(R (R Z7791 u35 35) u99 99),(R u1 Z212 1)⟩,⟨(R u96 Z1236 96),Z5205,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2158 u10 10),Z6142,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2976,(R (R (R Z7004 u35 35) u99 99) u118 118),Z2976,Z2976⟩⟩,⟨⟨Z512,Z4355,Z512,Z512⟩,⟨Z1411,Z5393,Z1411,Z1411⟩,⟨Z2328,(R (R Z6415 u35 35) u99 99),Z2328,Z2328⟩,⟨Z3152,Z7157,Z3152,Z3152⟩⟩,⟨⟨Z747,Z4916,Z747,Z747⟩,⟨(R Z1624 u93 93),Z5582,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u112 Z2472 112),Z6624,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3352,Z7473,Z3352,Z3352⟩⟩,⟨⟨Z1019,Z5029,Z1019,Z1019⟩,⟨Z1942,Z5831,Z1942,Z1942⟩,⟨Z2749,Z6838,Z2749,Z2749⟩,⟨Z3595,(R (R (R Z7700 u35 35) u99 99) u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3663,(R (R (R Z7734 u35 35) u98 98) u99 99),(R u1 Z38 1)⟩,⟨(R u21 Z1101 21),Z5063,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2019,Z5872,Z2019,Z2019⟩,⟨Z2830,Z6890,Z2830,Z2830⟩⟩,⟨⟨Z308,Z3847,Z308,Z308⟩,⟨Z1316,Z5275,Z1316,Z1316⟩,⟨Z2219,Z6290,Z2219,Z2219⟩,⟨Z3009,Z7068,Z3009,Z3009⟩⟩,⟨⟨Z565,Z4707,Z565,Z565⟩,⟨(R u96 Z1457 96),Z5470,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2352 48),(R Z6514 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3211,(R Z7348 u118 118),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4943,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5669,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2512 113),Z6698,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,(R (R Z7535 u35 35) u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z154,Z3707,(R Z7753 u98 98),Z154⟩,⟨(R u21 Z1160 21),Z5105,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2047 48),Z6024,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2872,(R (R Z6937 u35 35) u99 99),Z2872,Z2872⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨Z1355,Z5330,Z1355,Z1355⟩,⟨(R u48 Z2254 48),Z6346,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3044,Z7103,Z3044,Z3044⟩⟩,⟨⟨(R u29 Z634 29),Z4775,(R u29 Z634 29),(R u29 Z634 29)⟩,⟨(R u32 (R u29 Z1522 29) 32),Z5508,(R u32 (R u29 Z1522 29) 32),(R u32 (R u29 Z1522 29) 32)⟩,⟨(R u112 Z2390 112),(R (R Z6552 u98 98) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3264,Z7382,Z3264,Z3264⟩⟩,⟨⟨(R Z931 u81 81),Z4973,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1843 u35 35),Z5760,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2646,Z6737,Z2646,Z2646⟩,⟨Z3495,(R (R Z7579 u35 35) u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z185,Z3763,(R (R Z7779 u35 35) u99 99),Z185⟩,⟨(R Z1200 u85 85),Z5173,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6092,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 Z2937 113),Z6985,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z403,Z4187,Z403,Z403⟩,⟨Z1397,Z5362,Z1397,Z1397⟩,⟨Z2300,(R Z6384 u118 118),Z2300,Z2300⟩,⟨Z3087,(R (R Z7137 u35 35) u99 99),Z3087,Z3087⟩⟩,⟨⟨(R u74 Z703 74),Z4868,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 (R u29 Z1575 29) 32),Z5557,(R u32 (R u29 Z1575 29) 32),(R u32 (R u29 Z1575 29) 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z6584 u35 35) u99 99) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3324,Z7443,Z3324,Z3324⟩⟩,⟨⟨(R Z984 u81 81),Z5001,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1905,Z5794,Z1905,Z1905⟩,⟨Z2674,(R Z6796 u98 98),Z2674,Z2674⟩,⟨Z3533,Z7627,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z262,Z3817,(R (R Z7795 u35 35) u99 99),Z262⟩,⟨(R u96 Z1244 96),Z5220,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2165,Z6160,Z2165,Z2165⟩,⟨Z2984,(R (R Z7008 u35 35) u99 99),Z2984,Z2984⟩⟩,⟨⟨Z531,Z4407,Z531,Z531⟩,⟨(R u32 Z1419 32),Z5413,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2334,Z6428,Z2334,Z2334⟩,⟨(R Z3156 u93 93),Z7171,(R Z3156 u93 93),(R Z3156 u93 93)⟩⟩,⟨⟨Z762,Z4924,Z762,Z762⟩,⟨(R u32 Z1636 32),Z5588,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2476 112),Z6644,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3380,(R (R Z7492 u35 35) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z1028,Z5033,Z1028,Z1028⟩,⟨Z1954,Z5836,Z1954,Z1954⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6842 u98 98),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3615,(R (R Z7704 u35 35) u99 99),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3671,(R (R (R Z7738 u35 35) u98 98) u99 99),(R u1 Z45 1)⟩,⟨Z1111,Z5067,Z1111,Z1111⟩,⟨(R Z2026 u99 99),Z5956,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2834,Z6894,Z2834,Z2834⟩⟩,⟨⟨Z320,Z3856,Z320,Z320⟩,⟨Z1335,Z5287,Z1335,Z1335⟩,⟨(R Z2236 u99 99),Z6306,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7075,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4723,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u29 (R u21 Z1474 21) 29),Z5479,(R u29 (R u21 Z1474 21) 29),(R u29 (R u21 Z1474 21) 29)⟩,⟨(R u48 Z2362 48),Z6524,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3233,(R Z7361 u98 98),Z3233,Z3233⟩⟩,⟨⟨Z894,Z4947,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5684,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6708,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3443,Z7539,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z159,Z3713,(R Z7765 u98 98),Z159⟩,⟨(R u21 Z1164 21),Z5110,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2061 112),Z6044,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2888 u118 118),(R Z6949 u98 98),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z360,Z3879,Z360,Z360⟩,⟨Z1369,Z5342,Z1369,Z1369⟩,⟨(R u48 Z2261 48),Z6359,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3048,Z7121,Z3048,Z3048⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z4796,(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R u32 Z1532 32),Z5526,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2404 48),(R Z6564 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7405,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z936,Z4979,Z936,Z936⟩,⟨(R (R Z1868 u98 98) u99 99),Z5771,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6741,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3501,(R Z7591 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3769,(R (R Z7783 u35 35) u99 99),(R u1 Z195 1)⟩,⟨(R u32 Z1215 32),Z5186,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2115,Z6112,Z2115,Z2115⟩,⟨Z2958,Z6991,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z498 74),Z4275,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1402,Z5376,Z1402,Z1402⟩,⟨Z2314,Z6396,Z2314,Z2314⟩,⟨Z3104,(R (R Z7141 u35 35) u99 99),Z3104,Z3104⟩⟩,⟨⟨Z721,Z4900,Z721,Z721⟩,⟨(R u32 Z1580 32),Z5564,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2437 112),(R (R Z6594 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3328,(R (R Z7453 u35 35) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z993,Z5015,Z993,Z993⟩,⟨(R (R Z1922 u69 69) u97 97),Z5811,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2678,(R Z6808 u98 98),Z2678,Z2678⟩,⟨Z3560,(R Z7690 u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z270,Z3823,Z7800,Z270⟩,⟨(R u29 Z1255 29),Z5230,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u74 Z2178 74),Z6168,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2989,Z7014,Z2989,Z2989⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4575,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5422,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2338,Z6436,Z2338,Z2338⟩,⟨Z3166,(R (R Z7311 u35 35) u99 99),Z3166,Z3166⟩⟩,⟨⟨Z766,Z4929,Z766,Z766⟩,⟨(R u96 Z1645 96),Z5611,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2480 112),Z6660,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3390,Z7514,Z3390,Z3390⟩⟩,⟨⟨Z1037,Z5042,Z1037,Z1037⟩,⟨(R Z1974 u118 118),Z5849,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2795,(R (R Z6848 u35 35) u99 99),Z2795,Z2795⟩,⟨Z3619,Z7709,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3680,(R (R Z7743 u98 98) u118 118),(R u67 (R u65 Z117 65) 67)⟩,⟨(R Z1142 u85 85),Z5071,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2030,(R Z5990 u98 98),Z2030,Z2030⟩,⟨Z2838,(R Z6922 u98 98),Z2838,Z2838⟩⟩,⟨⟨(R Z326 u3 3),Z3861,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1342,Z5303,Z1342,Z1342⟩,⟨(R Z2240 u99 99),(R (R Z6316 u35 35) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3031,(R Z7085 u98 98),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z606 74),Z4751,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u29 (R u21 Z1483 21) 29),Z5487,(R u29 (R u21 Z1483 21) 29),(R u29 (R u21 Z1483 21) 29)⟩,⟨(R u112 Z2376 112),(R (R (R Z6533 u35 35) u98 98) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3248,(R (R (R Z7365 u35 35) u99 99) u118 118),Z3248,Z3248⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4951,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1734,Z5696,Z1734,Z1734⟩,⟨(R u113 Z2603 113),Z6715,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3454,Z7546,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3735,(R (R (R Z7771 u35 35) u99 99) u118 118),(R Z165 u3 3)⟩,⟨Z1184,Z5137,Z1184,Z1184⟩,⟨(R u112 Z2070 112),Z6058,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2921 113),Z6957,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z378,Z3883,Z378,Z378⟩,⟨Z1376,Z5347,Z1376,Z1376⟩,⟨(R u112 Z2275 112),(R (R Z6366 u35 35) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3052,Z7125,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u93 93),Z4807,(R (R (R Z670 u69 69) u73 73) u93 93),(R (R (R Z670 u69 69) u73 73) u93 93)⟩,⟨(R u96 Z1557 96),Z5544,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2409 48),(R (R Z6572 u35 35) u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7412,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4992,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1873,Z5780,Z1873,Z1873⟩,⟨Z2664,Z6765,Z2664,Z2664⟩,⟨Z3510,(R (R Z7598 u35 35) u99 99),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3793,(R (R (R Z7787 u35 35) u99 99) u118 118),(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z5196,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6130 u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7000 u98 98),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4315,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1407,Z5381,Z1407,Z1407⟩,⟨Z2318,(R Z6409 u98 98),Z2318,Z2318⟩,⟨(R u29 Z3115 29),Z7145,(R u29 Z3115 29),(R u29 Z3115 29)⟩⟩,⟨⟨Z739,Z4905,Z739,Z739⟩,⟨(R u96 Z1605 96),Z5576,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2462 48),Z6608,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3335,(R (R Z7457 u35 35) u99 99),Z3335,Z3335⟩⟩,⟨⟨Z1015,Z5019,Z1015,Z1015⟩,⟨Z1930,Z5815,Z1930,Z1930⟩,⟨(R u113 Z2719 113),Z6831,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3566,(R Z7696 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z289,Z3827,Z7807,Z289⟩,⟨(R (R Z1302 u81 81) u93 93),Z5253,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2192,Z6264,Z2192,Z2192⟩,⟨Z2993,Z7021,Z2993,Z2993⟩⟩,⟨⟨(R u67 Z546 67),Z4631,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1440 96),Z5429,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2342,(R Z6496 u98 98),Z2342,Z2342⟩,⟨Z3182,(R (R Z7323 u35 35) u99 99),Z3182,Z3182⟩⟩,⟨⟨Z774,Z4933,Z774,Z774⟩,⟨(R u96 Z1649 96),Z5624,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2484 112),Z6672,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3397,(R Z7523 u98 98),Z3397,Z3397⟩⟩,⟨⟨Z1041,Z5053,Z1041,Z1041⟩,⟨Z1992,Z5860,Z1992,Z1992⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6852 u35 35) u99 99),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3639,Z7715,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3658,(R Z7726 u118 118),(R u1 Z14 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5059,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2013,Z5869,Z2013,Z2013⟩,⟨Z2822,Z6882,Z2822,Z2822⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3832,(R Z7847 u118 118),(R (R Z298 u66 66) u69 69)⟩,⟨Z1309,Z5271,Z1309,Z1309⟩,⟨Z2208,Z6278,Z2208,Z2208⟩,⟨Z2999,(R Z7058 u98 98),Z2999,Z2999⟩⟩,⟨⟨Z557,Z4687,Z557,Z557⟩,⟨(R u96 Z1451 96),Z5464,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2349 48),Z6508,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3207,Z7345,Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4939,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5666,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2507 113),(R Z6688 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3430,(R (R Z7532 u35 35) u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R (R Z7749 u98 98) u118 118),Z141⟩,⟨(R u21 Z1149 21),Z5087,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2041 48),Z6004,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2864,Z6931,Z2864,Z2864⟩⟩,⟨⟨(R u67 Z345 67),Z3868,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u74 Z1350 74),Z5309,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2248 48),Z6336,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3041,Z7091,Z3041,Z3041⟩⟩,⟨⟨(R u29 Z626 29),Z4769,(R u29 Z626 29),(R u29 Z626 29)⟩,⟨Z1519,Z5504,Z1519,Z1519⟩,⟨(R u112 Z2387 112),(R Z6543 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3260,Z7370,Z3260,Z3260⟩⟩,⟨⟨Z924,Z4970,Z924,Z924⟩,⟨Z1834,Z5757,Z1834,Z1834⟩,⟨(R Z2626 u99 99),Z6723,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3488,(R Z7558 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3760,(R (R Z7776 u35 35) u99 99),(R u67 Z176 67)⟩,⟨(R Z1197 u85 85),Z5160,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2083,Z6076,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z6969,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z391,Z4119,Z391,Z391⟩,⟨Z1388,Z5358,Z1388,Z1388⟩,⟨(R u112 Z2286 112),Z6377,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3077,(R (R Z7132 u98 98) u118 118),Z3077,Z3077⟩⟩,⟨⟨Z695,Z4848,Z695,Z695⟩,⟨Z1572,Z5549,Z1572,Z1572⟩,⟨(R u112 Z2430 112),(R (R Z6578 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3321,(R (R Z7435 u35 35) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u67 Z970 67),Z4997,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R Z1897 u53 53),Z5788,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2671,Z6792,Z2671,Z2671⟩,⟨Z3524,(R (R Z7603 u35 35) u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3810,(R (R Z7792 u35 35) u99 99),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1238 96),Z5212,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2159 u10 10),Z6148,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2978,(R (R Z7005 u35 35) u99 99),Z2978,Z2978⟩⟩,⟨⟨Z518,Z4359,Z518,Z518⟩,⟨Z1412,Z5394,Z1412,Z1412⟩,⟨Z2329,(R (R Z6416 u35 35) u99 99),Z2329,Z2329⟩,⟨(R Z3153 u93 93),(R Z7158 u118 118),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z748,Z4921,Z748,Z748⟩,⟨(R u32 Z1628 32),Z5583,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2473 112),Z6628,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3357,(R Z7482 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z1022,Z5030,Z1022,Z1022⟩,⟨Z1943,Z5832,Z1943,Z1943⟩,⟨Z2750,(R (R (R Z6839 u35 35) u98 98) u99 99),Z2750,Z2750⟩,⟨Z3596,(R (R Z7701 u35 35) u99 99),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3665,(R (R (R Z7735 u35 35) u98 98) u99 99),(R u1 Z39 1)⟩,⟨(R u21 Z1102 21),Z5064,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2023,Z5883,Z2023,Z2023⟩,⟨Z2831,(R Z6891 u98 98),Z2831,Z2831⟩⟩,⟨⟨Z309,Z3852,Z309,Z309⟩,⟨(R Z1328 u10 10),Z5277,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2227,Z6292,Z2227,Z2227⟩,⟨Z3018,Z7071,Z3018,Z3018⟩⟩,⟨⟨(R Z588 u10 10),Z4711,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1458 96),Z5473,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2359 48),(R Z6516 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3222,(R (R (R Z7353 u35 35) u98 98) u99 99),Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4944,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5671,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2515 113),Z6700,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3436,(R (R Z7536 u35 35) u99 99),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z155,Z3708,(R Z7758 u98 98),Z155⟩,⟨(R u21 Z1161 21),Z5106,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2048 48),Z6026,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2873,Z6939,Z2873,Z2873⟩⟩,⟨⟨Z356,Z3876,Z356,Z356⟩,⟨Z1360,Z5332,Z1360,Z1360⟩,⟨(R u48 Z2255 48),Z6348,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3045,(R Z7118 u98 98),Z3045,Z3045⟩⟩,⟨⟨(R u29 Z638 29),Z4778,(R u29 Z638 29),(R u29 Z638 29)⟩,⟨(R u32 (R u29 Z1523 29) 32),Z5511,(R u32 (R u29 Z1523 29) 32),(R u32 (R u29 Z1523 29) 32)⟩,⟨Z2401,(R Z6553 u98 98),Z2401,Z2401⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7396,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4974,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1865 u98 98) u99 99),Z5764,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨Z2647,(R Z6738 u98 98),Z2647,Z2647⟩,⟨Z3496,(R Z7583 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z186,Z3764,(R (R Z7780 u35 35) u99 99),Z186⟩,⟨Z1201,Z5183,Z1201,Z1201⟩,⟨(R (R Z2108 u9 9) u57 57),Z6096,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 Z2939 113),Z6986,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z404,Z4235,Z404,Z404⟩,⟨Z1399,Z5373,Z1399,Z1399⟩,⟨Z2306,Z6388,Z2306,Z2306⟩,⟨Z3100,(R (R Z7138 u35 35) u99 99),Z3100,Z3100⟩⟩,⟨⟨(R u74 Z704 74),Z4870,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 (R u29 Z1576 29) 32),Z5558,(R u32 (R u29 Z1576 29) 32),(R u32 (R u29 Z1576 29) 32)⟩,⟨(R u112 Z2434 112),(R (R Z6586 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3325,(R (R (R Z7444 u35 35) u98 98) u99 99),Z3325,Z3325⟩⟩,⟨⟨Z989,Z5012,Z989,Z989⟩,⟨Z1911,Z5801,Z1911,Z1911⟩,⟨Z2675,(R (R Z6797 u35 35) u99 99),Z2675,Z2675⟩,⟨Z3536,Z7629,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z263,Z3820,(R (R Z7796 u35 35) u99 99),Z263⟩,⟨(R u96 Z1245 96),Z5221,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2166 74),Z6164,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2985,Z7009,Z2985,Z2985⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4419,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5414,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2335,(R Z6432 u118 118),Z2335,Z2335⟩,⟨(R Z3157 u93 93),(R (R Z7298 u35 35) u99 99),(R Z3157 u93 93),(R Z3157 u93 93)⟩⟩,⟨⟨Z763,Z4925,Z763,Z763⟩,⟨(R u32 Z1642 32),Z5597,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2477 112),Z6648,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3384,(R Z7496 u118 118),Z3384,Z3384⟩⟩,⟨⟨Z1030,Z5034,Z1030,Z1030⟩,⟨Z1959,Z5837,Z1959,Z1959⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6844 u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3616,Z7705,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3672,(R (R (R Z7739 u35 35) u98 98) u99 99),(R Z61 u10 10)⟩,⟨Z1121,Z5068,Z1121,Z1121⟩,⟨Z2027,Z5960,Z2027,Z2027⟩,⟨Z2835,Z6898,Z2835,Z2835⟩⟩,⟨⟨(R Z321 u3 3),Z3858,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u74 Z1336 74),Z5293,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2237 u99 99),Z6308,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7079,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z594 74),Z4731,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u29 (R u21 Z1475 21) 29),Z5480,(R u29 (R u21 Z1475 21) 29),(R u29 (R u21 Z1475 21) 29)⟩,⟨(R u48 Z2363 48),Z6528,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3234,(R (R Z7362 u35 35) u99 99),Z3234,Z3234⟩⟩,⟨⟨Z895,Z4948,Z895,Z895⟩,⟨Z1723,Z5692,Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z6710,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3445,Z7540,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z160,Z3715,(R Z7768 u98 98),Z160⟩,⟨Z1167,Z5122,Z1167,Z1167⟩,⟨(R u112 Z2064 112),Z6046,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2890 u118 118),(R (R Z6950 u35 35) u99 99),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z366,Z3880,Z366,Z366⟩,⟨Z1372,Z5344,Z1372,Z1372⟩,⟨(R u112 Z2269 112),(R Z6362 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3049,Z7122,Z3049,Z3049⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4799,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z5529,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),(R Z6566 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7406 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z941,Z4981,Z941,Z941⟩,⟨(R Z1869 u99 99),Z5775,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6743 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3503,(R (R Z7592 u98 98) u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3771,(R (R Z7784 u35 35) u99 99),(R u1 Z199 1)⟩,⟨(R u32 Z1216 32),Z5189,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6118,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2959,(R (R (R Z6992 u35 35) u98 98) u99 99),Z2959,Z2959⟩⟩,⟨⟨(R u74 Z501 74),Z4299,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1404,Z5377,Z1404,Z1404⟩,⟨Z2315,Z6398,Z2315,Z2315⟩,⟨Z3105,(R (R Z7142 u35 35) u99 99),Z3105,Z3105⟩⟩,⟨⟨Z724,Z4902,Z724,Z724⟩,⟨(R u32 Z1582 32),Z5565,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2457 48),(R (R Z6596 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3329,(R (R Z7454 u35 35) u99 99),Z3329,Z3329⟩⟩,⟨⟨Z996,Z5016,Z996,Z996⟩,⟨(R (R Z1923 u69 69) u97 97),Z5812,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2679,(R (R Z6809 u35 35) u99 99),Z2679,Z2679⟩,⟨Z3561,(R Z7691 u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z272,Z3824,Z7802,Z272⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5237,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2181 74),Z6236,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2990,Z7015,Z2990,Z2990⟩⟩,⟨⟨(R u67 Z543 67),Z4579,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1430 32),Z5423,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2339,Z6440,Z2339,Z2339⟩,⟨Z3175,Z7312,Z3175,Z3175⟩⟩,⟨⟨Z771,Z4930,Z771,Z771⟩,⟨(R u96 Z1646 96),Z5612,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2481 112),Z6664,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3393,Z7515,Z3393,Z3393⟩⟩,⟨⟨Z1038,Z5044,Z1038,Z1038⟩,⟨(R (R Z1976 u98 98) u118 118),Z5851,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2796,(R (R Z6849 u35 35) u99 99),Z2796,Z2796⟩,⟨Z3620,Z7711,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3688,(R Z7744 u98 98),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5072,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2032 48),(R (R Z5994 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2839,(R (R Z6923 u35 35) u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u67 Z331 67),Z3862,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u74 Z1343 74),Z5304,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2241 u99 99),Z6322,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3032,(R (R Z7086 u35 35) u99 99),Z3032,Z3032⟩⟩,⟨⟨Z616,Z4754,Z616,Z616⟩,⟨(R u29 (R u21 Z1484 21) 29),Z5492,(R u29 (R u21 Z1484 21) 29),(R u29 (R u21 Z1484 21) 29)⟩,⟨(R u112 Z2377 112),(R (R (R Z6534 u35 35) u98 98) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3250,(R (R Z7366 u35 35) u99 99),Z3250,Z3250⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4956,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1735 u50 50),Z5702,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u113 Z2605 113),Z6717,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3456,(R Z7547 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3739,(R (R Z7772 u35 35) u99 99),(R u67 Z172 67)⟩,⟨Z1192,Z5151,Z1192,Z1192⟩,⟨(R u112 Z2071 112),(R (R Z6065 u35 35) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),Z6960,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z379,Z3884,Z379,Z379⟩,⟨Z1378,Z5353,Z1378,Z1378⟩,⟨(R u112 Z2279 112),(R (R Z6367 u35 35) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3054,Z7126,Z3054,Z3054⟩⟩,⟨⟨Z671,Z4816,Z671,Z671⟩,⟨(R u96 Z1558 96),Z5545,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),(R (R Z6573 u35 35) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3317,(R Z7413 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4993,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1880,Z5784,Z1880,Z1880⟩,⟨Z2665,(R Z6769 u98 98),Z2665,Z2665⟩,⟨Z3512,(R (R Z7599 u35 35) u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3794,(R (R (R Z7788 u35 35) u99 99) u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1229 96),Z5198,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R (R Z6134 u35 35) u99 99),Z2136,Z2136⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7001 u35 35) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4331,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1408,Z5382,Z1408,Z1408⟩,⟨Z2319,(R Z6410 u98 98),Z2319,Z2319⟩,⟨(R u29 Z3121 29),Z7149,(R u29 Z3121 29),(R u29 Z3121 29)⟩⟩,⟨⟨Z741,Z4907,Z741,Z741⟩,⟨(R u96 Z1606 96),Z5579,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2466 48),(R Z6610 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3337,(R (R Z7458 u35 35) u99 99),Z3337,Z3337⟩⟩,⟨⟨Z1016,Z5020,Z1016,Z1016⟩,⟨Z1931,Z5816,Z1931,Z1931⟩,⟨(R u113 Z2724 113),Z6833,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3572,(R (R Z7697 u35 35) u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z293,Z3828,Z7816,Z293⟩,⟨(R (R Z1304 u73 73) u81 81),Z5257,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2193,Z6270,Z2193,Z2193⟩,⟨Z2994,Z7034,Z2994,Z2994⟩⟩,⟨⟨(R u67 Z547 67),Z4643,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1444 96),Z5430,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2343,(R (R Z6497 u35 35) u99 99),Z2343,Z2343⟩,⟨Z3184,Z7324,Z3184,Z3184⟩⟩,⟨⟨Z775,Z4934,Z775,Z775⟩,⟨(R u96 Z1650 96),Z5640,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),(R Z6676 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3399,(R Z7524 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u29 (R u21 Z1044 21) 29),Z5055,(R u29 (R u21 Z1044 21) 29),(R u29 (R u21 Z1044 21) 29)⟩,⟨Z1993,Z5862,Z1993,Z1993⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6853 u35 35) u99 99),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3641,Z7717,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3660,Z7731,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1095,Z5060,Z1095,Z1095⟩,⟨Z2017,Z5870,Z2017,Z2017⟩,⟨Z2823,Z6885,Z2823,Z2823⟩⟩,⟨⟨(R Z299 u66 66),Z3842,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1311,Z5272,Z1311,Z1311⟩,⟨(R Z2211 u35 35),Z6284,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3005,(R (R Z7059 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨(R u67 Z558 67),Z4691,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1452 96),Z5466,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2350 48),Z6510,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3208 u118 118),Z7346,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4940,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5667,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3432,(R (R Z7533 u35 35) u99 99),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z152,Z3704,(R Z7751 u98 98),Z152⟩,⟨(R u21 Z1151 21),Z5092,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2044 48),Z6008,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2865,Z6933,Z2865,Z2865⟩⟩,⟨⟨(R Z350 u69 69),Z3873,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1351,Z5312,Z1351,Z1351⟩,⟨(R u48 Z2249 48),Z6340,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3042,Z7094,Z3042,Z3042⟩⟩,⟨⟨(R u29 Z628 29),Z4770,(R u29 Z628 29),(R u29 Z628 29)⟩,⟨(R u32 (R u29 Z1520 29) 32),Z5505,(R u32 (R u29 Z1520 29) 32),(R u32 (R u29 Z1520 29) 32)⟩,⟨(R u112 Z2388 112),(R Z6544 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3261,Z7374,Z3261,Z3261⟩⟩,⟨⟨Z927,Z4971,Z927,Z927⟩,⟨(R Z1839 u35 35),Z5758,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2628,Z6724,Z2628,Z2628⟩,⟨Z3491,Z7566,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3761,(R (R (R Z7777 u35 35) u99 99) u118 118),(R u67 Z177 67)⟩,⟨(R Z1198 u85 85),Z5164,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2084,(R Z6084 u118 118),Z2084,Z2084⟩,⟨(R u113 Z2934 113),(R Z6982 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z392,Z4123,Z392,Z392⟩,⟨Z1390,Z5359,Z1390,Z1390⟩,⟨(R u112 Z2287 112),Z6379,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3078,(R Z7133 u98 98),Z3078,Z3078⟩⟩,⟨⟨(R Z697 u10 10),Z4860,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 (R u29 Z1573 29) 32),Z5550,(R u32 (R u29 Z1573 29) 32),(R u32 (R u29 Z1573 29) 32)⟩,⟨(R u112 Z2431 112),(R (R Z6580 u35 35) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3322,Z7437,Z3322,Z3322⟩⟩,⟨⟨(R u67 Z972 67),Z4999,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1899,Z5792,Z1899,Z1899⟩,⟨Z2672,Z6793,Z2672,Z2672⟩,⟨Z3525,(R (R Z7604 u35 35) u99 99),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z247,Z3813,(R (R Z7793 u35 35) u99 99),Z247⟩,⟨(R u96 Z1241 96),Z5213,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2161 u10 10),(R Z6152 u118 118),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2979,(R (R Z7006 u35 35) u99 99),Z2979,Z2979⟩⟩,⟨⟨Z519,Z4363,Z519,Z519⟩,⟨Z1413,Z5404,Z1413,Z1413⟩,⟨Z2330,Z6420,Z2330,Z2330⟩,⟨(R Z3154 u93 93),Z7162,(R Z3154 u93 93),(R Z3154 u93 93)⟩⟩,⟨⟨Z749,Z4922,Z749,Z749⟩,⟨(R u32 Z1629 32),Z5585,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2474 112),Z6632,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3372,Z7487,Z3372,Z3372⟩⟩,⟨⟨Z1025,Z5031,Z1025,Z1025⟩,⟨Z1946,Z5833,Z1946,Z1946⟩,⟨Z2754,(R Z6840 u98 98),Z2754,Z2754⟩,⟨Z3613,(R (R Z7702 u35 35) u99 99),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3668,(R (R (R (R Z7736 u35 35) u98 98) u99 99) u118 118),(R u1 Z41 1)⟩,⟨(R u21 Z1104 21),Z5065,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2024 u99 99),Z5930,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2832,(R (R Z6892 u35 35) u99 99),Z2832,Z2832⟩⟩,⟨⟨Z310,Z3854,Z310,Z310⟩,⟨(R Z1330 u10 10),Z5280,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2228,Z6294,Z2228,Z2228⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7072 u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z4715,Z590,Z590⟩,⟨(R u29 (R u21 Z1471 21) 29),Z5476,(R u29 (R u21 Z1471 21) 29),(R u29 (R u21 Z1471 21) 29)⟩,⟨(R u48 Z2360 48),Z6520,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3225,(R Z7354 u98 98),Z3225,Z3225⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4945,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5679,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6704,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3437,(R (R Z7537 u35 35) u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z157,Z3710,(R (R Z7759 u98 98) u118 118),Z157⟩,⟨(R u21 Z1162 21),Z5107,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2050 48),Z6040,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2876,Z6945,Z2876,Z2876⟩⟩,⟨⟨Z357,Z3877,Z357,Z357⟩,⟨Z1363,Z5336,Z1363,Z1363⟩,⟨(R u48 Z2259 48),Z6352,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3046,(R (R Z7119 u35 35) u99 99),Z3046,Z3046⟩⟩,⟨⟨(R Z640 u9 9),Z4779,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1530 32),Z5522,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2402 48),(R Z6556 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7401 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4976,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1866 u98 98) u99 99),Z5765,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨Z2648,(R (R Z6739 u35 35) u99 99),Z2648,Z2648⟩,⟨Z3498,Z7584,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z187,Z3765,(R (R Z7781 u35 35) u99 99),Z187⟩,⟨(R u32 Z1209 32),Z5184,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6098,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2942,Z6989,Z2942,Z2942⟩⟩,⟨⟨Z405,Z4251,Z405,Z405⟩,⟨Z1400,Z5374,Z1400,Z1400⟩,⟨Z2312,Z6389,Z2312,Z2312⟩,⟨Z3101,(R (R Z7139 u35 35) u99 99),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z714 74),Z4875,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1577 32),Z5562,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2435 112),(R (R Z6588 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3326,(R Z7446 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z990,Z5013,Z990,Z990⟩,⟨(R (R Z1919 u69 69) u97 97),Z5807,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2676,Z6799,Z2676,Z2676⟩,⟨Z3555,(R (R (R Z7688 u35 35) u98 98) u99 99),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z267,Z3821,Z7797,Z267⟩,⟨(R u96 Z1247 96),Z5225,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2169 74),Z6165,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2987,Z7010,Z2987,Z2987⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4467,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5416,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2336,Z6433,Z2336,Z2336⟩,⟨Z3158,Z7306,Z3158,Z3158⟩⟩,⟨⟨Z764,Z4927,Z764,Z764⟩,⟨(R u96 Z1643 96),Z5608,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2478 112),Z6652,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3385,(R Z7512 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z1031,Z5035,Z1031,Z1031⟩,⟨(R (R Z1971 u98 98) u118 118),Z5847,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6846 u98 98),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3617,Z7706,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3675,(R (R (R Z7740 u35 35) u98 98) u99 99),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1133,Z5069,Z1133,Z1133⟩,⟨(R Z2028 u99 99),Z5978,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2836,Z6900,Z2836,Z2836⟩⟩,⟨⟨(R Z322 u3 3),Z3859,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u74 Z1339 74),Z5298,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2238,(R Z6310 u98 98),Z2238,Z2238⟩,⟨Z3028,Z7081,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z595 74),Z4741,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u29 (R u21 Z1477 21) 29),Z5484,(R u29 (R u21 Z1477 21) 29),(R u29 (R u21 Z1477 21) 29)⟩,⟨(R u48 Z2364 48),Z6530,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3235,(R (R Z7363 u35 35) u99 99),Z3235,Z3235⟩⟩,⟨⟨Z897,Z4949,Z897,Z897⟩,⟨Z1730,Z5694,Z1730,Z1730⟩,⟨(R (R Z2574 u98 98) u118 118),Z6712,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3451,Z7543,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z161,Z3716,(R (R Z7769 u35 35) u99 99),Z161⟩,⟨Z1173,Z5128,Z1173,Z1173⟩,⟨(R u112 Z2065 112),Z6048,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2891,Z6953,Z2891,Z2891⟩⟩,⟨⟨Z372,Z3881,Z372,Z372⟩,⟨Z1374,Z5345,Z1374,Z1374⟩,⟨(R u112 Z2273 112),(R Z6364 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3050,(R Z7123 u118 118),Z3050,Z3050⟩⟩,⟨⟨(R (R Z668 u69 69) u93 93),Z4805,(R (R Z668 u69 69) u93 93),(R (R Z668 u69 69) u93 93)⟩,⟨(R u32 Z1535 32),Z5542,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),(R Z6568 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7407,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4983,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1870 u98 98),Z5776,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2660,Z6745,Z2660,Z2660⟩,⟨Z3505,(R Z7596 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3773,(R (R Z7785 u35 35) u99 99),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1218 32),Z5192,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6120,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2962,(R Z6994 u98 98),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z504 74),Z4303,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1405,Z5379,Z1405,Z1405⟩,⟨Z2316,Z6400,Z2316,Z2316⟩,⟨Z3108,(R (R Z7143 u35 35) u99 99),Z3108,Z3108⟩⟩,⟨⟨Z735,Z4903,Z735,Z735⟩,⟨(R u96 Z1603 96),Z5571,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2458 48),(R (R Z6598 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3331,(R (R Z7455 u35 35) u99 99),Z3331,Z3331⟩⟩,⟨⟨Z999,Z5017,Z999,Z999⟩,⟨Z1924,Z5813,Z1924,Z1924⟩,⟨Z2680,(R Z6829 u98 98),Z2680,Z2680⟩,⟨Z3563,(R (R Z7692 u98 98) u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z287,Z3825,(R Z7803 u118 118),Z287⟩,⟨Z1284,Z5242,Z1284,Z1284⟩,⟨(R Z2183 u98 98),(R (R Z6258 u35 35) u99 99),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2991,Z7016,Z2991,Z2991⟩⟩,⟨⟨Z544,Z4587,Z544,Z544⟩,⟨(R u32 Z1431 32),Z5425,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2340,Z6444,Z2340,Z2340⟩,⟨Z3176,(R Z7315 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z772,Z4931,Z772,Z772⟩,⟨(R u96 Z1647 96),Z5621,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2482 112),Z6668,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3394,(R Z7517 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z1039,Z5046,Z1039,Z1039⟩,⟨Z1977,Z5857,Z1977,Z1977⟩,⟨Z2797,(R (R Z6850 u35 35) u99 99),Z2797,Z2797⟩,⟨Z3632,Z7712,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3697,(R Z7745 u98 98),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5078,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2035 48),(R (R Z5996 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,Z6924,Z2840,Z2840⟩⟩,⟨⟨(R u67 Z332 67),Z3863,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u74 Z1347 74),Z5305,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2242,Z6324,Z2242,Z2242⟩,⟨Z3035,Z7087,Z3035,Z3035⟩⟩,⟨⟨Z618,Z4760,Z618,Z618⟩,⟨(R u29 Z1485 29),Z5499,(R u29 Z1485 29),(R u29 Z1485 29)⟩,⟨(R u112 Z2378 112),(R (R (R Z6536 u35 35) u98 98) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3252,(R (R Z7367 u35 35) u99 99),Z3252,Z3252⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4966,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1736 u50 50),Z5704,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u113 Z2612 113),Z6720,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3460,Z7551,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3756,(R (R Z7773 u35 35) u99 99),(R u67 Z173 67)⟩,⟨Z1194,Z5152,Z1194,Z1194⟩,⟨(R u112 Z2073 112),(R (R Z6066 u35 35) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),(R Z6961 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z380,Z3885,Z380,Z380⟩,⟨Z1379,Z5355,Z1379,Z1379⟩,⟨(R u112 Z2280 112),(R (R Z6368 u35 35) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3060,(R (R (R Z7128 u35 35) u98 98) u99 99),Z3060,Z3060⟩⟩,⟨⟨(R Z692 u10 10),Z4817,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1559 96),Z5546,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R (R Z6574 u35 35) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3318,(R (R Z7414 u35 35) u99 99),Z3318,Z3318⟩⟩,⟨⟨Z967,Z4994,Z967,Z967⟩,⟨(R Z1892 u53 53),Z5785,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨Z2667,(R (R Z6770 u35 35) u99 99),Z2667,Z2667⟩,⟨Z3517,(R (R (R Z7600 u35 35) u99 99) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3795,(R (R (R Z7789 u35 35) u99 99) u118 118),(R u1 Z207 1)⟩,⟨(R u96 Z1232 96),Z5201,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2144,(R (R Z6136 u35 35) u99 99),Z2144,Z2144⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7002 u35 35) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4339,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1409,Z5386,Z1409,Z1409⟩,⟨Z2326,(R (R Z6413 u35 35) u99 99),Z2326,Z2326⟩,⟨Z3133,Z7151,Z3133,Z3133⟩⟩,⟨⟨Z742,Z4911,Z742,Z742⟩,⟨(R u96 Z1607 96),Z5580,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2467 48),(R Z6612 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3339,(R (R Z7459 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z1017,Z5021,Z1017,Z1017⟩,⟨Z1932,Z5825,Z1932,Z1932⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6834 u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3589,(R (R Z7698 u35 35) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3829,Z7819,(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u93 93),Z5268,(R (R (R Z1305 u73 73) u81 81) u93 93),(R (R (R Z1305 u73 73) u81 81) u93 93)⟩,⟨Z2201,Z6272,Z2201,Z2201⟩,⟨Z2995,Z7036,Z2995,Z2995⟩⟩,⟨⟨Z548,Z4647,Z548,Z548⟩,⟨(R u96 Z1445 96),Z5441,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2344,(R (R Z6498 u35 35) u99 99),Z2344,Z2344⟩,⟨Z3191,Z7328,Z3191,Z3191⟩⟩,⟨⟨Z777,Z4935,Z777,Z777⟩,⟨(R u96 Z1651 96),Z5648,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2487 112),(R Z6680 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3424,(R Z7525 u98 98),Z3424,Z3424⟩⟩,⟨⟨(R u21 Z1045 21),Z5056,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R Z2002 u35 35),Z5864,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6854 u35 35) u99 99),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3652,(R Z7718 u118 118),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31831 ok31831)
