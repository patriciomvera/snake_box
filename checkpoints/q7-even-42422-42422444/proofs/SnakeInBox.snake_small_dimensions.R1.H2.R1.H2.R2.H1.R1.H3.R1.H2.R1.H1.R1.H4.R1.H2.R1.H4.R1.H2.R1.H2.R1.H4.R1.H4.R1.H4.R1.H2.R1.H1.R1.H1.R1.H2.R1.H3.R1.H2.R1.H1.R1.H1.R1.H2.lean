import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34722 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326259) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 8043744272225569259548) (lf 30239724216359) (lf 30239724216359)) (node (lf 7896134315035445444742) (lf 88521021210650) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 8781388854094412939290) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060967) (lf 9297996775047603634216) (lf 61026184060967) (lf 61026184060967)) (node (lf 999913480378695822) (lf 17248600134) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16175194289) (lf 1071965570347876402) (lf 16175194289) (lf 16175194289))) (node (node (lf 97316511015053) (lf 981870486714081308) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655849) (lf 9298140900131284402234) (lf 3825655849) (lf 3825655849)) (node (lf 52232641470535) (lf 91268592222216) (lf 52232641470535) (lf 52232641470535)) (lf 69827377979451)) (node (node (lf 102815008792731) (lf 6862900447727854010392) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 1157552656710696968) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 1125977980355657742) (lf 14832853197) (lf 14832853197)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 8043564129339985739806) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 11006910500) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 7231871364596804927524) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81000833945388945089052676) (lf 3178869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719401) (lf 9372062976718496792620) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 15972810785) (lf 14027448521) (lf 14027448521)) (node (lf 1675405039931916340) (lf 9002956971651933814852) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14295474323) (lf 981891933230809140) (lf 14295474323) (lf 14295474323)) (node (lf 12416524441) (lf 9372081008709192351820) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 9002902895471056437256) (lf 8120901717) (lf 8120901717)) (lf 138005018534075)) (node (node (lf 10537361549) (lf 9371900836136794882072) (lf 10537361549) (lf 10537361549)) (node (lf 1056817) (lf 17248124940) (lf 1056817) (lf 1056817)) (node (lf 8523603999) (lf 130851414065166) (lf 8523603999) (lf 8523603999)) (lf 3457297))) (node (node (node (lf 13355835527) (lf 3457357) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 9150422816960100646942) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 1044926383820439590) (lf 1679437) (lf 1679437)) (node (lf 16913399980) (lf 9002902910864219226148) (lf 16913399980) (lf 16913399980))) (node (node (lf 43432789811215) (lf 3309947) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653521) (lf 9372026952319524274228) (lf 11879653521) (lf 11879653521)) (node (lf 133605092925651) (lf 1157562557281550418) (lf 133605092925651) (lf 133605092925651)) (node (lf 17114800359) (lf 137454523727976) (lf 17114800359) (lf 17114800359))) (node (node (lf 954862087519223940) (lf 6715299469142098378768) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 138001528610971) (lf 9372081014206750490710) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978131) (lf 882782497342144524) (lf 67626206978131) (lf 67626206978131)) (lf 2089087)) (node (node (lf 122606218076303) (lf 8855148809891132719132) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105505) (lf 9529729038) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 1125990074983677974) (lf 729169) (lf 729169)) (lf 3293467))) (node (node (node (lf 92919001325703) (lf 3391835) (lf 92919001325703) (lf 92919001325703)) (node (lf 1351112876781576204) (lf 9372026940224896368670) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 44535523106831) (lf 141303619682354) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192058031) (lf 115459861659686) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113810124955783) (lf 774698303698001936) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685058213) (lf 9150666024534118629430) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230532) (lf 78074452492296) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1144050660230742198)) (node (node (lf 119309428007049) (lf 7379517363785671557136) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091067) (lf 1157503178686709768) (lf 16980091067) (lf 16980091067)) (node (lf 999920078253867162) (lf 9395650572) (lf 999920078253867162) (lf 999920078253867162)) (lf 2105599)) (node (node (lf 417827) (lf 8043600157037493141532) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 270358) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777825) (lf 1071965570347876374) (lf 1777825) (lf 1777825)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 1324087980348203042) (lf 9371927859933582409756) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1646665) (lf 945844442769276954) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9002758790178584969242) (lf 1908841) (lf 1908841))) (node (node (lf 24740152582155) (lf 3457387) (lf 24740152582155) (lf 24740152582155)) (node (lf 11879702671) (lf 9371846801737359360040) (lf 11879702671) (lf 11879702671)) (node (lf 1071978770998018190) (lf 1157555959406379078) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007283) (lf 15972810802) (lf 2007283) (lf 2007283))) (node (node (lf 6493974569610265067656) (lf 837756396606275614) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639449) (lf 9372026955618059157562) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 891787497708077064) (lf 119311441748167) (lf 119311441748167)) (lf 69827243630683)) (node (node (lf 102815008776339) (lf 8043492068447412797464) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 1125988426656464904) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 91268994875406) (lf 14832803997) (lf 14832803997)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 7379517371482252951582) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1098968479837356068) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465800) (lf 8560036937906308562980) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702993) (lf 8855337970971087274030) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 16375513121) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576181) (lf 134153707094086) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295474329) (lf 981886979388497978) (lf 14295474329) (lf 14295474329)) (node (lf 33539064487963) (lf 9371909873022863589454) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 134149546344456) (lf 8120901657) (lf 8120901657)) (lf 1135045111048782010)) (node (node (lf 14832345229) (lf 6198817663272125448220) (lf 14832345229) (lf 14832345229)) (node (lf 1564849) (lf 1157552656979132428) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 9002956941965119864846) (lf 14967070879) (lf 14967070879)) (lf 3227927))) (node (node (node (lf 13745036271621) (lf 3408207) (lf 13745036271621) (lf 13745036271621)) (node (lf 8560118009301034123428) (lf 8043681222930297585694) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1495245659191222284) (lf 1125991177113255974) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1957999) (lf 134151425392676) (lf 1957999) (lf 1957999))) (node (node (lf 43433863536651) (lf 3416479) (lf 43433863536651) (lf 43433863536651)) (node (lf 1378131176279400482) (lf 8855274924974350483510) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 8929206032956583854226) (lf 1157559260625666158) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16711868599) (lf 9003056058540317540434) (lf 16711868599) (lf 16711868599))) (node (node (lf 47832447000599) (lf 6715317483540607893520) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 9372063002007264231514) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 7305604284502109274124) (lf 52232909905947) (lf 52232909905947)) (lf 17114816751)) (node (node (lf 999903581619609742) (lf 6862945485923151052828) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 581699) (lf 945844441963970574) (lf 581699) (lf 581699)) (node (lf 106390194915959185433296928) (lf 409622) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473693))) (node (node (node (lf 110510650499205) (lf 3375457) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992677) (lf 7600842277067709333544) (lf 12684992677) (lf 12684992677)) (node (lf 61028197523471) (lf 1157533969039278148) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452463) (lf 137450094542886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 927837190414786694) (lf 963849490866135056) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31339772796951) (lf 9372080996614564446262) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832804051) (lf 891787497707847688) (lf 14832804051) (lf 14832804051)) (lf 13872528070710125068344)) (node (node (lf 32437673631771) (lf 9371846788543219826704) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 88519813251080) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331868826) (lf 7748515293456293724172) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162371)) (node (node (lf 10773132750418941878306) (lf 7600896313666168111132) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 954875284410613892) (lf 115459526115350) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 876611) (lf 15972810774) (lf 876611) (lf 876611)) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 819750800968704134) (lf 6715371534432717832222) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 40136939708425) (lf 1157559254988521498) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 108861986488346) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 24740152582149) (lf 3309935) (lf 24740152582149) (lf 24740152582149)) (node (lf 16040452263) (lf 9298140890235679752232) (lf 16040452263) (lf 16040452263)) (node (lf 5436465169) (lf 14093533217) (lf 5436465169) (lf 5436465169)) (node (lf 1990867) (lf 108864805060676) (lf 1990867) (lf 1990867))) (node (node (lf 7674638256168252833928) (lf 783718698635870248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 8855365006862502707272) (lf 8120639513) (lf 8120639513)) (node (lf 14430134471) (lf 1071931485487251464) (lf 14430134471) (lf 14430134471)) (lf 13946297033705294348346)) (node (node (lf 981886983952629915) (lf 7379517368183718068248) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 738678858970333196) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 945833992576712718) (lf 6376087639) (lf 6376087639)) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3260743) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335525) (lf 9371765731446508404766) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 882796797234806822) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621220008) (lf 891802890870865956) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7583703057) (lf 9150512897748741242926) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 16778215457) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863572) (lf 9003056051943247773766) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12147990661) (lf 1144024269602144328) (lf 12147990661) (lf 12147990661)) (node (lf 67624193450011) (lf 9372026966613175435342) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384921) (lf 8781695088973470040072) (lf 14564384921) (lf 14564384921)) (lf 14020102025499227619420)) (node (node (lf 34636696870935) (lf 6715326497336932417564) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 725164211931660302) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 10334978070) (lf 17114587343) (lf 17114587343)) (lf 3375385))) (node (node (node (lf 40133852274697) (lf 3195219) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034107016) (lf 8043708244528061857822) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027432077) (lf 409633) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574799) (lf 11140481062) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593105863934074890) (lf 3539325) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 64325255864371) (lf 9150485880549023481910) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610195) (lf 6051162634893771505672) (lf 64327403610195) (lf 64327403610195)) (node (lf 17114652887) (lf 9224444021117626990696) (lf 17114652887) (lf 17114652887))) (node (node (lf 1252047979033067543) (lf 6862900443329807499280) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074909) (lf 9372081032898448162936) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844770185242) (lf 7231862344203410636812) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 17114718431)) (node (node (lf 270361) (lf 8043555121041219354652) (lf 270361) (lf 270361)) (node (lf 1728707) (lf 1098966829294845966) (lf 1728707) (lf 1728707)) (node (lf 2105567) (lf 891820483057057814) (lf 2105567) (lf 2105567)) (lf 3178789))) (node (node (node (lf 110512261177481) (lf 3490145) (lf 110512261177481) (lf 110512261177481)) (node (lf 1548461) (lf 7896026211044618059816) (lf 1548461) (lf 1548461)) (node (lf 100949364644900102929432590) (lf 945863684692525124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317645164718) (lf 891820483057057842) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9346855575561) (lf 1116971880478695440) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 8043699252721969889338) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368581) (lf 7231817306008113594376) (lf 14564368581) (lf 14564368581)) (lf 16712114361)) (node (node (lf 32437673615371) (lf 9372080975723843518480) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341807) (lf 1157533965012746248) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 115458116829196) (lf 6241869853) (lf 6241869853)) (lf 3227907)) (node (node (lf 99517413531813) (lf 9150422815860589019164) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757849154) (lf 130852689133590) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1990851) (lf 1071984262045827094) (lf 1990851) (lf 1990851)) (lf 3391789)))) (node (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 6862963501421172195358) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485861384) (lf 141298250432548) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361843598065704) (lf 134150754304026) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 9372062974519473537064) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965257) (lf 15570108449) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 130855037943876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537345171) (lf 1080956277062393896) (lf 10537345171) (lf 10537345171)) (node (lf 16711622839) (lf 9298239987019668127816) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 8560172030501967134728) (lf 5973401673) (lf 5973401673)) (lf 139105067229371)) (node (node (lf 33537051025421) (lf 8043618169236979400728) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 141296639819788) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 7748524301755060109326) (lf 6376054863) (lf 6376054863)) (lf 3244303))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289447) (lf 7822257243650597011486) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 11141390374) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980517037) (lf 107763145932836) (lf 16980517037) (lf 16980517037))) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686383) (lf 8043618184630142189620) (lf 16174686383) (lf 16174686383)) (node (lf 1522263958689046594) (lf 1157552661676752978) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1135043461982617780) (lf 134154512400466) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 810733705035399300) (lf 1144046259834699888) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16845873339) (lf 9372062998708729348180) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 7305550241306580729868) (lf 16711885001) (lf 16711885001)) (lf 16980599029)) (node (node (lf 52231030431771) (lf 7600770212876601507868) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 88520215904270) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 11006148630) (lf 778329) (lf 778329)) (lf 3490073))) (node (node (node (lf 9740205152083657170948) (lf 3342675) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1523884) (lf 8855419026968287068190) (lf 1523884) (lf 1523884)) (node (lf 14832738445) (lf 141301337702450) (lf 14832738445) (lf 14832738445)) (node (lf 69826438094895) (lf 108862791794726) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113809185431687) (lf 3539327) (lf 113809185431687) (lf 113809185431687)) (node (lf 11363716799950966136882) (lf 8855364996966898057270) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327403610181) (lf 7305541231908302716936) (lf 64327403610181) (lf 64327403610181)) (lf 1144050661036179670)) (node (node (lf 10330573028833030774806) (lf 8043492064049366286352) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107741) (lf 141303619682337) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066907) (lf 7305658327697637818380) (lf 122610245066907) (lf 122610245066907)) (lf 1056895)) (node (node (lf 1319065) (lf 6862999529118679597084) (lf 1319065) (lf 1319065)) (node (lf 11953832472922519257092) (lf 91270269943830) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2105565) (lf 1098986069003108374) (lf 2105565) (lf 2105565)) (lf 3326245))) (node (node (node (lf 7379454313395251101828) (lf 3195235) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686285) (lf 7379535391378320605224) (lf 11879686285) (lf 11879686285)) (node (lf 122609439662223) (lf 1126007669787672644) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161132323012656) (lf 1071964470836232242) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072140) (lf 774704900767768604) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 9371873833230728282170) (lf 12416639143) (lf 12416639143)) (node (lf 9003002018649834406084) (lf 738665109035188232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905641238713)) (node (node (lf 10404224882845128286218) (lf 6862891440528599253016) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228309023) (lf 17248092168) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 137448349712396) (lf 8389369933) (lf 8389369933)) (lf 3326211)) (node (node (lf 94569275629700) (lf 9371846795140289593372) (lf 94569275629700) (lf 94569275629700)) (node (lf 127008023060679) (lf 137449758998550) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 7305649328194964455450) (lf 15638257863) (lf 15638257863)) (lf 3162419))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 548869) (lf 548869)) (node (lf 10846928735012546469922) (lf 8855419025868775440412) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8486430125394151096454) (lf 141297579343898) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892551) (lf 9002749782979330211866) (lf 1892551) (lf 1892551))) (node (node (lf 1812045835) (lf 3211625) (lf 1812045835) (lf 1812045835)) (node (lf 61026049777679) (lf 9371783751342576058408) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071971074416623758) (lf 1157540566243360838) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192074449) (lf 1098987168514752562) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 97316511015049) (lf 981891931620196380) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655833) (lf 9371927876426256826426) (lf 3825655833) (lf 3825655833)) (node (lf 52232641470487) (lf 8781397851398063046664) (lf 52232641470487) (lf 52232641470487)) (lf 68727732002907)) (node (node (lf 120407194837147) (lf 7379409281792660979736) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 1071945231127920648) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 84671925010446) (lf 16980353243) (lf 16980353243)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 6862999530218191224862) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614601) (lf 17248321572) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803241) (lf 7305658340891777351716) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719377) (lf 9372080991117006307372) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 15973228654) (lf 16174948559) (lf 16174948559)) (node (lf 1675407238955171892) (lf 115462009143366) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14295670931) (lf 1144014369366392867) (lf 14295670931) (lf 14295670931)) (node (lf 16711622825) (lf 8855401038958056620110) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 115457848393736) (lf 5973385241) (lf 5973385241)) (lf 1144052860663513306)) (node (node (lf 12684861595) (lf 9372026936926361485336) (lf 12684861595) (lf 12684861595)) (node (lf 96718788214909369626001440) (lf 945844441829752844) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 134149948997646) (lf 14967070935) (lf 14967070935)) (lf 3490065))) (node (node (node (lf 13356032135) (lf 3490125) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 9297996769550045495326) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 1157552658723962918) (lf 44535388872717) (lf 44535388872717)) (node (lf 16107798700) (lf 115459727441956) (lf 16107798700) (lf 16107798700))) (node (node (lf 43433863553039) (lf 3342715) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686377) (lf 9372062981116543303732) (lf 16174686377) (lf 16174686377)) (node (lf 120410953375891) (lf 1157555961688080488) (lf 120410953375891) (lf 120410953375891)) (node (lf 17114800343) (lf 134156391448686) (lf 17114800343) (lf 17114800343))) (node (node (lf 954862087519273092) (lf 7895891089861657165840) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16845856923) (lf 9298239996915272777818) (lf 16845856923) (lf 16845856923)) (node (lf 51133398278171) (lf 9395421196) (lf 51133398278171) (lf 51133398278171)) (lf 14093889002893577273406)) (node (node (lf 855771900802187406) (lf 9150296715071022415900) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9445588753034933305504) (lf 10805690382) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 91262820859926) (lf 1056857) (lf 1056857)) (lf 3326235))) (node (node (node (lf 110511187370119) (lf 3440987) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686309) (lf 9372062969021915398174) (lf 11879686309) (lf 11879686309)) (node (lf 61028331806735) (lf 137449758998578) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735759) (lf 127554489745446) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113811198697607) (lf 900799095143686160) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443154597) (lf 9298239977124063477814) (lf 16443154597) (lf 16443154597)) (node (lf 119311307530437) (lf 7748272096877392019464) (lf 119311307530437) (lf 119311307530437)) (lf 1144047361695858870)) (node (node (lf 972878685320454280) (lf 7896026197850478526480) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 88519813021704) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 1125976880844259340) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105597)) (node (node (lf 1351717) (lf 9371765730346996776988) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1318934) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105553) (lf 1098987168514752534) (lf 2105553) (lf 2105553)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 9372026939125384740892) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 1044923634571608090) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 891797393312727066) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42332338626571) (lf 3506539) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040468655) (lf 7896134297435675148328) (lf 16040468655) (lf 16040468655)) (node (lf 5436465229) (lf 1098987171535028294) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 16375513138) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674566190327676371080) (lf 878304192522305566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 9298276008120105762874) (lf 8120639541) (lf 8120639541)) (node (lf 14564384979) (lf 9127215112) (lf 14564384979) (lf 14564384979)) (lf 69827243630651)) (node (node (lf 120409073901723) (lf 6715371531134182948888) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 725157614727577612) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 9002758783581515202574) (lf 16980353229) (lf 16980353229)) (lf 3227913))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826477860678582280) (lf 7600878300367170224158) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 1157559255659610148) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465768) (lf 8781397866791225835556) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 112710479126669) (lf 3375481) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703085) (lf 9371846805035894243374) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 16375881844) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 137452242026566) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12147957893) (lf 981891933633462330) (lf 12147957893) (lf 12147957893)) (node (lf 67624059232307) (lf 9298140911126400680014) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384981) (lf 137448081276936) (lf 14564384981) (lf 14564384981)) (lf 1144052310303523002)) (node (node (lf 8117414157133615939724) (lf 6346391615862070296604) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564833) (lf 1098966829160628236) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 9003056021156922195982) (lf 14967038159) (lf 14967038159)) (lf 3277079))) (node (node (node (lf 40133315338245) (lf 3440975) (lf 40133315338245) (lf 40133315338245)) (node (lf 8560081976655523119240) (lf 9371846796239801221150) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249052440094493409292) (lf 1157562554328760358) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69826572574827) (lf 137449960325156) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 43433863667727) (lf 3441021) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378133375302656034) (lf 9371783759039157452854) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 8929206034056095482002) (lf 1157562559160598638) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17114751191) (lf 9003083080138081812562) (lf 17114751191) (lf 17114751191))) (node (node (lf 47832447049751) (lf 6862891436130552741904) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 9298276037806919712880) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195803) (lf 84671790792716) (lf 67626341195803) (lf 67626341195803)) (lf 17114816735)) (node (node (lf 1318945) (lf 7379454319987958022172) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 1157540562485264398) (lf 680003) (lf 680003)) (node (lf 1827037) (lf 127550328553494) (lf 1827037) (lf 1827037)) (lf 3490077))) (node (node (node (lf 110512261111941) (lf 3408225) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611185293) (lf 8855220874082240544808) (lf 11611185293) (lf 11611185293)) (node (lf 61029271330831) (lf 13153894433) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203773255855) (lf 9224317884044176670758) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 927837191354318991) (lf 963849490866397200) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339772698647) (lf 8043681238323460374586) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 9126985736) (lf 134704470319301) (lf 134704470319301)) (lf 13872528070709319761976)) (node (node (lf 50029859676187) (lf 9371900831738748370960) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 882794046778015752) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 8560172032700990390284) (lf 6241869909) (lf 6241869909)) (lf 3187075)) (node (node (lf 10773096719422698307588) (lf 7822257242551085383708) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630279) (lf 115457378631702) (lf 1630279) (lf 1630279)) (node (lf 194620672196642) (lf 16375513110) (lf 194620672196642) (lf 194620672196642)) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 1035927981531660455) (lf 6862945487022662680606) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259986953) (lf 747687708901818404) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361844068098120) (lf 115459056353306) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 42332338626565) (lf 3375473) (lf 42332338626565) (lf 42332338626565)) (node (lf 12819226767) (lf 9371927866530652176424) (lf 12819226767) (lf 12819226767)) (node (lf 5436448841) (lf 14094180434) (lf 5436448841) (lf 5436448841)) (node (lf 16846315731) (lf 7748524331441874059332) (lf 16846315731) (lf 16846315731))) (node (node (lf 1269907) (lf 918826688061136936) (lf 1269907) (lf 1269907)) (node (lf 12416639157) (lf 9150512912042392404040) (lf 12416639157) (lf 12416639157)) (node (lf 14967038151) (lf 7305793433487435923464) (lf 14967038151) (lf 14967038151)) (lf 13946306040904549089338)) (node (node (lf 981886983818403986) (lf 7527091320773662916632) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325151) (lf 1157515273583230988) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 107761669537806) (lf 6376087631) (lf 6376087631)) (lf 3195149))) (node (node (node (lf 1351813) (lf 3293511) (lf 1351813) (lf 1351813)) (node (lf 92919941079177) (lf 7379535385880762466334) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 891803996489564198) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255299691) (lf 11006263332) (lf 8255299691) (lf 8255299691))) (node (node (lf 918820095555379332) (lf 3473785) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702701) (lf 9150666020136072118318) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 16778272890) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 9003083073541012045894) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14295474309) (lf 1135024762163740707) (lf 14295474309) (lf 14295474309)) (node (lf 67623924949019) (lf 9372062995410194464846) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 9003083039456151584776) (lf 14564368585) (lf 14564368585)) (lf 14020102025499227619388)) (node (node (lf 52228882915351) (lf 6862900449926877265948) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 738678859104550926) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 90163309215766) (lf 14966972575) (lf 14966972575)) (lf 3408153))) (node (node (node (lf 40134926016521) (lf 3227987) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550791341) (lf 8043735266125826129950) (lf 12550791341) (lf 12550791341)) (node (lf 14832738501) (lf 1318962) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574767) (lf 1044926379994791974) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593105864873598986) (lf 3359103) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 33538661834789) (lf 9371846809433940754486) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 6124949611188743929864) (lf 51132995625029) (lf 51132995625029)) (lf 17114652855)) (node (node (lf 1252047979033116695) (lf 7379409277394614468624) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107765) (lf 88520082333708) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139091) (lf 7305649320498383061004) (lf 138003542139091) (lf 138003542139091)) (lf 17114718399)) (node (node (lf 270353) (lf 9297933718055750565916) (lf 270353) (lf 270353)) (node (lf 1613893) (lf 1157559254183215118) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 13153894422) (lf 1826977) (lf 1826977)) (lf 3195173))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417357) (lf 8855256902879259574312) (lf 1417357) (lf 1417357)) (node (lf 131405666967751) (lf 1044942876494856260) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788145326) (lf 13153894450) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 26939175854089) (lf 981891931351760920) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638307581975) (lf 7896134307331279798330) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443449557) (lf 84671522357256) (lf 16443449557) (lf 16443449557)) (lf 16712016089)) (node (node (lf 50029859659787) (lf 5829873772398985314328) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341791) (lf 9127075848) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 127552744914956) (lf 6241820749) (lf 6241820749)) (lf 3260675)) (node (node (lf 95119098552453) (lf 9297996768450533867548) (lf 95119098552453) (lf 95119098552453)) (node (lf 118211393167559) (lf 141303216979990) (lf 118211393167559) (lf 118211393167559)) (node (lf 16242229442) (lf 1099009158747635734) (lf 16242229442) (lf 16242229442)) (lf 3506477)))) (node (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 7527046288075924013086) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 891802896977936420) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803303) (lf 137449289236506) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143932933) (lf 3482023) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384938639) (lf 9372080988917983051816) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 15570575464) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 134153572876356) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147957907) (lf 1144006672785104936) (lf 12147957907) (lf 12147957907)) (node (lf 12416622761) (lf 9372026963314640552008) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 8781532959386884407304) (lf 8120901719) (lf 8120901719)) (lf 139105067032763)) (node (node (lf 51129237069837) (lf 7896107267041817853976) (lf 51129237069837) (lf 51129237069837)) (node (lf 499769) (lf 891801246301208588) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 9002902898769591320590) (lf 8523604055) (lf 8523604055)) (lf 3293455))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335497) (lf 7896044219945569435678) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 11141128230) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16174915757) (lf 108862657576996) (lf 16174915757) (lf 16174915757))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 9298059832039456702516) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157712302146) (lf 1157555960211685458) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 17114800371) (lf 137453047332946) (lf 17114800371) (lf 17114800371))) (node (node (lf 954848893111255172) (lf 1144050657881211000) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 138001394393243) (lf 9372081013107238862932) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 78074720927756) (lf 14564270233) (lf 14564270233)) (lf 139105067245789)) (node (node (lf 52228882882575) (lf 7822131141761518780444) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105529) (lf 141296774037518) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 945846087204503574) (lf 778321) (lf 778321)) (lf 3522841))) (node (node (node (lf 84122371432583) (lf 3391829) (lf 84122371432583) (lf 84122371432583)) (node (lf 1523886) (lf 9150566932148176764958) (lf 1523886) (lf 1523886)) (node (lf 990906280989720716) (lf 127554154201138) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13503521126143666798638) (lf 8560181054193896308774) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 96217938927759) (lf 702640709056036880) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950966136868) (lf 9371900852629469298742) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 102762974726248130400632900) (lf 76974940848136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1144050661036179638)) (node (node (lf 84628054252200188107210760) (lf 6715371526736136437776) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 134151224172660) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 91268860657676) (lf 138003676356763) (lf 138003676356763)) (lf 1056893)) (node (node (lf 1319057) (lf 8043591149838238384156) (lf 1319057) (lf 1319057)) (node (lf 11953868501719538221060) (lf 10804936726) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1810593) (lf 13288128534) (lf 1810593) (lf 1810593)) (lf 3162407))) (node (node (node (lf 7379454317793297612932) (lf 3260771) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 8043618178033072422952) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 13288128545) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991730552880) (lf 13288128562) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 837755297094647836) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819292327) (lf 8043735281518988918842) (lf 12819292327) (lf 12819292327)) (node (lf 1761367) (lf 7231862342004387381256) (lf 1761367) (lf 1761367)) (lf 9445854496202495295672)) (node (node (lf 10404369013426501156891) (lf 7895909108658213191704) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341879) (lf 945844441561317384) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 8560235083095773691916) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 98967322140804) (lf 8043699236229295472668) (lf 98967322140804) (lf 98967322140804)) (node (lf 118210990497927) (lf 141304022384662) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 90170288537626) (lf 15638257831) (lf 15638257831)) (lf 3195187))))) (node (node (node (node (node (lf 548875) (lf 3391797) (lf 548875) (lf 548875)) (node (lf 1324083581899038754) (lf 9150566931048665137180) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 8486466154191170060422) (lf 1157533966220705818) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892519) (lf 91269800181786) (lf 1892519) (lf 1892519))) (node (node (lf 1812062219) (lf 3309929) (lf 1812062219) (lf 1812062219)) (node (lf 11142112670088899641358) (lf 7600959370658021179432) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1071978771065200782) (lf 1044943976006484038) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16175145137) (lf 14093533234) (lf 16175145137) (lf 16175145137))) (node (node (lf 97316510998665) (lf 878294296917508126) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639543) (lf 9150666026733141884986) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 9002758780282980319240) (lf 47834326425623) (lf 47834326425623)) (lf 68727732002875)) (node (node (lf 102814874558611) (lf 7600770210677578252312) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 1098966828892192776) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 6125057700878335901710) (lf 14832804045) (lf 14832804045)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 8043591150937750011934) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 1044925284308811812) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 91270471270436) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81000834017453136196747268) (lf 3309941) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583703087) (lf 9371765740242601426990) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 15972966510) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 127556637229126) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537345157) (lf 1144014369366499382) (lf 10537345157) (lf 10537345157)) (node (lf 16711622809) (lf 9150548944137946316878) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 127552476479496) (lf 8120901705) (lf 8120901705)) (lf 1144052860663513274)) (node (node (lf 14832345243) (lf 9372062965723380514840) (lf 14832345243) (lf 14832345243)) (node (lf 1564861) (lf 1157540562351046668) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 137448483930126) (lf 14967070927) (lf 14967070927)) (lf 3522833))) (node (node (node (lf 891803995215036551) (lf 3539277) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 128105521160329) (lf 9371783745845017919518) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132458639373) (lf 1157555957258895398) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554572898476) (lf 127554355527716) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 25840603750411) (lf 3375485) (lf 25840603750411) (lf 25840603750411)) (node (lf 16174686353) (lf 9372080995515052818484) (lf 16174686353) (lf 16174686353)) (node (lf 8043744303020015894674) (lf 1157559260223012968) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114800311) (lf 137454926381166) (lf 17114800311) (lf 17114800311))) (node (node (lf 30238650343447) (lf 5829873768000938803216) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004373065261210) (lf 9372026973210245202010) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978075) (lf 1098955282677153804) (lf 67626206978075) (lf 67626206978075)) (lf 115457138711704186097745982)) (node (node (lf 999903581619609754) (lf 9297870667660967264284) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1597507) (lf 9530515470) (lf 1597507) (lf 1597507)) (node (lf 1056849) (lf 11140382742) (lf 1056849) (lf 1056849)) (lf 3391773))) (node (node (node (lf 110512261111943) (lf 3539291) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686285) (lf 9372080983420424912926) (lf 11879686285) (lf 11879686285)) (node (lf 61029271330887) (lf 141304022384690) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735727) (lf 130853024677926) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 783713206245908614) (lf 918813493921341456) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1098981675520925860) (lf 9372026953419035902006) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368595) (lf 738665108095549448) (lf 14564368595) (lf 14564368595)) (lf 2039929)) (node (node (lf 1269787) (lf 9371765723749927010320) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 738678858701897736) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967399051418) (lf 7305793435686459179020) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 2105593)) (node (node (lf 29140078370853) (lf 7379535384781250838556) (lf 29140078370853) (lf 29140078370853)) (node (lf 918844288368394372) (lf 1056790) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1712289) (lf 14093533206) (lf 1712289) (lf 1712289)) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 96218610196615) (lf 9372062967922403770396) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 1157552657918656538) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 10335174682) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42334217674763) (lf 3211631) (lf 42334217674763) (lf 42334217674763)) (node (lf 12819226791) (lf 8855364989270316662824) (lf 12819226791) (lf 12819226791)) (node (lf 5436465225) (lf 1157559257941311558) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 16778215474) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252850316) (lf 981891931754414110) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 9372062984415078187066) (lf 3825541145) (lf 3825541145)) (node (lf 14564384967) (lf 945830694041829384) (lf 14564384967) (lf 14564384967)) (lf 69827243499579)) (node (node (lf 837756402579759250) (lf 7379454317788934766616) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292319) (lf 88520081457164) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 891790796242960398) (lf 14832738461) (lf 14832738461)) (lf 3293449))) (node (node (node (lf 1155205) (lf 3211591) (lf 1155205) (lf 1155205)) (node (lf 89464347826477860678565896) (lf 7896026205547059920926) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 91270270042150) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110232232) (lf 9224119724561060380708) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670225) (lf 7896134300734210031662) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 16375619700) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 9002956972751445442630) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295441541) (lf 981894683016511560) (lf 14295441541) (lf 14295441541)) (node (lf 67624059232283) (lf 9371927887421373104206) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 8560235080896750436360) (lf 14564384969) (lf 14564384969)) (lf 2072701)) (node (node (lf 1302559) (lf 6420178592157042720796) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 1157559254048997388) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 9003083042754686468110) (lf 17114587351) (lf 17114587351)) (lf 3293463))) (node (node (node (lf 40133852209157) (lf 3457359) (lf 40133852209157) (lf 40133852209157)) (node (lf 8560118005452542083208) (lf 8043699237328807100446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027432133) (lf 108862456250418) (lf 14027432133) (lf 14027432133)) (node (lf 62129856929871) (lf 9224317882944665042980) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9961448981879765196810) (lf 3473789) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1378133375436873762) (lf 7896107283534492270646) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1744981) (lf 5239505895649074839560) (lf 1744981) (lf 1744981)) (node (lf 17114751159) (lf 9224471030620763357266) (lf 17114751159) (lf 17114751159))) (node (node (lf 1252030385236410391) (lf 8043483056850111528976) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107771) (lf 9372063014101892137072) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694811) (lf 6125057699778824273932) (lf 67626072694811) (lf 67626072694811)) (lf 17114816703)) (node (node (lf 270367) (lf 8043537106642709839900) (lf 270367) (lf 270367)) (node (lf 1614019) (lf 1157552657113350158) (lf 1614019) (lf 1614019)) (node (lf 1827033) (lf 130849266090006) (lf 1827033) (lf 1827033)) (lf 3359007))) (node (node (node (lf 92919001391241) (lf 3440993) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417381) (lf 9297969753449839362088) (lf 1417381) (lf 1417381)) (node (lf 12322848423588720590862) (lf 13154656324) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1144046262788341966) (lf 8781695105466144456742) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 927837191354310790) (lf 981863889644314640) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34638307680295) (lf 8855337977568157040698) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916741) (lf 945830694041600008) (lf 14295916741) (lf 14295916741)) (lf 113643749955257345633878072)) (node (node (lf 50029725442059) (lf 9372026932528314974224) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091037) (lf 1157532865501102088) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 108861046964236) (lf 6241869901) (lf 6241869901)) (lf 3195139)) (node (node (lf 10773132748219717271556) (lf 8043618171436002656284) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1468216364308684866) (lf 127554154201110) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1990887) (lf 16778215446) (lf 1990887) (lf 1990887)) (lf 3506473)))) (node (node (node (node (lf 106662426886276) (lf 3408193) (lf 106662426886276) (lf 106662426886276)) (node (lf 1035923583082487942) (lf 7379454321087469649950) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729259970569) (lf 1157516374705487908) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361844068098088) (lf 127553684439066) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 24740957921293) (lf 3408241) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583343) (lf 9298239969427482083368) (lf 16040583343) (lf 16040583343)) (node (lf 7583965261) (lf 14093918290) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 115461874925636) (lf 2007157) (lf 2007157))) (node (node (lf 1728659) (lf 927833887450095656) (lf 1728659) (lf 1728659)) (node (lf 12416639145) (lf 9371900862525073948744) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176198) (lf 107761266884616) (lf 999917878962176198) (lf 999917878962176198)) (lf 140204713140467)) (node (node (lf 981886983952621714) (lf 7600878297068635340824) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516157) (lf 747686058225090572) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 7748515294555805351950) (lf 8523604059) (lf 8523604059)) (lf 3244301))) (node (node (node (lf 1613957) (lf 3342663) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 7527109338470707314718) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 1157533967026012198) (lf 128107132035209) (lf 128107132035209)) (node (lf 199019792810091) (lf 1071946878650040356) (lf 199019792810091) (lf 199019792810091))) (node (node (lf 918828891648401540) (lf 3506553) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702697) (lf 9372080992216517935150) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 17249026170) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004367540) (lf 127557442535506) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14295670941) (lf 1144031961552699427) (lf 14295670941) (lf 14295670941)) (node (lf 11585104751533025091610) (lf 9372081009808703979598) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885013) (lf 9224443968341068857352) (lf 16711885013) (lf 16711885013)) (lf 14020102025499227422780)) (node (node (lf 34636696870927) (lf 7379409283991684235292) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105533) (lf 747686058359308302) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 882795691481792534) (lf 17114587295) (lf 17114587295)) (lf 3424537))) (node (node (node (lf 40134926082057) (lf 3277139) (lf 40134926082057) (lf 40134926082057)) (node (lf 12483674284) (lf 8043744273325080887326) (lf 12483674284) (lf 12483674284)) (node (lf 121509793800333) (lf 1056818) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 107763280150566) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325524299827) (lf 9371864823832450269238) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 630578717978099720) (lf 64327672045651) (lf 64327672045651)) (lf 17114521783)) (node (node (lf 1253401) (lf 7526983229984559317008) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 10805583894) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 90169349013516) (lf 138003542139035) (lf 138003542139035)) (lf 9445881521099197104318)) (node (node (lf 1319071) (lf 6862972507520915324956) (lf 1319071) (lf 1319071)) (node (lf 46734143692805) (lf 141297579147286) (lf 46734143692805) (lf 46734143692805)) (node (lf 1810649) (lf 945863679390810134) (lf 1810649) (lf 1810649)) (lf 3260709))) (node (node (node (lf 6198790635083801870468) (lf 3539297) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390243469) (lf 9150404808059149271080) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 1157552660737228868) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712428351662) (lf 945863679390810162) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 26939175837705) (lf 711654507528044572) (lf 26939175837705) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 8043708259921224646714) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804037) (lf 7748326140072920563720) (lf 14832804037) (lf 14832804037)) (lf 16712016057)) (node (node (lf 50031738740763) (lf 6198808653873847435288) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 10805641224) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 130851279847436) (lf 8389369941) (lf 8389369941)) (lf 3293443)) (node (node (lf 810742502202318980) (lf 9371783744745506291740) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007486189767) (lf 134151224066070) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040927463) (lf 6125057707475405668378) (lf 16040927463) (lf 16040927463)) (lf 3522861)))) (node (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 8043555122140730982430) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 11006148641) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404841) (lf 9002956948562189631514) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 3506545) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 8043618180232095678508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965201) (lf 15570313320) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 137452107808836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295441555) (lf 918828887084204067) (lf 14295441555) (lf 14295441555)) (node (lf 12416622745) (lf 9372062992111659581512) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 9002893888271801679880) (lf 5973401625) (lf 5973401625)) (lf 140204578857147)) (node (node (lf 10478164998020239958042) (lf 9371846792941266337816) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 499761) (lf 10805673996) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 115458251046926) (lf 6376054815) (lf 6376054815)) (lf 3375377))) (node (node (node (lf 13355786375) (lf 3490121) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160359) (lf 8043618172535514284062) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 17248337958) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980222125) (lf 8560181053094384680996) (lf 16980222125) (lf 16980222125))) (node (node (lf 43431850270731) (lf 3244411) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879686289) (lf 9371846808334429126708) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157846519874) (lf 1157559258746617938) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16712098007) (lf 130857453863016) (lf 16712098007) (lf 16712098007))) (node (node (lf 954862087519273106) (lf 1144052856904466556) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12819325083) (lf 9372026971011221946454) (lf 12819325083) (lf 12819325083)) (node (lf 16711884953) (lf 7748272099076415275020) (lf 16711884953) (lf 16711884953)) (lf 16980549821)) (node (node (lf 86441664369572614550798350) (lf 7895918118056491204636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 1157532865903755278) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 1071946878649925654) (lf 761945) (lf 761945)) (lf 3244315))) (node (node (node (lf 92918464454791) (lf 3424597) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 9298140884738121613342) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 141302814277682) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541343790) (lf 8781541983078813581350) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 113811198713999) (lf 711647908310794256) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622757) (lf 9371909859828724056118) (lf 12416622757) (lf 12416622757)) (node (lf 12544200349672429731908) (lf 8559919828922833928200) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1144050661036048566)) (node (node (lf 10330573028833030774792) (lf 7379454313390888255504) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107373) (lf 137449759055994) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 9224119711366920847372) (lf 138003407855771) (lf 138003407855771)) (lf 1056889)) (node (node (lf 303139) (lf 6863008536317934354460) (lf 303139) (lf 303139)) (node (lf 11953868503918561476612) (lf 17247387670) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1777873) (lf 945864778902454294) (lf 1777873) (lf 1777873)) (lf 3211559))) (node (node (node (lf 7379454317793767399558) (lf 3309923) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611185293) (lf 8855274917277769089064) (lf 11611185293) (lf 11611185293)) (node (lf 131406606491791) (lf 13288874054) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577380161131920359472) (lf 945864778902454322) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907429036952849055752) (lf 878304192388087836) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 104465954168998) (lf 8855419042361449857082) (lf 104465954168998) (lf 104465954168998)) (node (lf 48934106587207) (lf 90169080578056) (lf 48934106587207) (lf 48934106587207)) (lf 2056315)) (node (node (lf 10404369013426366930954) (lf 8043483061248158040088) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228243487) (lf 1157540562082611208) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 9529638926) (lf 8389369885) (lf 8389369885)) (lf 3416479)) (node (node (lf 98967590576260) (lf 8043708243428550230044) (lf 98967590576260) (lf 98967590576260)) (node (lf 118211393151111) (lf 747686059164614682) (lf 118211393151111) (lf 118211393151111)) (node (lf 1958119) (lf 7748371185964799000602) (lf 1958119) (lf 1958119)) (lf 3277107))))) (node (node (node (node (node (lf 1161964990027087876) (lf 3359031) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 1324087979945549858) (lf 9298140883638609985564) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 8486466157489704943750) (lf 10805788698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 7748380193164053757978) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 8855337967672552390696) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125265038) (lf 1157552660871446598) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464106941382832) (lf 15570108466) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 114908697043081) (lf 878300893987373086) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639465) (lf 9298239979323086733370) (lf 3825639465) (lf 3825639465)) (node (lf 12617996333166656798742) (lf 882780298319118344) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 68727731871803)) (node (node (lf 120409073885339) (lf 7895918115857467949080) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 1157559253780561928) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 90169483231246) (lf 16980353237) (lf 16980353237)) (lf 3178761))) (node (node (node (lf 1122437) (lf 3293509) (lf 1122437) (lf 1122437)) (node (lf 57727649128485) (lf 6863008537417445982238) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125705) (lf 1157552658589745188) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835670185) (lf 7748380198661611896868) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95117487743109) (lf 3342709) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703017) (lf 8043618181331607306286) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 17248927854) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 130855172161606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12147990681) (lf 1144021519950659638) (lf 12147990681) (lf 12147990681)) (node (lf 1531963) (lf 9298122896727891165262) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 130851011411976) (lf 5973286937) (lf 5973286937)) (lf 1144052860663316666)) (node (node (lf 12684861581) (lf 9372080980121890029592) (lf 12684861581) (lf 12684861581)) (node (lf 1564857) (lf 1044923633632083980) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 8560235084195285319694) (lf 17114587355) (lf 17114587355)) (lf 3211543))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 7896107270340352737310) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1495245659191222340) (lf 1157559255793827878) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 16913105068) (lf 130852890460196) (lf 16913105068) (lf 16913105068))) (node (node (lf 43432789794827) (lf 3391869) (lf 43432789794827) (lf 43432789794827)) (node (lf 32439284441139) (lf 8043618185729653817398) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929188018558074372242) (lf 1157562558757945448) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16711999671) (lf 137455329034356) (lf 16711999671) (lf 16711999671))) (node (node (lf 47830836387863) (lf 6198808649475800924176) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 9298276025712291807322) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195859) (lf 1125976880844029964) (lf 67626341195859) (lf 67626341195859)) (lf 14093889002892771967038)) (node (node (lf 8191210140627843104910) (lf 9371657643955939688476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 565315) (lf 17248141326) (lf 565315) (lf 565315)) (node (lf 663585) (lf 108856349179926) (lf 663585) (lf 663585)) (lf 3440925))) (node (node (node (lf 92918464454789) (lf 3318163) (lf 92918464454789) (lf 92918464454789)) (node (lf 1450157) (lf 7379472340983537303592) (lf 1450157) (lf 1450157)) (node (lf 52232104501263) (lf 891820489163980868) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507191861423) (lf 134151559610406) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 927828394321764486) (lf 954842291477438480) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1499191) (lf 9372062982216054931510) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 882780298318888968) (lf 121510330785989) (lf 121510330785989)) (lf 66528306077753)) (node (node (lf 17044376608779) (lf 8043618164838932889616) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091061) (lf 747686057956655112) (lf 16980091061) (lf 16980091061)) (node (lf 1126020867820241050) (lf 107761535320076) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105585)) (node (node (lf 29139809902597) (lf 7527109337371195686940) (lf 29139809902597) (lf 29139809902597)) (node (lf 954873085387358340) (lf 2105366) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9445732885817342951584) (lf 15570108438) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 9372080982320913285148) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 1157555956453589018) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 107762474844186) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 15944059559941) (lf 3285391) (lf 15944059559941) (lf 15944059559941)) (node (lf 11745419407) (lf 9150512894450206359592) (lf 11745419407) (lf 11745419407)) (node (lf 7583965263) (lf 1157562556476244038) (lf 7583965263) (lf 7583965263)) (node (lf 2056435) (lf 1071984262045827122) (lf 2056435) (lf 2056435))) (node (node (lf 7674638256168252850312) (lf 774711499381112872) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 9372080998813587701818) (lf 8120639529) (lf 8120639529)) (node (lf 14967038163) (lf 1044909887320375304) (lf 14967038163) (lf 14967038163)) (lf 13946306041455445753914)) (node (node (lf 981871590655615122) (lf 7895963151853741735960) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819226783) (lf 725164211797442572) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 9529868302) (lf 16980353181) (lf 16980353181)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 8043600158137004769310) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 141298384650278) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129196200) (lf 882795691481907236) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703081) (lf 8855364992568851546158) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 17248977012) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 8781695123058330501190) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295670937) (lf 1144024264971190339) (lf 14295670937) (lf 14295670937)) (node (lf 34638576115739) (lf 9150666037728258162766) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 9002956938666584981512) (lf 16711885015) (lf 16711885015)) (lf 68727732084829)) (node (node (lf 17044242358287) (lf 6641539521041959993372) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 141296773808142) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 738675003700232214) (lf 14967038111) (lf 14967038111)) (lf 3326231))) (node (node (node (lf 22541666230281) (lf 3162451) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034123400) (lf 7896134291938117009438) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724033677) (lf 141300532297778) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929839) (lf 882796790993535014) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9961593097067841052682) (lf 3506557) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1482805) (lf 8855337975369133785142) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 630578716099051528) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309215415) (lf 9003083092232709718120) (lf 16309215415) (lf 16309215415))) (node (node (lf 1252047977422454807) (lf 6346391609265000529936) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074925) (lf 9372081028500401651824) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955625000986) (lf 738667308058443788) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 140204578824383)) (node (node (lf 270365) (lf 6862963500321660567580) (lf 270365) (lf 270365)) (node (lf 1630403) (lf 1157555955648282638) (lf 1630403) (lf 1630403)) (node (lf 1827025) (lf 134148203626518) (lf 1827025) (lf 1827025)) (lf 3490079))) (node (node (node (lf 110511187435657) (lf 3473761) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992653) (lf 7379517376979811090472) (lf 12684992653) (lf 12684992653)) (node (lf 12322920488879407095822) (lf 13154394180) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1144046262788341934) (lf 9003056034351061729318) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1187857) (lf 1080943082922860560) (lf 1187857) (lf 1187857)) (node (lf 34638307680279) (lf 9150485882748046737466) (lf 34638307680279) (lf 34638307680279)) (node (lf 16443416787) (lf 1098953083653898248) (lf 16443416787) (lf 16443416787)) (lf 16712114409)) (node (node (lf 50031738724379) (lf 9372062961325334003728) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 891801246032773128) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 9002902897670079692812) (lf 8389369947) (lf 8389369947)) (lf 3219847)) (node (node (lf 10773132750418740527108) (lf 8855274910680699322396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468220762355195970) (lf 141302814277654) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1892547) (lf 1044950569250865174) (lf 1892547) (lf 1892547)) (lf 3522857)))) (node (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 1035927981128999046) (lf 8043537107742221467678) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527527676485877768) (lf 90170758414372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621357445551554600) (lf 130852219371546) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 42333143965709) (lf 3441009) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452239) (lf 9372026945722454507560) (lf 16040452239) (lf 16040452239)) (node (lf 5436448785) (lf 17248698450) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 127556503011396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 981891932425502760) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 9371909869724328706120) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 7748515291257270468616) (lf 5973401685) (lf 5973401685)) (lf 140204713140411)) (node (node (lf 1286173) (lf 9371765728147973521432) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 88520081686540) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 108861181181966) (lf 6376087583) (lf 6376087583)) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824393) (lf 7600896314765679738910) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906121) (lf 11140382753) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980517069) (lf 1125990074983792676) (lf 16980517069) (lf 16980517069))) (node (node (lf 918828892453732493) (lf 3539321) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702673) (lf 9371765743541136310324) (lf 11879702673) (lf 11879702673)) (node (lf 12470404365078758056002) (lf 1044950573076250706) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1135041812513849524) (lf 130855977467986) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14295670917) (lf 1135026965952036954) (lf 14295670917) (lf 14295670917)) (node (lf 12685107355) (lf 9372026969911710318676) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 6051171644292049518604) (lf 14564368537) (lf 14564368537)) (lf 14020102025498824769596)) (node (node (lf 52228882915343) (lf 7526983236581629083676) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 1157516373229092878) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 891802890870751254) (lf 778333) (lf 778333)) (lf 3473689))) (node (node (node (lf 9740205152083120300036) (lf 3293523) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1425580) (lf 9150548917749667250206) (lf 1425580) (lf 1425580)) (node (lf 13758931085) (lf 115459526115378) (lf 13758931085) (lf 13758931085)) (node (lf 61030076637231) (lf 9002893904764476096550) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 96216999387271) (lf 3441023) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412517) (lf 7896134305132256542774) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 7231754255613330292744) (lf 64327135158341) (lf 64327135158341)) (lf 15503909047)) (node (node (lf 10330428900450345598984) (lf 7895918111459421437968) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107757) (lf 141302814277665) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 7231871351402665394188) (lf 138003676356819) (lf 138003676356819)) (lf 2105473)) (node (node (lf 1319069) (lf 8043564128240474112028) (lf 1319069) (lf 1319069)) (node (lf 97926090784102505085681668) (lf 90170758299670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810641) (lf 1044942872669356054) (lf 1810641) (lf 1810641)) (lf 3309861))) (node (node (node (lf 7379382255801213173892) (lf 3162467) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686309) (lf 9371765736944066543656) (lf 11879686309) (lf 11879686309)) (node (lf 131406606491847) (lf 1157559257807093828) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 1044942872669356082) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398537) (lf 878288799225069596) (lf 44533509398537) (lf 44533509398537)) (node (lf 11437260579666835849238) (lf 9298086856935755857978) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16443416773) (lf 6125057697579801018376) (lf 16443416773) (lf 16443416773)) (lf 16711884985)) (node (node (lf 50031738707979) (lf 6715317487938654404632) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309039) (lf 9127862280) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 134149814779916) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 98967590600869) (lf 8043681221830785957916) (lf 98967590600869) (lf 98967590600869)) (node (lf 113812943986823) (lf 141303619682326) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908967) (lf 738675004639838234) (lf 1908967) (lf 1908967)) (lf 3359023)))) (node (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 6862972508620426952734) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 11007172644) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 9003083049351756234778) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 80999653353768227677749252) (lf 3539313) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719405) (lf 9372026947921477763116) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 17248878696) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768852) (lf 8560235113882099269700) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 12147990675) (lf 981891932693938220) (lf 12147990675) (lf 12147990675)) (node (lf 16711622837) (lf 9372081006510169096264) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 108860778528776) (lf 5973385289) (lf 5973385289)) (lf 140204578660539)) (node (node (lf 10478164998020239958028) (lf 7896134288639582126104) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 466993) (lf 9396297740) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 127552879132686) (lf 6375989279) (lf 6375989279)) (lf 3440913))) (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 8855274911780210950174) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 945847192018108454) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16913400012) (lf 8781541981979301953572) (lf 16913400012) (lf 16913400012))) (node (node (lf 25840603766799) (lf 3277179) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686381) (lf 9150666023434607001652) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 1126015366369067090) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712097975) (lf 134155988795496) (lf 16712097975) (lf 16712097975))) (node (node (lf 954862087250788484) (lf 5829855753602429288464) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16845889723) (lf 9372062999808240975958) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 76969169567756) (lf 1794139) (lf 1794139)) (lf 9445872513900345000124)) (node (node (lf 86441664369572614550765582) (lf 8043492070646436053020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 891801246435426318) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 1098968476816801814) (lf 761937) (lf 761937)) (lf 3277083))) (node (node (node (lf 110510650499207) (lf 3359063) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538124849165) (lf 9371927861033094037534) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028331806791) (lf 141303216980018) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192058063) (lf 9002902911963730853926) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 96217938911367) (lf 756683906732064784) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443187381) (lf 9371927874227233570870) (lf 16443187381) (lf 16443187381)) (node (lf 12544308438262711230546) (lf 639585915353808904) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1117025763931635894)) (node (node (lf 12416393353) (lf 7895963147455695224848) (lf 12416393353) (lf 12416393353)) (node (lf 12685107357) (lf 725156514947497992) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051474) (lf 891789696731332620) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 1056881)) (node (node (lf 319523) (lf 7896026204447548293148) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 141300532297750) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105561) (lf 1044943972181000214) (lf 2105561) (lf 2105561)) (lf 3227943))) (node (node (node (lf 7379454317793767399556) (lf 3342691) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1433647) (lf 9150422822457658785832) (lf 1433647) (lf 1433647)) (node (lf 1071978771065200838) (lf 13288611910) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16175194345) (lf 1044943972181000242) (lf 16175194345) (lf 16175194345))) (node (node (lf 79724190736521) (lf 918820090991108124) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 9150566947541339553850) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 7231871349203642138632) (lf 48934106587159) (lf 48934106587159)) (lf 69827377979483)) (node (node (lf 10404369013426501148682) (lf 6198817661073102192664) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341871) (lf 1044923633363648520) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 1098956382188781582) (lf 14832853205) (lf 14832853205)) (lf 3449251)) (node (node (lf 1368103) (lf 8043735265026314502172) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 1157516374034399258) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 8560027925209495666714) (lf 16040911047) (lf 16040911047)) (lf 3309875))))))
set_option maxRecDepth 524288 in
private def p34722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fe645888ca8f771e143dd4ff59fea1d843b38ae50eca2b9c3058ad30c1a29dc3b18ae90eae0eec320863f1f262adc34c83531ff20f4c1ef8adb0a4215d439b88cb0efe21742704ff98ec21d94573876715ca182c569860d14ee18242f185df0bb213e421f806b00e6050c09f80af15953fd67fa8ff89ff71d943b183bf077617cc359860703e209227fcc7610eca2b9c3b38ae50c162b4c3068a770bc618242ef843f00e6265c0388965008e1d843b28ae70a520c440e986950eae3fde0ae87b90f0622d43744ff58ece1d8c31f876115ca1d94573860b15a60f7c7f7c6890d613fb617186b295ab17ac41088b910ed28c65188ad5191a1d8449385e30bbe00540138035170e31dc21d841115a52b5608a8fec959717641e083b5159528c63b085d907820ed456a8a3113c62b2e08981aa94631d842e883c1075a3fbc5658113182205a40e28a309fdf044c7f44ad58ec2249c00a8fef175a1d842ec83b5078206ac4f185e3077e009c01a811112ca025c22d8ad49fdf05943b0876315d22d643ab8fef13c615f41ac8ff1833a1f2c3c188cf0e6d3fbe3b081a1175a3fbc7f981251fe2265a7f9c761124e00527f8cbad0ec2178c1e083bf0776009c0198b8702223fac4b2804f14ee091c1478fbe9fdf00f40208fea9fdb2fdc65e87610bbe174464685150a0a2b727f5cbd30ec2178c1e083bf170e043c07889649fd30ed41d68eff06893f9e25e8855800e215444787729fcb17f43364fe38bfe101a7f0c0570fb61e1e45c87869e8f3c8410447e58fca3d1c1f74fdf85e23c527eec11700293f6e3b085b10bcd3f6631186fa9faf0aec0f8824693a73f5c1a6834913a53f5e4e7835713e50dde28d875d060a0ddc1d186eb1fab3ebc40b4407879e101a7e2c4a71f893eb67d6819e9fa7128400a8fb7079a10ea7e8c3ad0ba2071a7e7c121002906160c280149f4f17247d384e09f9b0f4428a4fcb83ae0d7c1c183c29f8b0f7c21d4fb9879a16947e28fb89f9317442e983c29f8f0f7c2c2845a9f8b15fc2c083e8902b20541d14fb989423ee42f34fc3898a131c34985649f83044c0c64fbf848e09442fd82189f7b0f341f34fbb83e2094279cc6dd1e721b6c2f88691002a0fec28a4fb9883a12027dbc3cf07ee00527dac11302711b7636e85ed0dc13ece3c288749f63082c17e4faf8efe22ba7d6c5c90f8a23244354fa98ad63ea27d5c8c90fe13ea62c88fa88b1b075c2c680af03553ea628b84b50b9213747d3c86b1f4b232442d48718f0621c42e44fa38b9a1202421c8731085234e46a88d28f4f22ec3d34805919220127d0c24f008610f27c2c0431f093e7e0bf88530f7b22a43de46278c4e1bea5c9cb9317220f0a7cec38304b53e6e1ef84f89f3307647bf85df07853e5e34785f29f2b1a2c2f94f9383e23e461b182e49f1f17ec2f941c383aa070a7c6c533094e3e2e1ef843e9f13010c00a4f8785ba08c40fd4f65879a3d927c2c60704313e0e29b8f7e9f03076429d81629eff07640b14f398bde1814301804500291f7679c87dc9efb09b412c4f7b9ee620ba7bcc5ff0be53dae1ac8f6a9eef17f42f94f758fbe3dce45487989ee31d242fe86e29edf045400a4f6d8dde1b7a1ffc3cf07fd1d1e3ac87469ed71d6c2be83a3033e20547b4c8c90f893d9e1d18899113620627b2c4ed09913d8e46488949ec3214c45ec8a911793d7e13980b09ebb0f3420f83fe9eb709ac058484791aa211a7accf2104093d5e43c85ea94ff180c36f4a7d8fc21eae44787aa94f31d9c3b28a7f14f2182c53e4f178d223c5a7aac86710651dc63b880069ea700e40734f519e0a1f6a7a7cef50f793d3600387758eee1dd23bdc77b0fc93d2e3f28f4987e23d1e3bd88348edf1dbc1e4882d07e13d161e58f3c8f2f22ec3cb4f1583be3c541044f439066219c3f14f418bea18a279fc02b00293c4e789882c95c31d9c3b2860f0c222b8279ec3f1097a3cee4168f399176214277fc7630ec23bfc34787229e6f0f7479ac8210ed61da63b480069e6709ac0fe4f31804607ba3ecc77b0fb112ee1e584ba9e5f3bac4274f258ece1d8c7924ee7800e3b9c0f74eff8bb2174477f856095b319643298ad89e37077c78d485790ce215a43dc87b0bd53cb62f584bb10f721ec795c88f10a93ca612986409e4f00cc0fe4f2584da1902791c41f0c513c862f587dd117621e278fc3cb097a0b3478ec85710ce1ffa78dc28304113bde2f58ef705993c6601880149e2f1d943b083bb075a0bf436d4eff8d263bfa78ac7dd1e271dbc3fd82cc9e2321ec1e385ea9e1f1d9c3b285e30bbe17e421d86309e1b00cc00a4f0b9db61fea164c2c90ff61dbc3ee82069e1321ec2f54efd822a3bf2783c7f91e0b22e43e84f039e023bdc2f54f0185ae0b2a77fceff1df51e4645c87909dff1d9c3b185e30bb20f041dd83b5022a3be4320826d04e60b940d5845b1dfb00d427681409df71d9c3b1863e9df31d943b184ef0d613bde43d87fd911e1ff277ac8a90ee13bce02f810e9de303fc01c80e89ddf308c10f8c9e9ddb010400a4eeb91722082774c7650ec2144436c4ee78fa222e43b44ee580720052771c5eb07e23b8643c8edf917620b276ec5150db13b6e45d87dc9db31d9c3b082910cdd2afe3b387650c22183c55f4ed783be082276ac1e1059112de1e584b69da70efc1dd820b0491) (ReplayFast.packedGroup 6 0x2fdc2828b3e82331d943b0893b02320494094812715861a7400a8fa9991a31dc2f185df1f52018c21d4fa98ece1d943b08b1d0822103c5c38cc500c218c242dc7650ec2073c0e88a0d134a04a40938b590f9b1a7456140e19df613343b287610bc60f041df83cd006a115c1f3902b01c207440e989a512de01bc08840e18eca1d848158035079a13341f385df0776038428b8523167e26940718f7f09bb018c00a418791aa1f32071c5df0ba2045428a40e18eca1d848158767169a3bec01a83d3079a15d43ab85e30ba2061c42d80e10b92123c24e8b3312de11fc24080dd0bfa19ba070cefb079a0f4c01a902b030e13341f384dd0eca1d843b385e30bbe174408980e116923ea4531859f166611fc240801501c600e433785f508793ea608985df0776060c00a813b00c63dfa070c7650ec2178c2e885930b2e2ccc531848101c2005226ec5750eca1d843ab85d90ba23ea45a485610aca12cc37e84dd0e6a3fe442e4fa98eca1d842e883c1075a165c0e28a6290b715d43b287610eae177c2ec85d110d61df442d88c709ba1cd425986fd0abe2d2425a8515167d061e3b287610aea1d5c2ef85d1076a0d641a68357141a2c34550858d030e06040c28b4914c6165c06c85c91f5221ac59f877d10b61374259851481b31d843b28767169a178c2e8848f093a2ccc4b780d9090140ae1e985750eae1a5c29084e110b621743be877f115a232c39b839b0dd12ade1e68ab6962f32343b085df0ba2045465e851517ee141458b502982ba3fac0cf502786663bda3b9c773000d409601380148593077c164500d879a403280acae7082a40527f6c5df0bc610ec3b387650ec618c4314900f0bda3fb27b1c1371ec5408e0958014a043184454b501f8c1a2a22094c7650ec604a409386b8933b178c2ef843f0ece1d943b089a3134a405c4ce501d80a62e0280dc7650ec61acc09a86b0a0330efc1dd83b5075a00ec7cc50178c162b9c63a90158822321a809c7670eca177c2f1843b0c621d8458e89a51532015457350118ece1d943188761169a268c54b8b1b0c2201545c041218eca1d8c090811f0d71403e3b387650bc6177c1df83bb048e10ec2fd8628a01b13dc55b500b868a096a804c7670eca17ec11f862aa00f0bc41405005851e08523d2c7850f49400e0278b80a0030c444cb4ee19dc217aa7b1c12300291fc67b187f09fff14a40ae4fa18bc6177c1df83bb00ca3e82793c2e31e4d3ff62f183c1077e01c40884ffb8ece1d942fd82350c5521de43b85ea9fe7044c00a4feb8f8a23243d94f0f8f022262573cb7116da103c5c04ae5913620ea56fc3bf077609241278add80523b9256dc7670eca07c43184ad38ece1d943b186b10bda18a255bc03507d129de08e801493c703f44cbc79f0efe1ed40ae49239dd620aa2e3c03d00290a063b0876515ce1d9c3b185df0bb218fc14085c70a4214942948adb15a6265c1ef84f9025e1a2435945c785021d8c7f987610eca2b9c57487570bb217442e386970d322b6c55b812f026a265c4f181d10afa0d64491877d0f8a231c0ce873502ca158456f89658a9a325a491c7610eca2b9c1888757115a1baa2e3cff30ec21d94573876715ca1d8c57487570bc60f041df85c713c6073c2be835909be1cdc1cf830f0622231c4678a77132e1df43c188950f9619f40cf8499093a021c569896500e604422e3c7670ec618fc3208ff30ec21d945738ae50eae171c37688ad115e22d43be877f0f06231c44b87b91246265c0e8815d008e24944b289278562127433e49238ec61d8457487570252049c56d8ab70aea1fae1a987368b8f0c441858997024e2ada26fc3590afa1bb439b88ad0983232446342818ec21d94573828114ee0c3c25987670ec618fc3208ff315d21d5c26f8adb12463fac26086ed0d322adc2e387eb124a2594027812f132d24962f183c1077e24923f5c7670eca2e042768f0f0c55171e3b0876715ca0abc3b28ae7061e3fcc3ab8047045a1fa43f5877f0f02225c3db867d0b8e126424e815d15a62594037899689831d5c3b1876115d21d945738ff309660a0453b830f09be248c56d876715ca0abc31f89270bc6177c2e0851b0a4a19f456e8ad3112e13041ef877f0be61fa41fc822d008e10ea7f5c7610ece2b94157876515ce0c3c3b1863f0c823fcc3ab85e307820efc45788b30efe1e0444b87eb0cfa08b424e804712ca2496056811089bf1a5c29085750dda137c7d288ac92470a043b387630c7e1104320825d1fe61d84491876515ce2ba44928adb1ff613bc2768cc518ea1a640118feb07b93fee3b287670bee18aa7f5c8290fb207ba140c28119931a3477c4aa58fae28c6433882685031d847f587670ec619041dd8ffd0ec21d945738ad30a4a1d9c57284990ec618fc3208ff315d21d5c1df83ad0d320d4c1858cc50dda18a42fd85f5115a22bc6238cc90efa1dfc46388970e6e19f42be82810562278c5528965015e0a7406b8a309fd71d9c3b1863f0c821d843b28ae715d2249c1dd8ffb1f262adc34c87670ec619041df83bb1e4a09cc5188bad00ca3fac01f82469ffb3e4c55b4ffb8eca1d8c2f185df0d1a1ac42f983df0c3e3fec21c4ff38ec21d9c572876515ce183453b8609077e0eec7f98ff59e4a09427f9c7610eca2b9c3b38ae50c1a29dc7fa860b15a6019403581151fe5)) (q (ReplayFast.packedGroup 6 0x25ae016801492d3205c1d1493b87760ed4172411984e60462498c7670ec217fc337492f9faa0e8a492c26b04ad22be3b387651e81225e3b38761077e0eb4106866d05390ff600780090ece1d843b285d107820efc1dd83ad0082010c0e4824f14c217e41fe8629167a3edc0a38b3101822eba413c00f00121d9c3b085d107820eb47db804116622d840e480c114c120360e889e2900f1ed4458879e826b2cdc09a8ac087fb1d9c3b085e307820efc1fe803d07f62cc40878b1b12da01440608b608fd724e400a47a18ec61d843b38b4f0eca2d3434b8699166e04bc5604785916e0bdc3c2880c8eff2354403477786223fda3b5c15d026f22d406cc8730f7102be3b387650bc6177c3b5843b015e18c408c826d201d02be2ef85e30ed610ec06c80af0ece1d943b085d907820efc070893116362c7458a84f9022a1ddc5ab8cc50d322af409a812f026e27e44ce83110efe2a24157812112d2044408780871ed6005406a80d714960df4555477f8ed603842ef85e308761d843b28b1d01b21ddc6628699157a1d9c3b181250c811dde2ec876b01b2177c3b080af0bc610ec0708b1509f204543b28b1d12621d9c3b183bf0776216c128824f00661ddc31f8641124a049413e8969157a1a645d680f10efe2f4a3bbc7650ec22c7442d87670ec61e845c3476b8ece1d943b085e30bbe0f041df83bb079a00d43b5843d07ca0f9c22b81110eee2d3458e896f10422a641278827112e1fac5b848978eca1d8402889a5023a406400a482787760efc3b287610ece2d342f185df087a2c741e0811112de208454c824f17022ea40788051179a269401f8a769043183c80e477781b21dac2f185df087a00d41e683e7077e0f041f2845702220eec3bb8251193e20843b387630ec232bc3d0c6990f422af2410c7670ec2182c4b687eb0ece1d846468b710d320144560812f13451fae2098b788eef178c2ef843d10b6327a3b5c7670eca0efc1dd876b0c5218c42fd8f25048d1dae05787650ec2177c3bb876b16711dfe01f80148eef182405787670ec21d5c2f185df07820efc1dd8efb08ae3f140888b3712d61274158867d112e1dfc45787eb10420c443bb48218eae1baa3f5c7610bbe0eec29487779efe26823b5cfc51df50f5e08a84c6853f1a643f540d98eca1d8c06c84f71fdd03663b287610bc6177c21d8fed01c2036458e40e1a02a2b9c634841318e903667f680af077e0eec7fa87610bbe178c21d8b1509de24bc7f68efb08821a543ab885b151231d45c08cb9061e00741eb88210ed6213c25c851b09be27e4344901a815f1d943b184cd01c2036434b80af053e3fbc2ef85e308761d9c3b083bf07762e1c63b8c8d08222c6c58b8777104e2a248078250904f1d9c3b2821b0c1a18c466247778ec224c4786429f815e036434b80e11df613343b085e30bbe009c14f84390eee331463b8c8d081e24c458b80148f4307c4320478398c2311c1dd83ad0f422fda3bbc7650ec63fba14fc7650ec63fbc14f43778f0607443dc815c853f110463b8c8d0bee402462381df078e2d6430487670eca18a431584090436090c615802307b22084413876b0eee1f6c41587d7040e08141f781ed03d60a7c1a98376815f036434b80e1099a1d9c3b280af127617dc31480650c5524ee01d85e30bbe0eec1d684391276216c5f78c430f42317249dc03b001e00241df83bb075a0184124813f05c62fdc6238c610f430bf480340af8232178c1df83c1015e043c07085df01b213341dd8f7f0f41216e3b3876110b6182c810485b8ece1d8480f8b1a8f43177c2f1843b001e00243b38765027e1e843188adb201d1e862ef85e308761d844ce81252022405c4b48121151104961df83bb1f7504863069002815f003c00480d901c23bec26687670eca1d842f185df07820efc1dd83b5075a00e401f843b1f3204ec09f80af022204647eb90110c62405c4b48a890c1a2e04027899c815f02bc08cc7670ec6190206cc0e11df615d426687670eca1d845a6885b0232269429181210012003c09d813f01b21e8404380af01560684550896f055604943b287610eae178c2e883c11fa212045318b330b3e03043e6c5c901f21e04437418786e617240de818710d104963b38763077600e401f90131fae1902090c7610eca1d9c5a68efb0bc6174409287a10242123c24e8b3312de03fc24047a18bc6176422d469d8b9204ae3da88b110d904963b08765134a1d9c5a684cd0ec6178c2ef83c1077e10ec8098b1d09320484088896f00a22b9c5698641201e2e1c56d87cc82431d943b0893b010e00b40958015023e0484561869d024904ae3b08765134a148c42d8575099a1d5c2ec85d1141a04ec1ac8113022a038c7d68561167e16445a441198eca1d8449d81190d3a2b0c08d812b197a00523c0c7810f4132f61df83bb076a0eb47cc87610eca3ea453185e30ba200e465e848116653ea62ef85d107820eec1d68f7f0072072265ec7610eca1d9c5a6805b0072018c030896f163a2a6431880c10c1e2f3208cc7650ec2038408c8a0d06b2216c49d8575099a1d8c3ab85d90ba20ed41d68737119e1e0c3e5819d02ca32f408d812b002a3ea4358868b0d1a0d142b18b0d02de2d2265ec7650ec61d842f185df0d7231dc64681250282009c21d8b8708222c72092cc8d0eca1d8408a80e3197a) (ReplayFast.packedGroup 6 0xabc0238061104e1d8c3b0876516a20f042f183bf00d20434038806f010e2a6c4d3830f03a214a45058a0d1676298455180a9141e22cc0ae83510f722b14439893b0fda078c1164a618ec61d9c12e8644941b1d843b18827127a177c2ec8f6f09f1282e3b187610eca2d442948087104e24f42ef85d9015a02ac00a8aa3141e0d544598b3b022a13e2459c5771349170602387630ec21d945a880af0782178c1df85c10b7e127424a897116420434038806f015a02ac0438a9b134e2a8c507830f06aa2692107c5e30bbe225c21c802b041d0abe05787630ec20abc1588a9b00e225c2457c5e30ba20efc1d688b2912f1d8c3b08061127a1d9c3b28027041e18c411f848f891e00523b5c93d0029123e3b2876107760eb407182fd0db9083e3b187610ba20eb41e081c914ca018449e8bcd17de06bc7f98c0c80c31d8c3b0876516a202bc3ab83c10bc617441d6820f163e12643058525091e011c01e81c914ca22bc5e6876b134e016c030897115360ac4060830f166a121c32488970cf51dae0e687630ec21d945a88525015e182c3ab83110ed61baa457c7630ec217441d6848f007600f4057876516a2083c58f860b09321d9c3ab85e3077e282c318897100c20ac44d388af0cf61924459c487053a0fda457c7630ec21d945a883110a4a02bc3058757112f226444d88b30dd5123e05787630ec21d945a8820f163e182c1e085e30bbe17441df83bb075a043c4b8848f0086058c0e489a714ca01445b08b81017e22bc14e8ab4891f02bc3b187610eca2d441078b1f0c16327c3b087630bc60efc1e0810f12e2083c3b387650ba20eb431888af090e0fdc106829c87ef1d8c3b08b35015e2ad432a848e841f178c2e8820f07ee1202247c7630ec22cd43b38ab50ce6030c5e7420f8ec61d8459a848f041e28344b887670782177c2e883bb075a058c0e489a714ca03045b08bcf009e19cc54d8fa10c3e225a247c20f015e123c3b08763141a25c415881d30eca2d443ab83c10ba20eb4023806503922a6c532860d018219ec07d889d0f4721cc3d14a0d8782178c1df8ef2841f003c00487630ec202bc3b285df0ba20efc1d686490caa2ad414e820f00763ce2505c7670eca0f042f183bf021e017c02e863094130ac424e80f893eb1d943b085f70db1271e4b881211535268e1878311153601cc4d3496d99722fbc49cc5051681231e1a28258904f1d943b18fef0ec61d8449e84ef0d1217cc410c6030fd71d943b085df0ba214543e5c9650db9046e08d90228f8b1a243d0c5f70be51df630f85f28e4302bc3b187610bc6177c1df83bb04a210f454d8821163d1a6614780ec8d2f0f3c015842107c90ff60898f0c826f0744188852902b204dc376419d90e61f2a09ac6890be504c62fc843e8233046450489f502ea271a08cc119148a05ac581412d8ec61d8439341299ece19f2092c0af0eca1d84586860d150504660b7816914bd02be3b087650ece2d340928a0b025a046409489a303a202bc02387570a521dda08cc0af025a04641e087610ece178c2e883bf075a04c401c803d021a2f4c0e4896d14c203042408b30826304643b08767024a282c057802715961faa057c12d023202bc09a8bac815f1d843b38125141604640988129159624e405780150ec21d9c4d185e3077e0f0408c811112da0ff454b9011009e209a057c7670ec21d8c0578b4e82631d943b1813102661ae209acefb0ec21d9c2f183bf07820464088896d025a17645c380f117a604d401a845a826b1d843b38119025a04945058acb1272005401f8782825b1d843b3812514161d8c5a78765169a1a5c34c8134824b3bec3b087650ece2d341df83ad076a0eec3908f9913460c4429485e307820464088896d0ec62d3c1ac857d024a1a5c59b812d1f8e2c6c028819c824b1df42f181190bb2116c01a87610eca1d9c5a683bf075a0ed41dd87211f32268c1888529078204444b681970ec62d3c3ab8b8709be2eb4028804f0c12025458d8a97153e3f1c09281428efb1d843b28767169a0efc1d683b507761c847cc89a3062214a43b18b4f06b215f43ab86950e6e231c3be8a0c8e431d8c3b08767169e0d642be8765169a011c0968721134614a4531419d839e0672390c12d0ec61d843b387c4825b1d9c3b085d90ba20f041d68165038a29840b4816b16122d142b285610e4204b44d187a11df232ba531c1cf062206760ae8feb0339292e01a801492cb0eec1d6860505f91f165a783590afa073c3ab87a11fe104b63b08767075a174409683c1038a298449c8147028a2cf414086d70d9e17ca096c7630ec21d9c5a783590afa073c3b28b4d0eae04b43be87c5118e3bec39b87350d2e2cdc0ce81650dfa04643b387610bc617642e8845b0aca13b44b28b4493f30d642be84dd839e067a096c7610ece073c3b28b4d0f6604b44d1852906220562096c7610ece04b456088ad12721d945a683bf07760ed41d68f990236009c0978b370a4213741878a9700c2005226ec7a10ec21d943b38b4d0eae1ba2096c7b30ec21d9c3b28b4d13f2268c52585210a4a2cdc58d811d0ece1d8449c83bf07760ed41d68f99025a1372525c7610eca1d9c5a6830b0ec62d3c34c8757141b22b437449f98616073c294815893c700b413581f8934b074481449a18746056c40b899d91621ed24b7c02d1fe5))) (q (q (ReplayFast.packedGroup 6 0x38e347872480df00d43b18761127a038c0378014825f1f94103406f8ec21d8c1e083bb00c2177c01c8163134e00fc03781bb0c121d945a885d1075a0bf4574812f02922d0428a85f71e2d04be294831103a21d5c0ac87b910e622d437540e380de06ec3b087670eca0eec1da83ad0226038c2fb89f50dba18ac3478fb1201501be03080bb0ec61d843b28b51015e178c2ef806f025e2cec290820f0c16183458f8a9b087a01c40398047055e25c44d381d3093a400407d420f80de1d8c3b0893d190e00d4187820f00290c3e03087630ec20f042f185df077e0eec01c803f170210f41278163163e2a6c02a89a6825f01bc0978c870ec61d842ef85d109da32e45f785151271083e08a80e312d904be037806101761d8c3b0876516a202bc2f185df0c16183458f8a9b087a0f7c0388047055e01cc5908971134e1254091c1d3062214a44cb80fa80df02bc3b187610eca2d440378b1f0c160184020893d025e0ff405787630ec21d945a88b1f0c163fa46068c5d0ec61d8458783331dfe331a056c28f04b501be3b187610eca2d44057842100de02b43068a9b00c201043b18761127a0ff41dd83bf049e018402083eb0ec61d841e085df0ba20eb40e2816314ca269c0e6872102430fcc34c40ad80c20104210806f0ec61d840568a9b00c201041dd8b570ec61d8449e83c10bbe17441d683fd038a2fbc3b587630ec22994030804107d60eec1d681450e422ba41f98fb101d902b603780370ec61d843b28b51127a02bc1e085e3077e086c0fd81f9041e269c0908971022202b478c812307d1083e3b18761127a046a037c7630ec21d945a880af077e0eec1288a9b0c1a04ba030c7630ec21d945a880af077e0eec1078f2500c201bc0dd8bcd0c16183458f8a9b084209420ddc7670eca04de2fc8f2280df083c03781278c060c3a037c061177a209c5e987630ec2177c2ec83f71795018610783c10bbe0eec030806f0852058c107806100de107c79288270bbe17641dd83b5026e13e41728126826f1d843b185e3077e0f04107806100de10a408789710ba20eb40e48a6501822cd41f9867a824f1d843b18ac5134e083c030806f0852178c1df83c1021e25c430488270eca2d443ab85d1075a2cec34d8b87026e03c45d681c9005a299409f81af02263042037c0611e4a083c3b187610eca2d4405783c10ba20efc1dd83ad00de183454d825100e225c40e48a65017e030455a8b351da60fcc36e406f80c21d8c3b083c10bbe0eec09389a700de058a093c7630ec21d945a88529024d04be4138cc5184e1d8c3b083bb076a0b9462e82d7158901be030820f0ec61d841e085d1075a009c037897103922fbc53281af0182303459a81131f6d049e09780470b82049a097cf250ec61d843b28b51015e0f042f183bf0776043c12889c6824f1d8c3b0876516a20c445ab80af0eae2e040ae82af0f7221cc44e867c80c3083c1f587630ec21d945a880af163e126430585250fde105c41d889b0f6e217c5ab8061134e0c440ae40618ec21d8c0308ac5015e1d945a88b1f0c161fbc42f8b570932149410783eb082e20e4458886d0eae0f042e883ad025e049c0e48bef1676283c53281bb0aee1722030c7ef015e1d8c3b0876516a22c7c305885f1702009c5ab8827198a1264292820f07d6105c41d889b0f6e018449e830b0d36057459d8a77134d217e3b28767041e17e431447ef8ec61d8458f83c10bc6177c1df83bb008e043c4b880510ed7058c4d347218ec61d843b28b510a520c445a081470b3a05643d8850791aa217c283467b8d2227d2247cb6d104e2e1c3b187610bbe17645be83f789f2135c59d430f8d223ba2107c67b0ece1d843b185e3077e0f04107810f12e20c3c3908765091e17ec31585d1090e0fdc105876b01c61b723b5c7610ec61fbc030876a8cf71d843b185e3077e0f04107810f12e20c3c390848f0bf63b62247c7610ec6178c1df83c1041e043c4b887210ece1d941dd88af048e19ea187c7ef0ec21d8c2f1820f00c224f42ef830f087a3fec247430f861e1d843b185e3077e0f04107810f12e21d945a880af163e182c44b8bcd170203c45d448978ec21d8c2f183bf0782083c08789710ece1d947fd8f41115d1fbe3b087630bc60efc1e0820f021e25c401a80330bbe178c21d87670eca1c848078630861f01843b18761127a0f042e883ad0fde0c3c53247ef8ec61d842f183bf0782083c08789710ba2120459a80c1178d0c3e4b781c6841f1d8c3b0876516a202bc023820f0c16183458f8a9b055e01cc03889a712e20c44294849d101a1d843b180af0eca2d44107860b163e183454d807112e201cc1578047061e08cc4578649015e12743b187610eca2d444d38529062207443ab815d0f7221cc44e8678861f021c05787610ec61d945a8820f0c162c7c3068a9b00e225c4039806b0bc6177c304843900c2209c187893b027e2b2c0a1430f8ec61d8449e83df1642025c7e78a0e841f1d8c3b0876516a2225c4d18897055e083c2e087610ec622cc4b881d3008e0c3c4398a0d113e207c3f787b90eca2d445058a9b00e63ffc4d34a0d815e1d5c33e4a0b84361d9c3b2822b03fe22bc33dc5f50c550c3e3b08763116625c444b820f0b820abc023876516a202bc3ab87ed113a19ec32488af03fe08fc54d830f045522ce44b820f0866) (ReplayFast.packedGroup 6 0xd140c485150db217c400a81f31279225e1058896927b019c128485b90b62f1a49dc28f007e086246ac34304b520863198ca68fdf080478b86e08d330d0c071c7630ec2038a33dc67b0d4e1a623e5c3d10be51a663b187610d311e6e10087670ec2178c2e8866d0cde0a5c24047758eea0b32370c2010eca1d842ef85d107760eb417e85150dc10f061938f148503219c3cd420f87920f2c64142018c0a17dc1df83c1040217ec64f82010c0e17442f1828101761804243820f0402208408a87ca841f216c10747cb8c0e17ec2f785e30bbe10e421e867380763cfa100c28101760eb41df82010bfa0a72107c7670fde083c308860d1621083e3b38765165e183c58942018c06080414080bb0bc61744107848710b623542fb8c9e840330f412d820f12ca0a041418c5f19120f240ef83270eca1d8410086dd081213ec1f787cb1e25083e3b387610ce60a0405d85d1041d24e60ee8f30917f223c45f420f841e3bea46ac7670eca29a4558860d155d22ce39183430ac1225e3b387650ec61d845798b2316522c945938a8b0c1a1c0466348278186032c4ab42018ba2178c14080bb0bfa121c2fb82831986209c100885b0fdf1d9c3b287ee90ff09cc12c485b994e11a4640483383c20b323f5c3c907d90a06302860305011f9616786b2815f1d943b080af1692183454947d18ece1d8c0578b430e022bf2140c2810ec217b43b1872506863bfa3b5c3c91e963b5a3abccbb0a0a2fca32ccedb10450a0644b82810fd519460f08ef687830eec7928248850317dc2f78281186a321c62783c1022e259456f8757104e0bc45ef43c1991e313c61a83b5075a0d14602825b066609fc7ef8bde850317dc2fe85ef0ece1d943b187610782045c56f875712ca1b7427d876b05021f2c3e88c43185e1f9432c8833064e194479487670eca21fa328cc2f03c20f2432883f1105a3c9445d8cc9182a1fec7808c46906717bc56f875718861f94617876307760ed449c82c70e023c9466482e515762afc536465983c218cc27d83c90cb23b8a3e8c7cb09f6045c3ab85ef15be1d9c3b188b318ba1f94419885b1e521f943b3876504ae1f4443f485b8fca09643e8885a91670bc45f348338ece178c2e886590402194c23f8a8c8f97311462f82f117e50a0627d83c9104e310c6618c5d03be0a041938f15059a19643bacf4910011dae6258cc711aa209a1e0c7650ec20f043e546d78792077c7a342098412130e00387750fc50f061da83ad068a096c13f85f70bfa1b5c45988330782312c6218c2f12762ffa1e0c3ad0ba20f040e284fb076a0d1412c87670ec6235449e8c5d12da1f443b58b0712721bfc2618afc8ed717bc3b387630d4e1c045a184c315be1d5c3b547d183be09741e4865107e220ac7928273117230645cc87d1043e007c0f5496d98ba300c12c87670ec61d841df83bb076a18fc792858d049204643f284c30ead24f61788bef17aa24ee1998115127317bc3b28adf0eae29e442d860f0c1a2bba46acc6505e22fea419c3b5075a0d141e48281189630bc5ff863303c2409a140c28109f6096c13f83c90ece1d8c0ef82090fc6219c41983f10ca22b245718701196922ce6658c4518be303c5f983331fbd22be04188ab8bd6001c3ba887c912f178c2e883bf075a2edc2fe829d090e096c19385fd179e2eec4b288968f731d9c3b087b91559225e3b38baf05e23c5456c8280911b09fc78a485b8fca1d9c3b2876b0e0229e4582861115d91dae3b387650ec61daa3f2c7650ec202bc42d87e50c1e2c7243fcab314d61844554485f87920fc441dc007105a22ec3b647058e0a1c2c030483990f612f2413c7670eca209c5708acf0c1a2b42413c7670eca29cc53a860b14dd1fde79082068fdf2a34547860b15091f963b2876110b62a623dccb290ca62c8a3dac8bb11191e6643f85ea8f0700a400a476b96962a543088b188eaf17bc2f185df087210f4390c0391e7d1a9e386870700c11a6633d8b2d0e022caa33dc7630ec22bd457c86ff15ed196632c8655015d17060ef8f58893303040618a2080ff06bc06980071dea1e6203ec07f001201f2247c0510552025440643f78d4e17ca187c2bd02190abe0af813e850b12c4162810e841f127c240419f894e16042f3418581ae06120a1c3590e6904f60a1800b027905e61db83a70c0e17fc14e4163806607ea095c1d3012e15ec0cf4121839e0d5404a819e8237001c7a7817881c31a341e8811509de1322037c3110a521724095815880c31d843b180e1134e01840378039104e1d945a8893d078217441d6802702360054562811d02262cec0e2869b0f061814147821500da0392070c06100de011c05d87630ec21d945a880af0eae0744188852902ba1ee43da8873116222d43cf86eb0c16183458f8a9b055e01c44b8849d01f501be070806f0bc6176422d8efa81c3018403787630ec21d945a8893d0eae0f042f185df0ba20eec1d6802d01c225bc00a811502c6071424789a714ca07441888529041e2c7c21d843f0c121bac45a88730f7205640a2814715d22d0409082fc841f1d8c3b0876516a214a418881d100c202ec057875707760eb430580550dd62a6c45588b511aa21cc3fb87b902b205145748fb105fa2ad40ff82a506fa0a12070c06f00c21d8c3b087670eca178c2ef804108762c7c07085f70c51)) (q (ReplayFast.packedGroup 6 0x131a58ac5f50be52aee2ae811715752c4e1e88fdc962307140764b0f86c60acc1e14b0d8bfe100a584cba517460f0a582c4d70d452c0e10d820495f30b3c0fd4ab3840e086c55981fa95e717ec5794af78946100a579c23504292bbe18d824e95db0b140744ae982263822573c4b915c7102427d840495c313ec1f84adf804a005256dc4fb09da131a54dc43315352b663fe877295a711cc5504ad18ad60f72567c69307ad2b2e13f8ed6959308941034ac5883e0f92561c4ed1f79155e2a985570bcd2b0601883e4957f3c144b64abd89d6131c00583e895771a4c2654101820202c255acf3507b12ace1678ed4956300743b84aaf9eaa0fba556c7fd10652aae01a8fbc9553010c5464aa386221e6a550c41b08052a7e2fc841f080525b610e896c953700ac7de4a8d8bf22a3254cc01b1e992a5e3d38152952b1f3c1d1480f8f9e203a111c2230f352a4e01a83e4951f21344354a8d883e1012545cee107dd2a261e685f2950b009c03d4a838046006c67f4a7985ae3b5253bc409099a3ef253ac40f07dd29ce20983ee94db08cc0fa48a1914217aa535c3e507d210242668a6987de299679d84b894c700747a64a619e9a0d063ff8ed486770cec1a04a0f95ca105a506c4ab021d0d061a083c2941714f409f4a0985c207f24fac7150be5271e43a87f888ab11541f449a7859e1ad24d1c41107dd265e672801d1b6925c6114896d803607aa4b2c2e7043124f625c89359e3a3b5239dc68b0e761ca2499c2d712633b54464cf0703dd22ee00f81ea91730f347ca48b189ae12e2454c1a10171228e01b83e89143215c25c489b806e07f2447c4b91e5e0f72382c1130e09222e210803d00ed222633c8f0f10d5073e0e78fac891f126c2474883840217ca037c1d100dd137e3ad84de8eef1d743bb487387a23f0a433c1cf1ed50abe01382ae82871d6c0a1429f8eba0a7a41ec7651fb1207e18a8fb08c4f1d9431343dd878e0f72376c75d0dd91bae3ae86ea8e871d643a147458eb21d121edc3c707b50f661e383d88dd31d7437447338eb61cca0f5c1dd03d50fbe1e483ee83df07740f741ed83ba07b20f4c1dd03d103f60e980fc81f3074c07c467d8ebe19f20aec1d102b905660e8815882af07440ab415b83a2056a39bc75b0e6d1cc63ad87308e6b1d6c39a46798ebe19e23fac81f0fe92046439883c8f9f21cc3e740079022001a400c81110011f0e40887c28f5f20443d7478f90221e3a3e0c8670f811eb643387ac8f1b219c3c6486d913621b2426c89b1099210644d884090bb22c442e480991622022430c8c910c120fe464883e9103223c45147bf911e1efa3cac8a90f2921f645d88828f1322ec3c4487591722282437c8b9110118d6445863490db222431a45eb90fa17aa2e4c8750b9121ae43785c890d321b42e4481b90d6172240cc8690b910e8e40d83a28ef320641d140078ef2001a3b6c76d000d12e61e584b8897b0f2c25e4927879a3c620dec1cd037903ee0e980fa9167078478042cb83c20b2a103c1df040d080e0ef8202840b077c10243f187920fc20dfc1cd037d0c3e0ed830e87cf00dc1f3489983a6282244bc75f124d0f5e1e883d690f314cc7e2485b86363f5a416c4a71f8d20760178f5a902f0c6c7c9476180663e1a088c1db0221042e0ed810a8213076c084410f83b6043a1f2c3cd07c904360ed810c8357075c0d541c983aa07220e2c1d503891a1e3b3868687c70f341f143e9879a0fa2263c3d1098d13161e884c4880b0f3c2024401879e1002201c3cf080513261e884c889970f4426546fb8eca1bea0e3c1d5038d1d563b087548e7f1d8c39f428583b60a12409c93100c116361b4858c8fd3180476c47cb84560e8c40b88b10fd11ee633b845d0ce11e6e1d185c91f662072382c1a103251b8640983a28dbb0e8c40f881c8cf717fc23d8041080d177e07f80b4891303fc07244838912173c241407f810a01fa030c70500c10fb634887ca876b1a4c2f9412f879204ba1d6c68d0be5038e01c902480c31d8c3b085d90ba2018434788b301c5083e76f87d280c30184640412f83be04ba030c5d90ba2157c2f1879b0dc20ed4243806104021d9c3b287610bbe0eec1d685150dba18a431584091f62083c6658cc117f6216c28287b8841f1d943b085df0ba2145436e85e3090e083c653885b0f7219ec1f68327105a22ec3fd82cd18b214145ee43b580c23fec3cd82010ece1d943b085e30bbe17441da83ad051e00fc0568215068a08fc28a86d90be218a4807847f040200fc14782150e1203a40c48f191ff90b360f082e705991fbe24e85c910de226c44c89268eeb0c9c3abc25d04b101860308c808e130a3c01f80ec80c30184382c69104021f2a030c2010eca1d842ef85d100c21a3c76e41f383c23c7a030c5df0ba214543f780610f3607cc3b087650dba17442f184870bb2157c42d8709064e19ec6608bfb0a0a225c3dc40618ba21e6c2ef851518be32ec0f08ccb07921d943b086dd05ce01843ab86a70e0a20e2384c2e707921c246608c6517f6078428287748e130b9c1e486330ca20f243b1876118b22f742828f3d07e220b445d88790bd624cc37f893480c30f246658c5f19761d5c0f08f1f1dee1c24381806083e71e6c10087650ec2178c2ef85d1077e0eec1da83ad08fe1b84147803f042a096c12b80ed01d2) (q (ReplayFast.packedGroup 6 0x3bd620a83d89de709ac01789e3063607f26dac8ff04d236d45044c478086311a777c0f100ad3ba625686869db300a41198ed89dc700fc300829b04313b860d380b89dbb16142f34ed983f20d8c0fd4ed3846a17ec0fc8009042d382602184069b6b00cc47f4a6d805229b267fc5b10ea9339613980b49997127c2424cc98a623dfa663c31b027d331626686b49987103c1ed4c8d851e00fc3008c8d0159330612d835d04ad32f6148825699770cdc0d1818c997308fc59a4cb589620b1459e810c995f14b40cf4ca78522235264fc45b0c85325e35f85f2991f09c419cc33904b1322630380431911323610a825707060c5448e4c89842a0c5412d838317272e4c12d4c878b5e0722641c38d0b660722640c5a9039130b61488601185a310c630c387039130b62d985b50ce9300613782589727095c48ec2bb06ba0f0a47fc1dd03c238ca47ccf9d04212396131825691c300fc47048dd83b6076401d802911f1236e63088db03b6075c0ec81e103be00cc472813b185a003c0898bdb180223a45dc88dd16d223e6119807491d3076c0ea88e091b7076c0ea81e103be236c1e6803509da31844728c2d11d23d8c1fe81fb18022f6c1198b6911ba23845dc48dd83b607540d780f111b923a60f08c5703be30b42f085d303b600fc021803b17722f6c626851516d2141407888e891b70ee40ed81d707660ef41d581dd11b623945c9802d1ebd23960ed81d703c220745cb48db91b609b463048e1851e039246dc0870bca176c22d81db03ae236c48e88e1012e23e246dc1db11b6027404a88e491b7076c0eb88ff0132236a63bc02d016131d679784ba98d314147a24c65843a081455fcabf0fb525fe0ea81d91dbe3b6c1f882070292052c4bf4c6183c2077460b4c5f806a04ea4cfc1db03aa07644cf89430182261a62ec1db03b200ec013807498b3128c33382b90d0d313e20786170fd6312e7aa8884988f181c2014c458c8212a43434c438522096a61ec15307e21ebc41a47938bfa1d2436c40a38146015c3c4879283170e1c2d4818b038930d60ef83c9104628c476f8edb0bd61fac32b8204967f077c1788b3e985f044415b82568d8f1afc36385f28c4f0c8c3134c2b9f560982613c2ab0cf1308e11286191502081a60cc02d027130567f58158982317bc3154c0f8d1e3dda606c29116792b0622b8ac0980b095c1c28258980717d433f867097ff16042c284c897f702e405982bd021d2fde0a0813b063a3dfa5f9c67f0c852c3e11e82f9042d01860308b0e8aaf01842ab433b80c20cea0cfc061033d2fbe0308fb897db01847e545e780c2179a1e1c06107852f9e34382b917bf099c12b4bdd80c2095c10a821904ce0c541e14bd58436080a5e9c32704b52e865d08a5c93e705ac4f94bcf81023d32552c02307b62a940f64bcd88ba1faa5e5c21b03f52f1e26b888e975f2ebc1ee497b937a05144bd49779362051c4bb4bbd93f629340b48af0943b045c2ae818e943326ac50e816f14312eee07f8076976f0d0c12c4baf83ba2b525d6c1df0fed2ea61128204974b0bc476a4ba394620f6a556c32715592e865808169140d2de60428b7897331e5c0684b4b822a3d922efc0250bbd2d1e78281ec968b008c1ec4b0b89ae0f6a57cc043042d291678487e98ffa3b523b3c27f04ad1d8e01681a102260502367ced7035a09fc076469983be3c8478d45e380722c4a2ecc03b0029174651d8a27029226021dfc6ff14890eee021840484030b9c49d40af805202ba0ddc3cf0be504b601183dc824f087c10240af846607e2030cb4b015e06ec03040af993e1d9c3b185e30bb21a6443f80af08b618fa057c699024e04b43048201015e32d2100cf2500c21b3c10085e30ba20efc1dd824904a21fa4147820d08422be234cc7670ec63ca4367412780c2049c2ec85d10abe1a642b04b07968a0b2a57cc48508052a467a8820495031dec44343b587a20ed23b2c03b20491a9e1a1887e824b086c57c40af8eca049435380ae8fa300f456f47658ece1d943b187d10d4e1bfc5838b0b0c1a2a023e8c7630fa22d1c3068a910e0229ea5a3c7650ec62d1c3808afe970f09740f54b8183ba008c5964b7d9dd60f6a5bcc1af01a524d625c82d712692dc610d8b4c96db086c12e8b4c825b1b3c3b387631e5204b25b0c28304092d660428f4c91070f3c4414b5790ae28c426b84b715c72b8c1ed44b789ae12da5a8c03d0809220e01e90248d9f01841e786cf11052cf61398256965b2b541ed48218982206a409c1e10bd51b3e0308b4b03761d8c3b382011026010c10a8b2d0c820efc1dd826d04a2108436748138ece1d8c320863f0bc617645a080611026049c3478821167a30f2410c82119692cf603081bb0ec61d9c31f845703be1d9c3b1864104ba2e8464b83cb04da21dc7778b3d18451b3e3678404969f0bc43284b4d804607aa5a5c7670ec6190431f85e30bb22d025a4c64b0bd52d1678e84ba96871f4c76d8206968309cc22d4b3f8986081a59ecf0511752cee1198b3496731e7c59bc99d02b90dde1bb83a2966b00ec10a4b3392461faa598c1ab06ca04fa597c03707c92cb60218218838f0e3c0e34b2b8d26157408b84c8965310243164b27806607e2592c0ed01ce2c8e15b811096432fbc5f683c2963f130440a4b1d85ce085a58dc235042d2c6627d8b17899a) (ReplayFast.packedGroup 6 0x41a62fa8a88832307540eb8191180d419e33f85f50cdd41962fe8134a0c71a4428884caa0c30ac433c4889856212744444aa38a522a8a52fc6ef0c511c1e377862a877f0efc383870114bd0efe1df8a3c966f2cdc434505f89821cd282ec1d703aa07644b9851d0a5226f436189c2a0b71eec0ae505983aa0fcc519860b19353f5e2e985e508fe144464941b983721274158879b0746066c3d180d9113206bc0ac41b9856206e2037c2b10a520c441ac806f037306e40d98fd680df0d642be849d056214a4188879b036201ba82bc1d5147a075c1c0837902321b14563505581b2149c82546af8bc207541868309142e2894357862691b323643a1505383aa075c1b78375145e4146362811886ef0c341bb504f8ba60eac826d0450ea9412e028815ca0931ab4355813c86ef013c1568376a08f011c21e50458d1e1ca2821c1d503ae05d40b78707138941060ed81d512a20ac451f503f83aa075c520816b13e127ce0ea81d713e5281e0ed81d512a212742488a3f0cc628da4bcc1d503ae07644bc816b130128160ed81cb03ae07644f68a07140a25344be8a03065a0cc43ad83110562127436e889f0cf1296e502816914b540f60b4857d14b926260ea81d703b226240b4897ca0771e043bc4a95828a0c0c54a81bea07307540eb870d0e022e82521c1d503ae1bfc4f9c9f3148540de81288350fd540d61c886690c0a0a7239dc5810e7540ce0078403080e102427d8f6a9e93408c7a450318bde3b92817c5a30a2940b60e881cd0a0a053a545c3c9081e2a2a2d7c5af038940ae18f86af0df50af615e8110a05302140035027852e096a812c1df000d408e20284a1080d40860d7814ca03f1a3c395501d9f8a15347cf501b8d161ce4394465f8cbe128c3434b5188422d4280cc4cd0281405e1498289078511560188454826317342e78407026210020c2c273167a21fc1e68457006202d40c280b8a02b07bc3ba82ca87cf0f341f35013804a3b927b0c4bb1ec21c425d7c3c7175d40462fb8a889e5b057c03a480f87963cb219ac04101cd06f61b98335101e06f27eec5f9083e18b27e0c5db0ba63f7425985610abe075c0ea83431f811dbe3b78850a01f2004804500b83b607544704fe58e923f92804ced71066401e13f8bd2a00701f403b80290491400601380769fff0b3c19382ca98ef076c0eb825d18ed3ff630082910ce112de26b8f2f096d26160ea81d9130a05245274ffb85ca04f27efc3271fbd3fe61938fc09fef18cc7844fed8a0a0bc40f94feb8812086c3174f5383b607547a94cb796f6104c65b4fe98bc2076c2f281d900ea01f401584389ea33d440f54fdd9fba076c0ea81d719262f0c0408085173a301c40e8117183e06341938c53005a076c0eb81d90162097446482cf1f69232600088c905953f760ed81d51fd2039c07285d30bca23a414b847f04fe07540eb8c9318722f8c7ee8b9d0106301c08b818d064e3fb27eec3b903b6075c1de81d9103a3f74012807500ee10a41244fdd83b6075c40e8c1f187209fc5ba821d040a1f6c7828fdd04a631da7eec1db03ae207412c825d1fb93fa60ed81d70002002401f803900823fac7f4825904b6097413f8c0718722dd40418b9d103a307c10e8a9103d53fa60ed81d503ae301c0418b9d0162207412e8fe89feb1bbc3594ff18bfa3fbe34885f29fd7003c0eb81d5031a0c9c01f8feb04ae09fc61c8be31fdb3f7c6294feb808200e401f81db03aa09741368fe984a603ac22e83b9077a091c61c8b7518fa2f8c60f8fdd043a25fc3e94fdd98722dd44b68c1e9fb30ee41de8251007609227ebc159133a25a260ac395072e305426e4fd58dde18ba7e8c25d03dd2b6656c883296fb2df44154a6f83aa076450a8145131925860ed81d914de264402789609f9f10542078b6e9f9700ec11d807d1f8f0c5c10b4db5894a36d2799c31b0626085a504c02f1e6509a61348a089f8b153425e4fc3885200f4201494392ae05144a14fbb80f601d429684af0bcd3ee6234840f0fd5304615a82b918213ede1e78663094611fa7d9c5f10d621ad41b3831b0785201e188852902b6201c07d4fb1879a0f3c2ea85d708713eb61e784a109013ea624b857310d13e8618a82b50416093a7cec5b503913e661e38e909f27153425d4f878a6614ac202427b8b96175c242427584ea09ec1e14f6b89723cbe79783da95ef3ba457b86869ecf0ae462c8ee9188d3d963028f9685c30b841e14f638f0e015a7afc50509713d6e266813a9eb312bc0874f4f834206327a5c233005200ec2fd8af303f602bc79fc21707160c4c03047618ec23cfa7a4c43f08093d1e6c78f459d1211a473d4f41899a04fa16ec2dd03e93c5e1318f169da70a1c1298ed29e7f096412d826904c63cf614683c29e2f09a42fd823504a62bcc1098009070607ec18983c29da708d412b82591da607dc14683131e2d3ce613686429e6300a4792c2431e4709b40fc4f1f86320f0a77dc5f71f2d36d615b80dd02192c9e20783d891ff23fc1368db511fe236c77d8f13164d3c761c8838904b532be2d18cae9dff09b43234ef384d6301412b8259005e09ac4f18ef31dfe07f278bc35b07853c06004825904ae07e40fe8ef906b63c0277fc35b1dfd3c4e12c82571e030e1477fc2b507853bee47f80331df307f418d81f89def0b74014824103f5))))) (q (q (q (ReplayFast.packedGroup 6 0x288450186390256066e332904c8257076c0ea819100de05a44ac82b11406075c1548a190c76293431c903d17420d2c1df8143119e067409540f983aa06440378169069626240e581d70766176c07c85b90a3a148c294852714aa294c5138a490d861abc08c86dd11b21bf481c86ab0e7d03e60ea819100de05a44c481d701f20c0c1888309145e289c51286c5023206645d0903d2072050c46288d30e86166c3648a5483330ecc2ed86ad0243407c39f40f983b607540c8806f02d225641a589890bc2072c0eb85e50ef21b7440a83a31e1e23447b480d920aa29240cc837701f204843cd903d0af615dc5de815d14a618dc02383df140610fc304812882430644037816903aa285c52481db12b20d2c2f283bd0b6e066c33c8a030c4a1a1c0908ba10e6a0efc331866509322942090c1db03aa0644037816912b2075c31c81211431066e05d81d5032201bc0b4890d0ba6075c2f283ab0c9211ac528848707e60fd452a859b02321d5434789f50e5103e60e5806f069620540cc86dd11a21de4787878103b607540c8816912b2174c0eb83ab033603e42db8095012e28645de863d0c762e84501873520c21bf41df86490ea906660ed81d5032201bc0b489590696075c24b849d177a280c31d8a19012a30aa037c19103b607540e581d7077a07644958a3d1332259c0cc848f0b8616f4513875d0a5201bc80d907502320e040dc8afd09be18240f48af50cbe04d20f4c1cb0322075451e81db12ce07644cc85bd144e1d7429485c30332075c037892b203641d408c838103722bf42d0848f092203040cd82a9153a18e45d0857d10e2233c39b419b8ef21e6c3c0819b01f101be0ec89990b7a289c294875d0b8606640ed896703aa28f449581910396075c1d985db03d22bf403782b1093a06e45808381036a06c41be83790e7e04644038aa713ba1c54023804f00a229ec575877d1f4107a60ea8a3d125606442e981d70bca0ef41d581e907020df408c8aa70d5319943438efb0ea907a60ec89990b7a289c294875d0b86123c0cc81db12ce072c0eb85e5077a137c30486870d521b740f488d1153a02545d580b70c6e2e842be87368d5307644cc85bd144e14a43ae848f0332076c4b381d5147a06440e581d705520a8c54e8aa70d5218ec3328ba115e204642be8737092e168441044df8eba137c3768b01116e18e436e82a9153916f62e1848f0332076c4b381d9133206442f083b90396415c2de8b5b0df618240948afd107a188453d807d009e2e122dec19120ae170c247819903b6259c0ec899903aa28f449581cb03ae406c83a81190eb21f1c57e82b103721b742de852311a22bec39b86ab16011f1e495906e8b8707644cc8311144e0c0c4ee892b0d8d123e0ec89991256123c181831113ba1b1c513448f83b6259c3e48a9d055206640ec89990322072c24785c30b7a14a40908a27033a415c1d1448f8766176c34a881716021cfc0ed89670f922a7404a82a903b2266449581910bc207540eb85e5091e2bac3e385bf0af615dc4068bbd15f6011c02783df14f610fc27c86930ef91f1e0ed896703b226643e48a9d091e2bac04a82a90d2a06640ea8a3d032217840e58121134a1f1c0ce804f133a29ec0ac86270362289c3ae83a2902f076c4b387c9153a025415481d91332075451e81910afa205c51385290622219c0d88c14902f1a540ed89670f922a74154881715fa1d6c0cc81d9133206442f083b903961bec82b883d0c4229ec575830d20aa0e8a3e4c6950332076c4b381d91332075451e81910bc20ee43548ba10eb615f40f4839f055a0ac453d8afd107a18ec5138af10a52125c04b84dd039e1f1c0d9899d02b107a63548ba10afa076c4b3881715fa18ec5788497012e07a43e446678cce12123e4c1db12ce1aa45d0881715fa18ec57881990f9204aa40bc57d0eb606640ed896703b226640ea8a3d032217841dc81cb03ae01bc24e8a270df6415c3048897113a227c78787a30dba41c41818a7b13ba189c3628aeb0232149c2d0886a8d5306640ed89670c7218f457e8af1012e15ec35487c909b91aa60ed8967093a07a64208448833306440ea8a3d02ce076c4b381d913320e6c1ce835503320d441ac8a9d15722c0431c8afd0d52013c0f48a7b0d2a205a354c1db12ce12740ec89990bc203f440687a30a4614a444e8afb144e19f4304902a83d32a7455c81db12ce07644cc892b1252236c1dc83bd008e013c028804914f62bac7a681f10fae09440f4877d0d5230a283cc737092e2082094c2b1093a04a283bc1d703b625344f6819105520ac44e88639140541d62e983ab20ca1d5257fc637148520fe24b8097103620fc224473183221ccc34a81d503ae076447e8aff023241240ea81d713660e042cb89f3148615bc83a87308e671a540c881d503ae05bc0ba88f715fe0464386859506ea29644e2834d0e6641d6462907391a61d0a52cc1d903ae412216cc1d503ae06444818aff023226fc1b989890d2a072c196903906661ab44ed8309102a201416c4a0383aa075c501816914b141c6027830d01fa066436e506f8bca0ef434486ef1eee1a1a57fc6c10269289e0c88a2715fd2e860c881d503ae2e82563c3750e85296e0b489da944f07540eb8a5a93bb06440ea81d7158e289c0b589dca0db18142f9504f8cd6413a835c27f01d5) (ReplayFast.packedGroup 6 0x27044da875f0562127444b852700a2227478787a3102203f420c8021000e20a407c886b0ada2b4207cc06f032207540eb85950b22046436189bc81e707540eb903f02ea270a075c06f0bc20ee40eb80eb13e21cc441e40eb80de06442f083b903aa075c0ba89c30e6620f2037c1910bc20ee40ed81d700de240c4f6894d01d60ab415889cd140603cc513906f107903ce03780eb0322075c4f681db129a0ac450180f3055a273415189d7073e07544df81d912fa0eac29480f902b6051440f89e081f301bc07590771742075c0ed894d055227440c889ed0562280c31d89fb0af2125c1ce83a103aa26fc0e587b3133a130443487350b3e03e44fe40f5835e06dc34e815a81e7075c0ed894d055a273415189d7055227440ec897d077217941de804700a203d407989f70c4a0944127868704fa0a6c5c540eb83aa075c03789bf03b225f40ed894d13da0644075812b017606bc05f80c113ae27f416c816907360d1c4ed8199144e14a40ac81d700de04ac05d81d5137e076c4a680bf13ae03044fe82d913da064408c81b9036e0dcc83987b082d307540eb819100de03ac09580bb137e076c4a680bf13ae03044fe82d902321d640dc81b7035e27b41b981d912fa072c0df832d144e05a4198d0730dc10cb6294831113410b662e985e50cd612120dfc1b903ae01bc0ea89bf03b6253409580bf13ae06440db80bb01d627b40b8837303b225f4480890311b6072c1de804f00a201244e689f71e9a06fc513875d06221b844b488d31f5e0cc43a181190e2a40d42f941b983ae076c037894d03aa26fc0958191035e03ac4f6817106e607644be89011206236c0e583b30bb61bf4196873f20ea04643ac870b05b2289c294831112d22674236815a825703ac09581d700de27b40c881d5137e05c41b981d912fa076c4a689011206236c0e583b30bb606e437e832d0e7e41d408c87590e160b6451383110ef21e0407d846d809222aa0dcc1d700de27b40c881d5137e05c40ec897d03b6253448088db0372011c0278049139a3d343eb846d06920d1c4e881eb13b6216c0f880ad176511b60ec81d700de25f407581db129a06e402789cd00a227dc0df8a2706221d744f6819103aa26fc46d8171120201247a6804706e6240c2f083b9039617941de86e112d2234c7d78331203e1c543be843d049e0d2e30385f2866307640eb806f12fa27344fb81bf144e0c44294888513da07544df83731202240c0c888db0766176c39f869520ea1bb408c85a10e8a2d2430b41bf83b2075c2f090490c4d06e60eb81db00de253409580fb0f3a234c3d189ed03aa26fc1b981d912fa06440dc8a27100e05140a381b313c228043a186d5023106e607581d700de27b40ea89bf06e6240c0e58169037e0e8c1a389db03321aec0dc41bf83ae01bc481819103aa1d645ae81190e2a06e636085f282d307640eb806f12fa0c0c18489e113b61b140cc40eb8256075c03789ed032207544df817106e6076c4a68ba102d216dc2bc8575177a27fc07581b902321c9c0df833101f641cc3ce433183b2075c4be81db129a240446d8051009227dc55a81e987be31e20dfc1b90e4e07540eb819102d203ac03789bf035e2fe20dcc1d703aa01bc4df81db129a06e44fe81bf017e413c4eb41bf80de075c0dc89fd174205a42ba89ff03aa06442bc8bbd0b6e27b41a6875b025626fc1b981d912fa076c4a681cb152a27843628a2706221de41d187810f9e03ec0df804700a2051c4fb8a0107e621e20dcc1d700de2e840b4857513fe07540c88579177a16dc4f6834d0eb604ac4df837303b225f40ed894d0396030454a89e10d8a289c18887790f02213407d804700a227dc43c83eb08d903ae5d081d503ae01bc4df81db129a27b448181910ba60eac37e87010e5e03e408c89fd0eaa03042fe813517a20a5c075416983ae01bc4f68ba1069a1d6c09581d5137e0dcc0ec897d03b625340c881cb02d21c0408c80f913fa03042cf8a95154627843628a2681f31bf42e983ab03aa075c0c88ba100de27b438081190eaa17f432489030bc20ee407c8135140a1bec35d8b1482d3075c03789ed069a1d6c0ea89bf06e607644be819103961cd446288d111a61b74181831113c2289c36281190b421d0a095c1d700de27b40ea89bf06e607644be81db129a240c0c881cb077a17142df8497093a12445de8a0313fa18ec31b8ba113a603e439a88d10dba0c341818311139a278451386230cbe325a07cc1910ba607540eb83ab0dfa1c0405bc1190cc61d52037c19103aa01bc4c48169025602dc07c83970662414c513852903722e8481e8143119626740ae819100de05a40ea81db12b2262409580b701f20e5c19881b9207a2e840a188cf20aa29244668f0f06e228841b78a2f008e013c50b8fa10c12189444b8a0283730644037898902d204ac05b80f903aa075c1ba811906e228841b78a2f03b625641a581b9140612740f48a190c7a293404b857b091e22744218448891f076c0ea8959093a24342e983ab20c20dde32487550da63e5a0f4c49d012a09843f98fab0f46225407e867d008e013c3048fa1142d06e60ea890d0ba617941de83ab0d5102de0ed81d5032201bc0b4895903ae1d7c3ad8a0314ba18dc31c8a4d016e025c5a9412b83b607540c8806f02d225642e981d707560aa415182b11432)) (q (ReplayFast.packedGroup 6 0x25e429481db03ae03cc0b5894b016e27bc24e875d0b2e072c2e487a50fde182418881b913920ac40da837d06f203ec4ea89dd008e3e8205bc1db03ae01bc0c880f302d6252c2cb80eb12f20c44294875d0ba607540e583ab037e02dc4e480f90b9221ac43887a50f762104467822b139e0aa40d889e70c6e06644f989d30dfa1bfc3cd811906fa1d5433289d4845706fc0ed81d7129625e4188852907720ef431c89f3053e27640f8815d008e0144128862513c906c60ed81d7129617842f282a9013203f4225804700a20f4c4f28625087d06660df81d70c7618dc4e9873513e503e6037819101e605ac0eb80b71392076c4a580eb12f20c443ae81d5092e124424d89e713d2279431d8625139e03e415481190702066409040b7832201bc0b581bf03b6075c4a5859701d625e418885290eba174c0ea81cb075606e424b849113ce27a431b89f303621bf437f80b6836305ac0eb81db1296072c4bc8597037e06e424b89e70c6e27cc31d89d3009e0ab409087350362232c4ce815a837f075c2b7856d13e618dc4f341b9809e0ab40a1c0f50b921e9407d412183b6075c4a581cb0b7e125c4f3863b0c6e274c4f986dd11a21cd2079c0eb032201bc4bc83110a52076c0ea81d712a226cc2b880f31426013c0a18121092e127451a8a3f036f18ec50c8355012a26920a1c1d501e6284c0ed895101d601bc0c885d30756050c24b849d140e28d451f87550c6e41120a1c97903aa076c4a8804f03ae26cc2b8890b062214a43ae81cb0766176c82d88d1113e17242a58593028628dc4f9873f0e2a055c51f87a101f1055e306889681e7075448581db12a206440eb85e5077a03cc82082a90546286450f863b146a125c09081570cca1a1a079c06f03aa075c4d9857103b62544075819112f20c44294875d039603cc08c8595025628cc0b481990242125c24e8491146a28fc51b863b0c6e316450c89f3143e0d5439a837f163d04860c8806f03aa075c08c81990b2a26cc2b880eb12f214a43ae81cb0766176c43888cf028604844f941998766176c37e873f148505a60ea81db12a2072c304862502d104ae028849b166d03ce03781d503ae26cc2b8890b03b62544075819112f20c44294875d039603cc095860902ae05a63f78a3e82af174c1d5867f0c3a3e5c3aa412b83aa242c0ed89510bc2072c2f283bd025628fc34380f90c92281c3328a371032172450f88470f76416c06184712096011c1f5843d146504ae2e983b903960ef41d5849d11121724324905b0eaa011c347906d049d03ce0ea819100de25e407585bb0a92164c2c88a37147603cc07c8a3f1fae07540ed8951062214a42f085e50c924164830889d113e415482d9047146503e62f283bd0cc61a1a079c1d50b2228ec2dd890b0c1203cc33e8a3f0c3a1b2c2f940f383aa152c0eb89b30ae2242c0ed895112f20c441d985db113a225482a84c11466050c30f89f313ea1cfa075c06f032217841dc81db03aa072c0eb81d901d605ac2b8816f12a2260452080f90256189c37d883d146618240798a3f0a4e1d7c44b889d20aa21c4181859520a22772095c0f900de0644075816b03aa05bc520890b0ae2075c2f283bd0d2a406c83a8a59023227cc2ca8a4306b21cdc46288d302560e6482087450c461924343412b8d2a03ac0c8806f02de05ac0ea8a4114b227cc1ac85710e6e231446981d72036242c83a81191486165409583970e8504ae34a80eb032201bc0b7816b03aa290452c89f306b215c439b88d103ae406c485907502321d640e586dd02560dec4ee412b83aa242c36340f980de0644075816b03aa05bc520890b03b226040ed89510ae20ee40e581d70756284c18682ad009e03e434a901b20ea296408c89f30eb2290c1ac87371712234436e837b13ba317417e40f9832201bc075816f03b207540b5898103b6254402782ad1482242c2f083b903ae1bec2fb80f301f203f404a8097143228d431e85f313e61aec35f86bd0d1e0efc2e88bf881f307540ed89510772178437d80f30c1207644c0804f055a0c343cf87a3133a227433e8a3f0c4204ac51940f3893a126c51f8621146503ae03781910bc20ee40ed81d701e61cc437d80eb01f225e44a5815702d2127424d89ef0c4227920b4c1db03ae252c4e4804f055a05a407d415783b6075c4a589c9009e0c340ea89b30772178437d8609035e06644f78897113a03640ab419983b60764310807d16c505a60ed81d71296272402782ad061a0ee42f086fb0c121e7c3d1899d113a19f44f7862113ca04ae293815c81f30ee42f0806f0e621bec304819103b607540eb81d902ea25144b980f913520c34156804f02562704310867f00fa26d45c18527093605a43f6822b03322ce407d419983fe07540eb83bd075602ec141829d135905a60eb81db03aa251424d81d912e6149c2e985e50f46204407d841701760fac2348487137104ae0ea81d903ae0644037817512e6076c4a2804f112e224c44e88d30256417408c870d158d04ae06c830d02b903ae0c8806f01e60ee42f087310df6182407586270256236c0ed81d50396075c4bc894b11f626cc4f789e502e6165c3af82b1093a225c2938051113a1e8c408887101fa10642b6856b00423cda095c3b90bc201bc39886fb0c12064446d81db03aa072c0eb81d902ee05d44a288f512e6) (ReplayFast.packedGroup 6 0x131c075c00b1f7903861d483b705f903062b98448816f15a42e585668123160c39f406f86c21c6439f404f8ba607540eb83ab032201bc027816f02ea02dc08c80e1012216dc2dd8593137203044e2834d0e6a2334787904d03ae076c0ea89450c92198c83089c0818307540eb8191016e0464037804f02ea05bc07080910b2226f436888f713ea0ecc2ed80c081c307540eb816f02ea23dc1d985db0dfa410c060d0750e7d02460ea81d7032202dc08c80eb00de013c0b781d902ea25cc29481db128a1d742e981cb075603041ca836f06e226c44d680e10122271439a88cf10e212740cd89c0812303ac3ae819100de013c0b7817503aa07640eb89730a5203041ca80b702320dbc4d88371135a038404887f50732076c4a288f70ba6072c1d580f3136e03d450c863913820ddc44440f581320982079c63d04b103860ea81d711ee0ecc2ed856f0ad627144dd80e10cd227d41fb873e81c3174c1d587550da627d2060c1d503ae064405b811901d601bc027816f03b205d44b983110a52076c4a288f70eba17842e981cb0bca0eac060889f01c228641a482a9012216fc2b7856d0ad627144db89bb0c6e270409486790c12182c32489b50eaa0f7c4fa86030871024646881d50396075c2e4873501222712070c1d703b607544a281cb01c2172424b849d136e18ec4e040e183aa075c07940c181d60644037804f02de07540ec81d702ea25cc18881db128a1d740e580e114320304079c56f0ada271431e89b6818306440eb81d500de013c0ba81cb01d61d740b781db128a07644b9831101c2286405b81190a5223dc2e983b9077a0eac06089c5012221ac787863913820ac444487ef02ae1e6c324860913520d1c3aa89af0e2a07c42f98605049103861a482a90db90306075819100de013c0b781d503b2075c0ba8973062214a40ed89450eba072c1a687350dba233c15882a910e2270450c84970c7626da05bc0eb032201bc027816f03aa07640eb817512e60c4429481db128a1d740e5870d0b2a0dd405b89c50ade0d3439a88cf11a221c436e8497093a0aa44db89c10c76286205bc04f06ea01bc2ca870d01d606440b781d503b2075c0ba89730622076c4a2875d039602dc2b689b70c6e18f44e08a1905620d2419840b7832201bc027816f02ea02441ba85950e1a03ac0ea81d903ae25cc294875d039641cc40c409183ae076c0ea8945092e12744db86371381013e075875d00de06440ed81d50396075c4bc85290622024480d80b702d615c44a8890b20ea04642ca812b00de07540eb81910122406c05b816b121641d408c859503b625442b880eb12f214a43ae81cb107e01bc0c880b702d607540eb80912036242c83a81190b2a076c4a8816d0ae21a540758979062214a43ae8a35009e06dc0ea81db12a2072c51f849d166d013e0ea8a35146624240ed89510a521d7446d85e10bca011c027804914263d3455a816901c210fc45683df1f4a138451c40b78122406c0c8806f12f2236c0ed81d503ae252c47d89b302e602dc028804913ca03042b6856b0a8a279c55a81e913d50306037819103aa075c4d988db03b6252c4bc80b7009205cc47d8f4d00a2013c048901b11fa41d408c83810b2e1a5407583110a521d740e580c101c222d445b88710dba125c24e89e713de18ec31b89d281c3221418885290eba236c0e586ed0c2e2d2444440c183ae076c4a5819100de25e405b805113ca013c4e481d51366024480d88fd20ea04641c0859701d614a43ae81cb05620aa415180f713de273c4ea881910e2189431c877f119e27cc14f8198816f07540eb81910122406c47e9075023201bc4d9859703b6252c34a80eb12f20c44294875d039602dc06089ef01c20e7415489cf0c7618e44f3907913e503860eb81cb12f2076c4a581d51366165c06089ef0702050c24b812115fe279a060c2b1093a050a05bc1910122406c03785450a86038465f409181d606440378979062214a43ae81db0396075c079859702d6252c05b89ef0562127404889cf0182050c2b7856d13e618f44f340c183ae01bc0c880f302d602444e781db129602dc4f7849d0b2e03ac4bc85290eba17840e585e5008e01444f280c113e618f44f3856d0fde21ac3048841087e0f4c22340c180de0644079816b03ae25e40ed894b009e27240238091139e02dc4f7849d0562165c07583110a521d741dc81cb077a15bc3f785c901f2182436e825106a607c44ec409183b6075c037819101e605ac4a5817312f20ecc2ed80f50ade15b42b5854313e627ac39f8091009e03ec4e44091832201bc079816b03ae076c4a580b713de127415888fb02e603ac4bc83110a52236c0ea8123017606bc05f80c102b627544f487b705b21e04787811901fa19e43258091115503ee0eb89e711fa23ec0ed894b11b6014402480fb13ca2ad43be83df0d2631c2091c1db03ae252c24e82b1024503ee0ed81d7129617842f2804700a23e2c4f240f583b6075c037819101e605ac4a580b713de127415888fb0b2e05cc0758979062214a43ae88db039606e444487ef1032172443889c90c121dfc3d280f907460d3c07a80490332275432788aa81eb03d407d419983ae01bc0c8816b11f6076c4a5817301d625e418888db07720ef40238049049e3e847a681ff13ba1ffc0a282cb05e903e6075819100de))) (q (q (ReplayFast.packedGroup 6 0x2232213c50d084e10124f8c1af13df3e7c25d49ed90b220a44f449eb9462215c4f4cae707b510fe1e3843e93cf044c70849e585e23c6a2d7c00f08f6409c33d829701da0e1c2d749e1843e0bc440a87db0fc23c143fe8b4d13bb1dd44194425884a276e286840493b311a472349d7822637da4eac0ff001e274e77880e504b616cc1c381c493a314145e349cf822a3a124e6c1131c19272619f825a938f044c6d749c5822637ea4e1c45d01d92706785883290cf219c41949bf822a044c70349bb822638524dcc15302ea20ca4dac1151bdd26ce26b8374936317443fc49af822a37924b4c11312d126b60898db09353103c3c049a1822637fa4ccc297167920ee1e4883b0f0123161e488c49313008c0108d5493030454721497d8a0a07841e4897985e2256447d88590f5a3d3425e817302a525ce7aa878092d304547094967946203e24acc77b201d25462d981c4929b117457048a19e9a22824a5c7490e5524ae10f8f51024d24a626b8dce9247135c7af490b8106001a3c9c1e107921e4a484c7811e763d7a480c50509ae29943c048fd85e223ee3f187ff201123e67378dab1dc63b3a47bcf07059522a620488a891eb135c66148e581063d3246dc49b1e16205246ccf0b1da9234e0898dfc91a305fc3e087fe919b1ffc16542e185ce3b8a03fc3c908d20a0c03f424182aa05320fac7e31dad047e08f82410539047e135800b056e0ad440e811f03e90906005826b0e2a0a7c120872f023e069c0fa82310785090612082e114d9106620c879891970b5c36946ed85ae1bb2462cad5164d230e17888b7843a2d0c0f648b5810a22aa454c0ef00f122863eb87ff2029205e04287a3035e205a44fc6e50c31225e1e48b58912b087c3eb87e3112707ac2b3812691133c741a24815843e20523f4c84f10b23c143f44867952e1fea42dc333203921561e49028909b14fc58342dd81fe02c2120c24105b9211e22e87a2907f09fc7ef483d88ba1dba40fc35910b1205e7bd80ce902b0bc4103481182aa0542403c2f904311fce0a78153060605723e7c5050f9e1e023f7c7d90fd3200480a47dd842a086418a825087ef0b5c78483f710ed184626b861083e721440f987a702e305c40a947d585ce1dda3e7cf3b09791f263fe849a8f8f200446147bb8822135c3c747b388221faa3d8c40f166603e23d2c54d0c66203a3d1c50507e11e8614b82568edf14143b78f5e8f3f3cd4090479d871e07123c9c8551ebd1e3e1ed89230f0314141f7477d8fae3f423bbc29104311d9e2e585d50a291d661e18fc90bc2145222cc4590bcd1d1627d81688e87068409d47378bae16145fd4733857e0b1405a4731856e1cbe0588a0d01711c9e18e8cc88e3710541148aa48e2b075c0ed80b08e1b065c0be469d8ffe22ca1b2c36506c61a741d8836506c6043c058470b8f1a1f5a383cf05064e1d5c0f745d180461742380c23907851bfe7af801d08223cba376c2f10da51b5610787ea8da73b5449887fb04ba3b6c56582568d97104455246c988a2041c05a41a9805a11640d480b88d8f20d41f746bf836a3dfa357c51309091ab601681a704de02c2355cd9b09ae3662354c3910db51a8e14682188d3b02e425580b08cfb0e0c1e1416f8cfa1a744d7816f14491a760ba8a5a8cfb276455c816b144519e638d83610e7d198e1e182f90cc519ae3a487228cd300ec10b46638476085a32fc38f0391193e0ec81d70271192e15b810e842720cc10d82e7042518f60f687e90fa918de1c887548c4f0a4466046238fb220042df461f85220ab230ec2d70b7d184663a83da8c1b0c9c43f45d19e0a3bac43a81ed07b6184435045c9938e1a8a2e2c7d70ffe16fe2df81ec8b8707bc3ba88b28b7f086c58e8ed48b7b08fc03d45bb83ba1e643ec85ba88e311c459e45bb843a25b42b385c08b731bac34f45a183be10fa29bc4f90a6e04e22cdcda309ae36722cac15f00f515ee016813e8af31e3c443457596660f6a2b8c25704fe08122b7c3db12460fba2b4c21d12da08142b3c25d0ecd152e78287f9116515163ee820489c306c41cf8f1f0335137e01e8429080913063d3815089370b5c5d24499822a25aa24bc27f1679123e34d8618890f0c343cc447184fe049a236c2d7088d112e2078b2c888f087c2078aa4887f1e6417884198ef619448038ed687ef3c143fe9014877f13ec17386e50dbd0eee12c83a3980a0d121d0c44102590e7e1378338873b0ccc2a681f28737158c027439985ae0e5e199854d160d0e5609c8f8302810e06132828b04ad0dfe0e88a9486ef078452240a38032028a1bac3cb11410dce0f08fe686e3077478140f5855203d21acc1e120510d360e98fa88697008c5d74347878e2ac2198c1dd15310cb60e8877681f717d407d40f38d1a03ca186c3c920490bd614688f885b30af461742ad99123e1214fc28711c90a6e0128bba84fb1274830424d8bee297a125c5f70e0d08ae01f900483d300d427b8fbc839709341db824a837f09b478041b9805a22a20dbcc8d1dc506d62fb8b0e83631a3c7b8419b8d1e1e4a0ccc38d0b5d064629a902a82d3181c704415b8b623eda0abc5f91f85050e1c98f9c8257181c1dd412987923e62091c8dd1e95048600e841507b5046610b8219046208bc79e40fd879e0d2a07dc67f0c5503e62078b4481ef0a446d640f389d6) (ReplayFast.packedGroup 6 0x292208fc11f07ee180c00985f30d1e25a40b280b715aa390c01182d113023aec0c4869d8c663ada168c11f0c06004c2f9868f12d2059416880b715aa1a744df88d68d3b047c1fb8603002617cc347896902ca02dc34483d3001e2b545328a530c3e0ab43fb869d1a46198c138825906c2191c32084a917ce055c35784de8d3b2604469869c930302146ce469d83c2137434e8e428fef3b343198eca8ac7292456a85db0ac513761e38a6287ef047c30183f709ba008c59c8165016e2b544c0417f835e05fa26ec3f7023e0b4430183c7167213743fb89bf169e39824dfc013064e0ccc7268e6b04b20bc409a825d12663b3246bc2d1078e207c73047f78c062ce41fb811f11a61fdc0428a651b39234e1998eba8fef004c3018135023e13740f083c71e9a1ffc72188b31d7113766498a4887ef047c1688603078e003c00583f7004600744698a95154a26fa1fbc11f0c0607841e38013026a044c6048e1d14920fdc469411f8c06004c08f85f30d121a3c16887f702ca02dc46b80010042008c00e89c509ae13744fd83330a9a3e4c4f78859035e200441982f1147222f24fdcad51c95271656a8e4891af05941e38013001e235c26b903313da0d644e248d791ae3b1a4f4c2f11481271650489e915aa391c3198a5891af18cc4e28ec2823f1fdc30180130be61a3c1688165001e002c05b811f084e288400080210046235c26b89fb15aa392c4c48c1f0a9a09cc4f786c9035206bc2f38a331b0d2b5652483ab001629241348ae691af008c30180130be61a2446b4a218c06004c2f9868f03c20f1c0078a2109ae27b44008359141228e452f82f1000e20cc04189fa94bf30e45248e249473003c0058a65154a361a510c603002617cc344868f03c20f1c58f8a5f1d8d047e08f8a198042008c00e84dd99b633f45ba8ef2823f180c00985f30d121a3c0f083c7001e137426b903313da0d644f48a09023e001a504c80116b6126c3878e68823f020c1e3800f0c0627b41ac8801002617cc34789fb10660b9c17888bd14ca086469d8d87051a047a4fdc327066621fc6bc49e988f6192456a8bc316b629246c344dd91ae34a40f083c709ba2c7a4e2c1e1163e3b1c0c483331b46021440f48d79956292472448bd9c4a39a46ad8af11411227e294832c903f078451c434783c20f1c1a3877306e61ef43fe89fa8fef1fdc0118113180e29244e2480b8c0628823fbc1130c06004c2f986890d1e0b443fb800f1572135c4f688011012301c5248ae31bf6126c57d48098c66386a3fbc603002617cc344811303c20f1c0078e1909ae28623a3c27303511c3e16b8afc8b6f0b3c44f86b489bb0784178821d0fed0b5626b89e885a3207c01180211b722f8c7798d42833b0ccc2a683971f2627bc16a82d110a621643de88bd100205f4419837905ee202c404819d11ae13744fc85b71ec21c3c3198746903f37944d68603002617cc344868f103e2d8e6f68b5d9bd62d6e26b8398903f207c6dd8be91493002c524481f8c06004c59d89ad0be61a2440f4a4984d209b40fc8ef91e25207e0f083c71bda2d6c5a18deb103e29225adc54d1bd62d6626b880e8c231534308439b8756176c1d983450735207e26b881f1f252d4e13681fc969328c40904b439bda18cc6f44b3b8c062ce60098f96966f2d0c0f5492f925e1ba2599c25d04fe24aa449c21f11251d562d68754965b3e4c26b8e8a859b0b3449d4af5810a06bc57a8772964f0b4c0de4b1f9cce37ac7638a650a9a0ccc4fb8da2963b3b5c16381ee961f044c70f4b018a9a2bfe19989f7810a06bc4fb877295fb20043ec800f0b7d2bee0898e04948307840428a4091cb008447249a78dca269a57ac7ab02a52bce26b8a2695e30b3c1cb4ae3956a2b8c30f4aeb9d12314c30f4ae7868a013a571c113180d2a9646e8aa495c31a2456cc6ef0d692b56762847b1b492b461358f26958f044c70d4ab98226386255ac1131c2d2ac60898e008833077c20c443f83be10fa50cca190bd52a9e0098f94954b3b6459d8233015e085c0fd82b307163ccc1e14aa395e608d40fd8f3f03f12a765e5820695333ccc0304a9798723bcc6ad4a95822633d24dfc9bf024b0784790812494f73bcc135871485c30b844194a65801e2986474828f055904961788377024a081a45ac1df1169297e1998b4e94b71cb452d4a5d859e09fc5ea81fa94b70b3c35b420985e2082252cce4b14ab180c7cb44c383ba087c2614a5383b2176c1d981d70772178427c8ffa94a3096c526c327106529260c48d7c948b1d543714a439e9a23f2520cf4d11f528fe1788a60947b0a0c069488d967a223443f4a3b89f6054a51cc2f115b116be20484cd07b506260c485ae93ff008c4ff445988a2116251bc4411689130e2618b60946b11e423a85e69467144c23c8406945f044c6fa4a278226380a2e8c4d7004607741e382d70ba120fe43f883f167923464688832944b05fc511c327188527fe0ee89fe9443144c23b8406943f323c331c2870cc528661ba8a3115c5284e16b87ee941b003c005823b1e5919763a0865c940f0b3c0cb84b5027a05540a74a058c1a22ca2e8c5d10ed1280e0118e3a9403020c69d4663851a198a4ffc3c7115527f61e38f3693f705fc0a5883293ef1efc0bf4189801e409c14b847b031203b24fac1131bf127ce12b888d864e)) (q (ReplayFast.packedGroup 6 0x3dc0b287f71b811fa66e08bf91de6351a3a3cef31ac51bce7798d5c8b7305f4011845101ee37b2228c0f71d1a03dc47f83c71cd206ce2828978833b248c16b87e882fb03dc0d48eaa81ef03dc0b2819d036605f435587f70e8d06ce0ce817d0c6606cc07b81650d5637320bec19d08a20f1c0be80f70a9a004c1e385b909761a9449445b991fe21ea0cec19d01ee05943fb8e32833b06740d980f71b9106ce22885051f8a23fc011885910aa05942a687cf081e03dc57e8e870de6363a0cec0f708a2067447f83c714a62f6c6d985eb11ca3bcc69f419d91fe0f1c0be80230a9a004c1e38dc316b23d5c3cc8dcf1db61f6444987c51b9505f647f883881ef05f431980f711f22a8c0b286ab152905f60be83c716e105f607b8aa303fe05f400080210366135c0ce41b381ee23e452d417d8a9a23fc5ac8aa308a20f1c59440f79546004c35284510a9a23fc5518b5d0f9e1044206840f18d212343198505097a2164485884f10ea214c3de839d05d20b9c199800f15ce00041ea885b02fa06cc0d7846f01ee21244258f691f5e27e42dc4ae788a2153447f8aa316ba1f3c208840f18d211743198505097a21641ce82e7001e0f1c42a80f709ae059447f86ab15e123e60098aa3170605945ad863311f21a943558df291f32e0c3198023154611442a68165078e14143e78373081e104404286ab15cd03de0ff88f90bf6086410b80f7047e3b8c6994b83878e1144551802316b62ca45b8c54d066623fc5b84b5d878e20e2594c33311fe20e430285eb0ca2225c173893b1afd20e62a68838954711445518b5d170618cc5948de8970715341998aa311fe0f1c5b8c80f1e1213342d0c6890b412d76199854d11fe14147f684bd1e56153478886330f9e103c59480130f8a39b2594c01320c9242e1e3802112152a8e2288aa3165205943fb8db896530ccc2a68fed14bd2a8e19984510a9a2d6c5ae8fed1ccd2a563fb8dbc94b723fc1e38dbf17ea17ac4728ef31a89294e2a688ff078e20e62828838947317ec55148bf8d121bbc35848af9abe3bcc71846ab801e189c148860104b62e0c10c45a18ffa22fc1658a5b0e2111460b281a90026003c3fb84510b4238c41998db720ca17f472084d71f262164400883305ce0bc43bb8b848b4306a473d84510b422d6c2fe81a9002641940078c8b1bc6278472f87770c4e0a4417d8bdc88a3168430481650fee153447f81a900260f1c4578e311c7e0ccc22886331b6e354c5a7880f16b200845c286a50d5522be47f81a9078e22bc26b8b5b1f262a5474048af8b4218240b288ff03520f1c4578e8108a218cc6af88e50bd522be59480230b4218240b288ff03521aac51c84510c0a22ba228c87f167a09cc5d5838508a122be4578dda9473004c09a445188a20d145f38a3891130a3c6608b888d570ccc2a681a909660f1c3558a5311112bfe056828f1982095c1a2825d16e20bd2457c023078e278472e8d590c6622ba529c3331d66378c3198b4f0c0a397a444ceb31bc618cc5a786510402397a352c605026916860b287f7035238ec2d081650fee06a444484d716b61a9473f48898b4206a4009888920ca3ac2444c0230b4205943fb86a502ca168457f86f3852e409c660888920cd1a9601181a900263e4c4278f051dd621d409686a507b516860b287f7035238ec0d485a116b639ea2d0c5a10bee2ca426681650fee16840118a5310fe2cf41c2834507620ebc35681a706b604f43798aff802606a457f46f381fe0a3c7bf8f81048e1bcc3174a5394a62e82594c1a911fe2ca25d5c00b174b21fc59e8273070a3b841a24ba1802606a426b8aff8a9a23fc25987c50d570f1c3558e8315fe378a529c0130f8a294a5c4c0ad12762e0e1c1834494a715340d483c71d0635bc6f1833301060d1c40f8d2114a6397a2d0c1a900260f1c73f8b831d5e2d6c3198ddf1d6204d430285a11cb51a9620484410bea2c5433f862d0c52190c31f821b0dca097439686a503d61a7c72047f7949209b43fb4b85986629247114b83990a292471e4b2d87aa1e02594cea70f4a3aaa58fc77b11252bf63198e8895e312e442c837510aa001c0418ae70c6634ac6d28d79051e3bc2573cd271d7a36842fd8a53847e08aa469c54d1d55202e3198c7d1b2e06dc75341a9896606a23a3ce350c6638da364c7390c7d158e76d8f051125143672586331c8d06a630181a8884f02046b041a98a1a0074011802100263e5c08f800f001617cc09a88d313ae305c67c8d4f02ca109c139887f180a06a4364806f068a179c32083b10a26202c26f8af68a1b2b9c0b28013026a3e5c08f83d30ac6294c00988ff026a3e5c1e3800f1d1a3a2c57884d70c22216481984092052001c2028d8f0106143428984751ac21d1c2f34af1965a3a322b1ca490ba6158a573c11f13992b8e138833704b12b5610d8fd4952b3cac7fb4a65842a36d403c4a638582043a52cc25d13e727cc12c4a418cfe18b251cc3610c81288610d8b2891cb0f1c47242c9859e086c1644a09843e379a3cec79d01d1271626b82d70fde27b24dfc6770cb5235e39c86b691a7004c2f983d30016292413681130bb617942e9871504b2116c2b187190c8d1abe52486af0bca2f9a463c26d1e4d1abe1e9800b149209b435747f787560ecc46346af8bb6179438a8c9e87ef09b465e42d19882) (q (ReplayFast.packedGroup 6 0x20c40f422389ae088a166ce3b16b63aa20bdc17b1d8a05ec2fb86c11d4e0f3c16684d70d4a3b0a166c3331f260d1c42c8da110020b32360c3330bee078407b8ea71cca0f3c178839d106613ec3ff84df11ca349c6ba84dd010a25ac0208da08a0706bc17888d0868f0ccc2a6808513e105ee0bd84d7068e3aac76384ff879e1f121a3c17b09ae13342fb80f7078e15341998633169e073c7338ea9079e010c111c96b008635dc0108083068e34a40ab8429047e009c53241cf8d122b6445f82cf0e5a0b2c3e3871082f717dc0f080f70d8213ec0e7817b1d560f3c02184df1a5600744f6890b044325ac6bc417b8c66140c27f81e10a9a0ccc7c983971ec2214c42788590eb60d4c3de8eeb100220cc0a5890b02f5073e360850309fe13ec2fb81e1078e073c7558e69196232cc26f82f11a5600744468d7901063cdc40f8b3f088a110c19783290442088a0e7c1e10f4905ee4f7817b000215f41ee83db0926073a360c5f702ca078407b83c70972216442b85eb0c661b0475583cf008625ac6bc802120521b464448da48d83078425c8857078e17ac31988591cd20bc4485888d1af11abe0218f0c89831a247fa446d937e0bd21eac7390c8d06a633f862882eb1ce40d440f781ee05d46e441a984e6191a0beca7b1ad903de0be884b01ee004c60786ae82fb05f40ba80f7002611b20bec3d502ea36e40d4801301ee212c0ba84c102fa195e6078de882fb008c6f3840f043e225439c8c351eaa03e43f584410cae05f432344c1804607840ba83c71eae21dc2b18de687ab212c0ba80f700260f54236cf651b890f560d481751bd636e46f384d708d90bd676f8edb0fd6288410242d1867e2f72108c8e9051e02b41158257067e08f448e41b380463daa0d4c1a902ea376a0aec15d098105f612e892a82eb05f40ba89cc82fb004c07b8f6502ea2bec00980f71df605f40ba82f1137626a44ac883482fb05f40bac0f702ea004c77d8c0f04221abc719417590960bd41688211099e135c28280f700261a3c7b285f3036600741ea88490f9e1e043ff88310f5605d436841b383c20bd41e386c10366103c4d4883b106205dc3fe86d190660bc452f41b383c206ca360c505001612f43e7885110b2103c76d88010de505d629f868f02ca0c9c0ba872b029e1b443a5874d0d820cb40e28a569097004c77d80f68fef1eac3a3c17502a5084616884d705ea141407b800f03ba008c3fb874710963a1c20789a910761f3c4158831010a05cc78287ab1b1e054c14782e70422095c10d8b869097004c2fd8f951d151d1e17a87f701ee004c77d8e510e8e3a1a3fbc01301ee3d943fb82d083e714140f984bc8fef1fdc07b868f05ea008c0ee84d7099a103c4d4883b0f9e20c441a81770ffa1dec1658815059e235c73347f7802603dc77d83c705ea008c0ee81b285a31fdc168483991fe242a3fbc0131eca03da387c40f16fa26a2168c2d10e1d1bce72284511cc50b4637982f51ebe214476f89a910ae03dc0098efb11fa0b4471446f3802603dc7b286f28e8f008c4d48f5511291bce379870f85ea3d7c4288edf135203dc0098efb1d0d1bce17a85050972214476f89a9078e008c0ee80f700263bec0d9c1b31cc51aae1438bde85eb004c07b8f970c0a06a472c82f5004600840d486f305e20bd40118021035222345cd8a491aa510fe0ef8a4285eb10fc04181a90d5631f46b68ef31c76278417a46f3989a22ba355c0f70352004c77d8ea4887f10fc1e381df1e9a06a463e8895149238ea21fc3c7035203dc0ef8f4d00263bec47e8e7e83a3103c0cec21f025d03de0ce80f7158d067607b819d00461aac0e880f7033a008c21f445185e22aca0e8c1a901ee067401080230e1e003c379884911fa11443ff82910c0207443bb46f3833a008c07b86f3033a23fc41c470f801627d453d81131a911c2616782c7153907461738a50839b0bec14c8218829b07340e8814c85eb06a473d419d81ee067417a86ab8d56275a17ac0f7033a0bd421f46f38c661bca21fc6ab138d0bd60ce82f501ee004c21f90650e121144387840f12020fdc513470f80263ddc2fe800f07ee1ddc14889a10d9b1b3483347098e120bd221fc2f50a0a067407b88ff002610fc35286f30c660dd43558af28de71aac558443f81ee067421f84518d5628ba0cec19d01ee27320cec0f7135a1bcc22882f501ee004c3528605033a18cc07b88ff078e1e643878ab8833b067458746f385ea03dc00986f30e8e06748328ae88fd310243c0474785ea004c832870985e203dc4ac885912462ae2379c0f715f610fe07b843f0c662ad2355c1130fed114608986aa85eb03dc0bec1a913cd03de07b86f302fa008401187e882fb1bcc228817d05ea05943558b4285eb03dc0b288ff001e0f1c2f58799112e1f646c0828f015a1d1c6608345070e1fa417a870901ca021c25282d9046637023a3c00f15fd1bce379802310951bce0be84510e8e1bcc425c165096603dc05b89fa8e8f03dc74646f383c603dc0b286f3010a020c6bc8da5001e0a3c0568cc104ae27541a2838304ca0e9c7df82f48de703dc009879309ae1a9476345b9881e2e8c44a445182fa03dc2dc845100421fa4424874711fa38b462486f28e8f318c3a38e3690933d5442b878107aa3d7a41cc505078e17ac1ba8f55165911462dc817d08a2) (ReplayFast.packedGroup 6 0x3aac63e82a10c0a080471d826d037e058c19c825704160462100c3c704461ef4755868f18fa057475282a10c0a078404287730ffa1da4782835910b203dc2e88ea90be600340088c8f0b7e080425d879f0a7e347c80d866305a10b3639c872285430f1c1118085087e3962111c223045a365a111c15d01ee0f1c11185ef1d4a31f46cb8e59059a38ec7798add1ada347c0418225167d088e150822305dd08260f0820885df0a8463e8eab1c76396419986c11de635b2150c2a1059b39640b8c2f102e10a860ae8ea4844738ec1118e5884832b2432c8120847b102451b423981ee3c32100c1e1010a1db43d384cd035e046c16782c7040108d620a82291ddd08b6302803f051e23a440382cc8403090409f41cd843e2cda08dc1e1010a1dcc3fe87ab099a06bc08d4171902a087c3f08b370ffa2772017c02f14f5058e7cb800d1e4505760b8801d0046008400b815d02c633f411a89e303f22d7c78b876082c705c40118021000205742fd8163024608fc33482e70a0a0e7459a827f04560a4472581cd035e054c3d48f7313b2034a0e6c03b176634dc1cf866282e30f1c0b1815d08a208b4344820108221e3c2668ad905c605741168163078e114410084110f1e133445f868915b20d9c0e681e102e20a846c34171845a05740b183c708a20804208878f099a1a2456c82cf0a0a0fac1e9821102e21f52108c1e1114107362fd822b007e23a40e6823d0e010806377868903c217ec2828b75040234ac7cb8011042233840428af50f260b9c26686db042e1d3411c8fb284031ef41ce820119c108b622883c702c605742fd822d046a08ac17784d70f761e4c0428ce085df17ec11a822b1956368c1df87bd1eca3b1a116c45102c6182406c8505045a135c49187bb0f2621645b98b7719fa0b5c177422d88a2058c0f0815d0bf634a4208822d1d8e3e5c00882110542368a228c3c702c607840ae85fb0a0a08fc01d8b350cd208ac1738af5073a2f0c50f8da4860f15341b942a1810a20ea116c54d0f9d03661e380d903e505760b184510c12036400e80230042005c7128f2514f6334a06cc01d0046141417888490fc61ffc76b820710663b541508329060e08b43f687e701b2201416d892312022144206815c82e31bbc34485f70f5e1f6440081ed02e2086c173824b0c5e1b7c256852d08750bbe3d787d9100207b40f7817105960a9c17482ef06521f2a228c3c702c607cc22886890a0a059461c8747010a020c6c48d5b0eae34042088ad11c4a06cc26688bf15b20d9c16782df202e1f1c3eac8350f011f1e3ec880103de0b2c12ac25d064e09523abc689187200e401280ff14f638943ab84cd117e2b641b382df202e274a3abc0ff004a00e42828f5f111e06cc427844108123c142ef8b6d00f11d1e2288689078e058c0f981e11e9a1e4c3ff84cd15b20b3c17182cb1c4a0c9c3ab8ee683e71414178874703e605dc0b988668e8f0bc428281e10ee60dcc3fb881e88a3058c22885050e8e135c49187bb0f26214442c87c71a011d1e3a381e10a0a03dc6bb8d290faa104426683ef0f9e20ec41a802d102305dc0b987af10020b2c0a7880b859e055409f47d58a0a3d7c3c98851109e21643d38eeb10020f6c0b8841105e234123e3c7a710020bc40b8c1711065114601381630e8e14143e384d712461e4c428884f10b202143d38edb1dd6200450983db08121f544058451152d202e01c8e251aaa0bc4408829a8fab36242288d868f8f35dc41f8e668e8f0f1c0f0850501061dcc3c983730f56135c73382f10e8e1b0208dc9f70236281c16547bd83c22c023d2c04314c119a62fd823f0cd11bb601f82118bf60842311c27f08ba300a2b3c21d0ff61fe476d8f050406159c4b641cf83c228fa0b1c163068e073a25bc0430046135c16b862313d90d1e1e78efa839f058c63e85f7039e38ec1a38e591f2e0efe006801114710d1e2fb822385e207847cb800d02fa1b0447283270fc61ffc12d8a5d1da9073e011816318fa1a3c2fb81e1078e3e5c0088223036a0b346cb808506b21da43b98859114e3c143fe83471d52073c2668ad9059e16fa1a3c4d705ae1a8425c83bf1da90b36115828f039a2e4a111c1630046088c75481cf099a1ce445f41cf8966073a111c6ed1cb1073e377868f0bee1ce445f84c1059e073c17386db0dbe1d2c2958514839f008c76a89310ffe09740bdca310742191a0b1c16302f617dc75583cf039e419476341cf89ae073c3ff82231cd2010c511883311660b9c58d8e4a84470bc424d8ed51c960b3c0198b52839f078442b84b909f6137c33d8d2b096e36920b1c17b0bee058c34481bb0d12059425980b7066615342fb8c7d04460b3426681cf0be606dc616880b05c306bc48642cd86663e4c1a388591b2e200417042238dde1a2419985f71cb20bc41ce883309f61ffc36f86d910ae1d4c7c982fd099a0c4c56c4163866615342fb80f702c60f3c16680430446010c1998f9310b220043ea8832859b0ccc0f084b3059a135c73382f1073a20cc27d87ff09be19ec694859b096f021426e42cd866615347c9834710b2200441982f11cce362423d867b0082055c58684fb1a02102400e84b682c70ccc75482cd09ae3e4c1cb8859059e2004419816305e208d472c46f386663e4c1a38859100220cc1788d8516b6362a360c3c70042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x812455c41f1f7921360c6818f064e2132453c00710b11d163a283728737174c1cd46c7800e1b1a450c00b0ba607540eb85db009e06342b0414583aa07640a289911306052c4cd4145828a2b340a38a28828b05240a28a46912f174c2f2848103aa224c4cf8ad7028a293a3eac8970faa319a44bc7d518e6104c5b5489398fa11a4651488b8fd6001c41a433583b6075423d8334911307544c28a2a90f7174c0ea81d70bb6063c0c683430abd21de1e58c9290d3202c3eb486791fe2f3a3d4c8ff0f51218647f89b290bf23fc472448791fe121a42dc8ff15e9215647f902890a723fc462484f91fe3b9a425c8ff112d212647f8854907723fc41d445191fe1142422c8ff151520be47f88aa901f23fc407437591fe0dd23b6c8ff0ed91da647f87688ee323fc3b8477391fe1dca3ccc8ff0f31206e47f8f08902f23fc43b45eb91fe17aa408c8ff1ead202e47f8f4c800f23fc003480591fe217a26ec8ff09b91fde1e987f58bca176c5a047f385ca193a335c68f0cd51fb6114822518251f9e01982e30c9d1f7647f89fc8fab3f3c5bf841119091e1627884f50bcd1bae3c286ea8f9f0c8c15d824e8f8f104c30c8c4b07dd15be207856e8f63085c15a82188baf14ac2c385e686cf0d9c39f45519c22234c751430f903621842a840a986d202a418785d703550c3e054830e89630bf43028214821b12c408647af867a096a24ac6070671098610f8023081e1ec462787eb0aea20ac2b98f0503da0d3c212808d092a0aac22488450fea098233ec3130cf91ea61e58f4c8f3f1ce480d87250b4e15fc2b040d98f1a28c402c80d907b51dde09c813f0b1206aa3b0c18900291d7e2fc85f28eaf15fc2d385e68e8f006c10e8a9103d905fe042817e85430a5415047239c1e1c0674a854d1d39120e6fd8e4b0a9a390a0e3c483190616cc0e38f8483f700dc0fd46f39cc239a42a68e048da303944a880e88b1f163c0d5410d858a0432360c68d001e131c004861088970e2c15c83c283bb008c0ee83c70895198e33f86430c7e0dac2c3873e844f089c0f646118c223ef2309ca0b0d6918461f48caf099106ce26b81b28ba3086c31e45bd9f7a0f942958edc8b3706342d481928acf0b8c0fd44df83421cba1bfc2f104da27ca1bcc6050cc5077e1bc837e80ff077c03f445187923d321b9c3cb06e510961e49036867300ec552432d807616f2134c03304d10bbe0208a32858f18043bb429b8bf2109214cc03905350846015888a84071a3455e41e18bf2137a0dbd00b036d06b6161831b048d05de178821d0ace20cc193825b04b209fc12e8abf040505ce301813482c706b40c6415d863a0b920a7c15110163b5206cc1551e81034e0f080f7078e058c282811b01b2053c20789a9121224043e7882b105e20c441a84d3099e15244378f730f561ff448581731372000400b801d05ce0ba4069815d007600fc670415d899a03dc00a85ef042e0864552821b045e33845ba8d290c320a643728fb2829f053c00e8021002e036408d815d01ee05dc00e803b16fe06fa0bbc0150bde2a9453d8cdc829f03640ae814f045a367a0a7c3c702c6078408d850502ba03dc04281af0eda1e4c3d384cd09ae053c75f815500660b8c09f40d98236058c28281770042036420789a912021f3c42488310ffe1eac4dc82f11ab62b4473341778236058c0ae81e1078e07cc731840f1076020c54b411b82c614140f080f7078e046c20789a9121224043e7882b105e20c441a84d3099e15244378f730f561ff448589b905d208440b9800100460074069822d1b0d05ce28287cf121213340f0883b205205cc0bb814f05960554167822d0af634ea108c1630a0a046c20787cf135220c43d587fd13720bc40f088351216242426680f71c4a356c011802d102220ea08dc15d0236008c722411b81b2058c282815d03c20f1c722822d1b3e021457a879302360b1c10840d982c603640ae8e6281a740b428281af01a6053c3f98461065a2674309875f10d10b4601d896a81a714140d7881701a6053c151832d101a1274309417d879e3bb20b1c17d079e058c00b80f71f120b42164c1fd059207e2168c17d079e058c00e8021002e03dc00a82d114f600f45af81be85a30f3c00b8015007a0074011802119ee20fc668417d82fa058c00e8021002e0b4417785ef00222a9453d8cd8860f0a44300821485a3280c0b1417d82c6008400b817d05a10bbe07b8d6d04d6005438a81be85a3058c01180211c4620fc6a942a185160f0a100c2f113e5058e100816280cf019c3ee42238d1603f2100c201079e3d9410080430c0e0f3c1e3822306b21ef44f684d70541088e100860702ca1b440b282010c0e0f3c1e382ef04460c1c27d812b08121844168422380860f3c07b808304450bbe303816511110b4644481351b4508061e382010f7a180c1e782d11f2e39a2168c3c713d1080630183cf1f2e0802111c96b1a75082e4418d248403180c1e7820104160ccc7348da50082088c150c1351d8d088e07b88db1e1a392a105c3cf01ee082c7348da50d820104110420b8c060f3c09a84b304162f0c6c4859b0d821bcc7798d3a841701042a681e10416135c5ad8b5713da1ffc41982f1121622f2105ce6705e21b044468d7684030f3c0ae80f71cc6367c760804106660054360802d1ae5058e1e382230f7a) (ReplayFast.packedGroup 6 0x84403e811b11ba005c04e864e8097013c0ed81d916be0f041088076809307540ec804d0092012c4c1407787560ee41d983bd16122f8c2f085d30a2a2e6c28280768127013c03283cd17c60ee41d983bd07560ac404983c1161214145cd8603117a026e089887a8127005c02785e10bca024c1ef809b017e10f41e088dd002e075c0ec813b027a003c7f4809d83e2005c5f183f90a0a30fc04e8c5687f3005c5f18c33013a313205fc4fb009e17841dc81d703b20f0409d813d02260b8c1cd86fb0d1e29fa04dc04f079a17841dc85e507560bf446e8605087a0f0402180be8127076c0ea81d70136251404989b68137076c0ea809b011e2552158c06507f20ac425f43f980ca01dc158c04f079a0ee41d983bd07560f043ac83fb07f202fe1fe88bc80ef2f8c1dc81db03aa0eac0ec8957130e01245af88dd172e0bf45ca82f11459019600b804f17c617842e983b903b607541d983bd0756076460f801f00362e9c5af83c1042201dc5848515134210242828781105620c443787ab00ca255c0a98987060602fc10d821f00ea00ec5ca40bf8c2e186424e82b10a522032032c1d9009e076c60f801f00362d7c10889a107560ee41d983bd07822c245d38be3002e01dc2048781106a1dec28281d50bc2174c28a80651fd20924470804f17c6005c1e68b8b035e3fcc5c7406583b6019401d8039172a2e2c10f8127017e257a2edc4cd1ebd12fe0ed81d503ae255c04789bc80ef076c0ec807d1fb201da08dc1db03b2002c0078076809f176c2f2804f0236116a1f9c1131105046e027802d0fea1c52027cc6d009e005c0118021003a025c5c88b5f172e09b45f188dd172a027617882c8812f076c0eb80b2812b1414402404f809e07540eb80950226287443d4095980e013c1f9811b00a2020c5f183c719562f0c0d78095012e09b460f884f05ae314a04ac1db03aa075c04e89b7012a255204ec1db03aa075c04e80991289046e1ea808304da09745f183c703ae076460f884f059e04f42778c930236314a1f9c3f3173905b628288a6812f076c0ea81d7143626ac04b894e809f07540eb804f1ff231b41e3804f17c61f547e087ed0fee314c25f8c39103e005c010816d173912fe4ba8fc10ba6075c1d581d90eca2dd426e87ff10660b2c17382cf0c0a1a44327813d001212fc1638a448fef013c43d87ed8226013a3eac1d503ae063c08b80f7192515960ed81d70136024c4a4404f8ba60ecc2ed83ab068a1594027459d802e3dba1fac4fb10890fce016816d83b6075c0b643c1822a23fa19ac18d031e0c9c29f88c483bf14fc485416d81661fdc38a41458bc2176c7cd404d83b607540ec8953009a24fa028c3b903b607541de81d911c2014401c8f53028a077c0b683f52005077e1da81db00a20764629816d04222f8c0ef811f18d9077e0ed81d511c2076410881df079e00e4072827f002a0bc41e088a083bf2f646188c3f023e034c43d8bfc82db014401c8990828b014401c81451321059e0ed81d9005610cc03b414583b6014401c81d908524002028c145068e076c0ea88e11872076c0ea88e116ea0514020833501ca039c0b387ed07720ef4127827f02da077c62983b903b607541d581d905e20bf44c58a1112b6051c0288a7107e625820efc3b907660ef41d58b2117ae006c63b892a82db2f8c64d8b9d04fe006460f892b04ba080462941678bca0ef434383b9049e076c0eb881d0bca176c136864303f200dc22d414596ea076c0ea88e10772075c1d983bd075631f434789bf028a2f640b6824f1642104c112895d1396059c5eb881d04da2e3404a8a6682cf2dd463e83bd07560ee41d9814502da2c8420981db0d1e26fc0ea88e1049e2f64112895d0bca059c6078687150e0ac40ec898d009228545f88b55017622547aa82fd07de1fac4a8859d0caa077c3a3834f125505b60b38efa828b059c77d814482cf00444c8414596ea31f40a284130d1e0f240ed81d511c217842e983b903ae0ef412788e90faa27544a389c7184a006c4c78515143a302c4bf876d1f82059c0b68a1692ff076c0ea8edb12fe081422e906a931f263c2828cb709da0f5a4c7c1db03b2263a4e3c9c70fa9263e4af8051131d27563ea83b9077a093c3f689c7806e3c8a0a2c68f137e31f45ba81db03aa23841dc83ab138e275417e814493ab1a3c4df85e10ba60ee40ea81d7075613ec28a8a1d05fa0ee41de824f03b6075c4a88a6f0fda20744ea82f1044a316a4eacbfd172a006404186c6938f1a3c4df89c7028a174c2f0851513a70f4477d49c783b6075447083b907560bf24dfc5e10bca10f4808843a92eb004c1e8887b12e907d640581f49323174c0ed81d50bca039c4c880e492eb174c2ed83d10ac1251e0ed81d703b2251c028897493771e1c3b449b9843a3f8410349b3810a1ea24d0cb9b003e306a4cfced71e860fba4cdc3c9130a08124c8c29708fd261676d876c8fdb26143f68c4091d330cc4748b66930b08741128c24914f0f2c45349799dbe20424acc02303d9229e45384bc92a317841dc85e5077a10f412789608d8f0f24363434190160d02494c69307a23e3a485c1d503ae063a47fc1d703b213b462f48f98bf62a22474c413188123960688f750409234e00d821d11a321a40f646cb89ae1b2a462c1d703b20b3c7ad8b06917b3e5c1cd48af843a)) (q (ReplayFast.packedGroup 6 0x17aa2dcc5f50b711f3e1718f270ace1f3c35a494b881e1b1a4a4c6df0db60e243aa47b18f62086479981fa928f068460c49458d1a01224a1c44107a9250625084af01cd225e20787d514e9100e20284030856225a49fc04311250ef625483bc923b1a4c024490b803626e22a2c4770a89222601e8b511112100a06ec4a501b923fe2fb8ad486cb0f3c68f42e586ca0b92474c383071a0632357c3cf0d5d155e207855691bb17747d148c58016002445ec6030a22132c2638407204616942bf8f87017d229e31985ea86070c0c0a4815886770d6c19d48a18b4a127c05f41d9856a0edc1d481d8912f16ac1de41578056078454d869702ae14ac2c285ab085602fa0a7c7ab0ffa053a3afc3d70bda101a2c3c6ef0d122b842c386b2866b0cd47c745d9879e1d7a04bc3cd086600ac54d80970bb1224e5468a9f083e22262d587f690f702140d785052039037606e864a8187030c10248778c0e2be20f9c2f905f607ca2b3c0330acd21361368f23104f096412b81fd1df20ad40fd481d8542235236ac4130daa25c2385c70b00ad20365db8b3311a91fde01a83e51f7a127c1dc47f58fae25623f9c07b00ea12bc21c47ed831e31840c947e7805a0684382817d18c2063a3c2c25d0f091f5627d8b1707b504ce595855d068604cc0c9478584b2095c19e83370f090ec61d883b705c91ede10f89588d372b2461187e30d362e8a188c229082607b43e98edf0f1221f41f787eb00b2015c30b86190a360c440ac864d04fa3c3c3db47bb89ca02fa3c2c28701391dde2768b2a8eb313bc5954757966204ea393c7270275030e06180568e631cc4058471584ba24ac73046fb8796020c00c877287270adc7ac41c5872607121b3c2c3062a0272048c09106ce0db40a046e9895e017c0874275807609d2360c5a509091a662738ab68cfb14b405f41d78706075a336c361013914de1e88013079a003429b81408c5b0f442d3855e8c5317bc3168629056a193e191809c8c4b0cfc04e461f868a0e1459e46118d1a13bc1eb45e7858618947744565885e3ef2098c43b08f204c2290c5210ac907162da81c480c7018c7c045e58b0a129c05f43bf8d22143c26541fb86b60e1404e419f8522096c30082c70706067a0fcc0370086181c10a8af903f607e41c583be8b7319fc33644eb804616e2271c4e3017d0e6e275839a8bc300740108cd08baf11a414188e48ba717d452045bd9cda08a4715456f9bd636e416b8dc88acb1a6c18586e88aaf25e43f5454588e602fa294c97907dd11be245846e8093045401a84ed0091138630381692046169405f44bf85e2127676b8a7d02a511660d48fad180508ee3198698846f08dc11d809c88971a3c4a5442b893e0fee21583e487f30ebc18d87768093012426343c39e860fc21e0c00d0be501260248610877f012454c42a180920a821dec0490b790ee60248784876701242eb43ab8092112a1cdc0490d810de602487568677012433e433580920efa196c04908b10ac60248a38855b012430f42778092292213ac04906f1090e0248a34842301242704119809204620f9c04904e906fe02481be83e301247dd41df8092405a0edc0491da507660248b9283af012448e41d580920ab20cfc04917b90186024806082cf01242ab414b80920cea0a3c049033d05160248bee823701247ed40bf8092179a04ec0490785026e00e87ba812f0474196409386ea20bc26680171f79023e010856e80fb09dc16181f880973bac40b40498096012203bc3cd0d4901962fc8f5c80a30f347b2404f92f21e8a026c3cd149501261dc83ab00ca0bf4024804f079a2f8c2f085d300ee21dc1cd80511f2e1a3c7bb86030a2a01345da8bb1177e2f240f98bb880ef0f040274065809e0f3430283c11179013644985d30bca12145f181d91112225c0a58147132901260278049002e115c04b404b809e0f0404d40498092005c02783b90766012c026801f00322d940b38a9b001e13dc3f9404d8096013c5f185e10ba60ee40ed81d507660ef41d581d91722006c5af83c10422059c54d803b08662c244d08515007213345ca807d0a0a2e2c10d876f1ebe209c2a2404b809e005c1e683b903aa075c1d983bd075607641e0804b172e2c242fb88bd02260cd47da404b809a013c1e08017079a2f8c2f085d300322dec2fb804b117a107c05f8b6f0a2a027428280770125012e02783e7099a0f0402683cd03aa075c0ec85f7117a044c7da82cf031e063429f83270095013602781db03b210cc121807c809301940248b9d009e0f041e68be30bc2174c1dc81db03aa075c1d581d9009a22f4302860305fa023a026c019017e0132047c51500ee024c0a38977011e250205fc01703b2075c089813b099a3ed4167804f07820ee41d582e705fa23745bd8b691daa1ffc42b81df0975013600b81d903ae3ed4089813b099a0b3c3f3804f078200645f185e10ba6076c0ea890b031a14fc193804b0422145403b8565012601340a381451325024e0ed81d713be023c4b1407797c6076c0ea81d703b2052c4bd808f1285012e5bd8b0716d1012603280930092013c1f384cd002e0f340ea81d703b2012c03b83c116f62da404e8b6f0c0622f40898fb5059e213204ecbe30bc2174c1f585050a2a12fa03bc04f0782076402781db042217842e98515097e01360ec804f03b6) (ReplayFast.packedGroup 6 0x1a4402444cb8c0e131c27084ca92ef1814831851109c2131a1ffc01b07fd0e8e21081e8834f069c1d1404b878e012c1ec47538ea6007c00c8cfa8ea7354400d8cd68c9f089430b42318462191615084598dea091407d4231a0ce1d443a98fad08b2027419185d2845f08bc118809c86db0aec32742898f0229dc7af41ab83560db4138864483f70f2c74a406185120a4c03081fb04b10b6603482d8820702740ef803902061b42270c04309c1083e2c1820f14e51f1e11487c692bf2f7c04e494784fe2f7a4a0c2f1081e267c53a827f106223de556825a846f29640e64217842e0864146823691af13ec30848c587a21f1245fc011058d21a614189e51eea2de2375c1af0a0a054a182c6a106de0c1437544d989b210341ed47358d421a7c1a987348eb71d6c3ae869e8cdb008c24344df8fae1f8c2b4444f91ee24e21ffc86912d90f8e01684de841b00c422783e282f308341ff80410bf200f40bc824e870b0e1433646b7879e3f322eec06d0642043c2ee8f7e821712ac085430d8a5a14520fac6b70c8e13341d040cb810a0cc2064c54b0f39031e11b8b34818b0f24062849d02a630f43d580c90ee503161e480c5106a0fc406580c703e903163bd830d018a3b5a45bc6070cc9163e01a84f7156e04f409f86b90226115c2c748a188122f320dec4650379226620e85090809222e4dd80589113006c00f8cd48553022415487cc904f10744ed48218a620a6240cc3211f8d204e2a68e8c8ba30b9c2e848078ffa2812143c27f050e0a3406680ef0d5a283404e47e78036339a3dec7d9163d039600780ff11320e1c07247b181fe1ab23cfc13f027a044c2c647278e4e05023cec2d70b051d862ff83cf1f291d2e00d88b68e7714cc1bc46c584b60e7c0ef41318a3a0f7c43c8041026113862bf8f8709c110ee37785f7049618bc256843a8b9f00d456145b3806a044c0d086c5031e173c2d98bfb07fe01947c6471f85be0aba2c1c229003607b2048c58301211b1608987e68263173c09844598bde1162361c3c91115184e3cf80788abb13cc30940df8aba037a2dec1e30b791ac61e489768d0301043b0467987961ef2108c381042119962108888833f189c0cf44e180861382330c113128d0bce01682f28bc3008c2f044958052125203ec03700f9179601183da8b6b17fc56941a98bea06a219cc0290671075e30081d68b5b11ec4af45a78d22231229ec5811141147629985e48a0f160c33c44b18bf632e2177c60305dd12a60db8c2c890f0f24243446f8dbe16b436d4071895e01c453144039ece0d3a1d8c1bf04ee005215cc5051089085601b879d165d03b6007800b0bf2100a073c00f001603b4073821505722c8a02acedf00aa0fba10ac00f12822c920ebc00f058e0a4465e8215100e075c12d40559db61e9c0a88055040d0ade15b8c050539094612881cb062a3e121d5c5ab0b5a19d21c1ccc703e10c7e2c9831e86cf13cc03c43638e721aca196c3b107290c7e237856d151d0c0e4108734857312ac1f242498a6604fa0e2c3cb0f52204a0c5c51d0605060e283881882b7156c05f414b9b2603dc6ce407991ae01e434587390d620c7c055410d857e1a1a055c36304ce027419f872504b60e44030407980f21ce434580ab0e4a062c16640ab80f2198400887390c821a2c35888d7063e056c0e281430156052c15c8aec815701e434587390d620f5432084a90cc21cec00681c50e52060c00985b512f501e634587390d621904330801111ae0c7c03c80ab0d8a1c92055c35b07060eac1b384b080f3235c34587390d620c7c1ea86410cc202ac086807881570f441e784a90e721a2c12480ab0e4a0cb42d2897908fe1a040a5432d802203b407382b703f502ae25483cd0b02116c1e880110026056c2d3871f01ce1584055818c84930044166901b02b60d6c1c480ed01ce0adc04e410d87a20f3c297902f0d860b3203cc7390e9622fc33080110bde0f5439c864109521a2c35888d7063e01e416182490d0e1ec410c86650e4901e634587390d620f5432084a90cc20f3c1e6810d0022003403c897e8493003439c8641104e0922086c539087101e603c807b021a14f4196497f8cc20f441e6800d07aa1ce432084a9050a25fc2c0845b05e615824bfc3d50e721904254868b0d62235c18f82cd20360d6c1c4809d0d022f9a3a5c6610bde1a2c3a586e28cc31ce4320868b0d62198430d85f28cc33e541ea87390c8212a45f3866104ad25ee05f853d027525e62c085a50ac125de234863312f20fc24a7c6030a220ffa17dcaaf129d0be617d82f901391c9e39384c68bc7009c2f147d590521f522e4c2d70b9222ca4baca3110ae0b524b1cab7152612841dc49618542096c5ef862492bf01045864899807203fc368479d9e46179c79c434f8086181c10a42f3834202c2175c01b044a104c2828781025e20ac17982eb0f0e3c14437805712e207b430b82a911320d3c81d4403883e100a3c8c7390c810f763ce80e682670f447f840df87a204cc1a188d5002a065406f895c814b1e4477580a507ba065c80c495d871e321a395c55b0e55166e009859a84930b0c12445bd92ba16f4681495d843a087c698495b9bca236c742495788a6113405f495588ea010420d840091af1a2c46b49538796205a166c68b05992546234876e809f0f2c027494f8792))) (q (q (ReplayFast.packedGroup 6 0x255c02b88df081204a40bc416b80fa00141e58003016a0974135892b1c8504461e583c902223a8a0a3c3c703f60f2c1e48ea3078a01040a381890d0211ec14b85ad0b6a249c16c80e8828f0f2c1e48ea300820f1c0fd840107960f1c0fd83c91d4604a44aa8be707960f24751807d000a000c75a8f390f4a190c38a8e42828b3c143bd8568821b00c405c410b86660b2a03ec14700f9033e250811a80fb01f41e583c91d4501f60a28147000a042c34b80cf021a3f7413f834f00fa19241e58eb51cc2348c11289190caa194c12d891512360e2438b8cfe828b033c002863e821b09fc0ea807d079604340208145028f028c08541459cc20a0c6ce410d821600140948697151a072c002807d0c92085408540cf821600d4085800507ca042c03e8649019e107c4a38ee8819f001408583e90792033c085c129078e0f2c74a83c91d2201f413f83c502160d3c72a82831b2601042d38f6e82170f1c0858e5504fe39cc1e3810d05e2374a086c21b040e23dc3f0410b878e0f2c74a83c91d22042c08a84ca80fb0f1c03e8e99078e0f2474885ff078a17cc085c3c707961a4474a407d800a2adc03e83c9019f0f2c2768ea280fb028c13f807d021600141e580cf1d6d042e1e585ff1d6d039e1e58eb4819f039c33840a389da001455b4099825204ac0e5407d84fe033c05180a1000a04a44aa810d0d0e0b0c162807d0d2e0d3c72385bd121e244c46f80991aea00c439940cf819e0284002810b0252080c0a28ec30086085475e8e651bd2391c46d8e88828b139c20390230d822642085c10b0bfe22642da8005022211dc34c80be822304a47f1410b800a002427683e8819f09fc05083cb1d6e028c0858009007a0a1412b82bf07963ad413f83c5019e0ec4128410b8bfe0014094840701cf11dc4b140cf8796348c13f81f911be2cf44ab40a3825219ea050c005083e0f940048400800b0f2c1e480e70222051c7518d9d02521074050841f151a019455480091cc222ac2c2800505063adc23b80bf0a6a06a2002c3cb0792051c75180a1022204a420f8065000a3adc23b87f6800b051c1e583c91d46044409480a115523984032845d0bd200147b982810fbe2244102865b043619dc7ee400587960f240a38ea3014204440948a8d001222ac20e806501ce192436085f91bca11740f08d9d000a03445bc89570b66384a050c1290796051c1e48ea3022202843018b508143044422b83cb028e348c75a812907923a8c08880e70216255c051821b014219dc161863b019e102409582430395033e00186170af2015a051c3cb0792051c751840502210286073810b0252051c4ab88eb022206441ef88e70a2e0f8420488ef079635c46918eb51b3a325464883c91d4611041e380050006086c02b80a30f161e3415587951ee6221405086190aee0d540fe816908ba051406780d111da165c1be816b0a9e219443186dd10ba1b9c26d41fd8436051c1e584091a46039c4ab800300ae1e343f18005088235c4051825d0ae239820c8c0e70216051c4ab88ef07963ad409483c91d46044409588e30c16183c46f81cb064600dc1f3824f03220aec0fe441d889a0442202c1f911bd051e2708111878e374c1e383c91d22044430383cb1d2a04c61e28fee82230f1c7398111093e04a41e58e951caa20fc22d85810b0a2632088c131078e0f2c74a81290222003c325845b07923a446e981691caa20fc7394111878e04a41e481111d2104c61e383c91d220f2c74a84a7129d039e09480e7078e0f240a38e9108f20104098849f078a101428e81150c9621cc4b7845a880b0f1c1e481471d22010409884050bda0f5c07383c70792051c74884790262127c2c287ba880304a4546414781ce127c0948131028e11f4200841d0baa10bc43987f702620f844c98b12885f0454098441d8262039c29e899088031614271414781ce04a40988401085e11e420e8147132110be073849f025204c420083df08fe16944c6440181ce04a409884ed093e03ac26284c70b4a14f42f6847f00822262121caef113504c61e5813107923a8c1e381fb01ce11e43fb41318796039c1e48ea3078e07ec20e84530485039e07383cb07923a8c02083cb07923a8c09481118c06101a073c13109da04c455581290262129c088842f0866115c22980bf132216a4073875e8223100409883e1094e04a41e2899308ae044408a8ee4822310f42e68b130221264e007875f8d22131a200c1290262010420083df0ebd192e2c08585098904c609483c707923a4402083c50802101c2f68115094e2ffc263845b0a66404c09844018082100215ac4ab0c9505e615a8178932313b44c648f1885e1fda472c00501e20894472460b91de238c30588f0931f0024546498d822a13120fcc229044a390c0fc8e6089cf17b4024445589ce11524c5c3c703f600c40158956930f2a04327498380860132386c70d028110b621680be87bb371c6c681af1c150ea6016817c82230f740888b2307522c42296c5f91f2904a6094852d078e14440fd497f8bf20ed2094c52d025225fc229844d0a2602fa4bfcab70a5a00d41f2841b0a260ee24abc3cb1ae2348c0788d9c8a5b0f241e58ea3078e0f2474881290a1e13b44ab8ab68a131134216802b07c904a6296852b15560f1c1e581290a123a524bdc56b061d25e601b884c89c3) (ReplayFast.packedGroup 6 0x1e04204809287c322dc0bc43df800607341628e11103617ac7958f551b62023c7af8781099a102455543d9843603ea1e5c67f05223ff40e5842b09010f260bc80770399080e16782031ebd0f161638e1686fb00c422b8a6a858b24fc0bc41cd9bf6383c0bc808f06fa086c1e28e1909ae073470881dd1c2a08fc67982c50d9507360bc8605011e010c0e68e0c878b090c708868906fa086c1e28e15081e0f1e0018799102e02643ec886f099a16dc4ac43c5848638441be821b02f208fc679841100061e6404c87d9099a25641678ae086fb023c6d8837d1c320eb4708850510c10eb604781790c0a008c02189750fae1ffc30e8e0c86fb36c41218e11075a0df470a43ad8572023a1bec00302f218146d8808f0a0a1bbc31784090a51073626b802305ae27ac3fa407385c63c9c0f480730399072e3a8906682f3072c4bc8dfb1c0a0eb470a837d1c3205e4706437d9c0a37ec1d68e15043e0df40e5808f1c1a07a41d184091c2236c41e1c50505e204ba1d6c37d1bf6072c702808f1536055c2668e111c1a0eb470c82d71b620ed628282f112790eb61be81cb086607a21becdfb1c0a33cc00d8db106fa38540b88e0c86fb36c47028dfb19e6072c70681d11c320dde16b816a83a30f343e241cd806e13dc3cf88a2839738140e581d1011e383c7988e15039a384420788c7049f38644808db083a3383c6fd83771c22074470c8023049e36c404784d712461414062876f10a2360c22e87a71db600e4367815286ab0d5470a41d1811e093c1be8e1503a20dfe2828db086fb023c7068023049e1b4c16785f70dde2b842668db10a0a08544288f5e86ef383c0e6c08f01ee220a0e5ce0f039a072c70c808f19e608e47088241813636c211cc1bf079e08e404741cb839a023c7068e0f19e600747028689048238541218e1103960d563878db084870f3c0b942418d12023c00e85f70dde07e427f8e11082229a427d86df05ce0f6c41188291db6200476a883307821c220fcc4cd03f107367068cf31c0a37ec0e68e1905ae05ac6d841cd9c1e37ec7028cf3043a383400e83551c2a1054121863d04822b240e68c2312160b4c3f18521146222b41ec8fab01e90d56679821d003a090c31e82cf15c2133427f8e11040e1964164434f80062eb2101c4cd15c1072e26687ce831319042c5845a8263296459b408f8262023c0c48e050c0a0ce20c4ce0d1b620bc409881cb011f023c3028188811f33cc70984e11c0a384c3488e0d011e383c6d882f107ae133410182411c2904c64b482031c2a023c7098691098e13347068dfb026238441e8861109da386470782d7088e41b470242d98bee0fb2164c4110bc9023e709808f0c0a0fb2162c2d71c190afe3e389a7041d0aee07d8e168557000c1bb42858d2241b2128c3d1022a1d92047ce13011e1384707408f9c1a09441018e150262384470284fb081e29d40e8899f106237ec13f828512d236c40a784cd011e24946a54285805200dc6798e0f082a089409742519c0a093e706824385e236c210acedf1db60fbc7f58206840717dc0c441fd886a1a0c31841f985c62b82098c1311c1e384c273818987da384a0a3c4090b9d04c60a3813112d21aba0a3c131028e384c702818903f107ee00189851e3507e670a8e0d0c2238646d882f103f233cc00e841515921a6c46c41f985e2072e014826d059106262888e12826338346fd81471c2a384c09881888323009c67941899c0a14443088e1902f3236c6d841479c1a051c6fd81791c0a010c01982b082f3051c6fd837f1b61051e70985111c260784679814705ae36c40b58e05026325a4098416b8036230a0a3ce130c223862098c69112ed04a62fb83b50d1e1ce4377824d0c261304317868506760d6c18d86db0e9a0272088c431085903ce20484fb01e5043e4e082068213367c75e84691d49039e2d1867c81bb000c2e040a185e20282051c75d05ae0b4c49740a18786081a04cc003170101f630083ac800b1c8c45b85508007000c09883c7000a0f243018e90800b028c001c147014201f400285e700e2000a002c00507960f2475183c703f604a406e8697165e0262001c3cb000a0f2475183c703f61a5c0a38003131633944ab4003879600141e48ea3078e07ec03e812901ba3ad434b8d230436028400182150c86390c04c825d08121c2c4b8407d8142051c1e381fb07960f24751807d000a039c6918129042a03747218eb5045224440878643056609cc4ab810911bd043e1e580e71a4600141e48ea3078e07ec09480dd1d6a028410a8e430452051c142840311be044473040e7878e07ec1e583c91d46001434b40a1878e07ec1e583c91d46001434b810f08ba0f2c0a38d9d078e07ec1e48ea300fa001469180a102520374073816b1cc2072c472802f1ae105ae1e583c9055a3a8a06ec98f158902861e58d2307923a8c1e381fb01ba07e405080e681bb0f2c1e48ea3021e11cc23b8147078e07ec03e89110cce03741488fdd11be39840738111931605ac4ab410f87960f2475183c703f600140888009021e106c1f2410f87960f247518005078e07ec0888009158a039c34b8d230086398411285ff00fa043c12b8671122218e477f81ca821f01f41e583c91d4600141e381fb0d2e348c0a3811100122b1407380431cc22ea43f1878d044a000c145810f02d6)) (q (ReplayFast.packedGroup 6 0x35840698d4284bf196c32c825f1b3a111c3ff8e85088a3ae424d8de4888b0f3c2e887611d6a10b475b425f8cb6196412f8d8f082f034c6be425f87c23cac1f38eeb06e2229437e867b0b6a179422184450cce19d43ad88b104be12ec2c8851905ae3144435887115ca233c39a86e5082e10b44368334882f10247438417035216c4744467b899a135c03c86759d1619be0698dea84bf0f8479588b10a320dc445287d7080a19bc582825f20be20da333c3cf0c063e5232dc65b0cce3a8a337c23f0f6e105a333c65907c23cac25d84cd09ae01e4754465b9d4619641f08f2b07ce3bac2a4854318fe31ec73d80d30cce3aa426b88b11616196c096466780f2133409685e50972196e2498519030519660428a008cab0f3c6b9852d1aed194e178841c8ca300844a5464f80420cd2325c01901e2104c112863d9ec60f9a31dc2d70e8d18e6209864f0c9a1faa318c2f10a0a1daa317cc8f013a077c5ef44b5899a12d438646298bfa2a2230dc3710ffe083616b820d1165183e43687788c170dc43eb45eb899a2a6a2f4c023043a1ecc20880c28bbf17f427345d19f2a17b401180790e7213342da844107aa18fc12e861b0fca101215bc2b704ad11e604284788b830b5c11f454b8a9607ba20cc2f1083116f616b84d70e3516ee6c68d09010a16c2081c10303be27222dbc085085907ee04281fa8b6b02143ee45b38106154a2d8c01b043a11e623c8b608b4b087c2004597810a154e1b88894807f00fc026450f864e184a285c4ef00f10f5e26187b287971f643ce41cd836e41a41e58009039908363ba840482cf115c2ef41118d1e13b41eb8b4b0a1e142c2a98167022208322c5c67f0c8115e600d83348aef0b5c1554571803e0cd22b1c2d700360cc42e2455790520b5229ec2d70a79153e34785f30022323c35581b5013a0be435140d9805a036229ec3c907be1ff43ec85be80cf2384147822b0582019c00a45358ba20b1a1cacbed072907360e682c68a5330445ef452193d60eb228ec3cd20c9139e76d8edf0e92081c10282e704fe06c44a6867489c7115c55b44db8f3a1f641ef44cb8d222a22261cedf06fd12c6020804c894300e4493449f86e22332049c2f10125120616b84d7160d11fe77583c488f30dc43f141cf85ae073a23bc5e5000e20a2239c37f0ac60f12098c2f10261000e001855687ff000c1ff446d8006222a065c0030195116e00188d088ab000c453423b800608ea1a0c0030681111e0018866887f000c21f4209800608220e7c003039d106600184188863000c5a7442f8006207a092c003024910b600184c2883b000c42d441b800622d2203c00310a91016001884e86b3000c1ac440180062cfa198c00306610fb6001876c87cf000c3b443e580061dc21f0c0030ee50f7e00187988793000c40d43c58006205a1d6c0030bd50dfe001881086e3000c40540078006001a14ac0030ca108c664780110d1e17643a4867f0b72419c14b82950516237431482311fa50d561228074866b000c41742c58f6a11b215dc1230d41093e20481e8828b20ac0a288348483115c22a827310fe01bc323423f8006234a11ec0030b7508e612e85d3047a2fca0c8cacb167905e6001837082471b940d441198cfe1c7438c8f2920cd024e10e834e811f05e43028179012608e40bc8119012636c404781911c221414091868f066a385470682e701ee103c3c0890910621334019814e832305e411980938246024c0bc880907ee385a08cc1790322046411cc0511c1d046611c8e11024605e40c8868f066a3854047840f049e04d40088191024605e46478118847305e40c88233879e3d920c8c123012605e44048e17037e0b1a091c00303220b9c1198e191bf6024c0bc8e0d14f21ffc09188091c2e30340db8d4b1b06007c433412382f2014409141cd85221b320c8c123079a37ec0bc81911c2a3d940e6419182460f341628efb02f217ec0c880928467048c03b817883f313dc03c41cd812605e404788091c2e3b8c6068291058e360c6a58f850076007c0408e1119e636c4209883a8323202470b8ee30cfe0a4416386710cde002421585b10901048e6fd808f1c1e07e470881231c32135c0e6819105ce38346d882d70a0a24f20e6ce0f011e048c70c84d71bf607e4708802306a9064604781f91c2205e4334824119e5048e6fd8e0f03f23844011808f01ee1a2411982e71c1a36c428281231c2a1c3c4d484cd10620afc0c8814e8247023c282868902f2181437783c1024633cc11f84b1039a0aea091c50501ee104437f8781099a048a119c1790c0a08cc0088134846737ec70781f91c2205e4302808f04320dfc0118179039a0f120fcc1790c0a0f3c1d681351c3107ce2668078839b024c04784b310121a2c03c8613099a094c4a1888e8247053c418409382460f3404980370761048e70780030126023c0e68e191036205c2f587fd1e563bac0918e11124636c2091c08f09ae05e43028043024638540908cf30466383443b89eb05ce008476a8d4b059e07cc536412382f2010c302808f024628644ba41cd8126073470881f91c2a023c15c8db083f305e4302833919e6104450c808f03f21e3c6d841cd8472024e001808f1c1a37ec1ef8e1502f218140e6881b0f3217ac3fe87d91eaa0f2470c82d70f3a33cc01d85bf00020f847088db10a0a) (q (ReplayFast.packedGroup 6 0x1f6c3f087ad10de1ff4810849b1daa227c0f380dd0c9a185411841739bb6374c6a1817319d504fe73d8e730cb6342a088c4c7027e04446be883f0cb104fe009813f0a23303c2cb8ebc827f02143248a55027d131e6c785971d0d12fe26680ea81df008c077844b1ba50cee0098c0f067510b66078eb686773a244e78dc908d20cea1eec07f072b004c77d43198d2606c6208801b000e1b1c41480c989f62c5c164407f8362008c03f80c90d2601246c941b180fe03246be8d8f05e2142c4658da2822335f46cf85a51b1d01fe06486930092032403f8111004606c41f583d103fe1d4c022896a8363044403f80c90d2606c4024801b004634646838ce7035e0bc440a88db0fc634743d68a3b0c2106c6011801b0d2601244bf8d12822301fc04280c9036204444e983ed1db60c6410e84010f12001c41a85e90d26171a088c1b1010a01fc064869307a2175c1ca85b107ba3de41f68edb06e21f5c1f087fd085a20543ce8511022110b62888df10c22126c76743dd810a0fb476d85b107a2303c75788151bc10e56042831987da3b6c692881519d508fe16b8ea8836301fc06481b10b7602141f68edb0f12001c41a869307a2012468585b10bd212fa0d8c085019201fc0ff8319072a0f74216823f03620ffa216c0850b62165c7474395819201fc18c808506e21f5c0ff842d1a223424687821f08b607ac0d8c2cf04ba06c218cc69312fe131a0d8c5110b4e066c0d8831901c20e5412c44c787a22c54263442d810a10b468745bb810a0fb42e0862089cf16c42168d24898f16ec74041118c2237ca03fc07f01921a4c2738023003e274c32981af05e2044440a88db0fc61eb40a984fb098e18442768e9a82233a5c0888d728ca7374c0888d428b8f01246e944e7819201fc04283e107da1ff476d85d70cd617042e385fd09ce087c6f38653093613ec3088ebe8cd70fb476d88830b6d175e4e980c88b8f37a440a8ebc8b6f376c40a8ea4827f3a9c2168ea480ff0324349807f00460124739407f819204fc04283710b6e1a4c1e88dc900fe2c5474444bf962a39e209fc0c907a204fc00b80230b8e1a4c0248e70827f220c09f83dd8b2e39fa09fc0c912fe0324042869307a205941ee83ed0f2e2c547a28a3d1d01032606480170046007c00d813f0bae365469e8ce3079a12fa2ebc13f019219ac2eb801b003e333441f8cde8baf19ac09f80c90bae1a1c6be850505e21a5c6cf821f0d33236c097824f1b451a5e2198a9b03d2133449a8da28d0f008c6c945d7827e175a335c13f1b1d175e4418d96827f175c09f80c90cd619ec00d8eb5043e379417888db102a3ae43f187db03d21eb443784092042227c30c466b80463a522ebc13f1d0912fe4b5842184e6115c560805f01690eae20481e91a5104fe0648421027e0eac31480ee87670b5c1da40ef803e0ecc077844b835e141417884bf02a609fc3d3825b0ff62932077c017000237a434790111bce087c2eb80ef04e6115c05a43b39aea350c234886887570324210813f0c520fac7448f451b920cee1418b791ef61e8a09fc68500461a1c2fe813f0a7e07ec74b821f09ce214425e81fd8a0a374a09fc7490bfa1a3c011801f1ace0e041cf801b1a2a112c3358327067e084404e84fb027e3a5c10f84e70ff6214445984b91d36133438f413f82be17f400b86f5048a1b6c0fe82e7067627cc09f825307560eca343ce9908d221a46e94685804639ca341c83f19cd18a634786288cfb0a844e4809c8cef34a446d8cea8c8335846b985df9aee236c6a144218192006c01184210cea007c6b68e7b107e376a210ce9111063452118cd731d4a3a5c692817388422b02064c173019236720fdc5f70d1e2c541e08230819303240b981fa858b174c0d481d90646323c04e82a10e9e419a0fdc98103f63ad410f83ed06e217042ef864083f7260474283ed0d1e17dc30d8eb903f63adc16288ff09cd199e2fb8fd48473086c11c4173819205cc3334393872602d2333cd8f0cbb25f46be4173819205cc425808507da1704310897d0c8217f450484e68c83225475e46219d0e3a2410f85de8b83021403f842d1bcd16de44a8e8682e705cc06442c588121b0c363845d09f63f94310819a82e702140b9868f0bee3bec1e0823103f63a2412fc61b1d8507ee2fb884b112202141f68469050607ec40282f505ce13ec33b865d0dc505ce42587ff010a0fac0b2868b0c261ce419385f7026a04a426083c10462102416786c305963d1208cc46905060b12064c25f0192260408c8d9902e6154c6d34173879e260429684711b5236442e08ce2823303244c0825f0232154c75a411983fe19044c08e7d06b2186c4148ead02ea01e42208457099a04b474940c982e6097c08c887f064e365c6cf8d8f08e2338406486671b4504660ff81190bb2365a238c3cf0fa105ce12f85b708e20f3c04287a90ffe21fc2cb83271d0e22cc0b98ebe88e302143d487e308e23a922dbc5b703fe19062ec811984e621fc59e8c0502321c6414e86850c8116de2db867b879a3bea2dbc08507ce3bac0b28e911cf607cc204861b02523aa20f9cb0b0bca07cc754425f84be19d46cb825f0b6e19d634786031511196e30186648b6f0f3477d8ea50b6e17466078ea68b6b1a2c3094445879e14b212fc25f0cb23a4473982430c363a6a12fc25f1ae2) (ReplayFast.packedGroup 6 0x82c0308c99193a1bf426f885f025a133426b80791d7d0a4e03f836903e63724030829307a602ec6288c5507423a1a149c08705250da6342807f07fe154c406808f01060da41ca43ff80c23a1a1d0cd6109ce00c4175817d1cf50e566b083a91cf50dae1d48d7286d339cc27584cd09ae01e4745435790be023a149c88900c23a1c6b081a51a1509161d48d60834b203404780830925056e0be8e70828b102425f4061872a0182076c01b1a1503660768e7a80c3056c03f80d901de01845db825d11aa09fc06f81650dfa19ec6328d291a2a348c5bb8b7309ae0b5c011814482b701fc1d080d881df2354149834302b618ba030c07f01b20d5c0308bb704ba235413f80ee80c32edc46a834301c617c40ad81df00c20dac1b487290aaa14da0adc027007209140af83d500ea10dc21a80db031a06540d2815a87ab009c122859486af03645db825d11aa09fc03f835701dd0e8646a82930e7218bc16f84c086af1a2c1a1873900f2406c1ab8725086a1cea1abc8d5052618bc1228666868f176c0a7433b83f237aa0a2c3ff03dd04a61b28eed1a3d036603f80d902520514349804900fe04a400b80d9028a0f44772801b00461d4c3418d06828b006c00f80230cf635a42888d16825319ec4e981288193137c0a28a31019104a606c8e9500fe0cec06c808f0176325464881291a46087420884df028a3d543c68a3106e2217c3d9805900ae0b245a284910b32148c2b982a90f9a0a8c63241299d0a04a404185111ae104a6003861b10523ae409480788473001c41484050472116a094c5af02510cee06c834706750d5600f80231a810c0e00b817d1a25036606c807f0cf6008c00d801f1ace144468a40d98cf6036214ec9f304ba24cc59b821d1a5107ce1e6872082eb020c6b340d983e6112c047807f06aa036468a84930106359c59e817504fe18ec74d417587d601e40ba88790251036637e829d01060e841ea860d01060f5406c87fb0ffe1fe476d8a311e0a21d42b48b7316ee34a416b84811616136458288c90a92150c20583570605036616588b3059e036469443d599b635dc16b821d0d95036610e841101b2137a14ec4b30f521f5c3f187ff0a96137c16588b3059e0a7469443558896023c0f9807f0a5a020c01c835512fa350a1d0c4b30d16143c2598079053a133416782cb11921ffc12e8a3107420f52296c97d0f521f5c3f187ff0a96186c2968dea8a970c9c12c825b04ba09fc58e452d89660b2c167829d8d161ce430986b3067e1be4317423f85ae152a0f9c44b011e01fc2c881f31d2234541e7852d1d360b5c0b58dd283e7165c14e8d6d1a3e137c51881f3167a102413f8747025208fa14ec3a90539165e04185970c36124c6944597810611142498d1e8b2316444418e90853b182414e8d6c8b23112c441855b811e034c6ed444b80fe112c2abc023003e006c273ce731ac21284685444b811e01fc225867b1ce5112e6e4844b1cf6141427380831ac20514685851180720d561cf802d01fe040c0af835489cf3724003883b10b2102449181291d15112e020844a89271ea426f4145828a268a225c04d1ce60f3c2fc852d110625ac7458d0b1ac21bec41c8f2b0aad04461cf86250d8901fe03f808f02260442212c0811ad90d3e0408d668463087c178834e840b007c69d411180fe023c118844b02221094249823100fe023c2738173003e005c6b988d5043e09fc1028d430c821f84178850509ee053a273c23100fe023c0b9801b003e131e6b6888319b5124e33d84248897007c0b980df1ae110b623084670a3e25ea212c231003e008c03f808f0d4e359a118c07f011e08c4225880d1b3d08c6118807f011e112c21287770859109603f808f0222109422580c5101a379a225c67b0461109603f808f084a08c2216c80d1d69109633d8675101a3a92118c231022201fc0478d93101a367c37e80df1b3a2edc12e88d504fe10946cb8d7d05e2141424e863112623c542cf8b26884b2f145e086fd079e220c2968ce11b4625b426b83ff825a1f5a19dc9d31d4508c6118807f0d4e023a096ca3110ae04b42f284b9067612ea1eec80d1d2d0cee2c8856d0a32124c1874231822201fc047823101be20346b8829d1ada03146a1429d8caa220c16b8cdb02d6350a118c11100fe023c22387d7010223545db880d0462186c13f833b053a349475f88830eb2379c75280c51d690cee1048dd2853b097449c82cf041237ac39c84c0818b0bc40624231976e09741ff411180fe023c088801f1ac205ce1a188d50e0a3d3c2ad865e8223044403f808f1b1e3a1c3538895088e3582088c07f011e044406fc0df157504466c7811100fe023c74281fb11aa2edc159834307d607fc14e8f47071e06340d0814b9ac2020404a8dc8818b1414062411180fe023c73d88d5176e09fc12e888301df3194685407f80fe04541ee807f022205cc0778d9d0296367c6c7821f1afa0bc4282869881df004c077842d0676112c11840ef86761924234886901de37920b9c111098e05cc32e8d9c82e7004c007800b0a2202141f28f7309ce11e423482830436109445480d082230444011801b027e05cc6cb814b1b3e33841d18d7d11b6368a0b9c0230036004c0b982310ba2303c75e8e991a4e236c1d18ec28463004c32b41738506006c00f802302e60bc44f288690fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc0028e9d0666042c3ff87c11ba605fc1168d9282df0ab474c412b9b8a12546dc40fd9caa125471c406f81c6361a033c65b03763a1401e83cf1d2a047c033806f03760ab4730811f007a0f3c01180611d760ccc56f80691ae2367422387ff1166419475c406f8f06390a035c2c7060e0a44173821b06e20952033c1bb1d2a3a1475b806f084610a40338e6100d63aec0308e4300523c8c136802f0bce0624321406b8c6601aa033c1bb1d0a019c31980fd0d1e3aea033c4950376390c011811f02ca0f7c03384071b3901be0dd8eb71d0a3a5408f803d079e06643198ebb15be35c4010806f1cc2018472180291e4611ec10d84791b3901be0dd8e8502ca181c24a812b188e03f4111822d1c8616ac75c827b038e121466582d70ac2128c25286430c7e06ac7e58f9100de05ba0ccc1bb1d0a01ae0dd811f007a0f3c1d68adf10be35c2033c3cf1dca00f4303822b1276019c0358199025512061e7847b84ee2b7223ac21b04a9112e69384498c6634aa21bc0230042353221ace650c6639a2217c1150099032602080c88843020c19a441f90323dfa1ffc085011d08d61e78ceb0fa2350a0b4c0430c0e08d40b443f9855a36821eec0811af10f1e31983c687b7342c1988454878f0ccc0bc42558fae1ffc0f5825510650ef6141863301b90eae1118dea87430ccc21743958fde0f7a1b5c63313fd08ee178823a86d338cc71289e51c8d0d5e4c48d67003e38e21a3cd8900c2361a19dcdb900c23712190cd930046361a11ad023046a3d2218fce21003e355a181c7e7132d06ee348860303750bae1758023003a33e2175ce2f0036341a160c02910990af623f83da853b2d241d6427984f21ba214cc229078d0a4e1148415078d091626e83ac846b1734242420b8a6a0c1a0dec03310990696245831e81df044c0774173822605ca0cdc0810c95064619083f882cf008411a415b804a10820a6c5fb0a9d0516089874280e701cc2b3407d87a201f209fc5e10ea504be0898f4e8253180c41341218582177208ec01d1de901860f18060814b00840524103822a1c9a07cc3c50e0e05e2074c41f077a2b12053c37108a901a62ff83cf0d0211ec2d68297008219c40748257095a01a405382bc81db01840768b3b1c7503b60308e4301da36e403080f71c7223f47aa88570f0205147af40ed80c238ca064c475154101fe1e8811501c5018608e80c90036007c011810301da018403f812107a204a448e80f882530454090c01b003e008c09f8d7b136a0bc40908ec909361fec76d81908243008c0fc8e9e823b01fc07681030192008c00f801b023a04841e880e3123a3452090c023003e006c08a811d9d2a05344d788db03f23ae2064c07f023a01840768eb50d260f4408a812101c63494064891d1d2d04863498ea5008222f206fc11301bd047603f811d025204bc090869307a21ef4071883519d603245398adb1ba504860978129023a01fc6ed83a901be04846a1412f823a03b46f24129823a03b44d7411d82e2040e08181150239040e03f85570206047409783ff02521a4c73988951eaa2b6c5394129820604a4273807e820704a408e812f020601fa07cc0f91ad5053674a8d710942348a09fcd7b1d3e1284696412f823a01fc0978017004624740ad412f80fe39ec1228129823a0ffc06f81218b66023a08ec0ed1d09040e34983d11ac203248098d0a81f3404c68c40ed81f203dc030807f01da040c178811d0a0a23ec7aa87ad10ae1e8c3c0814d02a605447af84bd0b3e1024293848d099a15ac0758e9718de236c7d3411d81da01fc03080f902060bc4259811d11b620543f087fd10660c9c089868f1676184c754411d80c203e459d8ea48207047407b800f1bce26b46e981650242007c00d8ceb1a860e7c07f8103074e1b4413f81270fc2201c19d412180261ef42a98835110e0f7c6078de90c7226b40418ceb1a8609cc0b3411d9676376a076c0f9001e01fc1ff811d003e006c0768dc9139a05940908d61073e03fc08183a702be1b4414c827f0812049c7a18780824303dc09f411d87fe03e407b807f017604842a98895101a3d540478e7318a231540418d611b921e0417584091a1603ac08e8298824303e459d8e7a81f301fc07c81f3052604a4097821f0336006c090419b852604a403f812f043e03e40f988950f7a20347aa888707be023c4be8ceb082629cc3f586190c2e13ec372864d033637a2097c12900fe03e40f9829300c2349400d84df1eaa379c1788781049e0a72094c07f01f207cc0978017003604a2097c07f00c20a4c07c812f009a01040b88dda825f12c4752412199d60bc428288db075604ba07cc1a501f2008c00b829300c2048474b41a580fe03e400d801f00460a4c18188831aca20fc6e841219ba60bc428288150fc61f8442b834681f30a4c03080f902423a441ee808f12fa374a090c06101f23a5c03f83a91106359c0d28d1481f31bf409081bd043e13ac20788950f7a0d5c2698f551462221c1ef87eb01f2185c245864d0892210c31a41bd82420a4c0308de700fe018405d86fd05e2034c28289f3011e09741a188d51262409c13f82d31d7a18c424e81bd1e29048603f812107520a4c105880d0ab504861058369098e105426f8a3102422c2c26680791aed0da61058357912a20341ab420b80c201fc752836b00c2) (ReplayFast.packedGroup 6 0x18cc19a8085069e25bc04744a18c66125e04089fe888b0204222412b810215c2092c043112603340028497024a001424b812b01020ab41c98d748257010c00d83310fae181c3ff85bf059e158c1568331110a3af40958ec2824b010c09284a0894718cc1c98d788943006c02186070ac60cc43eb87ff0b7e0b3c19a8331110a18cc760812b1d8d12761c98490892f068c02184491a5600f4047833302f211ae1218d28824b021409244638c0a3e52222c0f10c79093e26b812c8467343407b8d06819b03341198e7a83ab12e474584d71ce503360ea80cc8447020c30d41d580263d92066c0cd1c76361c4c181bb1c8600141e7804312d604fc6aa8081000e216441480430c0e38e416a82231c91015602a8cfc82c7181c0dd8da31b2612dc6ce40cd819a260c0b180cd049e075422283931a7111166b68d1f02e6006c04780850c350eae30088b8849f0f341688d6c82c703344c180cd003e058c30d81d580ee3aa20b1c0811b2d033624b80cd02c60f3c021896b03aa359c1e7804312d606641118d7683ab0f3c021816992d635c20b1ce911d46376c069808f02e635b2077cc8f01dd033624b80cd11060eac25184a11106007c37e808102c60fb4003878910b20ab40ea827f049e11140b484fb12ba118c06984bd011e14fc1a1819488c7348c0b3849c849f020400380430c0e32b46548eb91a523b0c06989ed049e118c23584d3099e1174187874487570eac251c0430c0e364c68a80810ac6088c74d43ab875612866ce81990446368a1d5c08102c60eaa24eceb9088a3ad20d1c2ad1a4d058e02186070332158c69140cd9bb63a440d18d97003e02041f287951ee602047518d1f01a603c404788d5176e0d0c13f825d019a058c04f41a39d46034c04788d50686068a13ac6f106c5068e3b282751976068c2cd865e892f1a4c024849703760f446cb8e91010a008c30d86a51d51125e06f808e892b000c71d44938c1625c2248c01f0036336a241c02309050d8e16f8362890b135c38740eb8a0a0eb41ba8f5501d5120e00d8d168903006c3d444798046006c68a4429823e3a52211c4cd0591100e22b900c81d713343f480ea85871a7475d41c18382157a07fc0ff004a01d2147c40f0822349212ac19517da063a0b1c19702c5031e021860708060b0c57b406f8102029a01fc4ed04aa3bf2001ce47007e000c06383d1051e01bc007859c80df007400b80df07a2108c719808f1c4a33f4772842900dd0a3e01f81150006031c1478e32885310a44348db8851f00fc1478e250d26037c1ce847908f708046dc428f81be023c1478d8708520214361840f12523912147c0df0d261bb41478e4504ae11e6207808f04e635541b488390faa1942211ca1900762b7c4c44003807e045400143698846023a001c369018e00fc72586330852000c1cec2d91c890da6063803f07a2038c2868cfd0d220fca10ac3ad1eaa051c3f541f38c6e096a063ce3909c200fe723803f1c8502b61cf827504b60cfc063403f815a0854214803f03e61dbc6dc422b95c609d210ac0ad0a1a08aa056c0ad1c8503be355809c815b38cc01f8db90a0a034c047821511aa09fc1a180ad1c4a0bc44a0899f1c8a10440778cfc842b00fc6dc85050a1a0ae443085051c8a39242fb86ef045a38941788203842a1fec42882031da907ce26684d700f239220e3c7550db500fe723803f1c6502862fb8118807f00fc05080131eca03b471240a19c8636e42828e4b0226023c241839d18d20bc4214822d1c4900fe71c8e43079a00fc6dc84290f4620d43bd80a11eca0da46c340a18852143402740558032355201fcdb91c720284721868f202208b40f9850500aa07cc01f8cfd1c4a391432682f10826071a050c0a11c9a18cc11684191c4d0286286803e80ab33f47128e45044a028201fc1f319fa015401f8e2480ab1414178805506fd0e4e0188457158209cc1c98b3c88db17542e6855e849f0204127442988d2361a211c0831aa9108620782e482ff0ccc0bf43f3803a1044172c37f1dbe0fbc58c82bc84fb11a4402427b89ae0af206ac2f301aa04ba12ac145063a0b92127c01901e22e641f642358542257a115cd871b7211a402741e188d2021436141c7930e2b220d5c01906690626132825681bb125c06e412b849e13dc00d82290c3211b437281550d721cf42c74125807a023a07ecbe70c8503d67e88bb680cf006c114841512e2047402b861701ea1fc413e404d9e0a254a01ec1130099001600283f3011d001632d8067007a0f3c0028e7301ee2b7c6b080210c0620e442c882905aa090c745400580ce001407e860300ce034c0dd811f007a011c1e782351b7200842408d7d06b22164414813505aa37aa07ec3cf0c063e5c2f986890053034c5b14005800a019c0dd83cf0c063e5c3808e9d066600a43198e9900d2364c04285031ba500a61e786031f2e3a7407e8e39005204946e940fd9ba60ccc178839d106613ec3fd81e11db6205474b4005800a019c07e80d30255001600281890356019c0698dc483570f3c303806703563e5406982ad168506ae03381990cdd06260f1800500ce0f3c72a822d1b263d946e98e9d0cf218cc1ab8c0d1d310016033800501a6062409541998c0e12da0c4c0050046019c06981bb023e011c2108234800b05940dd83eb1caa03f41218e9b05ae)) (q (ReplayFast.packedGroup 6 0x97a13ec13d1d31097e68a8b7716e623d43e5422b87da3b7c23487eb066a18cc0cb422181020d3c66d81b31ae103d616b87d701e9084e2348f5506e21fac040834f0822336a0fac39303ea014416b813d0c3602046bc811d1ae907d61c981f4841b3ae47638deb0a0a1ac476181a30c4e215c7af84cd02b907d601481d59d7235dc04084510346033606684691d8506ce20882d70d96010c26b809b036608a4414882509fa200444088b3060a29e2079c0810c35002600480f311120e4c17541b59d163a140218e7282df05bc6b041b19d0a1bac6e440f3811e00246c780090052075407981b5010a212441a868d1a1639cc1068e8903ae06c20dac08510920f8441a87ab1d0a39cc1068e891b9226a43758e8705ce22fc3e240f3836a0e6c0cf80f31d1106d60da8e8483ab00a400481d503ea084c04283e10f7e21244148d0b1d1239cc0eb82c9099a1a446e484c9035e14fc5124213909220d4106c20d1a1507d60ea800903ea3a2430084ca83eb059c01441d5801200a40fa8e85109221640ea85051b9108360698e7283eb00247428029001206d60428051102605b46e4416f88261282079c08503c203cc13e4167828e0782069c4690f65010e26b82c88013059c0478043001200441424063928a368a004c16f0086034c6d08291197a189c12d825d064e08fc6d18009041a084a004c00f001207a427b83ab156e0d142c683a700c604ea069c16f005235f40da8d9301a636720dacd7d036a368c0f484090c920e4c0fc8659066a20ec16141b58c360e4c32c416f811e00a402181b502de0044352416f90961ffc3eb808502de097a0dac043005206d4047808506b209f427d861b03ea18441ef800f0c663b1c74d83191a5107d6042861b002211a404281e106b220d40fa8085066a07843198463032d07d60fa80951bb21ecc67741b5811e078420481e90b9e0214234861b036a3ae2109c371034508360b4898084170974193844e83eb34bc2088ea0836b01dc06640438086059e24e84788087023c021865902ce069e1e8849882cf010c042865913020e4c0b440438052010c0b380a7034d01f603e8da0834f0ccc1f087fd10660b9c1638da082cf0ccc22888490ffe20d441988b305ce0b1c0b38ec31a4e069c75b8611128a13ec4d18e98834f19e46f4416788a21152021c0431b4a010c0148167022a10bc3498ce10362364a0b3c1671b3a05a620b8d9282cf01dc6708d9d1b46120416b87d70ffe16fc2c185fb1b3d010e014804302ce11440d38ec502d23a720d3c1a70a3a3b120d3c4510ffe1f5c76382d70b7e082c2fd8d350f3a3b420b3c1e1081211443ff816703d2065e69584111d39059e1068ec68087010c0cf861b02ce142c7614167833e014475b8e9901a637a2021c0430051033604a8dea808709f427d88491052186c021842f159e18442668d2900df0b2474d40438c360784204804300de0534147406f9d2a11a404a8dd2808700d40f48fbd1bd63ae42668792805300a471d80291c6600140668199000a0ab40b380290086065c01e813f1c8e361c0378d54832f059c0dd80291c86361c02a808f0cf236e20b3c029019a392a0aec02d02b901ae0cb818e805300a40358e7a82bb05140ae876280d700a46cb806b04a2059a0bfc1170ce5040e34684ef020500fe0d0802d073600fa095c73d03e901ae066802902ce3aac751803b00d6067c753812b0c66008c748803d0792023c2a88ddb0f7e05fa095cb3d1bb619e4115808e80d700ec6b6801f010201ac7538633025635b20d1c7d70ffe05ba0b3c0cd00523aac0b38199805a1aac139887f07c6069c39741679a3e006c0b387d70ffe05bc68f8d6d0102006c0538ea682df18041488cbd04b60974193821303d5059e212837082c70edc196413d852232f412d825d064e08fa08ec6330729031e29d843c8053031c0148d8e818f00a40dd8e850052031c08e8043079e04f407b896a827b00a400283931ce504960028d0a823b0014575842707b5031e0668e8d00530334014800507f2031c30383cf026a0f4c0b140c7818e24fc6c940c78c92010c30381bb018e36746d28ce11b3e18cc00d853d075a0f7c1e48da314621f644b8825d024a364c08e84410c85049631984f7007a023c199854d0b41047e20a878d1462015c045811c805303340b38125027a068c00281bb0962010c0dd811f079e0ab44b58d75010200a414d86be82d3008c14882c7060e0b9c23a413d819a059c092816f0376047c02183cf027a06640408168833306ec0218607079e158c09a8eb8827b05bc0cc8043000a181c1e7829b083e00a40408085011e25bc2564029808606d40cc81bb023e008c30383cf0662001c1f287d70ffe27b43ca85bf099a0b3c5708029011e25ac09e8d77032e03c43c2809e82df00142244125824a05bc0928005019a12920b3c005024a06ec066822108523ad474a8d231d76059c258c2ad1d6d059e02181bb079e18cc1d6878d12d6059c6b84221800a0494066822102de068c0dd811f00860f3c15680231d7a1054114896b088a35d2250c2290889068e00281a28443010c0dd83cf094a047c2248221094206ec08f8043079e25ac0cc84ad8c0e0f3c09a8d7684430884011808107ce1e1c0b38ec0889306ec08f804300460f3c224896b075a111c66d44a580860f3c68a801b1d3a) (ReplayFast.packedGroup 6 0x38cc0048d870052002401d869107a201bc001403b8012390c0148009000600fc300819f002200ec67e8db9013604d47244043905220d444b403f801238e40148009000600fc021802900120146099800280870e4c021800900a9010e00480511c96390c6aa8cfd01e200a404083e50f2a002400181d7095232f46dc825d0cf205b404f808f0a7e01aa004c0090086363a004c04300c60c8400483cd007601dc24c8043040a018a03bc3cd0086018c004803b040a36744b7808f0806138c0288da3099a0e646d240438086018c0118e7300ee00240218063003e00a46b08e85079a025c7448dc912a2133427140438012094403180090052029c02180231d2a008c01d8e9d033e008c05e4043808602b2066c5051f8902b60538063001200a400f8001015a35c41618605079a00ec75d896f011e37941d68333035e0a0478c8295050e2592056c0f5003e35e46ba84690c66013c6a140a78012018c02883570c0a02b2031c0770012029c0668d8f00c6033404784171b3903466d286331b41018e0318d93019b01dc004803b033e033400480a795c6029a066c0cd0052018c004808f010a0fac7a38e7301a219a4173808507da1e9c0d840d18d86103c74340a78d56181405340cd80ee002401f80cd001200a430280d1010a1aac0478ae3014d034601d8451000e1f5c3ff85c51052187416780d1000e20d4761836b1f723b1c0a68ebe81a31a2435580a704e204aa066c6050052002403180cd01a2114401d85c5059e1aac05382710e7a191c2608c44814f0be405340cd8c0a00ec06680d1810a0d3c0478e951d3203446e940cd88a21f5c3ff861d1d35029e01d821680ef0944004406380c601dc6c7409783ae0b4203bc009014e010c03183ff079a0cd47b2807c80c7010c0048077019a025c03b8da1011e018c48e83c71b49025e004803b033e01dc00480cd00520ffc04b8945011e0cd442587ff0fae03f47618ca519423af416b88b314f2089c08581ed065e0ca4180860e81fb059c04740cd879a05fa03bc0cd001201dc60680f5812e142422b80ee80ef01dc6ce8077001200ac014808f0cb235f43c98a77107503be13980fc80ef01dc066c009014f00ec01e4077801200ec0cf802900120ffc22887ff0fae00ec03b808f1d6e078420481e91d72181430e407780520ffc30d80770199010e004803f8076067a004c04300363384021801b1a16010c00b8009014e045c01f813f0342040c0b180d384e60f8a01fc009014e010c01f8490814f010c053813f181a00a405380430046006c0048483027e346c18180d188d2254463487a3099a14fc41887630e0a1ff47ff40a7893a010a029c03108ae198c1f440438086363c05381330012029c029802900860fac6858e7308223d1474480d30aea3d542668b2b00fa0eb2053c0530052010c0538d0b1ce63a142088c0d084e20ec6e440a780a6010c0148d0b014e39cc0688e84814f00a47398411014e01f41f580791e8a13342ba40a787d63d143d9882b1dd606d203ece890c663a32029c00900a6010c3bb8e8d0726109c099807c80a7010c004802900a63a3468583eb0726109c03e81cd02de3a1a03ec0a71d11014e7428ca707d61a9c7a2814a8087010c077868d0012045c029802919c225146c984110eb20b946d2863300f903be0778053008603d46d040ef828e03bc0298029027a33846ce8d9308220eb47aa87811af903be021800911aa0a34345827501dd051e03b8042827b18cc6d240f988263a5a037c6010be5014e021800900a601bc07ac19f00224192068c411075a3d5406987811bd102f674c81fd0d6101be57186ab0c0a1a2435282f900220864146809d0de2071c36f40538052010c004805301022edc46a825d052201bc05e814d01a23af205ec6d512e208a420980bd0e1503465db825d08d21b543538d7280df1a9c66d405388a21f5c34583eb176e23540d1825d04fe10140f582cf0436014c2fd8aa711f20f042ae843a80a711443eb81eb07d6014c23481090926349a029c3ed0f2e1b0c068828f00a607e468a404380de010c0048da301be369416b813d1b4218cc07c406f80de03d430d80810012010c06f813d033235d201fc11707a200fc78c40f580de186c04080290086002406f80f5028e05e41d6832710fe084a0a3c633033235e207ac0430012037c014846909460852037c043001200a469480df1d8e03d47618291033e068c65e825b14620cc412e8327010223246bb82cf0ec600fc266806e81eb34a401484690c660dfc76f80d30fd6051c74d40438052010c6ce8da319c204f46d08d7d03fe06cc6c983cd05ae2f045e285051eca3694319895302f20aac02783751e0a0dbc19582e908ca117c26884d503de07b4153879a808707d4014800903aa010c07a8e951a4604f475b82c30986034a07ac1ff01ea09f40d9813d1a4d03d616b80f50fae1ffc2e140f588d20b5c7aa8a310fd61e8c0cb863312a605e41558f0506de0cac0f781ed054e0c0417b825f0efe31ac63786e08087059437e80f5044209f41428a3100860832110cf5508d2088474a80d31a4508865188f550dfa05943d1820d0086374a106cd1516ee2dcc12741d583aa1a9c10641d583fe075416b822108a2001c202845b06821ffc07a8829054e0c04459836f069208ac13e825f050b04f475b425f8366))) (q (q (ReplayFast.packedGroup 6 0xe520cbc3ad10ae008c16c8e61072a0b3c16b8e6715c213347af8dc482f305e42708e61075a215c7aa803502ff0a246e241799cc60eb47aa8e5500463ee46c4839505ae399c34482931a0201fc73089a91b8905c6015816f1b8905ae16b89451ccd059e77d8c8f05b21bbc2da8529029a18920abc273037104de03c8e6682530204198411f891e1eda08ec1a1005a178c08140cf8cfe300c8338587019e093208cc007106a19fc126824b0812086c3f586231335043e01d8e2e821b0d7c16e40f182aa2a12074c2cd0712406a072c38b0d5102f66b6800519b50176589805d016102961c6825481430f7c41c808e8127089408f406f84d201ba044c2f1021d01be77b81df02ce095a032c7af013901562088780809b0f3c0bf4045804202941f3403f822640c201dc03b123a00ec030897900a200d41e6803f008203b400a403f807601844bc8e3b007601844bc8629000500ee2708979007500f600f8083090d00ee01f84f7007a03c401d82c31d0a08f46918a9b1bca08c475a403b83d2102427b8035008a01940268a9b00aa00ec037821f07862d0c1ef84e31a86007c3de406f9bce3b04319816e80ab372403e816f1cf50136032804503d2403425384f703a21a2421e85390d6a0b3c271805500de00ec08e8ded1a560134760403b9d56376c01d82311d4901be6e48d0b1d0e013473d4065808a07a420484f7006a0e8c455806f043e024c044863307be1dec40a8064811337b469582f10036138c4858b37080202246bc409380fa08f4685406f9d823a1c6928de70c66024a022c1e9081213dc744806f1d4e028454d8de9008a3af2050cea709ee349c0e886891d7a0afc2828de880df3a2427b8035074622ac6938ebd003605c46f440458a0a0bc40ce403f807a03c401a83cd007e0b0c75b8eb91bca0dfc1e48edb0ffa126c4e7823d1a463b946ce8283024e3ad42fb8157023100fe01a83cd007e0014050806f017a3b94089808f008a18cc2a680e51d163aa41998fec81cb03ac1e487c91cf501160028ec71d1a3aac46d80450bd63b0205ec0bd0c660f243fe80e5093608ec6d140e59cf63d1c02740bd996632c474681291b4a3aac178810d0ffd01be05083cd168637b46e48deb00de3b940bc8333135902860028ec31bd23a2475382d711b60ed42f58ebc80df2d0c6f68d7d077a0dfc10f8de702ae02846ed403f80de00fc05e863307921ff411e8d0b093634a205ecec71d1a0ddc695403f968615bc675821d003600fa037cec31bd2349c1bb8e8880cb08f4675403d879a419401e80f100ca3ad44ad8eb880cb03c403280bd01d201bc00f80310bbe3582037c035079a01bc44a8297204e3b947aa8857022603942a98289011e020c6a140e981d2006c20988950f7a3d541ef87810ade0c4205ec137000a02f209bc0bd00d203a400d806e81d319dc685406f806201ba05ecea91cf6236c6ed406f80de154c0b880a7884e363a037cdc91bd635f40798d4280cb03c401e80351d7e3a1c0328ea51bce126c3fd87ff1dbe02f2032ce8705ae0014692816b1bcd014e19e866102be027201ec1d101e200f475c8de50236014c6ce8d711d0a007c04081ce807b41a4078803500ca03a401e84331536133427a8045032e06a403786bb0dea072c2dc82a108ba2b8c3b7808f1b9215bc1cb40459d1a37b41d98ec6807b41a403280e9006a07fc04d811b032e014c022806f00aa00f43a8808f0b72196405340e99cf63aa416b8ddb02d6126c68f87f908662a6c43a84cd0575019601a88ab09e213d42a280650a261af407481368233046475141299d8e3a3424d8dec81930bbc02086030252032405f406f806a01ba0cbc44d07f5029e22e80a681e3390c01a81971c7603c4719411b852e046a0cbce4b00a2010401e8243000a023c0188e331b7201541b483a08237026c01a8c0320ce11f421588f1023505fe0208ff282df0dfc1e48f2b1dbe0a220b3c25b04c6058e19e809c813f0f3404f414d8d160d8a0a5c019088901562488054828f10dc18f41458d1a090207fc03901fd04f601681448013078c0044135845a00a2095c0230471028e18580a28247074c15440fd83a61f3207ac029068d01460288d86812f0e04069405180a2025a04fc96f1582115c0d080b304f206e204dc45309ea2ada028ce3300a238ec0028db905e223ec44680f480a3014472180291c4a38cc04f809b06ae03146dc40ad866e300204fc09f079a4194001409f813e025c71980ad183a308437e80fd05e223ec086c5051eaa1eb442b87a30f021bac25c842d097903f6014833a815b38cc0288029015a390c7128e491c96026c71c84d700060d5c6aa8081088e0cd400388a510b220a425d8b0b11ea1c0c2048e4502461a7a07acd5500aa111a056c0291c4a027c00185fd151200c46aa80ad1c8a00a4712809f1c6635540cd8cfd005603c66dc82f111f63d5405ec857051100c6018845710fe09cc1f4810d0c8e16241af873e815b020405680550a122a6c1dc84cd0ea236e441e85b8815b11443f180a708ba16e460186bb04fe2c0c07d40a787da19fc2fe86c308120bd40d4827f0d76419a04fc0511c8501be1dc8565017d0146028806e813709cc23d40978052389203bc359008501be0dd8e3a80d71194187406380763aaa026c505041d00fe02681ec807718cc75340298012) (ReplayFast.packedGroup 6 0x96412d8271054102be0de804508b201da03ec1bd008a01dc057808f15c603440de8045015e023c571802b00a201dc03e80a310fe09cc59e8381064e080413f8de7024e1f843fe80f3059501f603e80bd01da0bc407a8b3d01e103d607682f100ee06f4022802b00a202bc0478ae3000202f4068827f051603c46f3887f011e2b8c10f81270fb63c140f680f3859e014a078c0811a8503b603b81bd008a00ac02880af011e2b8c00080bd0102034444682371ae5034632280e8817b06f402280af011e2b8c0158077017a367c06880e9812a096a068c1bd005602f46cf8045015e023c571864500ed02f60de802b0002014410f81311af902be0de802b015e19640428273040235f2057c1bd00560144057861b087e01f403b8005037a01146ed81191bd502be0b281bd0056014401480170046028c43f82730c3e08041af80b908ae374a03ec1bd0056014421f85531bcd01de03b807d037a00ac0288ce11a1602f404280ae817b342c03e81bd005601446708077011e02f404080ae817b06f4015807701d2336c14580d2815f02bc30d85531a523494832811906c902be01d8478814700ec1ab407d9a0201ae09a826d015e0fdc03b406384da311477f4045805201f409a8029086a00ac02280df00760d5c014843f168501160228633026a00a401580d10102037c6ba4045826a00a421a802b01a23b1414180df00760d5c1ee8209168500ae09a8029005601dc21a850d00fa001403180450052028c42b8f55005232c46598ec500ee00ec03f8e9d0586008c5a187811ebe25f428287a308161034269806b09790116014807d017a3d5402240bd8052028e47e8b42808b00a403e8077000a018c022821b0f5a00e45a182f100fe0b0c3c08505081203c40a840458c6600a401d8e99004604c45a1402b852e011459e8cc1204e01a409a8d0b1c6635847288e7b1b92007c04a8e87043e1ef441a8859110e17f4051840f1ce600ac14480bb82663a12051c7eb0f72185a04ad0670712116411a4045852e409c1938069008a025471d8db911fa02247aa821b0146391460188a10ba5028e04a8db900d2011447e8f551c7633f401d807f1c7226a4721409580d201143d0825d204e0c9c14b803b012a007c05d8ddb19d62f846e9802700fe379407b823f016a038c6f582cf0be215740678de7043e08dc3de892b081e0bb441a88870c2e186415280a28177025400f8045007601a43d0825d052e3304813832705e2022421f8237126624c410d8083059e023c19e8113046a02ec6928ebf0072009c0af82af09e61fca05dc6f501f502560229027064e0a5c074807f012a23f40448f55043e2cf414b8095017a35cc6b888471805025659e8d42808b04d47128dc5204e0c9c3d0825d052e00a47348b3d1ab6007c11f8d01007230dc0348e591876330432480bb004e01fc73080450106232404782cf067a044c11a815f055e04e4266818113861dba022c50510761e4c24f8373012a147c16786f30a82151c0d2848d022601147d340e9967a336a03bc44b005306f4014807701d208b40048e2481d3002402840778052018424a800519f900a6074802900c233f4030805100fe00ec14b88d500d21e840a3827301da057c013803902fd00a601480e901e604b431481371caa0f4408a80271dca0144349808f000a008c7288e591cc601dc07a4147991e258209bc1370052389209bc0291cc200a409685fd0c52009c002817b00721e848138c8f04ba099c1398327067e19f40a3815f026e059c07b817f9dca064454287f30a663ec43ab417b805204b4314808f000a03be72c8e6301ea3954077840f010a008c23b4179800a39620b3ce4f047e395a0a6ce51047e399a096c6a70052235414b8bb704ba17f4571812d103904de0af80270d161ce47ca81f906ce0b7c359801106da1fca096c051000a39647288d5b01ea007c04084510c361f5c73388bb0d163e540fc83670782086c0af80110fe500a60db802881e703cc0db8d0081e700a468040e981d203cc680806119f903a60748005092a018400440f38dda00a203cc67f00f21b243c882c504e620b2074c5f501d103be26684d7026d03a659c81fa8193259c44a40b58f42082c81340a3814602d428d83ee816b149405140ab86560b4c165409b837a38e2004c031045a0022018ce510086001412180ab0cea026c01880c91a02399c00d80e88157010c0558243079e02d477d80ef1caa399c2de8e6281df001468040b5808600145418243016a037c73380e99b1203cc6ad40df90fe09cc15b86ad05e6187a05aca830486180c72a80410156271473340ab83763982021ce6502f23964021868f202200d40558d5b003e1a3c0248e6103f2399c16b80350446023c5db825d03de1f4c3eb8edf10ae05fa055c27308ae2b0407784af0169010e72a804305b239840118c3b186e1bf40558e6705ae135c06f80e902ca2edc096877c81d3356c73380230446023a06fc87f04e60c9c2e488b30e5a05ec3ff40ab8d1e1ce43778167098205340558bb6808739543478e630086398401180df1cce12146e240df881e01e426685e51046209476f8f2b1f7212ec6c4853f01d218bc378814c8087398c207802301be023c0f08d8900460454285807f1cce34041e5804282f3396421a8179032e39541e687c50062399c6ad82d7003e)) (q (ReplayFast.packedGroup 6 0x23c0128087008e03441378cc10f6209641c2805106be0d6c49b80b112062484065857d00e201b449688f30a4e0c2405740e78012039a068c011054203444868489016a36240d78dc4817702b405d806587020a8403240bb815a02ec069c09d020a099417940bb816a015419e825b01a600c40284075817601441cf8055016a01d4018838102be19f203ac055016a02ec028839f01d201d433e803080eb0044012810503b201d2074c055016a371405d8d8900a217c42f78025074e03a4079808f001206bc10884fb01da1d2436d82e7062a0c4c20e890503ce241a079c0bb02e503a62f881c3028607241a1872a817702ec06981890221039e0018e2281bb001c33640d19982096c1c3809c8173001c17d40a98636198202ac007004a02e407683d1002217c41e785ef00aa1b7c23787670d6e05840f8821b01b9015601280b90022004c1898317062a01ec12480b9017600940768011062e0c5403d840900ea041c17380e7079a0f3c2f784390c56015427d899f04fe32d202ac01101720c5c012831500ea041c05d80ed0626015402880130be217bc36c82af0cc204e41bc808f0152034406540e7804a02e405d8055002203a41898317062a01ec07380130491039e01280bb01d20c5c008831500ea041c03d831301da01442f885ef01ce1b64008802500ea041c1e88013079e0abc330813906f203ca073c3cf00a20f44009876701ce198409c80f38aa202a406540e981d203b600883cd079e0c8c19286f70dea1fca074c3d10022004c2f883cf0bde1b7c23787670a2a14c4295838281770f442f883cf0bde03a405d86df08de1454186882081d30c8c19280fe81cb0f442f885ef0abe18b42d186e2817302e459e40d181d2039205cc0b5004a034c02a80b9015a0a8406882b705e503461e880130be20f3c2f782b304a602741c5838f07220342069c02503be09bc0868258817309cc04780e904b20eec1af835b017202c422080d281d30f441e68085130205a46c740d380a20f4405b80d3011d039600383d1079a27fc38040d387a2004c1e681390282048426680cb0e02008c3ee40d181ca1b8c0ca852f205d032e490891703ca247a064c0070dad031e00389fe81770c5c18a80fe816b17bc19c8134815f0d444d240ab800e1482053c0070489025e003804a8113001c1bf407d800e0f1203bc7c51b4501ae00383ac80cf017c6be4063800e08f201ec0070079017e003841880bb001c2104055837a0184028402b800e0cd2014c41101f1001e00380290056014e0de8e24805304d413681bf053e0fdc12b8259051a076c0318361070a08bc0fb86051e65001e01581e3026a37140f181350052006c0158047000e002472880530f4201a4813825d04e609c41938d5b0106023c19e823500aa053416f8e55201a13dc0f4803502361134063879e80ab078c09a802b00d2396401480b5059e0b5c2088e6702661a2473089090de23312029c02b0052011c6c480850102023c04b8d5a800f014c01481e3026a006c0158e511caa00241b883ed0fae3b7c00380551cce0b5c3ce812b1cc50156015850b00f21d847308e6313523962003c0290036001c41483ed0f120dc444287ff0fae19240f18135005639a405580671cc604ac16782d71cce078c09a802b0052090c57084231cb1014e01481e3026a006c0158e510012147430d8e66805700ec02e8633005601540148053043a006c02f81311ce5017e01480530822017c74484df1eaa1e0405d405f805205dc029402b8056017602a802900a60874030801b02623a32015c0550052014c10e84df00560c9c044863300a600a40238e891cf601a46c783310196109c04b808e80ab014c03080290036011c5a18dd300aa376c0dd8de500d2137c0158d7d1366023c571833d046a0edc22380d31a850156014841100a6087400d8be509be3d543c68a310f66268c02b805905922d142cc8523069a26740ac818b06121d2a015c05304b6096413f825d0055014e0de8e33037a0144014803b1c7200746dc82f1087e223447d8d551eaa28c442b80931c8a014c72180551c76010403485f90bb20b54286868b1c91014e0de8029007638e400e8db905e222346aa843f11f6024c1ce4045a0ca3afa015cc65005301ac0228dc500d601140538d5b10fe0c9c014843507022cf41398077058200ac6c48051000a3964734805d1cc2141443d837d011e395457181b900460a84029844105be2744733405d80d601dc02282c10056014472880a71ab621fc1938029086a0e0459e827300fa36241e88115034e056c72a8023015e02140478ae303420bcc150805300ba016c02f82cf05be174c09d82cb1cce398c26689b0815f186c8328e66814f01140358029086a029c0998e60814f029c022806b00ee0b040158d8900a2001472c801f010239440148e6907c23cac1f68edf0c36399c03e84350cf20a243c9883b011e3954266840f15c6044c38f80d11cc5029e022806b1b8901f60138076808b02bc03e81bd008a1924015805100ee029c12b827f000a31546288d8f1cf63a1c09387e30fb63d54782886f017a087c01184eb081e2d3413080c914ea145c2b9861708ce1184438889d184d029e0de8273014602bc03e802b00a23a1c0538552817b00ec73940af837a011403b80af017a034413883610b15034615080e8817b) (q (ReplayFast.packedGroup 6 0x19402d40999d0a026402f805a81330024048c277026901f65a3807c811b0d64019405b80b6374c07b89ae810f03c46be405b8016213409a803b1b8900be17e80e101490056282803480270054009802d013d00560c280138d4e005409e80130b0a055a009c015027a00bc043833d066e198400981a1005a044c13982f30202027459e82df01b613e4236818e805f09cc00980150cc200b40d0802f027a1cdc089809909f20b8c09a82df011a037a017c0150cc204f400981a1022600440268adf015a016c19e802f013213e416f80d2805f172c2bf87ec802b004c089802f0022013456f801502be05cc056809100b500be139802e810f004c382812f0afe0702017c02f010e0684016811305e606e45db80a1167a0ad406b80db12d603940c740a18baa16145fb402f834200b409a822d053e09ac00a872e802709cc00984e509d2044c01780bf0ab20efa048c26502c500be17984ab0371004e016802f0122004c0d0813d020609cc00a40998baa17342af87ec80b7068401681130e0a04bc2d4855f0baa15fc2c0813d0166016c5fb40918ec604f418e83d112de04740ae8f9106b6035200ac11305e6016c00a408d84ae096419b82a08027057408981a10ec60e941ad8012810f068408988e905fa0c5c1898660800f001c2394083800e028203fc007053901ee00380ea80f3001c15e4075800e0712039c0070af101c60038098809f001c027406d800e0772034c00710c10196003843080a7001c243404b800e106a024c007069500de003880e806b001c1ba402b800e0f2200fc007052900660038496801b001c1eb40098012398434880091cc2003402980091cc200ac025400d80923952004c009003606f4712800d1caa0f3403640099ca200640068e55037a38941e690650011006e0038e63001a39541ef83ad0fb200d473384030036007c6ad8d011c4a04a44b88d8904ba1e840044035800e003472a8e631ca200d471284db1a0200140b88e58806b00d4006ce5100ca06f4712802b001a39641e783d3001200dc58a406580d2135c0328e6680d3001c731829d1a0205e40038e6305723712032c065118e3892032c0071cc60f4c728802b1a0216f47338293006f01c46e2403592f2395200fc4031cc600dc003801b1a02100c0d58d5a8037006c0398e248037394401580051caa0194024816b028a356c00f80428033399c6e2807100ea39640028d010be201a401a80190c360ec471240198036006454b8e2480e3395402980751cb20014680801d0d12399c038861a80eb1a240038e670a0a218472a803502dd01be003857680d317b4332806f005e38940048069072501c603781bb1cc203dc238802d07523624042808f03422cf4139873080df0f3c6ad808101063624047804100de0ff4712406f9ab602046c48069001100ae0028e59001200ac019404b8376003472c402b80963984015806f0f41012e025800d00460f44346807f1b12101c047811700ba2c54731406f800e012c01187d91b8a0ae40378e6280570fac015406f8dde09741ec81ea80ab0b5c01180428097399c0118e5105ae010e00383948063001c23f400d800e340420883eb00623984021809909ae00347334031800e3404208801d187630dc018809907be0eb41eb804b0fb23d542b9848b07de166428b886b1ca221040378e6705ae24e4060808d00a901be0038d0108220eb47aa88d707dd01b658a800880ab029c680404380863892018ce25118e399c0188e610087001c6808411118e399c00e827a8067001c1ef40318062001c34a8d0108220074712805500660bec15e804b09f6133422084c501223bfa018c00700aa1a4c1f98d00801b231c7288e251cb23404021800d07022cf41398403052e0f8c047803100f203ba006c5fd1ab6147472a80f7000e1a2468084111c4a17cc00682991cc5003600686890dde03ec294821b048e052c16f8d890aba0a5c0674031800e39447348e5909661a5404786f3066600c43ff88c1021620cc388871305fe0dec1a9806d03c62b4416d8d5b10060064041877f02da0bda036c0071ca2023c199803111821c4c3a087110e5a1ffc41982e702160b3c72c80e70bfa001c34484c10a3a1b8c73183f51ca900c60478e5910ae00c2032ce611cb2001c0b84031819a3712015cdc51b1239640158081010a356c04780ad00da133426b8e6715a21d8c71282df00ca00c2036c0070572398c28286ff0972340442c8011100200bc71287c51cce2814728402b80da356c0158023005e3892036c0070c9d015608a80f71cc101360089012806f356c041808f010236240268e61006e01bc680404d800e356c0408d890106023c4bc8e5507a2045c56e8d0103763964000805d053a2114429868d099a13ec22084c51efa141c77f4037800e356c041808f0102362400080551caa00dc6e2816f009a396202ac007082a0af426b826d1e4e399a00ac02500220052009c19319020632008c02f00aa02d41e780e700da057c009807100da0044012807500f60f441e68661027a0b7c299857f09f101d603880a900d9004e4cc807100da0f4400983cd02be198409e81a105be1fb42e585cd09f101c603683af074e01d402a83d1016a023c05b86f3068a409c6c48dc503860b82036c055016a0f3c0738381079e0f4405a80550176039c03a86f3016e) (ReplayFast.packedGroup 6 0x4803b001600240038003000202ac025800d008e00146c98d1500e6006c0ba400d801a003c0008009000e25f40094001801200ec004806100063a7400b8001001a003c003854d066600cc03580370f86200442b82cb005e12f2006c00900760032003c029001202ac00180071cea017c6ea40078156000c6e98007001e0024055801100060bc40378e9a800f003c0048243008e001c2fb86ef00260bc42828202802702ac0018dd2800f090c0238015011e004400180ab001e009c00e80131bae0d5400340158022018c0088003015606f468c8cf100ba001a008c0090076002a007c0090076000c739400d8052000c74a400b8136000e00680111a1600a4742800f000a011c0018f47009e3722001c00f00120014001806100d6215c7aa8033008e008c0ff804d007202746b085ef0be21ef474380831b9214143c08923097a1024745853f07aa002a001c1bd0006005467c4011801a003c0de801100a2000c02383cf013a06f40068cfd0023004401680090022018400c80331002008c0098021099a007c04b802509ae0164695808f1a5202840858047059e2b8414740258052348a00fc01100260024030801e804300240308049003f11045d240198022001402680470046009400c801d1afa0234051401d801201ec015401980ce00ca008c011003200a4004805f19d9006600280470012016c0148de48023004400c8047000a01ac011844719c20104301897508d500660358f55037a006427d8a7507de00d40348409099a007469480571a49007600484fb006a1334034802b0046009c00f8deb1bce2b84167804280330044011800903fe020c03a803d00d6111c42b8f5500560184007801914ea0fbc1f8803500d212f4206840b0b261334269853f003a009c00f80871bd6379c04e803f013217c4005c00b0dde027a00fc2f10125007603587ad19d62dcc5bb82f100ca061c0a94019801200641738045003d0066282801119d6020c282802300ea015400380271bd6021c6f38689007e3db2008c0110012017c66740118022005600280468023004400a8d428023008c26684d71aee010c00382cf15c235ca007c00f0042008c00e80190066001c029801100aa00c40364067805200c46ce4053800a011c01480230012019c6ce80531ae1019e0118009018e019c00480c5010d006600e800f004201c4670801919b501c6007802100660074011805999c200c61ac80a2803b003c0108009204e0c9c0328ceb0012008c813832700ca001c00e8de6804300240de8051204e0c9c0de80651b71003e0de8e330012008c01987bd001d00763d0902706ba0a5c04a400f801e1e84813835d052e342c04a8e86801f363c00780850026109a007c009024a0374023400d8062003c03184d7001206f4006804700a202840168d551c9201ac053802109fe3912007c063037a00c403f800d008e0144020801d001e391202bc07715c100c60318029037a390a006c029037a01e4721800d01121044004807900e200c45a285730916087400e8edf0f123b6c1f785e900b2015c45782070a2e16640a482a300fa03f404580c680fb00a45f54071882201c401481bd1c8601e6208801d00f20024040821d09a6133c2668411003a02e40358033012e003403e85010f1a0dc43ec877b0916030c167805900ae2d340aa808b024602445cf4081801210440de8e331b7225cc47e40538102014a03dc505002a0bc4266809280ef04d433381ad0499011e004803b00523a8c0238e9100d601dc011807b014626cc6cb407b80ee018c023804d1a3d011e7488e7b008e00a4004805f1bb9011e03d800900ee00cc3bd806b10ae008c05280471ada31fc63d8043059e0b5c75480a9099a12e425d804900e215b42a384430a32060c4358815141d02a657085b6814b01dc03180a480f7002403b80611d5501de0de8e3a80db01dc6cf405d802604fa02dc2f100ca011680380c88053016c05483d100da251434680291ce6008c02e87c51d0d00a603680290152235c05c402985b201b44a286950012016c05481bb07a200a40448edf1db602b46928611004e13ec03d83f1008a0422056c40f102a374a036c05b015a01b402a80ad00b6008c00382d91d7d01b6004805b015a00cc3ec808910fa02a474580af043e103c08f806c815f0b6474340ad801202f4004805b0076002474d80331002126c6e94007800e002202dc009007602a400481bd0006014414b8e3905b22cf4722805b0d220172055c03b001102a60dd8ddb037639ec00481bd1c7600cc40080891db6205424d8ea5118a3aa2052c00900be33a2051c013011d027e23786db129207ca031c063001306f409a8008810b023c0428d8e805f0b3c04f400b801600ba02ec00b00b90286005817c813f002c25a409d8016038a04cc00b0e3d024e005814e8123002c2bd404d8016013203dc00b1dc90086010809280b706f4051401b80160ea2007c5f90155002e0488009001e002c02d82f11dae09fc5e9809d0015003e76d80888017026407b8e730132016c03d80d90016006c04c80f71ca600ec73b400b8036003c005813505623a1a00dc09f0c120264005884d026a006a04fc09901ee39cc02d809900f6026407b809f037a026407b810f000a0264259803b00c608ca04fc03b1ce1026608a8098813b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34722 : (runProg 6 (evenMask 217) (s34722,get4 s34722 0) p34722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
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
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h69 h74 h75 h85 h89 h101 h114 h117 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s34722 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,Z5178,Z941,Z941⟩,⟨Z1813,(R Z6306 u89 89),Z1813,Z1813⟩,⟨(R u113 Z2614 113),Z7407,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1155,Z5371,Z1155,Z1155⟩,⟨(R Z2025 u101 101),(R (R Z6572 u37 37) u101 101),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u118 Z2870 118),(R Z7701 u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z382,Z4171,Z382,Z382⟩,⟨(R u32 Z1418 32),Z5745,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2200,(R (R Z6810 u37 37) u101 101),Z2200,Z2200⟩,Z3109⟩,⟨⟨Z647,Z4926,Z647,Z647⟩,⟨(R u32 Z1582 32),Z6008,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R Z7067 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,Z5230,Z995,Z995⟩,⟨Z1848,(R (R Z6371 u37 37) u101 101),Z1848,Z1848⟩,⟨Z2671,Z7491,Z2671,Z2671⟩⟩,⟨⟨Z269,Z3842,Z269,Z269⟩,⟨(R u32 Z1206 32),Z5507,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),(R (R Z6613 u37 37) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7751,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z492 74),Z4452,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1456 96),Z5816,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z6853,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3150⟩,⟨⟨(R u74 Z702 74),Z5041,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1640 32),(R (R Z6072 u37 37) u101 101),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2411 48),(R (R Z7148 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,Z5265,Z1029,Z1029⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7536,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z309,Z3871,Z309,Z309⟩,⟨(R u96 Z1244 96),Z5649,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2112,Z6652,Z2112,Z2112⟩,⟨(R u123 Z3030 123),(R (R Z7807 u37 37) u101 101),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R u74 Z510 74),Z4739,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1508,Z5862,Z1508,Z1508⟩,⟨Z2301,(R Z6922 u75 75),Z2301,Z2301⟩,Z3211⟩,⟨⟨Z765,Z5069,Z765,Z765⟩,⟨(R u96 Z1657 96),(R (R Z6137 u37 37) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),(R Z7319 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3447⟩⟩,⟨⟨⟨Z175,Z3735,Z175,Z175⟩,⟨(R (R Z1119 u21 21) u54 54),Z5309,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1984,(R Z6524 u89 89),Z1984,Z1984⟩,⟨Z2820,(R (R Z7605 u37 37) u101 101),Z2820,Z2820⟩⟩,⟨⟨Z344,Z3989,Z344,Z344⟩,⟨(R u74 Z1350 74),Z5702,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2162 u10 10),(R (R Z6740 u37 37) u101 101),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u123 Z3050 123)⟩,⟨⟨Z611,Z4839,Z611,Z611⟩,⟨(R u96 Z1549 96),Z5960,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2343 u101 101),(R (R (R Z6984 u37 37) u89 89) u101 101),(R Z2343 u101 101),(R Z2343 u101 101)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5133,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1751,(R (R (R Z6261 u37 37) u75 75) u101 101),Z1751,Z1751⟩,⟨(R u112 Z2483 112),(R Z7366 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z5186,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1818,Z6322,Z1818,Z1818⟩,⟨Z2628,Z7420,Z2628,Z2628⟩⟩,⟨⟨Z250,Z3806,Z250,Z250⟩,⟨(R u85 Z1177 85),Z5381,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2029 u101 101),Z6588,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u123 (R u113 Z2921 113) 123),(R (R (R Z7708 u37 37) u89 89) u101 101),(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨Z400,Z4211,Z400,Z400⟩,⟨(R u32 Z1425 32),Z5749,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,(R Z6830 u89 89),Z2217,Z2217⟩,Z3119⟩,⟨⟨Z656,Z4932,Z656,Z656⟩,⟨(R u96 Z1602 96),Z6026,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),(R (R Z7099 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,Z5248,Z1005,Z1005⟩,⟨Z1854,Z6390,Z1854,Z1854⟩,⟨(R Z2675 u114 114),Z7495,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z287,Z3854,Z287,Z287⟩,⟨(R u32 Z1215 32),Z5547,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),(R (R Z6617 u37 37) u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2979,(R (R Z7773 u37 37) u101 101),Z2979,Z2979⟩⟩,⟨⟨(R u74 Z498 74),Z4535,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1472,Z5827,Z1472,Z1472⟩,⟨(R u48 Z2261 48),(R (R Z6860 u37 37) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3156 u117 117)⟩,⟨⟨(R u74 Z715 74),Z5057,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1645 96),Z6080,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z7155,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3425⟩⟩,⟨⟨⟨Z152,Z3682,Z152,Z152⟩,⟨Z1037,Z5272,Z1037,Z1037⟩,⟨(R (R Z1948 u37 37) u54 54),Z6446,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2787,(R (R Z7543 u37 37) u101 101),Z2787,Z2787⟩⟩,⟨⟨Z316,Z3875,Z316,Z316⟩,⟨(R (R Z1278 u9 9) u57 57),Z5659,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2134,Z6692,Z2134,Z2134⟩,⟨(R u123 Z3035 123),Z7820,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z522,Z4756,Z522,Z522⟩,⟨(R u32 Z1521 32),Z5867,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2308,Z6937,Z2308,Z2308⟩,(R u123 Z3248 123)⟩,⟨⟨(R Z775 u75 75),Z5077,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6142,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2471 48),(R (R (R (R Z7345 u37 37) u75 75) u89 89) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3455⟩⟩,⟨⟨⟨Z180,Z3758,Z180,Z180⟩,⟨(R u85 Z1126 85),Z5332,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1996,Z6536,Z1996,Z1996⟩,⟨Z2831,(R (R Z7611 u37 37) u101 101),Z2831,Z2831⟩⟩,⟨⟨(R Z349 u69 69),Z4025,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1363,Z5707,Z1363,Z1363⟩,⟨(R u74 Z2169 74),(R Z6770 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3075 u59 59)⟩,⟨⟨Z621,Z4867,Z621,Z621⟩,⟨(R u96 Z1559 96),(R Z5986 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2347 u101 101),Z6994,(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3317⟩,⟨⟨(R Z905 u50 50),Z5140,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R Z1763 u114 114),(R Z6266 u75 75),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u49 Z2500 49),(R (R (R Z7373 u37 37) u75 75) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z983 u81 81),Z5196,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1822,Z6340,Z1822,Z1822⟩,⟨Z2648,(R (R Z7453 u37 37) u101 101),Z2648,Z2648⟩⟩,⟨⟨Z259,Z3824,Z259,Z259⟩,⟨(R u85 Z1187 85),Z5410,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u48 Z2039 48),(R (R Z6601 u37 37) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u123 (R u113 Z2933 113) 123),(R (R Z7733 u37 37) u101 101),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨Z405,Z4259,Z405,Z405⟩,⟨(R u32 Z1432 32),Z5764,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u123 Z2229 123),(R Z6835 u89 89),(R u123 Z2229 123),(R u123 Z2229 123)⟩,(R Z3130 u57 57)⟩,⟨⟨(R Z668 u69 69),Z4992,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1607 96),Z6046,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),(R Z7121 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1017,Z5257,Z1017,Z1017⟩,⟨Z1859,Z6410,Z1859,Z1859⟩,⟨(R Z2680 u114 114),(R Z7513 u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z294 u69 69),Z3861,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1221 32),Z5563,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R (R Z6625 u37 37) u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u114 114),Z7784,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 Z502 74),Z4588,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1482,Z5834,Z1482,Z1482⟩,⟨(R u112 Z2275 112),Z6870,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3179 u54 54)⟩,⟨⟨Z736,Z5061,Z736,Z736⟩,⟨(R u96 Z1649 96),Z6110,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7299 u37 37) u75 75) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3432⟩⟩,⟨⟨⟨Z159,Z3699,Z159,Z159⟩,⟨Z1041,Z5287,Z1041,Z1041⟩,⟨(R u118 Z1966 118),(R (R (R Z6501 u37 37) u89 89) u101 101),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2795,(R (R (R Z7580 u37 37) u89 89) u101 101),Z2795,Z2795⟩⟩,⟨⟨(R Z323 u3 3),Z3879,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1311,Z5669,Z1311,Z1311⟩,⟨Z2139,Z6717,Z2139,Z2139⟩,⟨(R u123 Z3042 123),Z7839,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4773,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5872,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2319 u37 37),Z6949,(R Z2319 u37 37),(R Z2319 u37 37)⟩,(R u123 Z3254 123)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5097,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6158,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2475 112),(R Z7353 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3488⟩⟩,⟨⟨⟨Z186,Z3762,Z186,Z186⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5357,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2002,Z6542,Z2002,Z2002⟩,⟨(R Z2836 u117 117),(R Z7688 u89 89),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z354,Z4039,Z354,Z354⟩,⟨Z1374,Z5720,Z1374,Z1374⟩,⟨(R u74 Z2177 74),Z6783,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u123 Z3082 123)⟩,⟨⟨Z632,Z4903,Z632,Z632⟩,⟨(R u32 Z1574 32),Z5996,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),(R (R Z7009 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3321⟩,⟨⟨Z920,Z5145,Z920,Z920⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6278 u75 75),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2518 113),(R Z7384 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z988 u81 81),Z5211,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1844,(R Z6360 u89 89),Z1844,Z1844⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7465 u37 37) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z263,Z3829,Z263,Z263⟩,⟨Z1191,Z5416,Z1191,Z1191⟩,⟨(R u48 Z2047 48),(R (R Z6605 u37 37) u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,(R (R Z7744 u37 37) u101 101),Z2959,Z2959⟩⟩,⟨⟨(R u74 Z486 74),Z4299,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1446 96),Z5784,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z6842,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3138⟩,⟨⟨Z679,Z5007,Z679,Z679⟩,⟨(R u32 Z1629 32),(R Z6060 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),Z7138,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1022,Z5261,Z1022,Z1022⟩,⟨Z1865,(R (R Z6418 u37 37) u101 101),Z1865,Z1865⟩,⟨(R u118 Z2775 118),(R (R Z7523 u37 37) u101 101),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1236 96),Z5603,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6632,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2998 u114 114),(R (R Z7800 u37 37) u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 Z506 74),Z4720,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u85 Z1501 85),Z5851,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2285 112),Z6892,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u118 Z3189 118)⟩,⟨⟨Z740,Z5065,Z740,Z740⟩,⟨(R u96 Z1653 96),(R Z6126 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z7312 u37 37) u75 75) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3437⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3706,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5303,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 Z1970 118),(R Z6508 u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2807,(R (R Z7597 u37 37) u101 101),Z2807,Z2807⟩⟩,⟨⟨Z333,Z3886,Z333,Z333⟩,⟨(R Z1330 u10 10),Z5683,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2150,Z6722,Z2150,Z2150⟩,(R u123 Z3046 123)⟩,⟨⟨(R Z588 u10 10),Z4779,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1535 32),Z5942,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2334,Z6962,Z2334,Z2334⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5116,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1735 u50 50),(R Z6242 u75 75),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2479 112),(R Z7359 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3496⟩⟩,⟨⟨⟨Z190,Z3767,Z190,Z190⟩,⟨(R u118 Z1137 118),Z5363,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2021,Z6566,Z2021,Z2021⟩,⟨(R Z2864 u54 54),(R Z7693 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z377,Z4129,Z377,Z377⟩,⟨(R u123 Z1395 123),Z5731,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2183,(R Z6795 u89 89),Z2183,Z2183⟩,Z3093⟩,⟨⟨(R Z639 u9 9),Z4910,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z6000 u37 37) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),(R (R Z7015 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3327⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5156,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1799,(R Z6290 u75 75),Z1799,Z1799⟩,⟨(R u113 Z2604 113),Z7402,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z958 u51 51),Z5183,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1814,(R Z6308 u89 89),Z1814,Z1814⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7408,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨(R u1 Z199 1),Z3794,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1167,Z5372,Z1167,Z1167⟩,⟨(R Z2026 u101 101),Z6576,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2872,(R Z7702 u89 89),Z2872,Z2872⟩⟩,⟨⟨Z385,Z4172,Z385,Z385⟩,⟨(R u32 Z1419 32),Z5746,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2202,Z6814,Z2202,Z2202⟩,Z3113⟩,⟨⟨Z648,Z4927,Z648,Z648⟩,⟨(R u96 Z1599 96),Z6014,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R (R Z7074 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,Z5236,Z997,Z997⟩,⟨Z1851,(R (R Z6372 u37 37) u101 101),Z1851,Z1851⟩,⟨Z2672,Z7492,Z2672,Z2672⟩⟩,⟨⟨Z270,Z3847,Z270,Z270⟩,⟨(R u32 Z1209 32),Z5508,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),(R (R Z6614 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7769 u37 37) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z495 74),Z4509,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1457 96),Z5824,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),(R (R Z6856 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3152 u117 117)⟩,⟨⟨(R u74 Z703 74),Z5053,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1642 32),Z6074,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R (R Z7149 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z5266,Z1031,Z1031⟩,⟨Z1937,Z6428,Z1937,Z1937⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7539 u37 37) u101 101),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z310,Z3872,Z310,Z310⟩,⟨(R u96 Z1245 96),Z5651,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2122,Z6660,Z2122,Z2122⟩,⟨(R u123 Z3031 123),(R (R Z7812 u37 37) u101 101),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R u74 Z511 74),Z4745,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1512 85),Z5864,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2302,(R (R (R Z6924 u37 37) u75 75) u101 101),Z2302,Z2302⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z771 u75 75),Z5070,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1658 96),(R (R Z6138 u37 37) u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),(R (R Z7321 u75 75) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3449⟩⟩,⟨⟨⟨Z176,Z3737,Z176,Z176⟩,⟨(R u85 Z1122 85),Z5311,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1987,(R Z6530 u89 89),Z1987,Z1987⟩,⟨Z2821,(R (R Z7606 u37 37) u101 101),Z2821,Z2821⟩⟩,⟨⟨Z345,Z4011,Z345,Z345⟩,⟨(R u74 Z1353 74),Z5703,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2164,Z6741,Z2164,Z2164⟩,(R u123 Z3051 123)⟩,⟨⟨(R Z616 u75 75),Z4843,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1556 96),(R Z5966 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,(R Z6991 u89 89),Z2344,Z2344⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z883,Z5137,Z883,Z883⟩,⟨Z1760,(R (R (R Z6262 u37 37) u75 75) u101 101),Z1760,Z1760⟩,⟨(R u112 Z2484 112),(R Z7367 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z5189,Z967,Z967⟩,⟨Z1819,Z6326,Z1819,Z1819⟩,⟨Z2645,(R Z7435 u89 89),Z2645,Z2645⟩⟩,⟨⟨Z251,Z3808,Z251,Z251⟩,⟨(R u85 Z1178 85),Z5391,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2032 48),Z6590,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2924 113),(R (R (R Z7709 u37 37) u89 89) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z401,Z4212,Z401,Z401⟩,⟨(R u32 Z1426 32),Z5750,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 Z2218 123),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3120⟩,⟨⟨Z660,Z4940,Z660,Z660⟩,⟨(R u96 Z1603 96),Z6030,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),Z7104,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1014,Z5250,Z1014,Z1014⟩,⟨Z1856,Z6392,Z1856,Z1856⟩,⟨(R Z2676 u114 114),Z7497,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z288,Z3858,Z288,Z288⟩,⟨(R u32 Z1216 32),Z5550,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),(R (R Z6618 u37 37) u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,(R (R Z7775 u37 37) u101 101),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z499 74),Z4536,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1473,Z5830,Z1473,Z1473⟩,⟨(R u112 Z2269 112),(R (R Z6862 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3157 u117 117)⟩,⟨⟨Z721,Z5058,Z721,Z721⟩,⟨(R u96 Z1646 96),Z6090,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),Z7160,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3427⟩⟩,⟨⟨⟨Z154,Z3683,Z154,Z154⟩,⟨Z1038,Z5276,Z1038,Z1038⟩,⟨(R Z1950 u54 54),Z6448,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2789,(R (R Z7545 u37 37) u101 101),Z2789,Z2789⟩⟩,⟨⟨Z320,Z3876,Z320,Z320⟩,⟨(R (R Z1279 u9 9) u57 57),Z5662,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2135,Z6700,Z2135,Z2135⟩,⟨(R u123 Z3037 123),Z7827,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z531,Z4757,Z531,Z531⟩,⟨(R u32 Z1522 32),Z5869,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2311,(R (R Z6938 u37 37) u101 101),Z2311,Z2311⟩,(R u123 Z3249 123)⟩,⟨⟨Z777,Z5078,Z777,Z777⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6144,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2472 112),(R (R Z7347 u75 75) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3456⟩⟩,⟨⟨⟨Z183,Z3759,Z183,Z183⟩,⟨(R u85 Z1127 85),Z5336,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1997,(R (R Z6537 u37 37) u101 101),Z1997,Z1997⟩,⟨Z2833,Z7617,Z2833,Z2833⟩⟩,⟨⟨(R Z350 u69 69),Z4027,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1368,Z5712,Z1368,Z1368⟩,⟨Z2170,(R (R (R Z6771 u37 37) u75 75) u101 101),Z2170,Z2170⟩,(R Z3077 u59 59)⟩,⟨⟨Z622,Z4888,Z622,Z622⟩,⟨(R u96 Z1560 96),Z5990,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),Z6995,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3318⟩,⟨⟨(R Z906 u50 50),Z5141,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1765,(R Z6267 u75 75),Z1765,Z1765⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z7374 u37 37) u75 75) u101 101),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z984 u81 81),Z5197,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1828,Z6350,Z1828,Z1828⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7461 u37 37) u101 101),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z260,Z3826,Z260,Z260⟩,⟨(R u85 Z1188 85),Z5411,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2041 48),(R (R Z6602 u37 37) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2936 113),Z7734,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4279,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1440 96),Z5765,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2232 123),Z6839,(R u123 Z2232 123),(R u123 Z2232 123)⟩,(R Z3131 u57 57)⟩,⟨⟨(R Z669 u69 69),Z4993,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1608 96),Z6048,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R (R Z7129 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3373⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3649,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1018,Z5258,Z1018,Z1018⟩,⟨Z1860,Z6414,Z1860,Z1860⟩,⟨(R u49 Z2692 49),(R (R (R Z7514 u37 37) u89 89) u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z295 u69 69),Z3862,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1229 96),Z5581,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,(R (R Z6627 u37 37) u101 101),Z2083,Z2083⟩,⟨(R Z2994 u114 114),Z7791,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u74 Z503 74),Z4685,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1485,Z5836,Z1485,Z1485⟩,⟨(R u112 Z2279 112),Z6878,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3180 u54 54)⟩,⟨⟨Z737,Z5062,Z737,Z737⟩,⟨(R u96 Z1650 96),Z6114,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R (R Z7309 u75 75) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3433⟩⟩,⟨⟨⟨Z160,Z3701,Z160,Z160⟩,⟨(R u85 Z1070 85),Z5293,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u118 Z1967 118),(R (R (R Z6502 u37 37) u89 89) u101 101),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2796,(R Z7582 u89 89),Z2796,Z2796⟩⟩,⟨⟨(R Z326 u3 3),Z3880,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1312,Z5671,Z1312,Z1312⟩,⟨Z2141,Z6718,Z2141,Z2141⟩,(R u123 Z3043 123)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4774,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5879,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2327,Z6950,Z2327,Z2327⟩,(R u123 Z3255 123)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5100,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1712,Z6160,Z1712,Z1712⟩,⟨(R u112 Z2476 112),(R (R (R Z7354 u37 37) u75 75) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3489⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5359,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2009,Z6546,Z2009,Z2009⟩,⟨(R Z2837 u117 117),(R (R (R Z7689 u37 37) u89 89) u101 101),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z359,Z4104,Z359,Z359⟩,⟨Z1377,Z5726,Z1377,Z1377⟩,⟨(R u74 Z2178 74),(R (R Z6785 u37 37) u101 101),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R u123 Z3086 123)⟩,⟨⟨Z633,Z4904,Z633,Z633⟩,⟨(R u32 Z1575 32),(R (R Z5997 u37 37) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),(R (R Z7010 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3323⟩,⟨⟨Z921,Z5146,Z921,Z921⟩,⟨Z1796,(R Z6280 u75 75),Z1796,Z1796⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R Z7392 u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z5213,Z989,Z989⟩,⟨Z1845,Z6366,Z1845,Z1845⟩,⟨Z2659,(R (R Z7467 u37 37) u101 101),Z2659,Z2659⟩⟩,⟨⟨Z265,Z3830,Z265,Z265⟩,⟨Z1193,Z5417,Z1193,Z1193⟩,⟨(R u48 Z2048 48),(R (R Z6606 u37 37) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R (R Z7745 u37 37) u101 101),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z488 74),Z4311,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1450 96),Z5785,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z6844,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3141⟩,⟨⟨Z680,Z5015,Z680,Z680⟩,⟨(R u32 Z1632 32),Z6066,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),Z7142,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z5262,Z1023,Z1023⟩,⟨Z1866,(R (R Z6419 u37 37) u101 101),Z1866,Z1866⟩,⟨(R u118 Z2776 118),(R (R Z7531 u37 37) u101 101),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R u96 Z1238 96),Z5615,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6640,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u123 Z3026 123),(R (R Z7802 u37 37) u101 101),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨(R u74 Z507 74),Z4728,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1502,Z5852,Z1502,Z1502⟩,⟨(R u112 Z2286 112),(R (R Z6893 u37 37) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3190⟩,⟨⟨Z742,Z5066,Z742,Z742⟩,⟨(R u96 Z1654 96),(R Z6128 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),(R Z7313 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3439⟩⟩,⟨⟨⟨Z172,Z3708,Z172,Z172⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5304,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1972 u101 101),(R Z6510 u89 89),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2810 u51 51),Z7599,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z334,Z3977,Z334,Z334⟩,⟨(R Z1333 u10 10),Z5692,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2157,(R (R Z6723 u37 37) u101 101),Z2157,Z2157⟩,(R u123 Z3047 123)⟩,⟨⟨Z590,Z4787,Z590,Z590⟩,⟨(R u96 Z1546 96),Z5943,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,(R (R Z6963 u37 37) u101 101),Z2337,Z2337⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5122,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1736 u50 50),(R (R Z6250 u75 75) u89 89),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2480 112),(R (R (R Z7362 u37 37) u75 75) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3498⟩⟩,⟨⟨⟨Z191,Z3771,Z191,Z191⟩,⟨Z1138,Z5368,Z1138,Z1138⟩,⟨Z2022,(R (R Z6569 u37 37) u101 101),Z2022,Z2022⟩,⟨Z2865,(R (R (R Z7697 u37 37) u89 89) u101 101),Z2865,Z2865⟩⟩,⟨⟨Z378,Z4147,Z378,Z378⟩,⟨(R u123 Z1404 123),Z5733,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2189,Z6796,Z2189,Z2189⟩,Z3104⟩,⟨⟨(R Z641 u9 9),Z4915,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1579 32),Z6002,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),Z7016,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3328⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5160,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1800,(R Z6292 u75 75),Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R (R Z7403 u37 37) u101 101),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z959 u3 3) u51 51),Z5184,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1815,Z6316,Z1815,Z1815⟩,⟨(R u123 (R u113 Z2616 113) 123),(R (R Z7415 u37 37) u101 101),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨(R u1 Z205 1),Z3799,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1169 u21 21),Z5374,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2027 u101 101),Z6578,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u118 Z2879 118),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z391,Z4192,Z391,Z391⟩,⟨(R u32 Z1420 32),Z5747,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,Z6815,Z2204,Z2204⟩,Z3114⟩,⟨⟨Z650,Z4929,Z650,Z650⟩,⟨(R u96 Z1600 96),Z6018,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),Z7082,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z5242,Z999,Z999⟩,⟨Z1852,Z6378,Z1852,Z1852⟩,⟨Z2673,(R (R Z7493 u37 37) u101 101),Z2673,Z2673⟩⟩,⟨⟨Z272,Z3848,Z272,Z272⟩,⟨(R u32 Z1210 32),Z5531,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),(R (R Z6615 u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2973,(R (R Z7770 u37 37) u101 101),Z2973,Z2973⟩⟩,⟨⟨(R u74 Z496 74),Z4511,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1458 96),Z5825,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),(R (R Z6857 u37 37) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3153 u117 117)⟩,⟨⟨(R u74 Z704 74),Z5055,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1643 96),Z6076,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),(R (R Z7151 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3399⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3679,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1035,Z5267,Z1035,Z1035⟩,⟨Z1942,Z6436,Z1942,Z1942⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z7540 u37 37) u101 101),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z314,Z3873,Z314,Z314⟩,⟨(R u96 Z1247 96),Z5652,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2131,Z6664,Z2131,Z2131⟩,⟨(R u123 Z3032 123),(R (R Z7814 u37 37) u101 101),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z518,Z4751,Z518,Z518⟩,⟨(R Z1515 u89 89),Z5865,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2305,(R Z6929 u75 75),Z2305,Z2305⟩,Z3235⟩,⟨⟨(R Z773 u75 75),Z5071,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1659,(R (R Z6139 u37 37) u101 101),Z1659,Z1659⟩,⟨(R u48 Z2468 48),(R (R (R Z7324 u37 37) u75 75) u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3452⟩⟩,⟨⟨⟨Z177,Z3741,Z177,Z177⟩,⟨(R u85 Z1124 85),Z5312,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1994,(R Z6532 u89 89),Z1994,Z1994⟩,⟨Z2822,(R (R Z7608 u37 37) u101 101),Z2822,Z2822⟩⟩,⟨⟨(R Z347 u69 69),Z4013,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1355 u89 89),Z5704,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2166 74),(R Z6765 u75 75),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3052⟩,⟨⟨Z618,Z4848,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5974,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2345 u101 101),Z6992,(R Z2345 u101 101),(R Z2345 u101 101)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z894,Z5138,Z894,Z894⟩,⟨(R Z1761 u114 114),(R (R (R Z6263 u37 37) u75 75) u101 101),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2485 112),(R (R (R Z7370 u37 37) u75 75) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z968,Z5191,Z968,Z968⟩,⟨Z1820,Z6328,Z1820,Z1820⟩,⟨Z2646,(R (R (R Z7436 u37 37) u89 89) u101 101),Z2646,Z2646⟩⟩,⟨⟨Z257,Z3820,Z257,Z257⟩,⟨(R u85 Z1185 85),Z5393,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2035 48),Z6592,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2927 113),(R (R (R Z7711 u37 37) u89 89) u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z403,Z4236,Z403,Z403⟩,⟨(R u32 Z1430 32),Z5751,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u123 Z2223 123),(R Z6832 u89 89),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3121⟩,⟨⟨(R Z665 u69 69),Z4942,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1604 96),(R Z6038 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),(R Z7119 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3644,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1015,Z5252,Z1015,Z1015⟩,⟨Z1857,(R Z6406 u89 89),Z1857,Z1857⟩,⟨(R Z2677 u114 114),Z7500,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨(R u32 Z1218 32),Z5560,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),(R (R Z6619 u37 37) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,Z7779,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z500 74),Z4572,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1476,Z5831,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z6863,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3158⟩,⟨⟨Z724,Z5059,Z724,Z724⟩,⟨(R u96 Z1647 96),Z6092,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),Z7167,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3428⟩⟩,⟨⟨⟨Z156,Z3684,Z156,Z156⟩,⟨Z1039,Z5280,Z1039,Z1039⟩,⟨(R u118 Z1962 118),(R Z6498 u89 89),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2790,Z7551,Z2790,Z2790⟩⟩,⟨⟨(R Z321 u3 3),Z3877,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5666,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,⟨(R u123 Z3038 123),Z7831,(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4763,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5870,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2314,Z6946,Z2314,Z2314⟩,(R u123 Z3250 123)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5083,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6148,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2473 112),(R (R Z7349 u75 75) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3460⟩⟩,⟨⟨⟨Z184,Z3760,Z184,Z184⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5350,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R Z1999 u37 37),(R (R Z6538 u37 37) u101 101),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R Z2834 u117 117),Z7619,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R Z352 u69 69),Z4031,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1371,Z5713,Z1371,Z1371⟩,⟨(R u74 Z2171 74),(R Z6772 u75 75),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3078⟩,⟨⟨Z627,Z4900,Z627,Z627⟩,⟨(R u96 Z1561 96),Z5992,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R (R Z7001 u37 37) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3319⟩,⟨⟨(R Z907 u50 50),Z5143,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6270 u75 75),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2512 113),(R (R (R Z7376 u37 37) u75 75) u101 101),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3615,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z985 u81 81),Z5198,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1834,Z6352,Z1834,Z1834⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7462 u37 37) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z261,Z3827,Z261,Z261⟩,⟨(R u85 Z1189 85),Z5413,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u48 Z2044 48),(R (R Z6603 u37 37) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,(R (R Z7741 u37 37) u101 101),Z2946,Z2946⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4283,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1444 96),Z5773,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2237 u75 75),(R (R Z6840 u37 37) u101 101),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3132⟩,⟨⟨(R Z670 u69 69),Z4994,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1627 32),Z6050,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),Z7130,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3375⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3651,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1019,Z5259,Z1019,Z1019⟩,⟨Z1863,Z6416,Z1863,Z1863⟩,⟨(R (R (R Z2705 u21 21) u37 37) u54 54),(R Z7518 u89 89),(R (R (R Z2705 u21 21) u37 37) u54 54),(R (R (R Z2705 u21 21) u37 37) u54 54)⟩⟩,⟨⟨(R Z296 u69 69),Z3863,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1232 96),Z5586,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,(R (R Z6628 u37 37) u101 101),Z2084,Z2084⟩,⟨(R Z2996 u114 114),(R (R Z7797 u37 37) u101 101),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u74 Z504 74),Z4689,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1490 u21 21),Z5837,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2280 112),Z6880,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3182 u54 54)⟩,⟨⟨Z738,Z5063,Z738,Z738⟩,⟨(R u96 Z1651 96),Z6118,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R Z7310 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3434⟩⟩,⟨⟨⟨Z161,Z3703,Z161,Z161⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5298,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1968,(R (R (R Z6503 u37 37) u89 89) u101 101),Z1968,Z1968⟩,⟨Z2797,(R (R Z7589 u37 37) u101 101),Z2797,Z2797⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨Z1314,Z5679,Z1314,Z1314⟩,⟨Z2142,(R Z6720 u89 89),Z2142,Z2142⟩,(R u123 Z3044 123)⟩,⟨⟨Z565,Z4775,Z565,Z565⟩,⟨(R u32 Z1533 32),(R Z5891 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,(R (R Z6951 u37 37) u101 101),Z2331,Z2331⟩,Z3261⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5104,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1727,(R Z6236 u75 75),Z1727,Z1727⟩,⟨(R u112 Z2477 112),(R Z7355 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3493⟩⟩,⟨⟨⟨Z188,Z3764,Z188,Z188⟩,⟨Z1133,Z5360,Z1133,Z1133⟩,⟨Z2010,Z6548,Z2010,Z2010⟩,⟨(R Z2839 u117 117),(R Z7690 u89 89),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z365,Z4123,Z365,Z365⟩,⟨Z1381,Z5727,Z1381,Z1381⟩,⟨(R u74 Z2180 74),Z6786,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u123 Z3087 123)⟩,⟨⟨Z634,Z4905,Z634,Z634⟩,⟨(R u32 Z1576 32),(R (R Z5998 u37 37) u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),(R (R Z7012 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3325⟩,⟨⟨(R Z930 u81 81),Z5147,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1797,(R Z6282 u75 75),Z1797,Z1797⟩,⟨(R u113 Z2602 113),Z7398,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,Z5217,Z992,Z992⟩,⟨Z1846,(R (R Z6369 u37 37) u101 101),Z1846,Z1846⟩,⟨Z2661,Z7471,Z2661,Z2661⟩⟩,⟨⟨Z267,Z3831,Z267,Z267⟩,⟨Z1199,Z5459,Z1199,Z1199⟩,⟨(R u48 Z2050 48),(R (R Z6607 u37 37) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,(R (R Z7747 u37 37) u101 101),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z489 74),Z4333,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1451 96),Z5787,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z6845,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3144⟩,⟨⟨(R Z694 u10 10),Z5020,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1633 32),(R (R Z6070 u37 37) u101 101),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),(R (R Z7145 u37 37) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3658,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1024,Z5263,Z1024,Z1024⟩,⟨Z1869,(R (R Z6420 u37 37) u101 101),Z1869,Z1869⟩,⟨(R u118 Z2780 118),Z7533,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z304,Z3869,Z304,Z304⟩,⟨(R u96 Z1241 96),Z5616,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6644,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u123 Z3028 123),(R (R Z7804 u37 37) u101 101),(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨(R u74 Z508 74),Z4732,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u85 Z1506 85),Z5859,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2287 112),Z6894,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u118 Z3202 118)⟩,⟨⟨Z748,Z5067,Z748,Z748⟩,⟨(R u96 Z1655 96),Z6132,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),(R Z7316 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3445⟩⟩,⟨⟨⟨Z173,Z3710,Z173,Z173⟩,⟨Z1095,Z5305,Z1095,Z1095⟩,⟨Z1977,(R Z6512 u89 89),Z1977,Z1977⟩,⟨(R Z2812 u51 51),Z7601,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z336,Z3981,Z336,Z336⟩,⟨(R u74 Z1347 74),Z5697,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2158 u10 10),Z6725,(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R u123 Z3048 123)⟩,⟨⟨(R Z591 u10 10),Z4789,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1547 96),Z5951,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,Z6970,Z2340,Z2340⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5127,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1737 u50 50),(R (R Z6252 u75 75) u89 89),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2481 112),(R Z7363 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3500⟩⟩,⟨⟨⟨Z192,Z3773,Z192,Z192⟩,⟨(R u118 Z1140 118),Z5369,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2023,(R (R Z6570 u37 37) u101 101),Z2023,Z2023⟩,⟨(R Z2866 u54 54),(R Z7698 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z379,Z4148,Z379,Z379⟩,⟨(R (R Z1407 u75 75) u89 89),Z5743,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2191,(R (R Z6798 u37 37) u101 101),Z2191,Z2191⟩,Z3105⟩,⟨⟨(R Z643 u9 9),Z4916,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1580 32),Z6004,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7060 u37 37) u75 75) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3331⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5167,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1809,Z6298,Z1809,Z1809⟩,⟨(R u123 (R u113 Z2612 113) 123),Z7404,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3572,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R (R Z960 u3 3) u51 51),Z5185,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1817,(R (R Z6318 u37 37) u101 101),Z1817,Z1817⟩,⟨(R u113 Z2617 113),Z7416,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨(R u85 Z1175 85),Z5378,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2028,Z6580,Z2028,Z2028⟩,⟨Z2891,(R (R (R Z7706 u37 37) u89 89) u101 101),Z2891,Z2891⟩⟩,⟨⟨Z392,Z4204,Z392,Z392⟩,⟨(R u32 Z1424 32),Z5748,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2214 u59 59),(R Z6829 u89 89),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3115⟩,⟨⟨Z654,Z4931,Z654,Z654⟩,⟨(R u96 Z1601 96),Z6020,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R (R Z7087 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3351⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3639,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1002,Z5247,Z1002,Z1002⟩,⟨Z1853,Z6380,Z1853,Z1853⟩,⟨Z2674,Z7494,Z2674,Z2674⟩⟩,⟨⟨Z285,Z3849,Z285,Z285⟩,⟨(R u32 Z1212 32),Z5537,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),(R (R Z6616 u37 37) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2978,(R (R Z7772 u37 37) u101 101),Z2978,Z2978⟩⟩,⟨⟨(R u74 Z497 74),Z4512,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1466,Z5826,Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R (R Z6859 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3155 u117 117)⟩,⟨⟨(R u74 Z714 74),Z5056,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1644 96),Z6078,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z7152,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3424⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨Z1036,Z5271,Z1036,Z1036⟩,⟨(R (R Z1945 u37 37) u54 54),Z6440,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7542 u37 37) u101 101),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z315,Z3874,Z315,Z315⟩,⟨Z1255,Z5658,Z1255,Z1255⟩,⟨Z2133,Z6672,Z2133,Z2133⟩,⟨(R u123 Z3034 123),(R (R Z7816 u37 37) u101 101),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z519,Z4752,Z519,Z519⟩,⟨(R u32 Z1520 32),Z5866,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2307,(R Z6931 u75 75),Z2307,Z2307⟩,(R Z3236 u59 59)⟩,⟨⟨Z774,Z5072,Z774,Z774⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6140 u37 37) u101 101),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2469 48),(R (R Z7344 u75 75) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3454⟩⟩,⟨⟨⟨Z179,Z3756,Z179,Z179⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5317,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1995,Z6534,Z1995,Z1995⟩,⟨Z2823,(R (R Z7609 u37 37) u101 101),Z2823,Z2823⟩⟩,⟨⟨(R Z348 u69 69),Z4023,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1360,Z5706,Z1360,Z1360⟩,⟨Z2167,(R Z6769 u75 75),Z2167,Z2167⟩,Z3067⟩,⟨⟨Z620,Z4854,Z620,Z620⟩,⟨(R u96 Z1558 96),Z5978,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2346 u101 101),(R (R Z6993 u37 37) u101 101),(R Z2346 u101 101),(R Z2346 u101 101)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z897,Z5139,Z897,Z897⟩,⟨(R Z1762 u114 114),(R (R (R Z6264 u37 37) u75 75) u101 101),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2487 112),(R (R (R Z7371 u37 37) u75 75) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5192,Z979,Z979⟩,⟨Z1821,Z6336,Z1821,Z1821⟩,⟨Z2647,(R (R Z7445 u37 37) u101 101),Z2647,Z2647⟩⟩,⟨⟨Z258,Z3823,Z258,Z258⟩,⟨(R u85 Z1186 85),Z5394,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2038 48),Z6600,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u123 (R u113 Z2930 113) 123),(R Z7719 u89 89),(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨Z404,Z4255,Z404,Z404⟩,⟨(R u32 Z1431 32),Z5752,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2227 123),(R Z6833 u89 89),(R u123 Z2227 123),(R u123 Z2227 123)⟩,(R Z3128 u57 57)⟩,⟨⟨(R Z666 u69 69),Z4946,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1606 96),Z6042,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,Z5253,Z1016,Z1016⟩,⟨Z1858,(R Z6408 u89 89),Z1858,Z1858⟩,⟨(R Z2678 u114 114),(R Z7512 u89 89),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,⟨(R u32 Z1219 32),Z5562,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),(R (R Z6620 u37 37) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,Z7783,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z501 74),Z4587,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1478,Z5832,Z1478,Z1478⟩,⟨(R u112 Z2274 112),Z6866,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3164⟩,⟨⟨Z735,Z5060,Z735,Z735⟩,⟨(R u96 Z1648 96),(R Z6108 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R Z7293 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3430⟩⟩,⟨⟨⟨Z158,Z3697,Z158,Z158⟩,⟨Z1040,Z5286,Z1040,Z1040⟩,⟨Z1963,(R Z6500 u89 89),Z1963,Z1963⟩,⟨Z2791,(R Z7578 u89 89),Z2791,Z2791⟩⟩,⟨⟨(R Z322 u3 3),Z3878,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1307,Z5668,Z1307,Z1307⟩,⟨Z2138,(R Z6715 u75 75),Z2138,Z2138⟩,⟨(R u123 Z3041 123),Z7837,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4769,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5871,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2317 u37 37),(R Z6948 u89 89),(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3252⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5091,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2474 112),(R (R Z7350 u75 75) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3465⟩⟩,⟨⟨⟨Z185,Z3761,Z185,Z185⟩,⟨(R u85 Z1129 85),Z5353,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2001 u37 37),(R (R Z6539 u37 37) u101 101),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R Z2835 u117 117),Z7620,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z353,Z4035,Z353,Z353⟩,⟨Z1372,Z5714,Z1372,Z1372⟩,⟨(R u74 Z2172 74),(R Z6776 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R u123 Z3080 123)⟩,⟨⟨Z628,Z4902,Z628,Z628⟩,⟨(R u32 Z1573 32),Z5994,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),Z7006,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3320⟩,⟨⟨(R Z908 u50 50),Z5144,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6272 u75 75),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2513 113),(R Z7377 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R Z986 u81 81),Z5203,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1843,(R Z6358 u89 89),Z1843,Z1843⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7464 u37 37) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z262,Z3828,Z262,Z262⟩,⟨(R u85 Z1190 85),Z5414,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u48 Z2045 48),(R (R Z6604 u37 37) u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,(R (R Z7742 u37 37) u101 101),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z450 65),Z4296,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1445 96),Z5778,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z6841,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3135⟩,⟨⟨Z671,Z5001,Z671,Z671⟩,⟨(R u32 Z1628 32),(R Z6058 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),(R (R Z7137 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1021,Z5260,Z1021,Z1021⟩,⟨Z1864,(R (R Z6417 u37 37) u101 101),Z1864,Z1864⟩,⟨(R u118 Z2774 118),(R Z7521 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z297 u69 69),Z3864,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1235 96),Z5597,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2105 u9 9),Z6630,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2997 u114 114),(R (R Z7799 u37 37) u101 101),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u74 Z505 74),Z4704,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u85 Z1500 85),Z5849,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2281 112),Z6887,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3184 u54 54)⟩,⟨⟨Z739,Z5064,Z739,Z739⟩,⟨(R u96 Z1652 96),Z6120,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),(R Z7311 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3436⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3704,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5300,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 Z1969 118),(R Z6506 u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2803,Z7594,Z2803,Z2803⟩⟩,⟨⟨Z332,Z3883,Z332,Z332⟩,⟨Z1316,Z5681,Z1316,Z1316⟩,⟨Z2144,Z6721,Z2144,Z2144⟩,(R u123 Z3045 123)⟩,⟨⟨(R Z586 u10 10),Z4778,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1534 32),Z5930,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,Z6961,Z2333,Z2333⟩,Z3264⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5110,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1734,(R Z6238 u75 75),Z1734,Z1734⟩,⟨(R u112 Z2478 112),(R Z7356 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3495⟩⟩,⟨⟨⟨Z189,Z3765,Z189,Z189⟩,⟨(R u118 Z1134 118),Z5362,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2020,Z6560,Z2020,Z2020⟩,⟨Z2840,(R Z7691 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z372,Z4124,Z372,Z372⟩,⟨(R Z1385 u59 59),Z5730,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u74 Z2182 74),Z6793,(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u123 Z3088 123)⟩,⟨⟨Z638,Z4909,Z638,Z638⟩,⟨(R u32 Z1577 32),(R (R Z5999 u37 37) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),(R (R Z7013 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3326⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5152,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1798,(R Z6284 u75 75),Z1798,Z1798⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z7400 u89 89),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z993,Z5224,Z993,Z993⟩,⟨Z1847,(R (R Z6370 u37 37) u101 101),Z1847,Z1847⟩,⟨Z2664,Z7483,Z2664,Z2664⟩⟩,⟨⟨Z268,Z3832,Z268,Z268⟩,⟨(R u32 Z1203 32),Z5505,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),(R (R Z6608 u37 37) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7748,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4352,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1452 96),Z5788,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),(R (R Z6848 u37 37) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3147⟩,⟨⟨(R Z697 u10 10),Z5030,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1636 32),(R (R Z6071 u37 37) u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),(R (R Z7146 u37 37) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z5264,Z1025,Z1025⟩,⟨Z1870,Z6422,Z1870,Z1870⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z7535,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z308,Z3870,Z308,Z308⟩,⟨(R u96 Z1242 96),Z5647,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,Z6650,Z2110,Z2110⟩,⟨(R u123 Z3029 123),(R (R Z7805 u37 37) u101 101),(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨(R u74 Z509 74),Z4734,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u85 Z1507 85),Z5861,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2295,(R (R Z6921 u75 75) u89 89),Z2295,Z2295⟩,Z3207⟩,⟨⟨Z749,Z5068,Z749,Z749⟩,⟨(R u96 Z1656 96),Z6134,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R Z7317 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3446⟩⟩,⟨⟨⟨Z174,Z3716,Z174,Z174⟩,⟨Z1112,Z5306,Z1112,Z1112⟩,⟨Z1983,(R Z6520 u89 89),Z1983,Z1983⟩,⟨Z2819,Z7602,Z2819,Z2819⟩⟩,⟨⟨Z343,Z3987,Z343,Z343⟩,⟨(R u74 Z1349 74),Z5701,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2159 u10 10),(R Z6732 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u123 Z3049 123)⟩,⟨⟨(R u74 Z605 74),Z4793,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1548 96),Z5954,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2342 u101 101),(R Z6983 u89 89),(R Z2342 u101 101),(R Z2342 u101 101)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5132,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,(R Z6260 u75 75),Z1749,Z1749⟩,⟨(R u112 Z2482 112),(R Z7364 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3501⟩⟩,⟨⟨⟨Z193,Z3774,Z193,Z193⟩,⟨Z1148,Z5370,Z1148,Z1148⟩,⟨(R Z2024 u101 101),(R (R Z6571 u37 37) u101 101),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u118 Z2867 118),(R Z7699 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z380,Z4153,Z380,Z380⟩,⟨(R u32 Z1414 32),Z5744,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2193,Z6808,Z2193,Z2193⟩,Z3108⟩,⟨⟨(R Z644 u9 9),Z4921,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1581 32),Z6006,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R Z7065 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3333⟩,⟨⟨Z936,Z5173,Z936,Z936⟩,⟨Z1812,Z6300,Z1812,Z1812⟩,⟨(R u113 Z2613 113),Z7405,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3560⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34722 ok34722)
