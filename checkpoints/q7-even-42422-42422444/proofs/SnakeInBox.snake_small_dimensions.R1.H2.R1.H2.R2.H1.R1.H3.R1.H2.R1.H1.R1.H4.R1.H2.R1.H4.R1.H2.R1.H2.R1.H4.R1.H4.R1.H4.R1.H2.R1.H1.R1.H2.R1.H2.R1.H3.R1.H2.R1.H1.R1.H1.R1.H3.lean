import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s40956 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3506497) (lf 9076897045045469675542) (lf 1204363)) (node (lf 163830319906859) (lf 918844288233209928) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912455614661) (lf 8043744286519220420662) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 1098955282677137420) (lf 1826977) (lf 1826977))) (node (node (lf 43433863667727) (lf 3309941) (lf 882798990016725028) (lf 43433863667727)) (node (lf 7583703081) (lf 8043492064049366286352) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 1062938032812687382) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395039200706608) (lf 882783596853755918) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 118209782161559) (lf 900809545872900120) (lf 9224263840848648126502) (lf 118209782161559)) (node (lf 12416639145) (lf 6715398554930970476572) (lf 12416639145) (lf 12416639145)) (node (lf 134154915848388) (lf 7453115184498247565320) (lf 134154915848388) (lf 134154915848388)) (node (lf 16711884985) (lf 909811792090447892) (lf 16711884985) (lf 16711884985))) (node (node (lf 846764701413228684) (lf 1116985077504344104) (lf 7748524331441874059332) (lf 846764701413228684)) (node (lf 12819325087) (lf 8043600158137004769310) (lf 12819325087) (lf 12819325087)) (node (lf 52232909905995) (lf 6272640657369000624136) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457297) (lf 1099008059235991572) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3391821) (lf 7305658335394219212826) (lf 1122313)) (node (lf 59926403915789) (lf 954876381639639118) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033081294923) (lf 88520082333708) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081609) (lf 76969169682444) (lf 16712081609) (lf 16712081609))) (node (node (lf 927837191354310794) (lf 3375485) (lf 909834881834975268) (lf 927837191354310794)) (node (lf 1482805) (lf 6420169582758764707864) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 1098966830100152346) (lf 5436465229) (lf 5436465229)) (node (lf 16846315731) (lf 7305604285601620901902) (lf 16846315731) (lf 16846315731))) (node (node (lf 101715094462601) (lf 756694358065217564) (lf 7305793452179133595690) (lf 101715094462601)) (node (lf 67623924949035) (lf 9150422815860589019164) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804250415315) (lf 675614712372822024) (lf 135804250415315) (lf 135804250415315)) (node (lf 138005018534075) (lf 765703198936973332) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 122606218076303) (lf 810743601377476654) (lf 9002920943954426413126) (lf 122606218076303)) (node (lf 466977) (lf 8855419026968287068190) (lf 466977) (lf 466977)) (node (lf 120410684874907) (lf 9224137723566407106568) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 82466727821334) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10403029131) (lf 3391829) (lf 945840589646479386) (lf 10403029131)) (node (lf 26941189349415) (lf 1080983768276009050) (lf 26941189349415) (lf 26941189349415)) (node (lf 59929625469003) (lf 88520081571852) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 765688905822715916) (lf 16846250187) (lf 16846250187))) (node (node (lf 97316510998665) (lf 878296495001272336) (lf 1062964968028782628) (lf 97316510998665)) (node (lf 31339772796967) (lf 7600770210677578252312) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 135247849357345) (lf 16174948553) (lf 16174948553)) (node (lf 1117027414004367540) (lf 7305676343195658960910) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1270064576834289691) (lf 1134996726765027356) (lf 9224281857446180896810) (lf 1270064576834289691)) (node (lf 1126003273486385306) (lf 7379454321087469649950) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9076798002144061571222) (lf 6124994647185017716744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067180221) (lf 1098971775351734292) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319057) (lf 927840490224205876) (lf 9076897092324469669996) (lf 1319057)) (node (lf 1614019) (lf 8855247897879028072492) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 7453376393276635529224) (lf 6241755165) (lf 6241755165)) (node (lf 3506473) (lf 9076545764274534137878) (lf 3506473) (lf 3506473)))) (node (node (node (lf 95117487743115) (lf 3490145) (lf 8707809043382299934746) (lf 95117487743115)) (node (lf 12819226795) (lf 6420169578360718196752) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323533) (lf 84671052595220) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 8707745985290935238668) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3557007381) (lf 1134996725959720976) (lf 909818389160411174) (lf 3557007381)) (node (lf 1107989974287311014) (lf 6862900449926877265948) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8929206032956583854226) (lf 1098986069003108385) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 82465788182548) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043492070650799079562) (lf 981874339568369694) (lf 1062958370958917682) (lf 8043492070650799079562)) (node (lf 16980091067) (lf 9297933719155262193694) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 7305604282303086018568) (lf 14564384981) (lf 14564384981)) (node (lf 1056893) (lf 1107993268392067092) (lf 1056893) (lf 1056893))) (node (node (lf 1384489) (lf 981884785264377910) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 9297969756748374245422) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827023) (lf 9076897037348888281096) (lf 1827023) (lf 1827023)) (node (lf 3195187) (lf 7305793441184017317910) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 765696601867190298) (lf 1597587)) (node (lf 6862972516324592599178) (lf 981894680869027912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399367) (lf 7896161328929044070458) (lf 14027399367) (lf 14027399367)) (node (lf 122060287901856) (lf 6124994649384040972300) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 96216999387275) (lf 3408249) (lf 1098971775351734308) (lf 96216999387275)) (node (lf 11879702673) (lf 7379472327789397770256) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 88521021095962) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974509) (lf 1098956382188765198) (lf 1974509) (lf 1974509))) (node (node (lf 819742003801809042) (lf 927848735823216664) (lf 9224281855247157641254) (lf 819742003801809042)) (node (lf 12416622745) (lf 7896017197248293535772) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907539) (lf 9224002615577585745928) (lf 65427317907539) (lf 65427317907539)) (node (lf 1702428837122097210) (lf 1125984577425457172) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 34636696870935) (lf 878300894926897196) (lf 9224263857341322543172) (lf 34636696870935)) (node (lf 1564855) (lf 7822257243650597011486) (lf 1564855) (lf 1564855)) (node (lf 67626072694811) (lf 7453232278088559411208) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277079) (lf 693636808403271702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40134926016521) (lf 3539277) (lf 9076545766473557393434) (lf 40134926016521)) (node (lf 97318390292621) (lf 1117005968225271886) (lf 97318390292621) (lf 97318390292621)) (node (lf 181425459019851) (lf 137449759055994) (lf 181425459019851) (lf 181425459019851)) (node (lf 16644964552) (lf 945832893064970252) (lf 16644964552) (lf 16644964552))) (node (node (lf 44531361882121) (lf 3473789) (lf 1107993268392067108) (lf 44531361882121)) (node (lf 64324987412501) (lf 7526974227183351070744) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 93461307228193) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 747675606019506190) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 828750302635278472) (lf 819744752848519196) (lf 9002893906963499352106) (lf 828750302635278472)) (node (lf 94905178124558541550665754) (lf 8043699236229295472668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804250415255) (lf 765686706262409224) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732084829) (lf 909818389160312852) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8191075032088930599054) (lf 918829992434565166) (lf 9224317901636362715206) (lf 8191075032088930599054)) (node (lf 96718788214909369626001440) (lf 8855211866882985787432) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 999919527894007962) (lf 945830694041829384) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408159) (lf 945838390623109142) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11476787339) (lf 3424599) (lf 7305793443383040573466) (lf 11476787339)) (node (lf 11142112670088899674126) (lf 1135039058432458864) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 100344827939109294114947140) (lf 1062926485121409036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 7748398199865981878284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252850312) (lf 819744752043212816) (lf 1099008059235991588) (lf 7674638256168252850312)) (node (lf 30239992635415) (lf 9297870665461944008728) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 882796797234806822) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 882783596854001678) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194837147) (lf 878296495940796446) (lf 9224434979833511772202) (lf 120407194837147)) (node (lf 4094124077) (lf 8043537107742221467678) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 7305586267904576503816) (lf 1777753) (lf 1777753)) (node (lf 139105000128700) (lf 108856349179924) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 3557138469) (lf 981891933230809140) (lf 3557138469) (lf 3557138469)) (node (lf 1613893) (lf 8043618180232095678508) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 9076689871766028861448) (lf 6376087631) (lf 6376087631)) (node (lf 3260715) (lf 7305676347593705472022) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112710479126669) (lf 3178861) (lf 9224480007033692536858) (lf 112710479126669)) (node (lf 11745419407) (lf 7822122127965194256400) (lf 11745419407) (lf 11745419407)) (node (lf 8707800064226900869260) (lf 107756703195156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 8707754992490189996044) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1237015) (lf 878288798956634136) (lf 1125991174495420454) (lf 1237015)) (node (lf 1107989974220062870) (lf 7822131141761518780444) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 46734814781461) (lf 1098993765584617505) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393785) (lf 882787994900283412) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8043618172539877081226) (lf 1134996726899245086) (lf 945866977925742642) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 7527055295275178770462) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 9224065665972369047560) (lf 14564368585) (lf 14564368585)) (node (lf 3285391) (lf 1062958370958917652) (lf 3285391) (lf 3285391))) (node (node (lf 10920724719606218145800) (lf 1135007172595253302) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1468220762757857351) (lf 9150422825756193669166) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778321) (lf 6272532573176966791180) (lf 778321) (lf 778321)) (node (lf 3326259) (lf 9076680872263355498518) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 303113) (lf 3490121) (lf 909811792090529818) (lf 303113)) (node (lf 8633913991695749628042) (lf 927853684363739212) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455598217) (lf 9150566947541339553850) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990851) (lf 6125012663782550487052) (lf 1990851) (lf 1990851))) (node (node (lf 113811198713999) (lf 3506553) (lf 108856349179940) (lf 113811198713999)) (node (lf 16174686381) (lf 9150359758868735950864) (lf 16174686381) (lf 16174686381)) (node (lf 122609439694991) (lf 882794047985975322) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974449) (lf 675618012786769934) (lf 1974449) (lf 1974449))) (node (node (lf 963870386419851410) (lf 981874339165716504) (lf 9076897053841562697766) (lf 963870386419851410)) (node (lf 16711622809) (lf 8043600157037493141532) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907527) (lf 639585916293333000) (lf 65427317907527) (lf 65427317907527)) (node (lf 16980599019) (lf 107756703219732) (lf 16980599019) (lf 16980599019))) (node (node (lf 52231030431771) (lf 918828892922937388) (lf 9224281871739832057924) (lf 52231030431771)) (node (lf 516157) (lf 9150422816960100646942) (lf 516157) (lf 516157)) (node (lf 104576584825608357357895706) (lf 9076545756577952743432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490073) (lf 7231817313704694988822) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261177481) (lf 3490127) (lf 7305676349792728727578) (lf 110512261177481)) (node (lf 130304007577741) (lf 1080980469741125716) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634004080183119200394) (lf 88519813136392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355549610152) (lf 1125976880844144652) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 82209907429036952849072136) (lf 734170311808974864) (lf 1062958370958917668) (lf 82209907429036952849072136)) (node (lf 93091568025198314593222676) (lf 9150287705672744402968) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 108856349065249) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 1062927584633061390) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 972878685320454280) (lf 918823944650850332) (lf 7748524317148222898218) (lf 972878685320454280)) (node (lf 138001394393243) (lf 8043735265026314502172) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804116164807) (lf 909801896485748744) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 1107976775717404692) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1318945) (lf 981880387217866798) (lf 9224480031222948347974) (lf 1318945)) (node (lf 1564833) (lf 6715425585324827770924) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 1125974681821003784) (lf 6241869909) (lf 6241869909)) (node (lf 3522847) (lf 1125982378402283542) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624500363) (lf 3359067) (lf 9224254827052323602458) (lf 13624500363)) (node (lf 11879702699) (lf 6198790635077291409424) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 882783596853862414) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639371844329504812) (lf 909804095509250060) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 14161240211) (lf 918823943845543952) (lf 1126035154961088548) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 7896017195049270280216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 185823505596499) (lf 1062942981353209898) (lf 185823505596499) (lf 185823505596499)) (node (lf 16712130803) (lf 7453376396575170412558) (lf 16712130803) (lf 16712130803))) (node (node (lf 120407060603019) (lf 819744752982736926) (lf 909834881834975282) (lf 120407060603019)) (node (lf 4094074909) (lf 6862963501421172195358) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 9002686722688942260232) (lf 5973401625) (lf 5973401625)) (node (lf 16846348511) (lf 134148203626516) (lf 16846348511) (lf 16846348511))) (node (node (lf 3154452519) (lf 837769597188259894) (lf 3154452519) (lf 3154452519)) (node (lf 5704884293) (lf 8855337969871575646252) (lf 5704884293) (lf 5704884293)) (node (lf 6375989279) (lf 9076707886164538376200) (lf 6375989279) (lf 6375989279)) (node (lf 3440941) (lf 9076563778673043652630) (lf 3440941) (lf 3440941)))) (node (node (node (lf 918820095555379338) (lf 3375473) (lf 891803990382395428) (lf 918820095555379338)) (node (lf 3288719405) (lf 6346391609265000529936) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 115454224113684) (lf 1695823) (lf 1695823)) (node (lf 1974447) (lf 9224281840953506480140) (lf 1974447) (lf 1974447))) (node (node (lf 47832447049751) (lf 878296495538143256) (lf 8707745999584586399782) (lf 47832447049751)) (node (lf 3825655833) (lf 9150296715071022415900) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400518164) (lf 630578715964833800) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13872528070710125068344) (lf 1098960780235292692) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85835946946058649289785356) (lf 819747502097350696) (lf 1098993765584617522) (lf 85835946946058649289785356)) (node (lf 4228341815) (lf 6862999530218191224862) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 882780298319003656) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 945866977925742612) (lf 3482023) (lf 3482023))) (node (node (lf 101716168335497) (lf 954865386523361338) (lf 101716168335497) (lf 101716168335497)) (node (lf 117661167575234) (lf 9298113875234985246772) (lf 117661167575234) (lf 117661167575234)) (node (lf 761937) (lf 76968230027276) (lf 761937) (lf 761937)) (node (lf 3424567) (lf 9224263832052555104278) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 565261) (lf 3244363) (lf 1125984577425539098) (lf 565261)) (node (lf 33538124898341) (lf 981896879892283468) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399305) (lf 9298113888429124780108) (lf 14027399305) (lf 14027399305)) (node (lf 974919) (lf 8707556834106585333772) (lf 974919) (lf 974919))) (node (node (lf 783713206245908618) (lf 3244411) (lf 134148203626532) (lf 783713206245908618)) (node (lf 32439284441139) (lf 7896161305839299887120) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893165199) (lf 891797397272313882) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 9224047654872394416142) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054144109948558278664) (lf 1134996726496591896) (lf 945849385739501610) (lf 84628054144109948558278664)) (node (lf 67624059232283) (lf 7822257242551085383708) (lf 67624059232283) (lf 67624059232283)) (node (lf 103366625961301253300994070) (lf 7231763262812585050120) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139105067163867) (lf 129749620129812) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 87421577519247) (lf 981879287706239020) (lf 9076897070334237114436) (lf 87421577519247)) (node (lf 499769) (lf 8043708244528061857822) (lf 499769) (lf 499769)) (node (lf 138003676356811) (lf 7453250292487068925960) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293467) (lf 9076491721079005593622) (lf 3293467) (lf 3293467)))) (node (node (node (lf 109962438246537) (lf 3227987) (lf 9224137733462011756570) (lf 109962438246537)) (node (lf 1062946280693907596) (lf 981902377450422358) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388921925) (lf 639588115115261964) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 7453232280287582666764) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059469) (lf 734173610343907344) (lf 945866977925742628) (lf 114908697059469)) (node (lf 16376070325) (lf 6420178589958019465240) (lf 16376070325) (lf 16376070325)) (node (lf 14027448465) (lf 115454224138273) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 7231871352502177021966) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738724379) (lf 981874339434151964) (lf 9224263843047671382058) (lf 50031738724379)) (node (lf 138001260044443) (lf 9150566931048665137180) (lf 138001260044443) (lf 138001260044443)) (node (lf 122609976533143) (lf 1107960283042840584) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672121417788) (lf 891806189405683732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270353) (lf 819754099167117364) (lf 9224434997425697816650) (lf 270353)) (node (lf 1515697) (lf 7600869300864496861228) (lf 1515697) (lf 1515697)) (node (lf 6241820749) (lf 8707745983091911983112) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 7305658333195195957270) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42333143965709) (lf 3375457) (lf 9076689881661633511450) (lf 42333143965709)) (node (lf 105015105904807) (lf 6862873421732043227152) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 1098966829294845966) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 1125976880844259340) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190542357) (lf 963859940119330832) (lf 8707628905994274553894) (lf 46731190542357)) (node (lf 105015642742935) (lf 6198817663272125448220) (lf 105015642742935) (lf 105015642742935)) (node (lf 133605361344659) (lf 891820483057057825) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130743) (lf 7748542316153569624078) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815008776331) (lf 927831144039825438) (lf 1107993268392067122) (lf 102815008776331)) (node (lf 8389107741) (lf 7822194193255813709854) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 6125012661583527231496) (lf 8120901705) (lf 8120901705)) (node (lf 2023647) (lf 909834881834975252) (lf 2023647) (lf 2023647))) (node (node (lf 819750800968704162) (lf 927848737836482614) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 112163609419970) (lf 8855392013067104190508) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967070879) (lf 9076743914961557405704) (lf 14967070879) (lf 14967070879)) (node (lf 3457327) (lf 909809593067388950) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171471) (lf 3482023) (lf 1098969576328445988) (lf 1171471)) (node (lf 3288703017) (lf 7379409277394614468624) (lf 3288703017) (lf 3288703017)) (node (lf 12322848423588720623630) (lf 765700457405693974) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1695919) (lf 9224434963340837355532) (lf 1695919) (lf 1695919))) (node (node (lf 87421443301523) (lf 878300893584719896) (lf 7453376409769309945894) (lf 87421443301523)) (node (lf 3825541145) (lf 6641602571436743295004) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 6272523563778688778248) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130745) (lf 765696601867108372) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663781805736230924) (lf 927833893154439208) (lf 1126029657402867762) (lf 85837127663781805736230924)) (node (lf 4228309023) (lf 7896017198347805163550) (lf 4228309023) (lf 4228309023)) (node (lf 51133398278219) (lf 1062924286098178056) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293455) (lf 1062964968028782612) (lf 3293455) (lf 3293455))) (node (node (lf 12416524425) (lf 1080966176089964602) (lf 12416524425) (lf 12416524425)) (node (lf 48933166964745) (lf 8043618185729653817398) (lf 48933166964745) (lf 48933166964745)) (node (lf 663585) (lf 882782497342128140) (lf 663585) (lf 663585)) (node (lf 3375425) (lf 9224281846451064619030) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1335435) (lf 3522881) (lf 9224470997635414523926) (lf 1335435)) (node (lf 163831125213227) (lf 927851485340483656) (lf 163831125213227) (lf 163831125213227)) (node (lf 119310502125765) (lf 8043681238323460374586) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 1107962482066096140) (lf 1777873) (lf 1777873))) (node (node (lf 1215997190170869775) (lf 3211639) (lf 891806189405683748) (lf 1215997190170869775)) (node (lf 7583703057) (lf 9297870661063897497616) (lf 7583703057) (lf 7583703057)) (node (lf 14027448519) (lf 1098966829831716886) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161132188794928) (lf 891790796242714638) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 100615985488019) (lf 918823944382414872) (lf 7748542329347709157414) (lf 100615985488019)) (node (lf 12416639129) (lf 6862972507520915324956) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 7748263089678137262088) (lf 1761367) (lf 1761367)) (node (lf 1121531563521802424) (lf 1062934181702746132) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 103364831715468) (lf 1134999476013858856) (lf 8707755023276515573828) (lf 103364831715468)) (node (lf 1564859) (lf 7379535385880762466334) (lf 1564859) (lf 1564859)) (node (lf 67626341195803) (lf 747672308289945608) (lf 67626341195803) (lf 67626341195803)) (node (lf 3490065) (lf 1108015258624950292) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1677860873) (lf 3440973) (lf 7453232287984164061210) (lf 1677860873)) (node (lf 90673421238059478307651620) (lf 963883580894396494) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1486237360290627659) (lf 88520216551438) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16712081577) (lf 882782497342259212) (lf 16712081577) (lf 16712081577))) (node (node (lf 1187857) (lf 3391869) (lf 945863679390810148) (lf 1187857)) (node (lf 33538661834773) (lf 6641530511643681980440) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465225) (lf 1107974029354909722) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 7453178238191565750286) (lf 2007157) (lf 2007157))) (node (node (lf 119307280507017) (lf 774708756574732316) (lf 7453367404769078444074) (lf 119307280507017)) (node (lf 67623924949019) (lf 9297996768450533867548) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311441748119) (lf 693629111150739464) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 91262820859924) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 105014031999119) (lf 819750800632234030) (lf 9076707920249398837318) (lf 105014031999119)) (node (lf 1056825) (lf 9150566932148176764958) (lf 1056825) (lf 1056825)) (node (lf 138003407855771) (lf 882780298319118344) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490077) (lf 882787994900398102) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476770955) (lf 3424597) (lf 1062934181702942746) (lf 11476770955)) (node (lf 26941189349391) (lf 1117012565295038554) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132458688525) (lf 882782497342234636) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 7231889365801174908940) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 783715955024183312) (lf 1098993765584617508) (lf 114908697043081)) (node (lf 31339772796951) (lf 8043492068447412797464) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027399313) (lf 135250735710244) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513849524) (lf 7453250295785603809294) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 87421711769747) (lf 756694358199435294) (lf 9002956957358282653738) (lf 87421711769747)) (node (lf 1126004372998013082) (lf 7600815249972386922526) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076770979996205891734) (lf 6272568599774962565128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664527037) (lf 1107978974740693012) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368227) (lf 954862087988478004) (lf 9224480056511715786868) (lf 1368227)) (node (lf 1630403) (lf 9150395803058917769260) (lf 1630403) (lf 1630403)) (node (lf 8389369885) (lf 7748524298456525225992) (lf 8389369885) (lf 8389369885)) (node (lf 3522857) (lf 9224119716864478986262) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112709673787531) (lf 3514795) (lf 9076743924857162055706) (lf 112709673787531)) (node (lf 11745452175) (lf 6862891436130552741904) (lf 11745452175) (lf 11745452175)) (node (lf 130305886822541) (lf 2416189460) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399416012) (lf 9076680866765797359628) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 5704491029) (lf 734172511369134104) (lf 945847186716246054) (lf 5704491029)) (node (lf 1107989974287310998) (lf 7379409283991684235292) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206034056095482002) (lf 909835981346619425) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117028513516011702) (lf 747680004065902612) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8043618172539944263826) (lf 981891931754414110) (lf 1098987168514752562) (lf 8043618172539944263826)) (node (lf 12685058221) (lf 6641611579735509680158) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 7453178234893030866952) (lf 14564384969) (lf 14564384969)) (node (lf 1056889) (lf 1126007667169984532) (lf 1056889) (lf 1056889))) (node (node (lf 22542605918217) (lf 981891933365026870) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 7600896323561772761134) (lf 5302198343) (lf 5302198343)) (node (lf 14966972575) (lf 9224470989938833129480) (lf 14966972575) (lf 14966972575)) (node (lf 3227955) (lf 7453367393773962166294) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 106663500726410) (lf 3211591) (lf 84665751076890) (lf 106663500726410)) (node (lf 8633913991695816810658) (lf 1080973872671359048) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14564270279) (lf 8043735281518988918842) (lf 14564270279) (lf 14564270279)) (node (lf 1990891) (lf 7305586270103599759372) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431691) (lf 3424633) (lf 1107978974740693028) (lf 113809185431691)) (node (lf 16174686383) (lf 7895981161854204739600) (lf 16174686383) (lf 16174686383)) (node (lf 13893198023) (lf 747686059164614682) (lf 13893198023) (lf 13893198023)) (node (lf 16175177937) (lf 1107963581577723918) (lf 16175177937) (lf 16175177937))) (node (node (lf 963857191877664914) (lf 954852741401444376) (lf 9002956955159259398182) (lf 963857191877664914)) (node (lf 16711622837) (lf 8043591149838238384156) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 639585915219591176) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702428837122097210) (lf 91262015537172) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 52228882915351) (lf 819749701120606252) (lf 7748542345840383574084) (lf 52228882915351)) (node (lf 12819226783) (lf 7896044219945569435678) (lf 12819226783) (lf 12819226783)) (node (lf 67626072629275) (lf 7748380183268449107976) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408153) (lf 6125012669280108625942) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3359055) (lf 9224119719063502241818) (lf 40134926082057)) (node (lf 103915460059277) (lf 1135020366734786638) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410416455883) (lf 630578723279699976) (lf 120410416455883) (lf 120410416455883)) (node (lf 16644964520) (lf 1062926485121433612) (lf 16644964520) (lf 16644964520))) (node (node (lf 44533509398537) (lf 3506557) (lf 1126007667169984548) (lf 44533509398537)) (node (lf 33538661720085) (lf 7600761203478323494936) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436448785) (lf 3355738145) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 765690004797423630) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972865490711134344) (lf 837759151358033948) (lf 9076680883258471776298) (lf 972865490711134344)) (node (lf 94905178124558541550600218) (lf 9298077833243826683932) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976631495) (lf 74770146295816) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732084797) (lf 945847186716147732) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191210140627843104918) (lf 927837191689322542) (lf 9076861042636729712710) (lf 8191210140627843104918)) (node (lf 1564861) (lf 8043618178033072422952) (lf 1564861) (lf 1564861)) (node (lf 1126021967331868826) (lf 1062924286098292744) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3440927) (lf 1062931982679572502) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13624270987) (lf 3473751) (lf 7748515301152875118618) (lf 13624270987)) (node (lf 11142112670088899641358) (lf 1135043456478969976) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100344237589254090412032012) (lf 1098966829160628236) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 8707628891700623392780) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252833928) (lf 837759150552727568) (lf 1108015258624950308) (lf 7674638256168252833928)) (node (lf 65424633258023) (lf 6641602569237720039448) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 891803990382395425) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440148023) (lf 1098956382189010958) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102814874558611) (lf 783715955963707422) (lf 9076897056040585953322) (lf 102814874558611)) (node (lf 4094124061) (lf 9297915704756752678942) (lf 4094124061) (lf 4094124061)) (node (lf 5973401685) (lf 7453160220494521352200) (lf 5973401685) (lf 5973401685)) (node (lf 139105000063164) (lf 111055640870932) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1315079681447624741) (lf 1080962877555081268) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 46734412161093) (lf 8855274919476792344620) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 7748542312855034740744) (lf 6376087583) (lf 6376087583)) (node (lf 3309867) (lf 7453250300183650320406) (lf 3309867) (lf 3309867)))) (node (node (node (lf 112711552868493) (lf 3244397) (lf 765703198936973348) (lf 112711552868493)) (node (lf 12819226767) (lf 7895909104260166680592) (lf 12819226767) (lf 12819226767)) (node (lf 1062963875027697804) (lf 107762944606228) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1135039063399170220) (lf 9002902897670079692812) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 30238650343447) (lf 756694357796782104) (lf 7305793449980110340134) (lf 30238650343447)) (node (lf 1515577) (lf 7895918118056491204636) (lf 1515577) (lf 1515577)) (node (lf 64327135158293) (lf 1126015363751493665) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515480) (lf 891795194289242132) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1286173) (lf 1135014319085289502) (lf 1062960569982206002) (lf 1286173)) (node (lf 16980091053) (lf 7822203200455068467230) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 747672307484622856) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 1098987168514752532) (lf 3318163) (lf 3318163))) (node (node (lf 10920724719606218129416) (lf 900822190994817082) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 118211393167559) (lf 8043618184630142189620) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056863) (lf 639588116256112652) (lf 1056863) (lf 1056863)) (node (lf 3391797) (lf 8707754997987748134934) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 565257) (lf 3539273) (lf 945840589646364698) (lf 565257)) (node (lf 1417261) (lf 954875282128011340) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 9298140900131284402234) (lf 14564270277) (lf 14564270277)) (node (lf 1990819) (lf 6272586616372495335436) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 3539321) (lf 111055640870948) (lf 96217938911371)) (node (lf 11879653521) (lf 6862999522521609830416) (lf 11879653521) (lf 11879653521)) (node (lf 13893197967) (lf 882790198017556506) (lf 13893197967) (lf 13893197967)) (node (lf 16175177937) (lf 7231799294908138962958) (lf 16175177937) (lf 16175177937))) (node (node (lf 1253401) (lf 981891931351760920) (lf 882798990016790570) (lf 1253401)) (node (lf 9150418326558640242840) (lf 7379535384781250838556) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65427317907479) (lf 6124958618387998687240) (lf 65427317907479) (lf 65427317907479)) (node (lf 16980599003) (lf 108856349065236) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614550798358) (lf 927836092177694764) (lf 9002956971651933814852) (lf 86441664369572614550798358)) (node (lf 516153) (lf 9297996769550045495326) (lf 516153) (lf 516153)) (node (lf 122610245066955) (lf 9224119709167897591816) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522841) (lf 7305604289999667413014) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261243017) (lf 3539279) (lf 7453250302382673575962) (lf 110512261243017)) (node (lf 130304812884109) (lf 1080980471888609364) (lf 130304812884109) (lf 130304812884109)) (node (lf 8634058123378647646346) (lf 945844441561317384) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941739) (lf 747674507313201164) (lf 1941739) (lf 1941739))) (node (node (lf 82209907429036952849055752) (lf 878285499884830736) (lf 1098987168514752548) (lf 82209907429036952849055752)) (node (lf 12617973941) (lf 9297861658262689251352) (lf 12617973941) (lf 12617973941)) (node (lf 14027448525) (lf 108862456250404) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576181) (lf 1098956382188896270) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 927831143905607708) (lf 8707755008982864412714) (lf 1269787)) (node (lf 105015911211163) (lf 9298113862040845713436) (lf 105015911211163) (lf 105015911211163)) (node (lf 118211661586583) (lf 945830694041583624) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419804) (lf 1125991174495322132) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270367) (lf 1080959579020197934) (lf 9076743951245441122378) (lf 270367)) (node (lf 1548473) (lf 6862999537914772619308) (lf 1548473) (lf 1548473)) (node (lf 6241869901) (lf 7305793433487435923464) (lf 6241869901) (lf 6241869901)) (node (lf 3178789) (lf 6272640665065582018582) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155085) (lf 3391835) (lf 7453376403172240179226) (lf 1155085)) (node (lf 97318524477583) (lf 6346364587667236257808) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323595) (lf 891790796242821134) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441399271468) (lf 1062926485121548300) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 115459056910483) (lf 927831143100301328) (lf 765703199473877030) (lf 115459056910483)) (node (lf 101717107859607) (lf 7896026202248525037592) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410953392339) (lf 107756703334433) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775538391) (lf 8707754993589701623822) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 120409073885339) (lf 837759151492251678) (lf 945863679390810162) (lf 120409073885339)) (node (lf 8389107765) (lf 7379472335485979164702) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 9076473698983914684424) (lf 5973385289) (lf 5973385289)) (node (lf 16846348479) (lf 135247849472020) (lf 16846348479) (lf 16846348479))) (node (node (lf 3691323431) (lf 900819991971561526) (lf 3691323431) (lf 3691323431)) (node (lf 1459212463857270853) (lf 9150485875051465343020) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 9224281838754483224584) (lf 14967070935) (lf 14967070935)) (node (lf 3506477) (lf 9224137731262988501014) (lf 3506477) (lf 3506477)))) (node (node (node (lf 918828891648401546) (lf 3408241) (lf 909818389160312868) (lf 918828891648401546)) (node (lf 3288719401) (lf 6420178585559972954128) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 115457378631700) (lf 43435743043599) (lf 43435743043599)) (node (lf 16174932143) (lf 8707809035685718540300) (lf 16174932143) (lf 16174932143))) (node (node (lf 1252030385236410391) (lf 783715955561054232) (lf 9002893904764476096550) (lf 1252030385236410391)) (node (lf 8120639543) (lf 9297870667660967264284) (lf 8120639543) (lf 8120639543)) (node (lf 119311307530437) (lf 5534653800828964536328) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130805) (lf 1107967979624251412) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127537679366701088780) (lf 837761900606865448) (lf 1108000964973576242) (lf 85837127537679366701088780)) (node (lf 4228341807) (lf 7379508364282998194206) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 891787497707962376) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 1098989367538040852) (lf 3514795) (lf 3514795))) (node (node (lf 12416524455) (lf 963872585778118714) (lf 12416524455) (lf 12416524455)) (node (lf 117661570228418) (lf 8043744285419708792884) (lf 117661570228418) (lf 117661570228418)) (node (lf 761889) (lf 747674506507747340) (lf 761889) (lf 761889)) (node (lf 3359035) (lf 7748542320551616135190) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 303125) (lf 3260747) (lf 6272640667264605274138) (lf 303125)) (node (lf 24741897609229) (lf 1080976071694614604) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270217) (lf 8043744303011894837332) (lf 14564270217) (lf 14564270217)) (node (lf 974887) (lf 9224065668171392303116) (lf 974887) (lf 974887))) (node (node (lf 927828394321764490) (lf 3277179) (lf 135247849472036) (lf 927828394321764490)) (node (lf 168228903354419) (lf 5829873772398985314328) (lf 168228903354419) (lf 168228903354419)) (node (lf 14966972559) (lf 909811792090505242) (lf 14966972559) (lf 14966972559)) (node (lf 16443662547) (lf 693632410356760590) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107210772) (lf 1135014318682636312) (lf 1062942977795964970) (lf 84628054252200188107210772)) (node (lf 34638576050203) (lf 7896044218846057807900) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 7305550239107557474312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067032763) (lf 134148203511828) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 105014032031895) (lf 1080958479508570156) (lf 9224480030123436720196) (lf 105014032031895)) (node (lf 499761) (lf 7896161313535881281566) (lf 499761) (lf 499761)) (node (lf 122610245001371) (lf 8707628889501600137224) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 9224065673668950442006) (lf 3375389) (lf 3375389)))) (node (node (node (lf 109962438312073) (lf 3277139) (lf 882790193923768346) (lf 109962438312073)) (node (lf 1062952877763674252) (lf 1080981569252753494) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132458688581) (lf 76974471151628) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056427) (lf 7748380185467472363532) (lf 2056427) (lf 2056427))) (node (node (lf 97316511015049) (lf 878288798419763216) (lf 1062960569982205988) (lf 97316511015049)) (node (lf 16376103093) (lf 6641539518842936737816) (lf 16376103093) (lf 16376103093)) (node (lf 14027432137) (lf 115459526115364) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 7305658328797149446158) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738740763) (lf 981891931620196380) (lf 7748542331546732412970) (lf 50031738740763)) (node (lf 855787295844155546) (lf 9298140883638609985564) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135804116066455) (lf 1125974681820758024) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792886373586534460) (lf 909820588183601172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319071) (lf 837768497676632116) (lf 9076861049233799479378) (lf 1319071)) (node (lf 1515681) (lf 7822230229749414133804) (lf 1515681) (lf 1515681)) (node (lf 8389369941) (lf 9002893888271801679880) (lf 8389369941) (lf 8389369941)) (node (lf 3408169) (lf 7748380190965030502422) (lf 3408169) (lf 3408169)))) (node (node (node (lf 42334217707533) (lf 3408225) (lf 9224263834251578359834) (lf 42334217707533)) (node (lf 96218744414351) (lf 8043465042451602014224) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 1107974028549603342) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 7305793435686459179020) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3556974613) (lf 981874338628845584) (lf 9076563787469136674854) (lf 3556974613)) (node (lf 135802505322663) (lf 6346391615862070296604) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929206034056162730178) (lf 909834881834975265) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775308983) (lf 9224281842053018107918) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407194820747) (lf 954852741804097566) (lf 1126007667169984562) (lf 120407194820747)) (node (lf 12685107381) (lf 7895981169550786134046) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 6272586614173472079880) (lf 5973286937) (lf 5973286937)) (node (lf 2023615) (lf 945863679390810132) (lf 2023615) (lf 2023615))) (node (node (lf 95668787273890) (lf 954863187500105782) (lf 95668787273890) (lf 95668787273890)) (node (lf 116561655931074) (lf 9298113870836938735660) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967038159) (lf 9224317867551502254088) (lf 14967038159) (lf 14967038159)) (node (lf 3506479) (lf 945838390623223830) (lf 3506479) (lf 3506479)))) (node (node (node (lf 25840603766799) (lf 3506545) (lf 1107976775717404708) (lf 25840603766799)) (node (lf 3288702993) (lf 7526983229984559317008) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720590862) (lf 882787994900373526) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 131957100495022) (lf 78067741655054) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 100615582834835) (lf 819744752580083736) (lf 7748524314949199642662) (lf 100615582834835)) (node (lf 8120639529) (lf 6862963500321660567580) (lf 8120639529) (lf 8120639529)) (node (lf 1098997070630109380) (lf 630578717978099720) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712114393) (lf 84665750994964) (lf 16712114393) (lf 16712114393))) (node (node (lf 103914386186381) (lf 963862690173468712) (lf 1108019656671526962) (lf 103914386186381)) (node (lf 4228243487) (lf 8043591150937750011934) (lf 4228243487) (lf 4228243487)) (node (lf 67626206978123) (lf 1098953083654012936) (lf 67626206978123) (lf 67626206978123)) (node (lf 3375377) (lf 1098993765584617492) (lf 3375377) (lf 3375377))) (node (node (lf 828759099802173576) (lf 1116994973108994106) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 99135164195684672269221896) (lf 7896107283534492270646) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 106390194915959185433296928) (lf 891789696731086860) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408193) (lf 9002956946363166375958) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1597579) (lf 3547567) (lf 9224480004834669281302) (lf 1597579)) (node (lf 163831125229611) (lf 954873083104755784) (lf 163831125229611) (lf 163831125229611)) (node (lf 13490512069) (lf 8043699252721969889338) (lf 13490512069) (lf 13490512069)) (node (lf 1777825) (lf 1125976880844013580) (lf 1777825) (lf 1777825))) (node (node (lf 1216014783430770703) (lf 3252619) (lf 909820588183601188) (lf 1216014783430770703)) (node (lf 11879702701) (lf 6641602564839673528336) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 1125988427595989014) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657395039200477232) (lf 909805195020632078) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 118208171532435) (lf 918841536568459288) (lf 8707773021182350671910) (lf 118208171532435)) (node (lf 16711622839) (lf 8043564128240474112028) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254355) (lf 8707493781512778776584) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056315) (lf 1098962979258581012) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 783720904101576748) (lf 9002902928456405270596) (lf 1302559)) (node (lf 12819292335) (lf 7527109338470707314718) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694859) (lf 7231871349203642138632) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522833) (lf 1108019656671526932) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 7748380193164053757978) (lf 22541666230281)) (node (lf 90673421238059478307651596) (lf 981897979403911246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 181424653697099) (lf 88521021857818) (lf 181424653697099) (lf 181424653697099)) (node (lf 16174882985) (lf 891789696731217932) (lf 16174882985) (lf 16174882985))) (node (node (lf 26939175854093) (lf 3416479) (lf 1062957271447273508) (lf 26939175854093)) (node (lf 29140480991253) (lf 6862891440528599253016) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965263) (lf 1125988427864424474) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 7748326143371455447054) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119309428007063) (lf 783715955829489692) (lf 7748515309948968140842) (lf 119309428007063)) (node (lf 67623924883483) (lf 8043681221830785957916) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804250415303) (lf 74769206771720) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 882796790993436692) (lf 2072701) (lf 2072701))) (node (node (lf 122606218043535) (lf 837765199141748782) (lf 9224281872839343685702) (lf 122606218043535)) (node (lf 401441) (lf 9298140884738121613342) (lf 401441) (lf 401441)) (node (lf 138003407790235) (lf 891787497708077064) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522845) (lf 891795194289356822) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624254603) (lf 3539285) (lf 1098962979258777626) (lf 13624254603)) (node (lf 34637770743847) (lf 1135026963804553306) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551710733) (lf 882782501436162060) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 7305676342096147333132) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674566190327676371080) (lf 878297594512916496) (lf 1108000964973576228) (lf 7674566190327676371080)) (node (lf 34638307680295) (lf 8855148807692109463576) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948497) (lf 137447141048353) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982617780) (lf 8707628892800135020558) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 87421711769739) (lf 878294296917508126) (lf 9076743933653255077930) (lf 87421711769739)) (node (lf 1548349) (lf 7822176178857304195102) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061472918) (lf 675614714251886600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105000128748) (lf 1125993373518610452) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1400995) (lf 963869287243235380) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 8707754990291166740488) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 765694403380854806) (lf 3162411) (lf 3162411)))) (node (node (node (lf 112710479093899) (lf 3539297) (lf 9224317877447106904090) (lf 112710479093899)) (node (lf 105015105872015) (lf 7379400270195359711248) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062963875027697860) (lf 10804822036) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1135039063399415980) (lf 9224254819355742208012) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 46732801187861) (lf 878287699444989976) (lf 1098969576328544294) (lf 46732801187861)) (node (lf 1107986675685179542) (lf 7526983236581629083676) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1744981) (lf 1062958370958917665) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 765694402843820052) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 1080953531370700830) (lf 1107994367903711282) (lf 8043618172539944263818)) (node (lf 12685058205) (lf 6862972508620426952734) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 7748326140072920563720) (lf 16711885015) (lf 16711885015)) (node (lf 1056881) (lf 909835981346619412) (lf 1056881) (lf 1056881))) (node (node (lf 89462576903014139050622984) (lf 1080963977066709046) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5839069255) (lf 8043618181331607306286) (lf 5839069255) (lf 5839069255)) (node (lf 1826975) (lf 639588115316588556) (lf 1826975) (lf 1826975)) (node (lf 3277107) (lf 7748515298953851863062) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 106505) (lf 3424585) (lf 882790193923653658) (lf 106505)) (node (lf 8633859947400709554314) (lf 1117002669690388552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512009) (lf 8043744288718243676218) (lf 13490512009) (lf 13490512009)) (node (lf 1925315) (lf 9076473701182937939980) (lf 1925315) (lf 1925315))) (node (node (lf 96217938927759) (lf 3449251) (lf 1125993373518610468) (lf 96217938927759)) (node (lf 11879686313) (lf 8043555114444149587984) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 765700457674129434) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177905) (lf 5682272792713718054926) (lf 16175177905) (lf 16175177905))) (node (node (lf 963870386017198226) (lf 963859940656201752) (lf 9076743931454231822374) (lf 963870386017198226)) (node (lf 12416524441) (lf 6863008536317934354460) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 5534662808028219293704) (lf 47834326425623) (lf 47834326425623)) (node (lf 207815952777274) (lf 93461307228180) (lf 207815952777274) (lf 207815952777274))) (node (node (lf 34636696870927) (lf 837764099630121004) (lf 9002920942854914785348) (lf 34636696870927)) (node (lf 1564847) (lf 8043618172535514284062) (lf 1564847) (lf 1564847)) (node (lf 104575551798932480008470554) (lf 8707610875103090622472) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3424537) (lf 6272586621870053474326) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001391241) (lf 3440975) (lf 765696602404110362) (lf 92919001391241)) (node (lf 130304812884139) (lf 963886879429279828) (lf 130304812884139) (lf 130304812884139)) (node (lf 129207314784459) (lf 88519813005320) (lf 129207314784459) (lf 129207314784459)) (node (lf 16107765928) (lf 1098955282677268492) (lf 16107765928) (lf 16107765928))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 909835981346619428) (lf 82209907356971112272592904)) (node (lf 64324987297813) (lf 7895909108658213191704) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 107756703219745) (lf 7583965257) (lf 7583965257)) (node (lf 1675407238955171892) (lf 882783596853886990) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 972878685320454294) (lf 878304192388087836) (lf 9224254835848416624682) (lf 972878685320454294)) (node (lf 103916399583387) (lf 8043708243428550230044) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804653068499) (lf 882780298318872584) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732019293) (lf 1062940778772611092) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140627843104910) (lf 954858789453594670) (lf 9076897071433748742214) (lf 8191210140627843104910)) (node (lf 1564857) (lf 6641611587432091074604) (lf 1564857) (lf 1564857)) (node (lf 1126021967331803290) (lf 1098953083654127624) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3473695) (lf 1098960780235407382) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11476885643) (lf 3539287) (lf 8707745992987516633114) (lf 11476885643)) (node (lf 97318524510375) (lf 5756068777307456864272) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 725164211931660302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 9224137725765430362124) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403111059) (lf 878304191582781456) (lf 1108019656671526948) (lf 10403111059)) (node (lf 65424633258007) (lf 7822194189957278826520) (lf 65424633258007) (lf 65424633258007)) (node (lf 185823237144659) (lf 909818389160312865) (lf 185823237144659) (lf 185823237144659)) (node (lf 7986667575) (lf 7453367389375915655182) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407060603027) (lf 878297595452440606) (lf 9224480015829785559082) (lf 120407060603027)) (node (lf 8389107771) (lf 6420241643651337650206) (lf 8389107771) (lf 8389107771)) (node (lf 5973401673) (lf 7748308125674411048968) (lf 5973401673) (lf 5973401673)) (node (lf 139104597409980) (lf 115454224252948) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1368103) (lf 1116991674574110772) (lf 1368103) (lf 1368103)) (node (lf 5167980613) (lf 7896107278036934131756) (lf 5167980613) (lf 5167980613)) (node (lf 6376054863) (lf 8707773004689676255240) (lf 6376054863) (lf 6376054863)) (node (lf 3326251) (lf 7748398205363540017174) (lf 3326251) (lf 3326251)))) (node (node (node (lf 112711552966797) (lf 3342701) (lf 91262820859940) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 8043483056850111528976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062962225558880396) (lf 108856349040660) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974507) (lf 9224263826554996965388) (lf 1974507) (lf 1974507))) (node (node (lf 47830836387863) (lf 878294296514854936) (lf 7453367402570055188518) (lf 47830836387863)) (node (lf 3825655861) (lf 8043492070646436053020) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 1099008062255956076) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950812216) (lf 909809593067159572) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 774711505823563816) (lf 1107996566926999602) (lf 15944730714125)) (node (lf 16980091037) (lf 8043564129339985739806) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 765686706262540296) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 1107994367903711252) (lf 3350935) (lf 3350935))) (node (node (lf 97318121824393) (lf 918836589504331834) (lf 97318121824393) (lf 97318121824393)) (node (lf 963883583378350274) (lf 9297996781644673400884) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778273) (lf 8707502790911056789516) (lf 778273) (lf 778273)) (node (lf 3424565) (lf 9002902903167637831702) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 172045) (lf 3162443) (lf 1062934181702828058) (lf 172045)) (node (lf 26941055131685) (lf 954875284275494988) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 7896161338824648720460) (lf 119310502109321) (lf 119310502109321)) (node (lf 1597603) (lf 693631311784656908) (lf 1597603) (lf 1597603))) (node (node (lf 113810124955787) (lf 3187075) (lf 115454224252964) (lf 113810124955787)) (node (lf 16174686377) (lf 9297969740255699828752) (lf 16174686377) (lf 16174686377)) (node (lf 14966972615) (lf 891797393312587802) (lf 14966972615) (lf 14966972615)) (node (lf 16174948529) (lf 7453160223793056235534) (lf 16174948529) (lf 16174948529))) (node (node (lf 13745439023113) (lf 1080953530968047640) (lf 891806189405749290) (lf 13745439023113)) (node (lf 1531963) (lf 7527109337371195686940) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 6272532570977943535624) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980598971) (lf 111055640756244) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614550798350) (lf 954857689941966892) (lf 9224317900536851087428) (lf 86441664369572614550798350)) (node (lf 516145) (lf 8043681222930297585694) (lf 516145) (lf 516145)) (node (lf 138003676356819) (lf 765686706799460360) (lf 138003676356819) (lf 138003676356819)) (node (lf 3244315) (lf 7453178242589612261398) (lf 3244315) (lf 3244315)))) (node (node (node (lf 92369178460297) (lf 3162451) (lf 7748398207562563272730) (lf 92369178460297)) (node (lf 846773498580123788) (lf 1117009266760155220) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8634058124478159274122) (lf 1098966828892192776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 7231871351402665394188) (lf 16846266603) (lf 16846266603))) (node (node (lf 79724190736521) (lf 734172510832263184) (lf 1107994367903711268) (lf 79724190736521)) (node (lf 134153036562613) (lf 6198817661073102192664) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027448521) (lf 108860308766756) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 1107963581577854990) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 32437673631771) (lf 954852741669879836) (lf 9002902914162754109482) (lf 32437673631771)) (node (lf 138001528610987) (lf 8043744272225569259548) (lf 138001528610987) (lf 138001528610987)) (node (lf 135804116164759) (lf 1062924286098046984) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419772) (lf 93461844148244) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270365) (lf 1116988376039227438) (lf 9224317903835385970762) (lf 270365)) (node (lf 1548465) (lf 7379508371979579588652) (lf 1548465) (lf 1548465)) (node (lf 8389369947) (lf 7453367386077380771848) (lf 8389369947) (lf 8389369947)) (node (lf 3260709) (lf 747680004871340054) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1946296333) (lf 3490139) (lf 7748524308352129875994) (lf 1946296333)) (node (lf 11879702695) (lf 6420151563962208682000) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 909805195020738574) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 1098955282677383180) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1946361877) (lf 954852740864573456) (lf 7231889380094826070054) (lf 1946361877)) (node (lf 135802102669479) (lf 8043618169236979400728) (lf 135802102669479) (lf 135802102669479)) (node (lf 133605361361107) (lf 108856349179937) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775538359) (lf 9002902898769591320590) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 102815008776339) (lf 878304192522305566) (lf 1062957271447273522) (lf 102815008776339)) (node (lf 4094009373) (lf 7527046288075924013086) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 9224047651573859532808) (lf 8120901717) (lf 8120901717)) (node (lf 2056415) (lf 137447141163028) (lf 2056415) (lf 2056415))) (node (node (lf 1324087980348211239) (lf 918834390481076278) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747322053) (lf 9150503889449974857772) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 8707809033486695284744) (lf 14967070927) (lf 14967070927)) (node (lf 3522861) (lf 882787994900512790) (lf 3522861) (lf 3522861)))) (node (node (node (lf 918828892453707914) (lf 3441009) (lf 945847186716147748) (lf 918828892453707914)) (node (lf 3288719377) (lf 6641539514444890226704) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534031) (lf 134148203487252) (lf 52232104534031) (lf 52232104534031)) (node (lf 1925327) (lf 9003074034455920082956) (lf 1925327) (lf 1925327))) (node (node (lf 1252047979033067543) (lf 878297595049787416) (lf 9076680881059448520742) (lf 1252047979033067543)) (node (lf 3825639449) (lf 6862945485923151052828) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771155) (lf 630578717038575624) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554777) (lf 84664811470868) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127663781805736280084) (lf 900812295390167080) (lf 1126015363751493682) (lf 85837127663781805736280084)) (node (lf 4228341791) (lf 7600869293167915466782) (lf 4228341791) (lf 4228341791)) (node (lf 9150562459341049888920) (lf 909801896485879816) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3547567) (lf 1107996566926999572) (lf 3547567) (lf 3547567))) (node (node (lf 11342766217) (lf 981886984287633466) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 9150548929844295155764) (lf 1646665) (lf 1646665)) (node (lf 1056857) (lf 765688905285664780) (lf 1056857) (lf 1056857)) (node (lf 3391803) (lf 9002920917566147346454) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 565269) (lf 3293515) (lf 747682203894595610) (lf 565269)) (node (lf 59926403964965) (lf 1117004868713644108) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 9150548947436481200212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 581671) (lf 747674506507878412) (lf 581671) (lf 581671))) (node (node (lf 927837190414786698) (lf 3309947) (lf 137447141163044) (lf 927837190414786698)) (node (lf 168229171789875) (lf 6198808653873847435288) (lf 168229171789875) (lf 168229171789875)) (node (lf 8191291231262545068174) (lf 909815645750247450) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846348531) (lf 6272586617472006963214) (lf 16846348531) (lf 16846348531))) (node (node (lf 84628054252200188107210760) (lf 734173611149213724) (lf 1098971775351799850) (lf 84628054252200188107210760)) (node (lf 67624193450011) (lf 8043618171436002656284) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215052822) (lf 8707502788712033533960) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250203) (lf 135247849357332) (lf 16846250203) (lf 16846250203))) (node (node (lf 122606218076311) (lf 1116987276527599660) (lf 7748542346939895201862) (lf 122606218076311)) (node (lf 499745) (lf 8043735266125826129950) (lf 499745) (lf 499745)) (node (lf 138003676356763) (lf 9002776794681489833992) (lf 138003676356763) (lf 138003676356763)) (node (lf 3391773) (lf 747680004066017302) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294652559497) (lf 3293523) (lf 891797393312727066) (lf 900812294652559497)) (node (lf 1062952877965025420) (lf 1117010366271782998) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928551710789) (lf 725164211797442572) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925323) (lf 8707610877302113878028) (lf 1925323) (lf 1925323))) (node (node (lf 114908697059465) (lf 756694357259911184) (lf 1107996566926999588) (lf 114908697059465)) (node (lf 134153036562613) (lf 6862900447727854010392) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948557) (lf 129749620129825) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863572) (lf 7453232281387094294542) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1270046982769180699) (lf 1080953531236483100) (lf 8707773023381373927466) (lf 1270046982769180699)) (node (lf 1126004373065261226) (lf 6420223629252828135454) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 9076798002144061571270) (lf 5682272789415183171592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245805) (lf 945849385739436052) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319069) (lf 900818892459933748) (lf 9224435001823744327762) (lf 1319069)) (node (lf 1450145) (lf 7896017206044386557996) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 9076680864566774104072) (lf 6241820701) (lf 6241820701)) (node (lf 3424553) (lf 8707610882799672016918) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 7748542322750639390746) (lf 42334217805837)) (node (lf 11745452199) (lf 9297843639466133225488) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323589) (lf 1125988427059118094) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 7453367388276404027404) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704458261) (lf 1080953530431176720) (lf 882796790993535014) (lf 5704458261)) (node (lf 135801968320663) (lf 6420178592157042720796) (lf 135801968320663) (lf 135801968320663)) (node (lf 8043744303020015894674) (lf 945863679390810145) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 8707809036785230168078) (lf 16577880279) (lf 16577880279))) (node (node (lf 120409073901723) (lf 954870333990141982) (lf 909835981346619442) (lf 120409073901723)) (node (lf 12685107373) (lf 8043555122140730982430) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 693629112761401352) (lf 8120901657) (lf 8120901657)) (node (lf 16577716415) (lf 1062957271447273492) (lf 16577716415) (lf 16577716415))) (node (node (lf 100066833784994) (lf 963870386754863158) (lf 100066833784994) (lf 100066833784994)) (node (lf 116561924366530) (lf 8855419034664868462636) (lf 116561924366530) (lf 116561924366530)) (node (lf 1827031) (lf 9003074032256896827400) (lf 1827031) (lf 1827031)) (node (lf 3522863) (lf 1098960780235522070) (lf 3522863) (lf 3522863)))) (node (node (node (lf 43432789811215) (lf 3539313) (lf 1125991174495322148) (lf 43432789811215)) (node (lf 7583703085) (lf 7822131135164449013776) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300615) (lf 882787998994300950) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 747675606019375118) (lf 1974385) (lf 1974385))) (node (node (lf 100615985504407) (lf 837759151089598488) (lf 9002902911963730853926) (lf 100615985504407)) (node (lf 8120639513) (lf 8043555121041219354652) (lf 8120639513) (lf 8120639513)) (node (lf 118761551708356) (lf 7231754255613330292744) (lf 118761551708356) (lf 118761551708356)) (node (lf 16712114361) (lf 882790193923571732) (lf 16712114361) (lf 16712114361))) (node (node (lf 87971467575436) (lf 981877088682983464) (lf 1126034055449444402) (lf 87971467575436)) (node (lf 12819325111) (lf 9297969747952281223198) (lf 12819325111) (lf 12819325111)) (node (lf 51133398212635) (lf 1107960283042971656) (lf 51133398212635) (lf 51133398212635)) (node (lf 3408145) (lf 1108000964973576212) (lf 3408145) (lf 3408145))) (node (node (lf 1400875) (lf 1135009371618508858) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039095304) (lf 7896125297933001785398) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827033) (lf 909804095509004300) (lf 1827033) (lf 1827033)) (node (lf 3440961) (lf 9076743922658138800150) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1335443) (lf 3178821) (lf 747682203089272858) (lf 1335443)) (node (lf 102816082665643) (lf 963880282359513160) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 8043708259921224646714) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 675616912335618060) (lf 1712289) (lf 1712289))) (node (node (lf 87420906365067) (lf 3375481) (lf 945849385739436068) (lf 87420906365067)) (node (lf 11879702697) (lf 6862963493724590800912) (lf 11879702697) (lf 11879702697)) (node (lf 14027448463) (lf 84664811528218) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161132188794928) (lf 945833992576466958) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118209782210711) (lf 927831143637172248) (lf 9002920926362240368678) (lf 118209782210711)) (node (lf 12416622761) (lf 6862999529118679597084) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254295) (lf 9076428662987640897544) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727731871803) (lf 1107970178647539732) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 17044242358287) (lf 810742501865848876) (lf 9076689904751377694788) (lf 17044242358287)) (node (lf 12819292319) (lf 7600896314765679738910) (lf 12819292319) (lf 12819292319)) (node (lf 50033349713947) (lf 7305658325498614562824) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 1126034055449444372) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40133852274697) (lf 3490125) (lf 8707610884998695272474) (lf 40133852274697)) (node (lf 90673421238059478307602444) (lf 1080977171206242382) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 181425459003467) (lf 134151224172660) (lf 181425459003467) (lf 181425459003467)) (node (lf 16711753897) (lf 909804095509135372) (lf 16711753897) (lf 16711753897))) (node (node (lf 26939175837705) (lf 3441021) (lf 1098986069003108388) (lf 26939175837705)) (node (lf 64324987412517) (lf 7379400274593406222360) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 91270269943844) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 9224065669270903930894) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119309428007049) (lf 810737553593761820) (lf 8707746001783609655338) (lf 119309428007049)) (node (lf 94905178124558541550665770) (lf 7822338307344378200092) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441649815) (lf 747672307484491784) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084845) (lf 891803990382395412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7010483411371519295630) (lf 900815593925050414) (lf 9076743949046417866822) (lf 7010483411371519295630)) (node (lf 1056817) (lf 6641602578033813061672) (lf 1056817) (lf 1056817)) (node (lf 1126021967331868874) (lf 909801896485994504) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3359007) (lf 909809593067274262) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10403045515) (lf 3359063) (lf 1107970178647736346) (lf 10403045515)) (node (lf 25841409253391) (lf 1117024659922944112) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 891789696731193356) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 7453250294686092181516) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850316) (lf 810737552788455440) (lf 1126015363751493668) (lf 7674638256168252850316)) (node (lf 65425170161715) (lf 9150296712871999160344) (lf 65425170161715) (lf 65425170161715)) (node (lf 8855378520966094717072) (lf 882796790993436705) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023543) (lf 9224137726864941989902) (lf 2023543) (lf 2023543))) (node (node (lf 102815008792731) (lf 774708756708950046) (lf 9224317886243199926314) (lf 102815008792731)) (node (lf 4094124085) (lf 7895963155152276619294) (lf 4094124085) (lf 4094124085)) (node (lf 9076798001593970114710) (lf 7231799291609604079624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703804) (lf 107756703334420) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 29140078370853) (lf 981883685752750132) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 7379535393577343860780) (lf 1728707) (lf 1728707)) (node (lf 6376087639) (lf 9002902895471056437256) (lf 6376087639) (lf 6376087639)) (node (lf 3244331) (lf 7231889371298733047830) (lf 3244331) (lf 3244331)))) (node (node (node (lf 95118293082253) (lf 3424615) (lf 9224434971037418749978) (lf 95118293082253)) (node (lf 12819226791) (lf 7600761199080276983824) (lf 12819226791) (lf 12819226791)) (node (lf 936861435992506508) (lf 93461307203604) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1080994218401956012) (lf 7453376395475658784780) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5704687637) (lf 734173610880778264) (lf 1107976775717503014) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 7600770212876601507868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135158341) (lf 1062960569982205985) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393817) (lf 82466727706644) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8043618171440365453450) (lf 1116982328389730334) (lf 1126008766681628722) (lf 8043618171440365453450)) (node (lf 16980091061) (lf 7379481342685233922078) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 9076491713382424199176) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 945864778902454292) (lf 3187075) (lf 3187075))) (node (node (lf 10920724719606218145828) (lf 1116992774085738550) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5839118407) (lf 8855274920576303972398) (lf 5839118407) (lf 5839118407)) (node (lf 778333) (lf 6124958620587021942796) (lf 778333) (lf 778333)) (node (lf 3309875) (lf 9002893895968383074326) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 172041) (lf 3457353) (lf 891797393312612378) (lf 172041)) (node (lf 8633913990596238000266) (lf 1135017068199903304) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027399365) (lf 8855419042361449857082) (lf 14027399365) (lf 14027399365)) (node (lf 1925283) (lf 693631310845132812) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 3473785) (lf 107756703334436) (lf 113810124972175)) (node (lf 11879686289) (lf 8855211853688846254096) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 88521021210650) (lf 14966972619) (lf 14966972619)) (node (lf 1974481) (lf 6272568603073497448462) (lf 1974481) (lf 1974481))) (node (node (lf 963870386419859607) (lf 963877532842246168) (lf 9224317884044176670758) (lf 963870386419859607)) (node (lf 16711622825) (lf 7896026204447548293148) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003799) (lf 5682236760618164142088) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599027) (lf 3355738132) (lf 16980599027) (lf 16980599027))) (node (node (lf 52228882915343) (lf 900814494413422636) (lf 9076707919149887209540) (lf 52228882915343)) (node (lf 1564831) (lf 8855274911780210950174) (lf 1564831) (lf 1564831)) (node (lf 104576584825608357357961242) (lf 9002758780282980319240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3473689) (lf 693636809342795798) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187435657) (lf 3457359) (lf 7231889373497756303386) (lf 110511187435657)) (node (lf 130303739125901) (lf 981901277938794580) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043708269824413548682) (lf 74775447896072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16644636840) (lf 1107962482066227212) (lf 16644636840) (lf 16644636840))) (node (node (lf 82209907429036952849072140) (lf 3383707) (lf 945864778902454308) (lf 82209907429036952849072140)) (node (lf 93091568025198314593337380) (lf 8043483061248158040088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 107762944606244) (lf 5436416017) (lf 5436416017)) (node (lf 136905641320661) (lf 891790796242845710) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7969822190145161576584) (lf 900809546141335580) (lf 7453376411968333201450) (lf 7969822190145161576584)) (node (lf 138001394393259) (lf 7896161312436369653788) (lf 138001394393259) (lf 138001394393259)) (node (lf 122609976631447) (lf 891787497707831304) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732019261) (lf 1098969576328445972) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8191210140627843072142) (lf 963865988708352046) (lf 9224471024023693590598) (lf 8191210140627843072142)) (node (lf 1564849) (lf 7600842279266732589100) (lf 1564849) (lf 1564849)) (node (lf 1126020317460381850) (lf 1107960283043086344) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490079) (lf 1107967979624366102) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624369291) (lf 3178841) (lf 9076680874462378754074) (lf 13624369291)) (node (lf 97318524510351) (lf 5829855753602429288464) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 693632416597884942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 891789696731332620) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 900809545336029200) (lf 1126034055449444388) (lf 14161207443)) (node (lf 65424633159703) (lf 6862972505321892069400) (lf 65424633159703) (lf 65424633159703)) (node (lf 185823505580115) (lf 945847192018108454) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684412239320891446) (lf 9076680867865308987406) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 102814874558603) (lf 810737553727979550) (lf 891820483057057842) (lf 102814874558603)) (node (lf 4094074925) (lf 6641602572536254922782) (lf 4094074925) (lf 4094074925)) (node (lf 8120901719) (lf 8707538817509052563464) (lf 8120901719) (lf 8120901719)) (node (lf 2056439) (lf 129749620244500) (lf 2056439) (lf 2056439))) (node (node (lf 30239724216359) (lf 1135006073083625524) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704851525) (lf 8043681230626878980140) (lf 5704851525) (lf 5704851525)) (node (lf 6376054815) (lf 9002920909869565952008) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 9002776802378071228438) (lf 3391789) (lf 3391789)))) (node (node (node (lf 774704907479523466) (lf 3285391) (lf 882796790993436708) (lf 774704907479523466)) (node (lf 1450033) (lf 6198817656675055681552) (lf 1450033) (lf 1450033)) (node (lf 1062963875027648652) (lf 111055640731668) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1974479) (lf 8707773006888699510796) (lf 1974479) (lf 1974479))) (node (node (lf 47832447000599) (lf 774708756306296856) (lf 7748515307749944885286) (lf 47832447000599)) (node (lf 3825655849) (lf 8855148809891132719132) (lf 3825655849) (lf 3825655849)) (node (lf 102762089264516544363790356) (lf 5239505895649074839560) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872528070710259286072) (lf 945838390622994452) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 33537051025421) (lf 810740302842593320) (lf 1126010965704917042) (lf 33537051025421)) (node (lf 9298010295745849426076) (lf 9297942726354516951070) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885001) (lf 74770146426888) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 1126008766681628692) (lf 3449251) (lf 3449251))) (node (node (lf 11879653543) (lf 927843788759089210) (lf 11879653543) (lf 11879653543)) (node (lf 113263121064130) (lf 9298086853637220974644) (lf 113263121064130) (lf 113263121064130)) (node (lf 761945) (lf 9076437672385918910476) (lf 761945) (lf 761945)) (node (lf 3359031) (lf 9076689879462610255894) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 303117) (lf 3195211) (lf 1107970178647621658) (lf 303117)) (node (lf 26941055131661) (lf 963882481382768716) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 8043735291414593568844) (lf 13490495625) (lf 13490495625)) (node (lf 133056612024482) (lf 7748326142271943819276) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 113811198828687) (lf 3219847) (lf 129749620244516) (lf 113811198828687)) (node (lf 16174686353) (lf 8043618164838932889616) (lf 16174686353) (lf 16174686353)) (node (lf 122609439662223) (lf 891801247240732698) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577896691) (lf 9076473702282449567758) (lf 16577896691) (lf 16577896691))) (node (node (lf 84626873552489231146975240) (lf 1116982327987077144) (lf 909820588183666730) (lf 84626873552489231146975240)) (node (lf 67624059232299) (lf 7600896313666168111132) (lf 67624059232299) (lf 67624059232299)) (node (lf 103367511432038939215151174) (lf 639585917232857096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139105067229403) (lf 115454224138260) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 86441664369572614550765582) (lf 963864889196724268) (lf 9076861041537218084932) (lf 86441664369572614550765582)) (node (lf 516129) (lf 8043699237328807100446) (lf 516129) (lf 516129)) (node (lf 122610245066907) (lf 7231889363602151653384) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 7748326147769501958166) (lf 3277083) (lf 3277083)))) (node (node (node (lf 109961364504713) (lf 3195219) (lf 8707628899397204787226) (lf 109961364504713)) (node (lf 1062952877965025450) (lf 1135023665269669972) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1679437) (lf 1125988426656464904) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 7305658327697637818380) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015053) (lf 878287698908119056) (lf 1126008766681628708) (lf 97316511015053)) (node (lf 134153036562613) (lf 6346391613663047041048) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948559) (lf 111055640756257) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 747675606824828942) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50029859676187) (lf 963859940924637212) (lf 9076689890457726533674) (lf 50029859676187)) (node (lf 138001528610971) (lf 8855419025868775440412) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804653068487) (lf 1098953083653881864) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658288700) (lf 882798990016725012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270361) (lf 1135002774548742190) (lf 9076861044835752968266) (lf 270361)) (node (lf 1548449) (lf 7527082324569524437036) (lf 1548449) (lf 1548449)) (node (lf 6241869853) (lf 7748515291257270468616) (lf 6241869853) (lf 6241869853)) (node (lf 3309861) (lf 7231871356900223533078) (lf 3309861) (lf 3309861)))) (node (node (node (lf 24740957921293) (lf 3318163) (lf 9002902905366661087258) (lf 24740957921293)) (node (lf 11879702671) (lf 6641512492847125954576) (lf 11879702671) (lf 11879702671)) (node (lf 130305886871749) (lf 1062938032275816462) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 1107962482066341900) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29139004497941) (lf 954870333050617872) (lf 7305676356389798494246) (lf 29139004497941)) (node (lf 135802102669463) (lf 7896161310237346398232) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410819158163) (lf 111055640870945) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130775) (lf 9076689875064563744782) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407194820755) (lf 900809546275553310) (lf 1098986069003108402) (lf 120407194820755)) (node (lf 8389107757) (lf 7600833264370896437278) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 693629111821877256) (lf 5973385241) (lf 5973385241)) (node (lf 2056383) (lf 891820483057057812) (lf 2056383) (lf 2056383))) (node (node (lf 100617059377319) (lf 927841589735833654) (lf 100617059377319) (lf 100617059377319)) (node (lf 954875284611965122) (lf 8043708252224643252268) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827035) (lf 9002956938666584981512) (lf 1827035) (lf 1827035)) (node (lf 3359023) (lf 891795194289471510) (lf 3359023) (lf 3359023)))) (node (node (node (lf 918828892453732493) (lf 3457393) (lf 1062940778772611108) (lf 918828892453732493)) (node (lf 7583703087) (lf 6862900443329807499280) (lf 7583703087) (lf 7583703087)) (node (lf 100948774286038799349235726) (lf 725164212468531222) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925295) (lf 9076861010750892507148) (lf 1925295) (lf 1925295))) (node (node (lf 1252047979033116695) (lf 810737553325326360) (lf 9224254833649393369126) (lf 1252047979033116695)) (node (lf 8120639541) (lf 8043537106642709839900) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 6124949611188743929864) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130777) (lf 747682203089190932) (lf 16712130777) (lf 16712130777))) (node (node (lf 85837127663781805736280076) (lf 918826693899681832) (lf 1099008059235991602) (lf 85837127663781805736280076)) (node (lf 4228309039) (lf 7822230222052832739358) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 945830694041714696) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 1126010965704917012) (lf 3260687) (lf 3260687))) (node (node (lf 11879653513) (lf 981891933633462330) (lf 11879653513) (lf 11879653513)) (node (lf 40136939708425) (lf 9298122882434240004148) (lf 40136939708425) (lf 40136939708425)) (node (lf 729121) (lf 76969169551372) (lf 729121) (lf 729121)) (node (lf 3350935) (lf 9076707893861119770646) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 565285) (lf 3342667) (lf 7231871359099246788634) (lf 565285)) (node (lf 59926403964941) (lf 1135019267223158860) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 88519813898248) (lf 1663051) (lf 1663051)) (node (lf 196820500791334) (lf 765688905285795852) (lf 196820500791334) (lf 196820500791334))) (node (node (lf 927837191354318991) (lf 3342715) (lf 891820483057057828) (lf 927837191354318991)) (node (lf 168229171806259) (lf 6346382606463792283672) (lf 168229171806259) (lf 168229171806259)) (node (lf 1712209) (lf 945844442769276954) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 693632411296284686) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252200188107194376) (lf 878288799225069596) (lf 1107978974740758570) (lf 84628054252200188107194376)) (node (lf 32439015923739) (lf 8855274910680699322396) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441748167) (lf 9002650693891923230728) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 137447141048340) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014032031887) (lf 1135001675037114412) (lf 8707773038774536716358) (lf 105014032031887)) (node (lf 466993) (lf 8043744273325080887326) (lf 466993) (lf 466993)) (node (lf 138003407855819) (lf 9076563770976462258184) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440925) (lf 765694402843934742) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597722763) (lf 3342675) (lf 909811792090644506) (lf 9597722763)) (node (lf 1433647) (lf 1135024764781297750) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 76968230133772) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925291) (lf 9076545758776975998988) (lf 1925291) (lf 1925291))) (node (node (lf 114910844559503) (lf 774708755769425936) (lf 1126010965704917028) (lf 114910844559503)) (node (lf 1499191) (lf 7526983234382605828120) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 134148203511841) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863540) (lf 765690005334343694) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1270064576834273307) (lf 1116982328255512604) (lf 9076707904856236048426) (lf 1270064576834273307)) (node (lf 1126004373065261210) (lf 6862945487022662680606) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8191327264458147414166) (lf 675614713312362504) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245757) (lf 1062942977795899412) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319065) (lf 918833290969448500) (lf 9076897078030818508882) (lf 1319065)) (node (lf 855787295642878112) (lf 8043591158634331406380) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 8389369933) (lf 9224254817156718952456) (lf 8389369933) (lf 8389369933)) (node (lf 3457321) (lf 9002758787979561713686) (lf 3457321) (lf 3457321)))) (node (node (node (lf 86321394720907) (lf 3473761) (lf 9224281848650087874586) (lf 86321394720907)) (node (lf 105015105904783) (lf 5829873768000938803216) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 88521021014036) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 7748515293456293724172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801155093) (lf 1116982327450206224) (lf 891803990382493734) (lf 46732801155093)) (node (lf 855785096552431766) (lf 6641539521041959993372) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8929188018558074372242) (lf 1062957271447273505) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 9224317870850037137422) (lf 16577880247) (lf 16577880247))) (node (node (lf 6862900449933387776138) (lf 963859941058854942) (lf 945864778902454322) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 8855211861385427648542) (lf 12685107357) (lf 12685107357)) (node (lf 103972048106303450790821912) (lf 7231817306008113594376) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 137455464071358) (lf 1098986069003108372) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 100067236438178) (lf 963877534855512118) (lf 100067236438178) (lf 100067236438178)) (node (lf 1630279) (lf 9150666019036560490540) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 9224434961141814099976) (lf 14967038111) (lf 14967038111)) (node (lf 3162419) (lf 1107967979624480790) (lf 3162419) (lf 3162419)))) (node (node (node (lf 43433863553039) (lf 3178869) (lf 93461844148260) (lf 43433863553039)) (node (lf 3288670225) (lf 7895918111459421437968) (lf 3288670225) (lf 3288670225)) (node (lf 14027448523) (lf 891795194289332246) (lf 14027448523) (lf 14027448523)) (node (lf 1657395039200706640) (lf 78068681179150) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 118208171548823) (lf 878304192119652376) (lf 9076689888258703278118) (lf 118208171548823)) (node (lf 12416639157) (lf 9297933718055750565916) (lf 12416639157) (lf 12416639157)) (node (lf 134154915848402) (lf 7305541231908302716936) (lf 134154915848402) (lf 134154915848402)) (node (lf 136905641107641) (lf 891797393312530452) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 103364831715482) (lf 1080956280485314600) (lf 7453376426261984362564) (lf 103364831715482)) (node (lf 12819325103) (lf 6863008537417445982238) (lf 12819325103) (lf 12819325103)) (node (lf 67626206978075) (lf 1125974681820889096) (lf 67626206978075) (lf 67626206978075)) (node (lf 3440913) (lf 1126015363751493652) (lf 3440913) (lf 3440913))) (node (node (lf 32438747504683) (lf 918844286085726280) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101460473106039078920) (lf 7896161326730020814902) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827025) (lf 1062926485121302540) (lf 1827025) (lf 1827025)) (node (lf 3473729) (lf 9224317875248083648534) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p40956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9690c87e4a693066404d5347893247ca9a2c03f016a01ca949c0cd03324a4a9a1c0b501354cc602393308f2307143c847d7915e1f5a9a0c2bf053d4be60e2804925f1482e06782e2903b1c34905881ca67f071431c822f041d4cf602480a0a6771a5c35e5339854e072a3bcc8570ef1212e41788791095226e437889aa66f162c21453358e1a47d426847cd8f9a1c343fb889ea66700c404d533183320282997c07d00fe2db297bc1b501b20be408f4793823e0ff497b8792a65b009c13d805725994cae35886168d0f1d941408686a6530a3c06353278bba14f2992c4c5052e0322991c36d0e95498e2599262a64312ec30446858eca1a1298fc1bf01fe06ba98ec4c3018d4c6e35d8748a6330c2c35b8702830706f40c1531786b21ce298ac10106064bea989c5ff08d54c462b185db261f12d4304530d8c42188c01c530b879612a422752bd8366128404092878bf64af40cb47fb86a61d84138864f250e1fec9805309836a0d2c09c8174a60f1544076811aa60b06e402c85c102f14c0e0da835500ae05e2980c7610b761aac39d52ff854e0ab47a4478185fa15742fd878102354bf6022842ea5f7159c09652f984b6084297bc80510254bd606c85bd112d4bce43d878390c61e0a978c283096202ba225c5b308954bbe02092aea5db170c95f92e90e751dce0db82fd0aba1dcc08d52eb8b860d6439d817525d322ac3d1c8630f454b9e34b86168ff7228c3fd52e58786185a3d8c3d508dd1dd63ba87b0a5c70c8c8ee52e1864a080a96fc3c3080a0f6a96dc1b525b54b762aa81b505fa036496dc11f0f3a05d294dc3590b861cdc94d86eca5b31a8c15e52d780a2002a3c8c04900151dce3c8877311221bc2954c04725514b560db85c301ae4afa3dfc8790f7d225e0db8896a5a7033493747fd875204743fe878d911a1e32968c10300154b3e3fe83a8a59b06dc08f80b325971e34446877e8fdf22bc3f752c9836a04dc2e5924b02ed4b1e17e86ed023e4b1644892c390c61e42960c04b00154afe1ac8178a53f1a9c94f52bd8f4e216295dc5fb0f031e34446885c8ee31dc43c052b990e21e9e45787a6912f047c3ce81789107225c44152b7899a476c14d52b5838a002a959c58525294ac620b83d88f0b1dd43c242b1836a0ac23cec79d114a1e2a43bc77110ed4abe068800aa55b223c407c879101d4aae1ff83c90a011f0e3ba87c2a553033400552a7808a002a952c04f00154a8e1ea84fca5430a0c2588686a53f0d4c39d529d86b2170c378873b25372224451c8a511454a6634d8616a52f1dd43c9529586424772949c04702d14a4619e8168a51f14cc8f9528d81a2011c005528b8b0a133a944c5e10c1105661c0815903594a1e1bb82ed07514a162db85c725012bfe942834d06922bfa942cafb06ae2c8a941c3a90dde1dbc3fe5271897649c2940d24b02f1053e25a800b243e0f0420e414b829e052c005527f808201ca93ec36502ff06f40bf48418bf62104278527b878e14fa93cc1bd06be49de1be83bea4eb0e14445525da4ba16a28e3c3b9075a471a939c6990c2d49c61ea841ca4df010400541658ad213fa0b1c1650002058a936c3c1096a175492b8609085615a41ee526b859a0b3c719526987aa119a933c69d23fd499663283bea4c710ac24e52618ff60ea292fc4950c11495e25a92570c11497626e84df0d4216b292dc3c107b549660e181faa4af100c24e52558c363d82929c2c91e614946020806ea49f0c8414f524d8a9e492a8ecc77510c9222e0eb82de8f0f47643c3476f8ede222a925c5fb0f3a229442d5225a44a05c23e7c8a50f9d49260de806d0301210642d88a5108121863b988610bf5491e2c587688fa70d5c3e952458bfa12723e9c5bf0c9e089c22787d3104f218c4135243912e1e1a920c1fb03bf070c0ef523fa18e161c85f47eb914a1faa91ec4cf2477050491cc8390f2b22143ca52378086002a91ac323222548ce31a8668a4632b243538ac68fdb0a341b18234856305e4158879f111a1fb2917cf1d245b1a7430b522b86c60ad2914c6350c2d489e1b1828d077d04a60df8128834f06ec0d352258f460ea43b98800a4470f048ff522186fa0cea90fc3c30015487626891eba3d61e1a90dc797243321bc3e45217886e10928e8d1d1040504be0df8571025d48560df812ea4270f040055211899e483e213920d903220e2905c857113948263228616a40f18fc30b52058c86185a901c3c10c2d48061e2864508691fce45787f2a3ff18ec30b444b8842112a1f6c3c307d947f6452879ca3f71d9434291f9875221dc43c87fe8ed305043cb876923ef206c21451f590722266442889887e700141f94847915e211a415c8af105547ce1e183f2907b133c3b5c83d0d5a1dac44047c58f8a21a644a88688ecf1f143b388690ca51e264378788a3e3091c102476d8eda1f328f7c42923a208128f6c533022147ae44b88369033221440c51e9878a11641ee51e782da04fa8f2c2cb0a1647728f1c29d23b6133a8f0c857107920ee437883aa3bf101431451dd89a20a7c8edc83d10ae1f9a8ecc8970fc1475e165829e8f6722543d951d5854e0a728e9c86f0fc947463e591cf90ae20728e6c43d084d201e44a8806a39700fc05a809ca39300fc005480b912e202a3e3c8850f8d471e0e181c504d9471625682810d09) (ReplayFast.packedGroup 6 0x3fb62858fed2733007c95e4fed803e3fb295ec01b1ead1de63bc87ca9fdb140c1f8840d0f69393e1538f5e8f6b006c0088d2c83974e340e587b50c76393a735c2cd2711393e9ce8619043a006c0089399082e34ba3dac1c30c764c1c10e885f0fc620e400b8503271e142c28786cd1fda070c9e187b526aa133c00884e51b4a1ede20b925a83974e3410e8445278210dc22286c70c32072c3e591e1257a13323dac3c11c9d072e31d939d043a080411f81db03be0c040e580e90eae0b8a0e5c1df057e070c98383c103961edc3da91e123a64a7c735539d843a4e729e0c1c30c764c1c281938f0a1e142c21b86cd278208fc10087cb0f9247848e98fed27860f7427284cea7870f042c38e4ea78318ec281938f086e4f04238867b03b618941ec53c18d9a143c28593c10852161c0e193070782072c3da91d31cd73fb4727ce4f25a640f49c490569c9f393c9c48e6aa78320543d981ca9fdb3f5c9c48feca77f0bf440153bd88020fba9ddc40507dd4ee621284e5103620ec26653b7a48603da9c6c61b27194ed61659218a7671ebc1d453b188e20614050539f905e216a9c1c40f0826480c00180072706325c304538f880a0fc29c6d38d273e4e3c9d7c61920e14e3e9c793af043a18ec9cc53afa75e4e3e30c938ea75f105c30c93ad8022361a9d3c40d080a4e2a9cfd38d273e329c9d383ef07e2120c24a93a52757496c9d4c5610c114e9e20293a5a0de4e8e00e8f0aa7431594381539fa72e087431d939d880a4e629cdc2a71e5d4e6692d83d909ca10dc266885f10714e5e00f939580363c929c6c50b271a4e4e838939180363c9a9c7c01f21d54e3628183f1081a10149c3d3872717007c0088d84a7130a9c14d53879ad6004c837538585c20c0c085538382ce06f4304534d8406194c18a934ca70347848e7937f8b0e109c2678437257b13941ee42c7863e0a7c0a08205058e4af29bec33726e54dee166932ca6f3077c0ed819f26ef0c04171537590ee1a1219bc331066d4dce34c863b0e461d5c39f83bea6e312fc0644337866e0efa9b7c70f0c2d4db61b68182a6d722244518736a6d3201c1e9485d90ba1f7a9b3cd3f00263e8a9b2c50b0a1e3e929b1c31f2121072e0e181db03c2072c00f801b1eae4bfc9838f6aa6c30afc0ef535fa53e10a49aec50326b711c48f953598b0e0fbc1f884710a064d5e214920d253d4d5618f88830d9a4d3a976c58725d94d4e13481daa3b312641f7485f8f8e206442f8201084a194411f91d8a65b13ac15492b6a62f08fc10048838b0e4a7c18f883923ba1f1c15f8205047e077a40bc3f508e20fba367c81711061b3a985c31f269d484e0209212a60f0f0493952f7843e111432952f588e21092976d20f253d037607380dd25d70a6c3c380f4a5bb0f0c96952c98b0e0c7c21492c7853e4afe3f4881ea53f161c268529da39e10a294dc68310ee216a3c9c55b0f254a060da9280a44b06d49125285836a4a1293ac4af2659489e3b0929a8f0306dc3c048af836a4bb2158c351056122963b0929c912b1d8c963488d8b6e4b22445c30124e922162ab92f490ff16f496e4879836a4baa437c55725ed1dce3b1877290d706dc98348678b724c2a432c761262d218e3b1929e90af06d495f4855860e489a402c30111151bc63b186f08ddf1d8c37746eb8ec61baa0bbc1b502ed05d60da817482e306d40b84173836a05ca0bcc1b502f102b60dc80ac8ddb1d8c37647358ec21cd2059c1b9016502be0dc80ae8d031d94340467f8eca19fa08fc1b7023d04660db8118823706dc08d4117836e045a08ec1b702391cde3b087368e771d8439d47338ec21cca39cc7610e711a0e3b286828fbb20143ee47d5900a1f523d2c8050f4920c643188549023218c41847f790c620423d7c8630f5d1fa63fb87e88f33215c3cc482f90f220ba412c87910491f6643c87d88c3f223430f4849911a2122421c88d10852036446880c8fe322343f84853914a214a410c8a510411fd645287f490a322bc428479790de1e5a42fc88510d5157e44a855e90bb225443f461f90ce187a2fdc8650bf5216e42f85fa90b321742fd484f90b617ea400c8590bf5157e427855e875320041d447ff8ffe0ea29a8c3c12391064e0d98192832b06cc0ca40b1837202c20cbc1b3032d1a1e2568686a63f177c98f52638baa498a994c1c126514c760e0931ca5f706fc97d52fd878a4bf2980c35326014bc60dc92f0a61316dc98452a18eca4a82938c56924e105660dd8158a4d312ec934522b860e48aa065c1c1019503160e080c48193070406443d987820f62063c1c1018d05f60de817c830306f40c04431878a10c20d7c1bb035d06ae0dd81aa841707141054209838a08221eec3c107b9137e1e384de89bb0f1c26e44db878e136a8e2c76523890f5e1e083d687e30f0c1f843ef87860fba270c3c709c1138e1e384e2886b0f1421a4131837e04c2095c1bf025504b60df812c83b7070c0ed442f878a10ba219c3c5086507760e181dc83b3070c0ec41a9837606a20d6c1bb0359083e0e2820e84230714108420d838a083299fc043267d4c960e09324a5630f049585315837e4c52924c3692491480602892008f7b22343de534f853e1f94101534d8e4a1c8a8ecc67d08e219ea401c3a90bf6476440147f98ff20ea29a5c3a9100a200a90cc29f040a)) (q (ReplayFast.packedGroup 6 0x16142685403809a0ce410854018856169a9ffc3c9003e4d529fec47108454fee2c286c8a7f318dc022845b08614fde190934ea7eb18dc21853f38372216c42c87710f1a02c41cf811ea7e30d7c0c053ef871606b29f6c033061a04c29f5c6a10b46034427053e9870a0c0c17053e78512032a9f2c23f26c14ed618f93b4a7c7228c93053e180fe02c29efc23f057e48629eec38106754f6e2d180d103dd4f661678e90a7af0d6c19d52ef878e4bba946c3c72519327e0d580a09013327c1df46cf8d321aec39143d387a6202440c842508e21b3c8f953d589ce3cba9e9c0131b1d4f462b6812ca79f1dbc37853cd8a0647ca9e5c67b052e02729e3d0eb003a3c9a9dcc00f1e4d0f4e1e983f507e21b3e28186cea75f10dc1ee5341a682077a9d3c31f24314e3684f9383803a3c4a9bdc23f04094d569aa801326c7003c78853559ae20074692534d89064ef2983c1f50075497e0088db28f6b007c3da46518ce618c20a7c14f24be1942976c3050e0521a64348070a4bf0f1c31d81c3242f1a8430b4ccf8906205e20483ee900f0b3414f414f8ca2053c40b814f100e428c30c90af10db333c43683f103ea077498a803a999f10344364cbb83b630ce0fa886c900f053c65d8619100e42ba40bc6c71866333c30c8fed0d46007c00888171b6e0fc49e28527278d333e6198619199e3fb600f9180999f18ec0e183c324e6007c8c94c338c3230cc664c01b1ecd30ce10e938f080a0fbc2388483092a32cc6198424996710dc1ec4c33903e1db4008820124b608fc2b081db0c1207d46194807900e4e3a174c2030fca0a72172c2e9075a0b92328c61b0ca1329e00e8f0e90db004c6bb486986d208da328c8690ca24eba434c61b0ca24e940a79075194e101492d83ef09e6120c92f4651803e194242fc2cb1a89194630d86508f2b18b4314830f0e0519460a7879510be194430c90ea8ca31a841e3821d0c8e18ec30b8003000e1944436876d0406186418a90df063e40842d1816709c21c8c1b684f70e99194635083c70c76185c003821d0d8e21a430c8cb3086e109c32885770cfa07bc270856107aa13dc3168629275a32d60fc870299674ac49d648698d4218ec10e881f0eda080c30c831521be0c7c81085a3269a1d5421b938307b1217e30c861b21f520562ca86088f2b1e540a7881510be1f2c8e7861b272a10141f78471242e0f6242fc21d0c8e080c30d83150a56147c31d886907de120c42f852b0a3e1a8492d84d309ee1c8c3a683b70c1121a6295851f0812101442fccc90c11205e202840d1b6d205630d90ef199e201e20283ef0bb6120c9d5479587e2186c9d3450989ee0f720f7c6a109c5072e0f981da829f4e340e5814f0a1207bc30c801d03863c4c1e1801d0d9e139c1638f1a8d9f133441c88351032201c212881707a51b2690784d08ca7087c71042c78c7649ca0f7c1cb058e1b2416381cb271a053c28492ed201a18ec0e186c7078649cc85381ef1c46087c329847107de10340068d708ca718ec42f8839099a109440a881f10d21db432982010d4a08fc9b086ce8a130b1c0e5843d0a121b2630c909e8a134e340e582c7087a1114711814f0d8e07bc8068883211d07be2648f110a12003c9e28d70829f053c28582c703964e340f793650d92161c9b184271036474c366829f21211b2684f8019201e03349e1909f1966389402086c9084e15dc0098d7303ea076c0ee826705a60efc19b817b02cd1b268078e2500824f0c659909f0c8e107c40f876d002635cc0fa81db03ba08fc13382d304020efc109817b00ea4944061846483df4e340a78503058e072c8f983f108e2103436681ef2592423c0098d6e83df140c8f98471084a207c3b683f1081a12d428786c903de4d9c3ca900d17ab004c6ab4469802634fa0f7c647083e07f4029821f08d2080411f81db03de189c11c8bd48f2b0fc420685091c46004c67a450983864b720a7d38d03960b1c285843d213e140c1f891f308e2143c7d184451c461034205908f029e403436692c8829f070c02080cd029d1416214920d099d11060078d7a858f4e347f682c70396087c983861903864f2c712909111064dec80742c7a71a072c7f6821f260e0f040e1850b0a0a143c2849365196a38949699091201e161c18f82c7084e206c36691d3053d0b1e2c3843708820f7427284cf107220fc3ca87c710321fa41638428a60f10149c783ef0a064d527f6d3b91fda4e340e581c30c3218ec98390912166220c807937b1c4a111442f8839099a13ac789537b87824b4c7d2937b1e254f2e85993c98c764c1a9dccfed080a0fbc9aac47107b2496c21b93b89fdb4e340e581c30a06142c9c7863b260e42448598503271e4d9428583c103861b349aa900f019a49bc712844510be1f8c14d82a91e25072e0e586191fda4e629e1c255278307bc0ed4feda71a072c7f686c72786087400f8011002e4f041e181c3099218ec42f9273107213349e293c8a7874e340e58fed27854f266dd84eb1a594f1e0fa840d03b607741f7867305a61c0c31853c3887a111426486c700224f049e193c583ea10341f783f1007612542b38540a787004400d843d1a594f060e193c1278607d420681dd020200ea9e1c3c3038633f49698d5f1106368a9e0c3c323e60fc4238840d19fa4b4c6af93578b0e4d5a9ced20d0851) (q (ReplayFast.packedGroup 6 0x1d8417e855d050612c49a5889310fa1bb439386828e531c1430083b10ebe1b1c1db874b037606f4ab7832306320c7439487ef16032ce409a8ba28fdf55c436381c1036206f43b182fd0aba1bbc443888f11261fbc43b934b19da50a4abc81350ba2173c0c58a6d165a2cd416882750cf21b845805579838206ec54092cb04ea55de5d0867116d933b60e081bb19a204d454092cb094e2e843378b9899a307040de8a6d2596129c59b872d8cde2cb2394c325076e1c143a581bb037a55cc49c893b16761ca43968ced19a255d631f92e6aae704d42e18ba4aae306ec0de81bf158604d455754298ec60bf42ae94290ddd55be0e081bb036206f40df8b8d152e304c58e8ad518221d842e182fd0aba1bbc447889110ee4b2c607866f180e17442538860aadb02c4ab5c7710ffd4ece07582f12766065aa2dd45b172555a6067956783ea077401d862f060651eaab2c2850479558eab18f1b09d2429aab1c4e709d63c42ab0c40d26b1557e0da81b90366297c0178ae2aabb096c0ed555b82920602aacc2c70ebd555e08395558bbe06aaaa9c54d0b9a17eaaa8c03b0191534e32294d2aa9f01b40c1554d851e032aaa5c4f90c11552622b8432aa8f087410155458c7e098c108554385ba5352aa0c3f1096a47caa9fc363056554f61b58285046902160428204a47754242c4923aaa7710cc2598434aa7318d434c873d0e4554de98f856701fe0eb40965535843e11148e85533838a08e44c855318bca1d7a1edd25b09760f6a12fc60b09c5093e12f824f077d54be22c842ea94b12cc35081ef294a1382a96c4f324b554ae27484ceaa5318f421a51f5899e47d43855527a7ea175421954038c86098ca015525880a18b2a0ec1c5038206f41db83bd27f25072a91c50f23b9548630284ff07ad547e0e081bb091a026aa8ec2a50539546e30e8c96aa331bcc35f551782ea064c3d3879aaa2b06ec0df8041021631daa89c1e10c5d54463c692ceaa1f0d6439b550d86e60ea2a73c4b929cd542e18382ff03b9513e2e9944eaa131624268423b881a0fba11cc239076a08eaa83c03b006a158c2618608aa0b001414982870139540e143828b0c554b2e14184b10d09151e17e855d023a4b2c05845438a8e17f42a15501878e0f0ca7fc5630a7910ee21c843b10b153f62f281aea9f7162426754f98ad215841f8531b86ce4c6aa7bc04b091a10c2a7ad1f30cf618eca4254f391461eeaa78c641245953be31e849308610b6616c81dea9db143426654eb871e17940d654e98d4e3f72a73c2890122031aa72c5d70e3e1d7aa10c645071a0e0ca1054e38bc253861c4875e87b7174c30485630ac20f6a987c3dd08660f642b485d5261d537e7da80cd203953761f791f32983174ca6054db8bbe4fbaa6cc7270d5914162c28504a9af18fc10654d584d2077aa69c0510861534625c80c8a99f1614a5f54cd8baa176c27154b78092096c31f94b725f1532e2eb875ea6af142c9ab54c98b3e07baa63c21106ba0832a62c63f041d530e0fa81daa983158c99054bf8852483426854bd8c860974a0154bb865e083aa5ac1db296a0842a5cc4030c1152de0ed94b5841a0df418094aca9670844a56820ca9630e1c08385df035d52be31f825d0bca52bc1c08159035e08340ef81db05a652b2a57c63f04ba1794a548211070e01340d654238c8a508aa56c28d06ba0efaa55c1c10376096c04c54a984ba077aa53c5df035152962b094a38bb61822a50c59f0865527e1c085d902ba06aaa4ec03f016a4d14038949b86d205fa36ad2ed0daa48a2a4cc6db25d9525e3259486a92b033c29a869f09bd079e3e1934b058a079aa49c0d70aa2046aa48c37105da4982a47c5c3114647f43e7873902ee0c94112548d8b860174327817725d21ce2a45c0fd0259522617b86a70dd9521e13e8682a90b17741c486e10ebd4fd622b93f4a9070dac330874aa90315cc1888130a8ff0a5c065547d8ac615c4086547b8ae604b2a3cc74b28ef18ec939874ca8eb04c49588500a8e714ec8f954718f3a046a359c6b306ce185c31d874aa8df104c317546d84ba503aa35c46307b151a634486290d6e1992a33c38d28cb1a2433d546380ea01c414780c8a8c31a243334fd583e60b540ee43439fb6139c7ea434186420c9477d42bb86820eac1a142b985760ecc15c545f87ea0fa2a2ed4351749516e09b8b2291034784440545988b24ac291bc1c5246d515e4c1897f0c9625b2a2ac69d2409514e5948b97026a3012a28cadb16ba04e45a8544f89a616a2a26c0b5006d512e3218339041d51260bb9447a5e251163b887a0a68308fc9a0544385fa157437794418d0a21dc4475417885211c4a0b91f2a87f22643e382030c9e1c2aa1ec68525e602c2a1dc2c905354d260239348a873190ca01543783c218aaa1acc13026a2ceaa19c321243150c629984e2a85f162c19291eea85b010c039542b8b0e133aa14c76f10b147468e88426a5c716249715427809602823bcc04f0b4210ca042c779010950965c58b7f01de2af2a11c051041d50860288210a83f011422c8430a83b08dc03747318e62200aa0dc1c30c2d50660c1815ea40b071490254178a061342a0ac7e923a9504e3198616a823070c91647cd8f9a0812a07c639045e010c106540d820606aaa05c8a3109d502695092f325e1501e94e87caa80b) (ReplayFast.packedGroup 6 0x189c59f802501661e0c59c4c578376070453b81bd15c2181c02980590f622e12591c1bb038229dc42bc4b1095e2e3c3108b828faf1ca40dd81bd0e622b842db81c114ee50a40d88861109e17ec45591fd0f0a4a5c3eb8b8f0c46188459f8b8304fe0be463c47d78e5206ec0de873115c216dc0e08a77285215fc1db860705061f5c351874d28b62194324864b170a514442b8b89162e2dc417a92d518f2014c3d88b82962f0eec1db82bc90af06ec0de8ae1076e0ef406c951110ad1f5e0dd81c114ee06f457083b72a1e2e4c3a686b50d6e2e245b882f519051cc63eb81c1037a1ca409b8a63125a24ac2e5857f0c0a0eec0dd81b116462c7c338866f0cda1fbc5818b17013e50d4a2d827500f6129c62b8c5d0ec21d3c1638c5b0e063164ab786e70dd21cc2591c1bd0e5204dc496892b285215fc3028601077606ec1d881bf164655bc6408c23161a043c0758c850e9e3032591c1c1037a04dc53184b105061d942e59429036215749b581bd076e16d4591874b0e2250d60de892d12560edc2da85b116462c64995874ca6d7218459cc87b0d091f5e0e081bd0e5204dc531892d125650a41ca818d03120dec1bc8b03161a19c46408b1f2ade12c401185468e5306ec3948b8d0fae303c59c922b86f62e7e3388be4967306f43948b1d03762e344fb89f50fae303c3f7943506b2170c0df8ad5167230442ae82fd173e48aa967cc070ce62f92915c1c1152e06ec5c681b10ce219bc5f28c0704ea1744253880299a34dac37847ef876e51e23ebc1bf0e522b5459c8c11173e06f458e81c1152e06ec5c681b1076e0644a1a874b0e9a27d44fb87d683230a0c2ae82fd06b233440c8818f03160ea43c192c30fdd33461ac85c309620a0c2ae82fd100617ec0c681890f0a4bc40b6878096732e7c39489f513ee06fc56a8b3905e24b3a5cfc72913ea27dc0dd8b8d0afe06f41db8761185251dca1a4b398e524b646688b39037e2b540de8b1d03822a5c0dd8b8d0afe06c41db83bd075249843c192c31746228c601922b175600944378c0b173e1d34a1a86210b86219460784b10c9602cc5e4951180a608f2915c72925b2334459c922aa5b327d44fb81bb171a0de4967cc8117f133460de8729163a06ec5c683b706a20d645f58cd1286948ae0df8ad5037a2c740e08a9703620ea45d1862718052e8e96187830ab631e25cfc6a30d6a50d42e187369673070454b827f05062eac3118c0e8e5306ecab88729026a258c4b08b390aa215745cf8ba31847181430083bb07621b5c606d5590e052cee0dd896112c60dc46408b80967306ec394813512c207045408963069655c41dd81b1076e2cec5a4802504fe0be46118ba10eca12c459c8371170232045d18c0d259a02cc06b877f16f61dbc96c86f0981b06ec0de83b7077a014c02b823d28a12ce617c827f004a0ea459c87831819308e0e081bb150206c433786711732027c5b684a7265e0dcc611956c967706ec394813512c2258cab88b3b05e20bf45c08c811745334635b874c9903181430083b10db255649764b3b8e5204d40dd8b3b06e60dc45b68b8103ae19dc64083bb07620b82640c1bb12c2258c36f8616973b1f5c3a64b8790ee4b2a59dc729026a07040dd8a81167609d4141957696771ca409a8b87038206ec540834b2ae206c496783a90f1a1e0c63c8b951676189c5d14b3b8e5204d40dd8b3b16f655c40e08a8103622e1c1a592cf0f1a0ea43c18c79172a18945d0934b115a0edc640874d0d76320c5ce4b3b83621ca409a8b8706964b3c3c6957101ae2cec08f4c8381b2008c08f4c818e520d2c09a857f037606f4ab98ba510ca1cdc353864b0d462dec915945098f3009c257811f181b05b40594b8783761d943b18ba10c462e8a59dc729037604d4ab881c100462a0259cc02504fe544408f4729837a1ca459d81bd076e1d2c3a6893b12720b1a3ebc60107621c4497395588e5306ec0de8aed06ea07045369571069a1ca459c8b8705fa1d840de81c114da06ec57681b126961fe4419887d0fae33448fd8b370cde19c45968b050ba201f423d861d04952e1e13a8283160a19c459b472f838206fc01b47298e4a181430083bb07621ca43af87030c761a643914729837606f457695710afe06fc36c86d71622043c075874f190915fe30081bb037a0ec40df87050ebe1ca436886d90dae043c2bf872f064a55c46068135127224ec59a8b1101e22e1a606c1bb037e043c4b1896117022e7c0778b87a40e31e2397c1bb037e043c1db87050e962e346098c0d17f203c464087270de6320a2bfc7050c020ec43af86c7076e1d2c0dd81b1037e15fc2c4858319da50a4a2d87610e5e04dc5c394251716154458dc8591092146a397c761037606fc08781c1036206f45708a63161a2c6c07582f106f2154428d8c81109a211c39792970ff22004055811c99db06ec0de957c8e530edc382874b037606f43948ced2afb04ec09c870715e533b6382860107621d7c36381c1037a55bc6768b87026e298c25884a7163e55ee3378b1699db33b4a145579838206ec53b8283171d55be0dd81bd172204dc590545b837606f4a2d4b87838206ec53b84b1094e2e3c3378b86a85306ec0de81bf154a04dc55e4ced8b0615fc0d894288fdf4bc40b6811a863307040d881bd037e2c7459d8b3914da2abc59b8319063a)))) (q (q (ReplayFast.packedGroup 6 0x301402c81bf15aa0eec1db87a125aa0ade15b8bea95331d840b781c1152e06fc56a81bb171a27d44fb809f0afe191c0d881910af24b64950887d26962a4e1788c81015524b60b781c1152e06fc56a857f0cba19846078c0500b2170449687a102f22c5c06b8bea925b070454b84b1050615fc323880990ee1a0a0b7c09f0afe0e6c1aa816f06b22f24609865d181e20240e08a97096215fc32380b30f0621ec341480983822a5c0df802315a91f5e0de81c114da2c7404f857f04f60a0c57e865d0e511cc6398857f2a7206f43b5c92b125a1ba2398c57f2a72027c0dd81bd027204ec48e891f0dd11ca60dd81bd166e04d45d046e98c020ec43af86e78c664b9a2bcc09f0af23042359c09f037606f4a2e4581826a2c2a2bcc1bb037a2c02055c09f037606f45fc8b7f026e2c3204fc09f0e9e02aa21cc2a70ed61332055c0ab013e1a840dd81bd02c60f1c6518a930fad02ae1dd86050afe027ca9c8703037606f40b18ca30d6630f41db83bd076220245678c5718ee143c055843919221ca45f34439837606f40b1857f013e18d43598c3d240e3274a9c8ca1184a18140df83c90e6213ec60a8ad7183a2e6c6048c1b165e10e42ae834b111902ae1d883b7037606f40b183bb077a20245678c5718ee328c28786050afe027ca9c87030c6a1acc61e9207193a328461281c1037e10dc23186c9192213ec2bc85810e62007460e8a99173630245978ad70dd21b9c1ba834b25b64a04055922498af06ec0de81630d6630f42bf81c101d2315c642807098af0004a8a4c4d808a10ca567c6050c0214f40dd81bd02c615fc3598c3d0e52320a50ac6890c511ca6202946a8d6706ec0de81630d661ca404f8a150c0e014c23383c115261a8434e857f2a72328c3028acf17c713fc92d4acf8c0e31342334a15837606f40b18729193a15fc04f9539142a2f8c350869d19462b3ca908c4d880a2f9e30c8c96959f06ec0de8163159d2856650860507820f1c64884fb087e1cc450a4be3813e15fc31a941b0d651ca6359857f013e2f8c1e281c30e512f8e0dd81bd02c615fc22b8acf80323242549c57f0c6a1c8c0e187cd8c6a4dba398c4ed18bd1ca631a86890c2e1c3c33146b3813e1d3c0dd81bd02c6322c30d8ca2813f06ec0de8163013e32342bf933f26d630f204fc1bb037a058c04f8ca50f9a1ca40dd81bd02c607046478321171a1c3454b807b113a1acc62691cf180e124c2148c9c8e5306ec0de816318f22f9204fca930f9a06ec0de8163194a15fc30083bb03820edc1de83b10ebe1ca45f18731189a027c2499425193a1a7c62b473197c6309432387310da2323c1908ace97c731e44d24acf837606c40de81bf16ca2b3c58185cb00fa16dc5f1866f17cd1ca60dd81bd02c651dc3949425837606f40b1857f0e631cc4a094729877606ec1db83bd076206fc34f86dd0dbe2024647810f0b0a0c8463b8c9d284a1ca403d8c4ca8ef07040dd80030386322c04c8247189950d634f853109c547e614184b123f25112644c4932a511f3611f81bb037a058c65281fd0c020ef41d8875f0cee50d413681c3191e0c8410287cd0f921cc48e992e71942323c8ea8c88a86b19e4a1a81c10376000c04d5435837606f40b1860107621d7c1348c8b28ee19e4a1a94798cee185aa3bc6dd268e546aa1ac1c1037650d2a22c2830d052fa697481768e630eec1db83bd07620f141e3873097cf2f9c5f4855d253550d6002809aa5370a0c258929aa77f15749df536b802a317a941c637240f011422d8432990b118c641cc91003a317a549c1bb037a058c65283bb03820edc6448c5f191e0acc19082a5152531e61908c8e98bb21443cd4c5ba88a02ca5e3c027178d1ca602581c103761ca262cc5b50e0e164262bc585101130de3798628984709740ed4b9d8de618aa5c5c1c5240d15fe0de81bb02c615fc644801b18bd2ce617a888496470bf42ae92828faf186c64547319012161464e46b3847e07040dd8471013e1aca394c23f01311ace03f8c4c8aff1acc0de87290e6204ec0e081bb0272297c2bf8aef09621d9448f891d03620edc3eb92cb10f621842da85b115e62ba43a5874d0e224caa3f7c8a30e711f5e0de81bb123e06fc54d891d0aa215745758c2315e11ace0de87290e6204e409d81bb123e24741db87d7069a0d1c5798adf0d661d323ebc7310e5204ec09c81bb037a1724573867915ba0dcc0df8a9b123e24742e38aeb18462bc417e81c114be15fc57784b1050606c48fd457f8e521cc409c813b037606f42bf85c90fad15fe3948731027604e459c8b23037606f448f891d0fde2bcc1a685b50ec2070452f81bf153615fc30283bb0362218442c88ab101a1cdc3518b8b15c6009c1ff83c9173a2bc43118703007a1d3c61b4b9d8d4606ec0de86050d4a14045744b8b8d4606ec0de891f123a1fbc57983bb076e188457886a7057a2b7a59cc1bb037e06f454d855b0aba2b8c3108af096471cc40dd8729027604e40de81c114be129c3ebc66f15cd1cc639881bb0e5250a43eb956f0aba0bf40de8ae10b6e254c4aa857f0fde516c1ac8cd10d461a9c58b8b708faf2e740dd873112a625543948b2316721f5c2e38c2317152e760dd873112a625542bf83b70ec230a45ce8b92967306ec39887292852155c2ad8b891706315c310957903762e3c59181c114ee) (q (ReplayFast.packedGroup 6 0x2ac04f857f037606f409d8ad906321a245774319837606fc0de809f015604ec54d81c114be009413f82f90afe191c25892a110f621f43c187c30166005c0f540d5813e02ac0c4857f0c8e0354313839f038206f4a148a63163e0c64589439f8156027c2bf8647038206ec0de81bf0276297c54d8aef15c60c6614184b12542156c013887b0f061fdc059801907fd06260dd81bd2ade04ec57840d5837a03543118b2081ab02ac04f81bb037a04ec3118af08157027c0e081bd01562c74536818904fe0a0c57b872901aa02ac0c4809f037a2c740e08a6d05061ca41ef827f15ee09d4582839f03762bb40df8aaf0762157418c811d01d203ac4028b10863302ac0c487d70d6606f40e08a6d04f62bf42bf809f163a0a0c394865f165216fc255839b074e06ec576864703621e2c3c688a310b21ce42e883191659063e0c3818f257604721efc1bd038229b413f8af7037e2abc0138625164906260dd81bd0156062457681c114da01ec582807d0cf22cb20c8c55d05fa1ff20c4c191037a02ac49c893b0afe0edc0c4870507271ba43a44189837a02ac0df8aaf038229b40118188856f1a8c3784189832206240de80ab163a06ec5768375038229b42bf8605077606c4058878307260f7c2bc8703056e4c64a9c8b0b18520d1c1d443df837a07040558a6d031206ec57681bf155e0eec1d8854701d203ac1718b10872706f40e080ab14da0624058878303762bb40df8aaf072615e42a380eb01da2c443708b34872706440de80ab163a06ec5768375127224ec2bf81b1056e0e4c1d4834915fa195c18e4393837a02ac49c893b0afe1f3461442b7837e06f40558aaf127224ec1788c81162106460de81bb01562bb40e08a6d056e2cb40c8807b0cf22c120c8c0ab037a0adc59686b3032216ec59881bb013e16fca2985e7163a0d343b0818915da0dd40df8aaf038229b449c893b03624ecc5888c810af20bf43ff83a90ee21ebc05881970042009c0768b25166a0fac93842b7837a02ac35981910b762cc40dd809f0b7e514c2f38b1d069a1d840c48aed06ea06fc55781c114da24e449d81b100fa4ecc5888c810af20bf43ff8771105e02c40578021004e014c592926924e2107c1ef8476832306f40558b1d0d660d343b0818903762bb41ba81bf155e07045368939127606c415b8319165a01f42e893b3277e064218cc7050c020ec40de809f01561d7c3638939127619bc33a8319063b1b4430b42b7837a02ac58e834d0ec206ec5768375037e2abc49c893b0afe191c0d88739115a4d2c17882fd03230adc5884189837a02ac58e81c114da027c25884a70e5a1ca206ac6230af102ae04f857f0c8e06ec0559571026a064436a818907260c7459d85790aba11d4359957310ca229c3c687cf01aa047a3e7c09f015604d40dd81c1150255c40c886d503120e4c2bf8647063a11d4ab986b310ca22ac5d18b95115221dc0128b490c4a4a843944475813e02acab8813503221b540c48b3b0af215740dd81bd06e62db418d81c115020d2c2bf8647036219c439484b10f9e51443308b9700b21704496887b0f06209c43080af089a11d433c8b98925b07040dd92a115011f3e2588057044a1f3c43986828dab07040dd809f015604d4540857f037a1d943b08729174a196c32e8b9700ee01646104191838206ec04f80ab026a2a0413a828316da19c439441898376027c055813512c2258cab8818905e20bf415b8b80831302ac1a581b10ffe498443b81890322027c055813503760704540857f0c8e1a0c394866f0ce24cbc5cc4191836202ac1a5926103121ffc43b8771038206ec04f8135150215fc32381bd015e015c02c945128a6197ca228728831307040dd809f015604d4540834b0afe191c0de84ab0962514c394865b0cbe1acca288057291d02ae2bf89f713ea17d40df8ad50daa15e43b181c1152e06ec5c689f513ee027c2bf81b1076e02ac6078191182605be3e68748815706ec5c6922b0daa15e43b180ab031205bc0e08a970afe191c0d881bd125a4d2c56788ad1792015c62580770cb61acc2e1873a925b070454b8275173d1b56055818902de070454b81bf15aa15fc32381b125b21b5461391f9181e188c3108bab007a009461a46d593ea27dc2bf85f5aa721ba2055c1bf15aa27d44fb82f105fa02ac15bcc810af106260df8ad513ea27dc2bf8605076e1a8c15b8c130e92062417882fd01561b542bc41898afe0edc35182b718261d2431a81bf15aa27d44fb860503120364605921709fd06260e08a97125a2f2413d816f037e2b540d881890bea17bc2ae93030af21e8c96c83a8831315fc1db86a3056e304c3a4863503822a5c4968bc9037e2b544fa89f7013e18140dd81bd24ea300c0c485c10b7a514c60583d5242e13ea0c4c1c1152e06fc56a892d179249d4601805704f605bc0dd8b8d013e06c498188970f3e1e8c012878d1756046c31381890af21d8c1d442b795320adc2bc4a9983822a5c4968bc904f62a64607876102de06fc56a809f03624b6431186211756300c17c8ba307510ade35183bb076e0ada496c6a303822a5c1dd83b7125a1acc567827f05062eac60786230af20ade35382b6959f24b435981c1152e06ec5c6857f1532303c32f8c05095601645678771015e01ec03e92ce959f070454b857f125a1acc54c8c0f0cbe) (ReplayFast.packedGroup 6 0x974a634231846608c41df485d854e0ab473f46ad90ba1ab258fc587063e478a58ec587084d2c668f580f4962f0974a614b158816149c1f84b138b0e10a2588c04508fe115421846b38c363ad22cfc59f0d66529421a4b0d8cf247ca585c40d07e12c0e00f8b02960b0a9ca1d4b03803a39ea15ec22b05792c0628692e295ff0a9c57ec3230b12478a57dc56707d92bde348826c95eb17f42d54aed89ce13a47444ae3891610c456bd4dd08692b5611482510419079e17781e6959f06dc9df4a99836e4eca0c8c1b703212a4e0dc91f894c706dc59149638c6651a249dc56d28e91e4e0db879281570dc4055492d8946554a1edc3c107b522be1a3949088031004a5c4895a96a077a43cd30f0861008e011937290df156c93a47818ec61e02432c359115d215e0db8894855712cc155480988ae549a402c2f529251ff61ab948c8faf1d8443c444b8942112a1efc1c507bd00f62ae803c8f9f170ca8747cd8c6e55223d7c00328391dfe209952c8ed7033ca184731808a54ba396c63328c91ca6181948a8dd352dca6a46d58c66519a359c6412941196602494aa837706eca5746578b86219218ec645063918161c395568c030da4aa745f5809255122f4c04b2a3d179e1c795308b070e3ca7e457f8aca52622bcc4c528fd151e026944a89570c44a3d44778706539223ac57127d90f7e1e2920887270c3409643918972031a18ec05108650c6e1e1941a86331a2431542bd8c8652ea155c4b507b106fe27b925a831f0ebc1dc82de831b09540ef418985ba077a0b7c5590ddd045e142826c81ab09dc34240ab868e0bb43ff409f850e0e140eb826c807b0bf43774023837606f42bf8647013e02ac01181390276035401e85e70bd21724573811715e60d3439c88a910ee06f40e081bb14be19bca228aee822f06ec0de809f0156008c09d81390afe247448f87cd076e0e4a06ac1bb037a04e409d891d123e0edc382839319d900f60dd81bd013e00f40558023027206fc09d8a9b0aba070452f87630afe191c0d8811707220dcc56e816f01aa2bcc39c88ab10c212c43388aee81ab15fc01e8763013e02ac0118139027606ec0df81bd1536157408b839102de06343ea831b072a070452f86470362035442d8877031e2b94155818928a10aae02d8224831f035432381bb037a063a0b7c1bb037a247448f83b70b6a16cc2d88af315ca2ba432a87cd26561d2208bc1bb037a027c01e80ab004604e40df813b153615740e08a5f0ec615fc323811710fa05bca28834904f606342f885b50b662bcc572818f8cb61a0c577418d915a191c0dd81b1037a17ec39c80d515e505be0de81c10376297c0d8816f0bf612ac2588ae50cbe2bba0b7c1bb037a063208bc03d013e02ac0118139037606fc0de813b15360bf40e08a5f0ec615fc0d8816f28a2045c0c6c5b50b662bcc3308ae4822f027c0de81bb0156008c09d81b1007a1d8c09c81c114be06fc54d82fd02de51442ae857f0c8e045c57981898cba4a6c577416f869209ec9a54117807a027c0558023027206ec0df81bd02762a6c17e855d0382297c3b1857f0c8e06c41a68739269622ac141827b10c22bbca2884ab0cbe2b9206ac1bd038206ec52f84ab09622b9432d8aee804702ac04f857f0376008ca9c80d5026e254c4aa86e881ab06f42bf80232a721daa011c0ab013e035409b9429004615fc04f80ab01aa04dc0de81c114c6045c58f84b1050600f4a1482fd0aba191c0b78187023a20243c74023837a07040118a6282df07040de8a6309620a0c058878310f64a8208bc1c1037a02ac04f80d5026e298c2e5803d28520bf42ae87630afe06c40b7811715ea06242fd88610f0a22ac0c78afb04f6063458a865b15fe200c1bd86711605063e0b781bd0c8e0eec1db865d28b6218c15e418d838206f4531827b00b602cc013862516250626055809f01aa04dc0de81c10312298a08bc57f013e02ac09b816f038206f453185cb007a50a417e855d0ec606c408b8189894e55ea0b7c1bd0b6a16cca2d865b1629045e012827f031e17ec3c280b081ab06ec0e08a7701aa55e413a867116c9035605581bb037a2b842db81c114ee00f404f94290aba1d8c2bf864703620354344929b171d035604f80ab0afe06ec2f4864701aa1a0c3448b8e81ab06ec2c181bd15c216dc4aa89530c8e0edc43988a310ca05bca2d403d8156027c2bf8647038206ec0df803d026e04e453b8953157a25545c880d50c4e188c5c18b8f2af24a8443d8a9317450356055809f007a04dc0dd813912aa254c2bf8b3f0bea027c055803d027206fc0dd8137157a070453b802504fe2e444aa89530afe191c30283bb037a1c0c42b80d50166015c02c9451170a196418e40d58376070453b860510ae06fc55e802504fe1dfc3c1878d101a21ec437868317122e3c3108b830ab64aaa01ec0ab013e15fc32381c1037a062439880d5063250a45318117007a12c42578b1f0c422c4a01ec1c1037a298c57a802504fe00f40584117838206f45318af5004a09fc17c81bb15c20eec32381b1076e061c0c68689163e1d9495091f910f621f496187c3022e07ac15582bd857a2c1a1cfc53b07e100f60e081bd14c62bd4012827f03762b842e58605036206fc3bf87830f0a203443d8683163e188401e8b13183e156c1ff85fb079216c42808b188633))) (q (ReplayFast.packedGroup 6 0x4c2a80dc001112a55fca5441bd803e06f27d9c49926a653d431283ee837b0074a8781bc961b1f1c1098c8e8da71b4c314442f8bfe12ec2d5842e8c0f0074771453b9f66033480d41c18a1e2e7c40341bdab1a14ec0048007003a566c21e81bd1e1e3c2c1e984e71e1a070478f858527fa1b2415f8503161a077a0e0c14f2ad106f600e958d0c8e00041e48f0b112a097431f83bd0c0e0edc0de81c1041a1194038823cab3b41ec34b9078ab37007478a489584ba18fc44a55999f62033480c55978d2e564aacac323053d563e245958eab271bcc36053fd8b0a0c849fe55918012001c33a92e6ab1b0074ac6950f883e543aac7cbeb23e5563600e853b2b1a3c54641935900261034692558d803a14ec78a8f0f087a0b2430d8f1d0012001c93383c91e3e16149fe83211e1a18fc973956307a54ff614f91dd0fce140c8e793fd23e555a631d92670c2e1a64866486d8c86084229dc53b2ad221b483a558b847610340fa81db0ce618b229dc53b003a55a4ac35589802634caac3d475202514ee099801d2ad2004c30d8d33161614ec7be55858b16109aac1c4fd0d81559e2069566ab0312ac3175569803a0f249aa8b0b081a14c4ab48f1d0c363c2aabfc3b107760b8aabec499047555be190902aa9b30aa4a6c550f800231945718f14a9eb126413494f529a90416082950e821f043c0c4956f28e6178c9f74ae38c7a2b8aabdcf99059240a2abbc7252aed55e618f83232119485e3209216aaef0a84361453b8a7614c406955739dd6033c7b35571855242caab7d473021e025c0c4533d8a764d1a8fcc31f0b0e220c28191f308e24b249f291ee88eb0c7c8fc410f85ba14ec087839e83bb007c78a41058932098c9a381052679043e0ee8475021d55b600e8f0caa3f003c6b952ad8dde4ab41fe550faa3e543aaacc01b1e5511862308608aaaf087410055558a624d1aaa9c4ed1e79553e1d9812c908b1e944225549892e47caaa2c5a525054b6696c829eaa630ebc11b531784264c5a9afc587107e207c9af552f8c1254b629b849523e52db62d28432849b093412c8b6caa4f006c80743eb87d62c2aa90c7d90f41547e2fa82630932055499e551b84da19eaa8ac38504d92b5e0c3923c8bd317a456b5511864644e2a87c001093217d49a3826301420e04aaa4c798002124c63c549fa93e4cf2a7ec40b29ef14941f84ad7a9ee123456b51cd8b0e4732a72c4eb099d537600d8ee8a977006c7ac54b9a97203440678f88a973404c0668fa8a96f10dc9a254b59f46033480654af9f4e033480854ab9dd2033c7ad54a59dc6033c79554a19fa61d3c7e854998c3a3ecaa49d29f07ce10a2411c3ff101a208a9d8c23f276133b6676829ea923143494f548f863e323c3f291d4a91b42e40689010a9170c84102547f807a51ee962811c9ee33dc40688f00a8ef3b840678f16a8eb034478b54699ef2034478154678ede00f2776cf01019a3bb2a32c01f1e19483e2c3920f2857139ca15545d803e0064713545b862a17d29efc01927bd514e0fa9352a8970aa414e5445863e50ee10f8202a863006c6fb54298bc606aaa12c01b1e9950769f68e22a837005c00d8df8a7db005c00a8f10a2ef0ab48bb53df803a37c29dfce1f003242029dbc18106be4ece1b4820ea74700d498e803aa65f13a4997537789d2139c7c04831906222aa9b9d297115938061528e00a6e313aca76536b83d21f0c43e5341854e0a947a0532f89ce3d0298cc25d03114c3e806801b1df94b660a087990fcd308661090a2a5ab15a42b6944ca59f007c84a52bb857e535260dc001183610d2955c61d1e154a6e00e801f1e2d49d600d8f469d973b2c7af5269803e329a930c01f274548ee00f801d1e3548ae30e9074a413169421a520785fe0aca8fcd341040944b699682cb215141468969051063e456a765c01b214d3ad630e8fb69d130b2414f4c7998f210d2676d3b70fc13296191923a99470c7c8ea87e52a8d328605a8034993b02d40374c979dce033477d4c91843a323e18f820298ef07d463b4c8d863e322e0fa8c8583ba4f7c0ed4c839dc2033477a4c8185aa077a63cc5f504c6527c0504c7785ba077244fc7e9113d317e008801f1b65315e00d8f649897006c7b84c3d803600446984c35801e3b82614c00f1e29309e05a944d07270e4c01c4c25982600d2610c01b1eb5306e00080b51836176404d4c1f85120efa60dc0011835307627384e91ed5306e05a91cb01360e2e1c581aa982b006c7404c13825204b42b880389823158427e4c0f82fe01ba605c5d50b5930260078d1087d708ec0fa81db03ba15fc1f54c058a660fc2601c50316152fe6148829700e52fae21a85d30b552f9e037937100e92eae0b5813e83b307cc0ec4ba586b60ad25d1c58724212e86393870a973f476c2664b998c3a3b5a5cbc1f50186106401c4b9588aa18225c8c1df26ee076a5bdc1f503b92c1ea4d80728b032c1c2c08adf02722dea2c0c13b0b012c1e5838beb026e2dc25c7c35f02fd2e3621a953b29452db65b683be9703180c2804b6d85aa07c40ee4b378bb206a2568cb3716f203ac5684b659d223a3c18f8e8c96770c0c0964b3781e203bc55d4b3580e20da40394b2f871606ba42ec2890191194642e8e89054a3b2a1f5c3eb0ca12cb628f8b2588160fc2591c17b077d0af602182bc9643) (q (ReplayFast.packedGroup 6 0xa7c18f8f4295fb139ca1584cd1806374241ad0bd23ba422a1f9cf3105923d0c18f829f0fce47841f94725998638bc384c04515c5187e2738f1d0a1e0b340e084cd062a20dc92180f7030e186c2fa8ea88abf10ec273814101d20b9400f855f216a070418f861b21ad157e00f84c901d2150c09983c9216a143c16681c1099a2ffc18a8837248603dc09d813518022c3c27d85fd0ad216a45fd9423079a49245fe443b828200747c2861b1e5d0f46164907a8637071496b41418e9e05020c5c2a7163d050618d8fd508760f0c0a081c323f2007c00c800b0316187c1e8418b88760f0c0a08fd503860c6c0058019003e47e40c583d1a11a010c718418b863610ec009801d0d8e062c9ac840d1a6d050621d831b003e0074009855f0282187c1e8861f253e140c5858d3a87a320e440c858707a1187e2c387088abf0c6c21d801f0b0e1b1ca1588391032062c1e8c013085211c411d8d7e831750ac41f87e906463a240c54141803a3e1c2c383230abe0f4458e881b0f2e474c41d81412ba20a7a2afd1af25c60b2483c443b8636161c363801f21fa073485b832303161c94859418b8b0e0c8c273942b241e47d48d78afd247a20d41e687610d4e4b8c0d9818b01d6157c30f843aa1fb161c00e91011ede1c2638484e521f94406859942b107e1fa4883829f06464402883c2c920e143f619195929eef004c6ba4f73848e4e9a75ecccf2a5d31960e1926686371d3c18d4c41aaba096c13294b28f5f1ebc6204af5803a31922f4c0030bd10f7e00c8e2486370f7c18d801d1eed2b5e0e29574863704cc26483c50c7a0c6c97380032b1e577218dc63d2bba122c11d831b15ae139c57a4ad7891604cc31e8ad707e620fc75e831f002636821f9c48b099e13342bb850307e654a275ec7e9053e0b240098d9295eb004c6f14ad78992014490094d317d615dc21b83ed099e0fd49b4883487bf0c8c2c483df15ae1c9657a870986461624a7d8afd10720a8444c95190e4a1c2257ac4e52b252b5e57a8ebd15ae13a42738f7295af0c8ca7d8ad7107220fc3e387e9053e0afca6a81df29524dec7614ebd9d7a139c88382c925c6140c58580131b9d3af619194fb15ae20fc3f4829f05923af424c823b1b13004c6c44af5a342139c57e82a91ec90f7e1918589026613241e490fd078a18f4973869707be0aec4fa8af52b2543f631e90fd09164f3418dc31b0dba47ca9e6c48b04761324099863d2bee569427393cd05924f4a9e6c48b279a4b8aad2c32329f62b5c41f87e9053e0b240098d12a1fb43f460e832329f62b5c41f87e9053e0afca6a8eaf2b4a3b5287ec32321fa0b2414f87e723c23074a7d55f7809612345f593fca1fb41c4ad290fc95af0c8c2c48ad6ab271a5cac995d705421c94afac29d113f227c38555f383864b061e292c0abe3070c00551af8b120c8ca7d883f0fd20a7c078923ca203440485b8b05235d57be02585e8aa331a5ca8c52338e7a48caaf6c619227d30ce34c8c32ab9f1864845522f8a16422a7eac01d1faa18ecae78619003e3f540048007245d52b632c825b25f25574106833503e652b25b6c64116d948263209208ab9357246e355eb8c36468aaf4c7f30655567e7e180cd20553f5600e8fd5003e3c7a7ead269003a007cacf8fd51e26187431f956d064257a27eac01d003e567c7ea83211e261874af4c01d003e3c2c642cc8503ea4ffa7eacfd52adb007cab64fd5ab3e007c00e8f130c3a186478e80011e162c84a5493c31faa0b6c93255e7a01e03347d255e58ac21b8a132c2db04ca077aaf1c6191e85578677f80cd1dd5577e00e8f1eabbb00747b7514d8c32453263cc64518f1576e0d2809aaa4354840bc55d98d9a406c14f55d78d2e1bcc35e55d58c364592ae9c6972aef474c44d9577053957460789508aaef55dc38555cfab3e007c7895523859a548aae6c63d25cd572e2c39140ab9307d4aae51a58b12469257acaf509f9571e30d861d1ed9571679395c38c323cc2ae0c6191f71567e264959eab7f1cf433155bd8c36401aaddc639045a0cb410755b785260322acfc1dd24d1561e344862ca037227c3864c338e7a567a0eec01d03b91b4e22d866883bb007cadb801f2b7603a461981dd0da6406c83a4c33803e56f430d81dd20ea421cac3831f18663212adec1dd0da63df2addc1dd003e51da0eec01d03b956e618082e083bb007c0ee95b78da639aaa32c0131af939ae30d8f1c83bb00740ee4b9f8a1e139c5cf8e6aa40b1a6490241dd83ba5192acfc6c32b3e1afa0eec01d03ba007c0008c651129077600e81dcaacf0b3428792b683bb077400f80e90026559aadac6992451077600e81dcab67478423a55b19f3a0334803550f9f56033480a41dd83ba007ca8741dd83ba519600f8f0a83bb56c4a3291f903b956c600f8c82ab5f1cf436155ada94e06a424491f2a6bb045407a51dd8b0e0c7c964935d23b91b4e00e86d2ab57061c0a044758fce1f2c23a514986464522369d5ad000e002430b801f2b564ffc2068b0b0d121b4a1e9c43f07a5559e78595671a4956b600f81bd0c663c62ad5c1bd1e3156a62c2832123dd569e423851cab4b139c57f55a38eda4d7a884c587221156861548afcab3f15ac27e558d864a47c2abfc2dd01a555ee166957aaad30b24166910ca9eb3df40688f06a7fb12348f9530b843a) (ReplayFast.packedGroup 6 0x5f4aaf425984b2337463884ed19d1096612c8c6909d6338212cc4e709d231d2032d4fd060607140da81b300ca1efc1d59593123e310c00580fb095609641b3933b05c5310e0da81b315d22b94aaf83cb0372297c1da8051008601246568cdb1886031c1b18367088a13143358cdeab271efc1b4836506be0db4361860b041e5576026804302f950b60e391048f7f0194a7e955d0f7e060c656c1b50366557c5748ae515be0f2c6348cad054a334a3dfc7bf038a06d40d98043285a247c005542d86060194a1692792b2550b611480c12859564e021955d0f7e0c0c99f95930c16184434b82112be20e141705593838a06e40d986c3264605fc0058547292222eaaaec30305651efe18180fb09560acc12cc0010d82182c34d869701a60b94171825906660842032d4fd0d460c0c2fb83a5074206d40d980212aba03ec09684ab0c060194016958f15b22bc4378888f0f7e07a40e6959305661b0434b82e4ab270eac16f558f80d2060c0be8b1708dd0196a7e80652aba03ec2558009000207140da81b90366297c01c86012b1e0d94445817f02960822ac7c6c10c16222c106557586ca0acaaaec1c5036a06e40d9955d0086002c48f80691175557618d952f2aa712fc233552f838a06d40dc81b31176297ca78800a80cb0c0c0e281b903660fd401780330976557c45d8c1301f6002c18d806508cd53f618181c50782496c1ee83f5005e00ccaaf8c1301f6002c03294f1809a05f2a56c369077e0a34a5654b3828e48861af9220a95b0a3c01a4ca989ca1eda633cc67003632a2918c1b7036648c455d53d586ca060a93bc2ff24ed0b6627595a084cf099c16c478785361e1c079410580920414005523f881e18b2887c5d70c1109867528ed90b163b7a128c26104a1442688485870b124642884d1950b16462a882d1032032404c2c29010a20748fc2c58589217138e69b2850d2169111e88290ed088e38e2811d023221e40942c59102a04744242c4858520454426884902aa76710ac2d6521da43a03da885c04d2766057a879d10b21de43cc2758f24a217442c9ea8f2aa21713b4274910a8a83150c2a0856307dd52461478067047950a604c9429013951b63658faea857178c04781a8a7db0a5c06353d3826204229e6c689278b199c331836b0e914dee34d84f709bd4da62b08b8ca6b315842e98608a5f30c8cabb5205a40a1af2883d10724b54b5e25e8628a53f12d425b8628a47b287ca99864b143504960918125247718bc90bc629052a496237fc6ff0ae604340859209870e0b82902c367056547d635f86e306ca481a8eec2bb067a0e040b051cd86b60aca8d7c6b90c5d441e1ee94c109c144062eb84e2a1fb0c1c185862e9dab26f44e083e113893b2e110898e9d7b070c8358e8980363c826cec45907b133b64d989850c9626da661c4e72aa532961908d688f5f187400e801f0032044c7ea8f13194a0f142458ae30f5e002a652c045009e383a54cc37915313206a7e8ebc885f12d42174a938eca2a4a2f4c0490bd131060e192e6983b0f1490b4c01878a53c25ffd23b1d95167e320859e87b70f6c1ee48658ec221920a0c04902812ff600c93ec97f7070c9774b218c7e2c825cfc4a501a92b560218ad4901318dc4044b6d809e2db258ec04f24112c5e02695ba962318f45884afb8ae22bea57ec61b21691ba61e191c88cb3091c90c431b878a0c6a128c251077d0f4632c86e88283096c32c8c811881044e0a0850d07a2006400f801315fa2c7457e8112961f186485e4afd961e004c00f801907a205042868fd515fa18646be4b0f8026007c00c83d1028214345878b17163b2c746ba88831ad92c766ba8cf5292220e440c91cd28da35e258bcb0f0227007c00c83d1028214340fa81db16f608fc15f8c23022652449d39084822720dc41f92430fd203dc07a829f02260c7c01a8e1f016a061c7554b0f9faa050428683d10032007c57e95f3078a070ca788013003e05042868b0f030e32946bf4b0f8026007c6884afdabe60f140e18b7b00160afc02880451c3e379418f818719d920d630c8d908e4b186483d455f863e0a743f187c7191d0f460a081c18c3a49820a0c0e91faa13240a083d10386006400f80130abe0f0c00593c51afa1c9467a804515fa0702392c04319e9157e009801d003e0f440a090b50a1e0b3497190b70abe1a6441a87251a5d20d658b8d728abf157c85988352105157e28782cd25c6157c0c380f7248620dc60e84cc95fb143c16692e30786070c57e91f9058e374a57ec50f059a4b8c1638da083830b342878afd09ce4cb40e0831f1a512bf66ce91f91b9d1c9607481f503b62dec1c282e32a161bf436084e50382007c392461f878a070c30f483589ce0c7c0e04725863e420a30fc64124e517a632194ac8abf157c2738b9f038242dc18a864325f23aba2afd5c91da90f460a080e905ca0f4400f801d0c3e2bf4392850f059a4b8c30d855f20e64774835455f878604cc0748f330d32190430b85e92b5a157c7544725803a3cc400f82c9106a007c00c872495fb0f0c00e801f240a3c7428782cd25c63c7a30fc0e905ca13242a190b50a1e0b344ef89dd25c60b1c7b7455f830e254221dc4710e590fce3f4959487a3050421d84e70abe007c00e80130c3e0f440e0831f0c363c821e8c4e707e62bf441f87e907a2))))) (q (q (q (ReplayFast.packedGroup 6 0x13f226ed31507e206cc1eb824909b209645cd895d168a57c407d957f09ba071c5bb44dd99724d9466044d983864c5418183c7044e57c426c947884931b1425580fb2be21844361422789ba136c34f920a844706e40d9806503fa088c9108a768447526c03281b3037207f453881ff14e6027c537817f06ca088c53a4209836e06e40d98a4f04120da40338180841306e40d981b7149e01940fe85f9074a0e840d88021156e082455e81ff1572027c1c2828904da2ad40e68227077e0db41b28ac91576071c0f287bd10ea525c6704227836606dc55b806505fe2aec111c1c7190e0c7c655420980ca07f4910420780ce4ca20a0c065036e06cc0a081ff157105060328207037206cc0db8a4f0512539c029806902822afa103c1b9036606dc52784b903fa0ed41b4835f06da0d940638ab7157a2b2455d806903fe2afc55c864f013e19cc55a866b2461050603281fd0bf20e941ce81b7036206cc04f838504da19cc55a83bf2a162b1455d864d290e071c43e87d5044d01960328c672aba0502032cc67028201240268065036e06d40d994eb1535050610381b5036e01940a088e5256a319a103c209040e319c08187bf0b0508260da81b7037201940a08a4d11ca088c103838718ce07142fc83a5072e17b41168209020650ac0d381ab155601e404685d915422abc900931304922aa43ed8421102211e2116c0b518d9082610381b5036e01940a088e518ce071463681b5036e23943c84141840e319c1168a9d0412040c0a04209870e069c05a808d27e208220a0ca9d045a081c0328c6703622b1c9f88140958f081c54e8605045a0e1c0328c67038a06dc05a8069035a31b42ec85e3078a0f0c482890f1226242421083e719c52a76116820700ca319c0d881470286050403394c482830e1c1048289011a071498e800b007618341808140845b081c0328c67036e06e4459822d153a050c3c84a9d80ca06dc0dc8c67038a081c4598387045a002c08181ab0bc6098c04e4631870e05242ec92d1035508b66338065040e0e1c11681b7037222cc0e292d1034e051ca62422d840e0e1c03281b1044b00d418094ac84470194103838718ce088c99f86390422083c116828503620efc180830503060a140db81b503722934046931d0449088e6338639040e088c1178631028e4eda318c207070e319c03281c5036e06d447286310016040c3e8c5e5035518c60da81b7040e319c03288e502aa4ad2112cc750c61088e63386390c8e081c1c38065038a0e941d0839d036e06d40d88021041a08943e8808d158e239454f8c6d162e49dc1df8aa30602088c54e4c6d870e4b440d34ac7a4f20c14431c30106311f463238065074a0e841ce81b7036a06c40dc8021149a294c1af927924ee0c0452b822314a108960db81b503720a245268147171d081e0328c67036e06e40d98a4f19be442c31c8c6d044a191c0db8065036a06cc54d835f18ce06c493c9277060a0c0455d8ab50fa22adc10381b703662b1c55d86470bee17cc1d088630c8e06dc0da81b3153617e42fb83a5074219740c08ac528721a0c3a488750d464f3a3e8c3a507420e740108223838e088c95787d0844b191c0db8065036a06cc54d835f0372293c1d283a1073a06c401080530182019c93c9277156e0c0455d8225156a1f440e392af8f7a07aa885c1b700ca06d40d98a9b19be0d7c633910b26460ce40bf510b80ca337c0d981b715924abc0da8a9b11d2319c0e2910aa55f06dc0da81b315360d7c0dc8a4f03620304034806724f249dc55f8ab706022aec3278ab52463071c65e510b82964fc2674c4bf00d211aa66fcc670c7e01940d981b719be06d454d8c670372293c66d820e99bf01946338639267e083c0d981b7036a337c54d4863959248c443193cf114d33863388ac499bf0da40c142098422082431c8cdb86d25242032c06518cd32b60ed82de98db0a3c56fc28904190506108820f05120da41df4065860601941c3872901fa17f40d7863f05be050417147bf82aa17d2032d315060607140da81b300ca15b409680fb0f7e00bc56f891f15d6557c005804307e231b263ac4c527d931b60d981b5036231b41f08ae709724a22636cc6d002a311a56fc1c515be010c0608067001649e4306820e95bf07140be8183009a0d7c005860d22151efe0e281b5037206cc45d8a5f2aba002a12dc3cb09963372032c1b5037206cc0328a7d15d225743df94f10606071400580fb025a180c0be818302960eac1da836904120b7c12d80c68f7f06cc03281b914fa00bc016895d038a010c63a800a80cb01940e287bf008632b412c83c70016071498a87bf00860194656825918860c0c0da81b9036603ec56f802d1116297c5c7817f06d2082256fc12d0c0612ac12c81b50366304c15c8cdb19be2b7c5784cdf8bfa010c5c7817f00ce508c10782bd0c1616b426d4adf836a06ccaaf8adf15ca1aa41e58ce099b706d40d9958f00d62bc456c8adf15b61aa40e38cbe995b0c0c1e0925b005e00cc60980fb00151efe0328303038a1efc0268c4304b2496c01780332a5e03ec6094c43878e4aba3dfc065036a06e40d987bf04b20f1c0be8a5f005a00bc621879118eb03ecac04c43837206cc0da817d14be00b41818c4301f604b430180c70512076c0c74c43878e4c5426e831b0bae49723dfd25b07ea) (q (ReplayFast.packedGroup 6 0x17fc0d6814504491e1e0a0866b04aa052c02f838700ca06dc0d8878703020efc3eac145029a054414487bf850e00d2335c2550296017c0a0806507720ecc18093a30cd61e1e0a381808cd700d42c7c08d010e06dc112c14d02a30544112800a89b3295452981ff14b109560a5805f02820e1c03281fd03620da4a56822d877208d20a5c141070e06c418180fd05be052c1b483bf03da0a14656414b82820e1c18180fd0296163c02f82df028a06c411681b904aa2304af8425582820e1c18180fd05be06c426c836d077e07b412a8cac89b3019402f81410296163c26c81450cd60e1c18180fd04b6002a335c3c50c1a0f043328669097a119a2c7c05f02f913661248cbd04363122169c08d195908b601680fd06060e1c1168223195908b607e8303070e0ed46568729011a180c063405f82820e1c0d8805f060603f412d822d016a030459181a684b7070c16f422d8282017c0a580fd06060e1c03281b1037208b40d581af028e05ec8e488cd077e304c1468287118207fc462422d8282017c104c0fd0bfa2cea0a5c0fd070e050c39485fd0355017e0a08387036e06e402f80b5007e22cc01a88b10016040c0a181ab0bc6222c8e5405f82820e1c03281fd036e06c40a5806700be030403494b304b60efc0bd836d034e06b408185d90bc6053497e82d3045a57c4477951504110b4e0db860d120a244c478891b121219a4327842119cd096e03281fd0282052c06094b300be019ca588387036e0bfc180825b0286053426c800b25de0f0c48788f111da23e40a881c704da32c465c82d505a614349b28fae89b3471c112425b81820e1c03281fd036e069c08182d32a2a05340a8822d044b23bc104c1ff11e5054647881ff11e9053647e88ff0015052e0a0838700ca07f40db81b10372089401a8a53013e29540ff8a59028e53aa0a0c1b702a206cc0dc8a4f04b601a455f8067156e02d4104817b11d2239c03281b1029a052c5618abd03fe050455c8ac125fa088c21082ff18de335c55d82a5196d096e0d981b702a223a4473820900ca07f412d858f156e09240c1835f06da0d9455e8ac9157607fc55c866b156a071c65e8c63029a13646558cc5055254e465f466b813e4aa4445458f86d208d212dc1b9036606dc0a88a4f00ca0a3c1448ab7157207fc55e8209036606dc0a888e911ce052a113c28d0469088e1c28c1e82a3088c9b68151005e088c104858f044e4c5418181b30ada04b40c180fb076a0da43df8b5b16c22d4c02380c718ea0e4425f8b5f0cd62d5c1f68b550c920f8467242278f0e163c0a8802f044608243db9315060606cc0c183ab06d20d7c4a3894916b62d845ac8b51029a089c5ae825b04b2132c38384bf08de30cc67547d3851e08d212dc1b316b62d4c5aa8b5d04b62d623c3c3032ae9163e181957502a200bc0168223262a0c0c1048065036600843e9835f0f0e2dcc5bc8b7103fe2d8ca738b7507da163a3e9c22303051e1e12481b306be1e1c4b4896b16962e4c0a681c718c632f465582a9064232fca9c8cc48f0f0d7c0d98787167e071c6318015187d1e1e1d58249026617cc1d283a1073a0e5c0ff84d90e72228445387f30f7a0ca43c381c718c633140f282a9039a32fc17086990db21afa3c3c1b316822cf45a394e707da2d0c2c7c3e1188e086c65844d983660c843838cab038e250c4a2814d1691054611193150606082403281b90366008453f84d914e6060c1da836906be0db41b28a77150605442b6812d036606e453a8a71070a22ec45c81fd0be60e941d0839d029a4aa4540809f04da1c1c53781cd038e09240f294f30e7105460d981b914ea2a0c45d88b9026617cc1ce8a7d0d56053454087070b1e20c439b414d82a20534005458f8be617b438384cb0b1d13661118065037206cc0c1836906be29c40ff8a7684470824181931504461f6c03281b90366136445c88bb25a6052c6098a77111607fc53944d984120c0c98a82230fb605ec03281b1036602d4016802f018201a493c83bf070a13644aa81ff129913660d980650faa13640208303057e1e1c3e9856d025a03ec96984dd03fe252a3c3c1b309ca0f2c1eb8c511022252c96987869023091c0ed8cc68f0f06dc0d98c7b18d2334c07387868fb701040dc81b314e2251c4a48b5b005e01a496992ef00162d4c5aa814d27a22d745ac83d704b5088e1048041262a0c0c0dc81b300da019c53d88b9117629fc969812d0ae215b453c83d7188629f41e58c7b19ba14341f88cd88413088c10481b7037206cc0be80b5149e02643ed830301f6222c60947db837206cc45c88bb00151f565c181ff16cd1f4e5c481ff16d513665b481ff1709092610e821f187d088e104803f02f908261048223005e00b4a4d806502fa014c02f80c100d2092426c83ab02fd1efe4a38949001513764a989550015136611f830324f217e41d281b103660efc1b6836509b207fc5c28b83167e2e4c3df8b7089b30c0c0d989471292002c07d8cac8493088c0be80690182017c104802f29360c0c03281fd036605fc1d5836d06ca13744a38949169a002c13680fb27a22d641eb824909b2096226ec17f0412088c016817d00d2030402f8053005e17e41d281b307560db426e8b6916ce2cf45b18b6f0f7f071c1e687d289bb0c0c03281fd04da070c26e856d025a03ec00583d9078e) (ReplayFast.packedGroup 6 0x1a7c5c543bb8d42488a1dbc48b27750ec62c28426872f23240e788c2849309241cb83b11862006c61643b187760edc1de83b10022003c93245ed8a624e3a2c7c6890cc91366350922884930924635801b195d135602594ee88f74f9492743a584ba535a1d0c63524050e760e2863f24050e5e20b872e85cf115c1ec42e38a624d6a169c43723a10806a03820084ab07ec3164249803e2bd2116c4d50c2d08268f091cf282d079618692fa836315bc976415b8ad6137a0acc5670ada137a0aac2930195052e19281458642402a09ec387021a06a2079c10d035502ee371875e812b1c542f3409387b213f2045c08b20a646948ce408b810646a42c590548107161c2c2905a80cb0f149524061884216cc42788530b21017e030830300ca0e1c07e82df00c2019407e838701060c0c02f802d05a5017e030806501fa0c0c609805f00c2019407e8303037206d41c3825b0106022c049800b27a229a40eb809d0bc606ac9468157262a29b453584cb18e2006c65c4093839a018403280fd070e020c03c830300be17e41d283970bda06d40dc8093012a011c0438a61195a299c3028a6b006629941f0847b04961f74419408b916e00b404681da80cb020c030805f036a06e40d98a5f123e247401680650112002c9a980fb070a0c0c16f4065836a017c0d980610372297c0168ad9010602d448e955f123e01942fc85f7074a0e842f6802115ba04f441680bb0d8e05140ed80f315ce022c00580fb05c9051648e891f00f20c0c0fe83fd10261f0c0f481cd08f62b9c045800b01f60b9c1d5837d0fa62b840ff8ada82830f8423d40bb827a229c0d981b500be008403080832abe06e452f80b5017a00b456c80bb15de247448f83030bf217dc2f983a1073a0514573808b001603ec9e88ae902820ffc1e483cb15ca12ac578846f0c8e196c57986a50e75050607d87f7112205020a2c13d105a017c0da81b300c2020caaf80790bf217b4079847a827b06cc0da805f00420184041955f0372297c0168ad90bf217dc4068145027a2b9a0a2c7bd036a06cc48e891f0372297c1d283a10116002c07d81e9028a073436382e4828b1dbc0da81b30bee0e840a0c6ef09562bc209ec3fd01e70c0c1f08aeb02024bea05dc1b503662b741d283a1027a07440f4408380c2017c03281b5037206cc01080830282297caaf802d18ea2b6457780bb15ce0e44a73828f15ba2b6c079813d8f7a21d48e240f3874a0e840f481eb048e086c61c40bb836606d42fc85f7074a0e848e28389060621ec43e87f70f860ff40f483e1039a2bac08086e105cd020e030808301760e1c07e85e3035d02ee0da805f036601840dc8a5f005a2b64060955f017601940fe8021027a06d40d98ad90bf217dc1d283a103d21f043fb83e507f902ee041806100be06d40d881b9036603cc06180bb15d6159ca51413d839a54540e88adc8107020c0da81b300be018405d931515d503ce52f94b114d5020e28191f300c2017c0da81b30282557c57383e118a6019403081b900be06cc0da8a5f005a051448e891f057e020c3bb87890f2e03cc9698c9519aa0c7c09e40f3836e06cc0798c7e828b08fc12381db1995050603080bb870e03f410481ae80c3017c0db81b503662a6c05d858300be02ec0da81b703662a6ca588aad070e238c0dc8a4d11ca040c0058141153e0a3c03080c707224c742ff84bf15560fb455381ad15520f84027815b19c610845574141836e06d402f88e311ca06cc54d810300ca02ec00581b9149a05042618145018e0a2455081ff154a17940ac4145836a06dc0dc805f149a050401888e311ca06cc54d810300ca02ec0058387057e4b4c0318045035a2aa42ec85e3155e2aac2108c55193605149d38cd6828b08fc12381db199905060db81b500be238c47281b31536040c03280bb29622ab400581b9149a07f4553803b0526027c55081ff154a05642ff85d90bc6031c5578aab07da018c02283e11552108467140bb836a06dc02f88e3037229340d98a9b11ca021c96881b5036e017c0dc8a4d03662a6c0468aa100ca02ec54f81ff154a0e1c04388e311ca002c0aa87d0817706d40db81b900be293405a806503fa02ec1d9822c817706d40db805f03662a6c1c381b9149a02ec0d883bf06c62a8c1ae8aa506d62acc04380b511c6239403281fd0bee17cc1ce82e30d8e08e40058647028206ac0ab8aaf0e0e1ce4453876f29121b645584141836a06dc0d985e51535017e0a0805f028a050c0be41458296017c0a0838700ca07f40db81b1028a0bfc1b283bf2966079414787d5030107960a5814106ca06dc0dc806503fa52cc1c381b105fe0efc3df94ad09b105160a5805f028201942f983a507420e740db81b90042095433581cd03861e1c1af836d028a1f6c2c788b314ae294c52c84d914a229741248093038e18c40f28a5b0f761c1c3f7458f828a1e1c1af858e8fb705143c3835f0cd609540a5814100ca06dc0dc81d7102213620a2c78706be0ed412a814b00be05041c3806503fa06dc0dc87db013e05123edc14b00be4e8a335c05f02820e1c33587db106206040cc82de90631f6c12a814b028201940db81b906be163c45988b109b2024c005458f84aa052c0a0858f00c9204604382248fb709540a5805f02820e1c03281fd036e06e43c383b506be54540a2c4d9018e))) (q (ReplayFast.packedGroup 6 0x177430e8b170c26001c8f98ed7048e2d4c3aa85d72362138c4d88585234d2d4e30e91f322ca17f40e191c716a60b947f782c913ba2d5c2ec895101da04b447d4b578c26001c27189e1234e16143aa91b096a717945a94b55881618225a0c613000e2d0258bc1c5162e422a4aac1c51b3e422c88f8f43054a3af40e182e51fa20b2408a89b912aa23ea5a9c00716a3070c5a6c10b02220c0c5a5c38905c12d262b0852327d606aa5a3c9dd07c2274a5a2c1c50c3a3af25a1c28704d92d062b4856309bd16562ca860f0fba1f6c3458b3f8e26198a59ec3f107de176c59dc4830c112c8e23183dc962f006c7a14b15800e070c08593e902212ba60e18fc115d22bd630e8fee95e7070c30e8fc095e3184c00384df0ba61382577c4090c112bae30980070a5647cc2ea84e295d310142068fe90026354a573c027004a26f4313896e95cb039406f88e295c712e40384aad955a261a570ca4b146e1aa44e74adf8c260ae4184920495bb001c00189f5026e137256dc4bb25ad2b662b8830d242d2b26003810d146a28b448589db01de51b2563c28d24b12b1651483e1141904f609e81ac8b3b001c00181c503420584050815f0b3a0dfc561c36106792b0684b90c905523c6255fc5e7071e14d40d54abd800e000c55e4a91838a2a4255ed1051516059a55dcf19043e37c255cc14b15512adeab190a3218613b478b4aa9838a4274abc901886bb000c0e2823906ba2aa255ac01f1e6d2ace974817495630ab46fb4aaf8c8e088422295329557162c5554aad932a03944914aab864a27d2554c071051e08da553d11d055a3cd2552ccc3224a13ac79b4aa3a65e44a2550c7cb0f3204fa54fc1c506ba08d254ec65f04712a6e06f811e8cbb0dac0e2865d15230a4411b4a8f9eba4ddc7bc4a8d951a0a948bb4a8d9e9e0a9c7c04a8b800e000c0e291dc951312842108478950f273c0728a36950710341cf4a8186ba059a53fd51513611a36346867a94fb07147a24a7bab96451a53cd0330b0a40d253bd2e90f9d29d60038003038a0d6c8ee443fa2aa10fc8b54a7394e2396418f8e1a94e30c941908e1494df0714537821d1c8610f47234a6f9c4610f47134a6d838a394c18f8e4a94d71a946684a69838a39e472983211c95299e30e808a91db0714476903494cb24d41e5893094c32984110821b206d298670c821d1c25297e019925894bb265402e8a1294b7015c02c899094b3183c33d4a578042047252ac33d029901862e484a100c1294e30e8e2494a30714528821b227a10fc8934a51a14a10fc85d4a4f876a0ee41594a4d9282193c4984a0187024f5a4ffc1c31de23cbc1648f5093b30bec377495d819225740478091169925765ab808d175d144613b950c874715242fe8603036e140c1d180d701b22efc5d98bbb176a2f042e381390ad61d942fd885917861e9494b876f101a0bf40bb816f00a6257408e851507f90e8e2a486030a220e8c01089ff17ba27643b280c90196014c94085cf0b9a2d740478bd693ff00842a48603036e171c4ff92850bf6014c3d280cb26122f1c54349ff8042180c3b28bcb17be2f4409c856b0056009c5ec8ba9151e31842658155008231cc0688166874715240db89ff0b8e28042fd876507462f2c09c92da94031e9494b9309023e0bd45d949ff8a9217f40db8bc9177e2f3c5ee82f50eca4b6c08f8133026a1e3c94b94510ee224b40d68bd700f2023c546896b850602c2288c549036e1d8c17e896b023e4b0c3c6889110b2171c5e7816f0a221e4a4b5c7630dca140c2a485fd0c0600844ae805325024a142e785cd16ba27645eb808f019125760db8021019625744b589d90b6e171c4ff8763109e47f450080d7176a009c5424a018f0203a40768175026606aca2849ff97a6009c54849d9979e009c546496b92d62f442588a8892d7009c2568a8e92bb2f340138a8a92ab0c2409441f183e247ca4a6c199021525260038616928b05841af833c92874a3c3b58533162a07c62ea95410c1107b60f681f1077d247e1b6817e923b244c6b78d7b0552349248dcd631b9a36646ba8dcf1946369a489c9131b5a0ab46954913854e0a9469b490f921e34540218cee921f00fc0248cf89213103c1ec49058bb60f6425987ee91ff302c27148f98d3613dc12444d9878e136247ac3d911e3117c3f748eda0ca0c848204085848e02120a8c151029a1dcc4fd415191da05440ff8773133923b64798773136923a6ae7908291cb275c4ec800a919b11cca6742498492137a462c9ff1402185a124c249220d088e124822284a3092412848c184924ea245dc24926d122de1248b8c9167092488748a784924d6244ac24924ed21e61248c8088c30924230485584922252126c2490499167e124859e906709245ca470984921c22418c24915c508c61248230905b0924aa548158492541a127c249049d204612494c087b709241ed440184921002404c24910f11fde124937c8fdf09249d547dd8492205219bc249066d1f6e12493208fab092498847c1849249b23dfc24925111eee12488548f13092492b4609849218221dfc249077d1e1e27392108eef41ac39dc61d210503ee5bd930701f60c0c9e8472f80963222370c06b2a9919ae02588088c63031c9948ade8c0b042c1818130880f101c60245f9886e4bd22fbc3c1188117ce31a9410877b) (q (ReplayFast.packedGroup 6 0x105c33d91c70bba175c2f2875500f202d427184350e920cf411a84fb08ce05a40bf8abd148a25a45af8b730ec21ef40f589b913c2275461f842113ad1ef61408279133507ae6248a9912c9071e0e289b913ca268c1408b9f10f621f43d187c303d6071c4c5823500d6014c5b089d506a2035c2e0817883d3111c22186fd03860c3c185830506220bac51789b913ae307c01d862113ca0a0425281e90f7a21d43424a2f872e074c38086090df2111c37e830f060a0c441d983b9075a2f4401d84170bba18242f28613000e070c001860f038a175c3aa843509c60cf427d8169204643cc5174225800e000c1124c55800e04242ef810c97a3001c0e180c91b062f4c6a081a502110e5e0e987010c121be422384430dfa070c001830f06160c141888035072e360c60f89b917a22f4c8e395db1a810e5e0e987010c1231441cb4b6983862f4c1678dae872f110c18291c7072e0c1422191c716c60c441878035088e1bf41858b691372268c03f8d1f1a220a9c68b4b69923a2f425b1c9d7039e26aa52acb6311f5111e0e9844306221c04304844714aa22c401489010c422da4628c0030bca026a5b4c60f172529560e987010c12111c221830506221be42ee80251192184c00381c3000647cc08688d901de175c2f284e301362d9c8e381cf18a1280e29b91f2888f111c221800700060714182831105d60ecc1d68a0316d223ec48384a50bca239c0d98c550eaa295262ac28106e20d1c8fd4b698772074c01080c91406032c22385e5111b177422182810eca171403c80530dfa184c00380030c1e0714187830505d60ecc1d687550bae1d2419e843509c605a46238c4913ae27744a889e116d212942a8888c989306dc3b2800700062a644ac84dd094a0dc48fd4c47868e0d4c4fe4a038772074c01080c90622280c623891494071be41dc81d30042032422384430dfa0c141888a03188f000c2f28ae78ce20282501c613000e070c4f285dd23e6043451d80ef17be175c2718b6703c60b2c7d044478042074c221830b060a0c441dc88f715ce00ac46389bd019215bc30484470c42272a223c5c5138223dc4dc860f0cfa0a0425285dd138a03bc33d8079011a253c34283792572065a0e9c44306160c4422381d311ee2b9c01588c7098626f2223c30f18a60c44185830f088e311c18289b9093e110c26184c1118e272c13f8a0317a3231c4e081c30006268404e81cf00fe344a501d1c700f250f2223c035098600ea0e9c44300060c3c182831107660eb46248c33238e31541fa84c30976130404d86f9199e103c0e981c3088e0a64873861921bd111e30780030862070c0e28447004a280c46588d117a20cec0ae90e10842236a223c60f000610c400381c3038a241c0a689030676057404a8147088e24425e8c60f000610c40e181c51406232c4688bd1067602540a384478842198c038844698ab0c3c629c68f0c59314647980251185312647d8b83004a130c4644c478dfa247261cc9e528122322619c60f0d1e19ea60fcd831b1e0a9c6b544438dfa0c3c1858305062225bc37c8c331872110c60f4c3998660c3c62187be986730cc185830f12de1bf418283110aca15bc01d8c38988712d4620c4b70c5930fe7fa8fa7054e3f6261cc8eb000e04345bb8d3f1a8a0a9c6a84c338df20c3c18888eb183e2f74380830b12de0c1437e8443888617fc47581b712e2001c30781c507660eb4667868f0cf615144bf8795238e04243b284c3033222f419d8283259625cc43b80aa888725e424f88eb036e183c4bd85cd0aa21a3c33d897f0f2a471c3b284c3097601e445e897705064b2c438887b10561e0c4308479088602ba60fc70106160c3c4b7831111d60c144b886fd0c26001c0e186090f7e1be460f91f3021a25ec5bb8bdf0bae138c5b38c31859630b67eb850b1fb5307e3808c138bba18225efcfdf1f5e0a9c8004bdd897212d445e8bd9804e25d25ebc97712fe22f4001860f00e625b4333805b0c9a34125e9c2cd059236425e8c8c911b60a6423b88ca9407280c26188d2979f00a44804bcd93c2271c14c89f490cb183c331896f130625dc4bf896d12421924528886497972f341658bcb1af92f360e18d6b054a349a5e5c2a5059634e25e4c323063e36825e3c97912ea0f844bd4baf804a00ac4674ba9838a35546a58d43155634f25cdc35102e12e562ab855b1409219606b88649727471c33d4b8d95d618225c4c1351f1d2e1616482cb1de52e0e4b8802b13a52de62ef853c96ef25c4077897a96eb264c1f0899696e72dcc4ee80eb12bd2dce07680ef12a12dc6497893707c224ca5b7c0df01ae24d25b5cf571ece3bac7a481131dfd2916003800311f623dc481890b121a239c0a688e30b722b941bc80f1069604d4a8b496993d2273c48c8a4512d227f44a085b706f203ac1a5813501ae545a5b4c97116c250b44f04b679f723f042858fba96c723ac0e788f296c3262c0338928957b248c49389211272071c55e4b5f86960d541a88bb296bb070c1808b4a96a7070cadc46ed8d520bdc3764b17962e17fc2fe87be962f17942ee91f316a6000c0508b1515e6000c5a980a1047e2d7458b80070592486418a831f0642175c0b4875520d12d762ee91f316b92bce5798fee96bb18748b24b5b8c3a469a5acc01112392d5e0038003038a0aec1bf894496a7) (ReplayFast.packedGroup 6 0x1e6c5de87a70b01107609a8139169e17645df43d586d60d9c1da81a7019600c45d3931d0bde2b2c20e84a107aa1402250c36705f218242e2836d06d62be40da86a30e861ad427b8bc308de1d8c2ae8bb70de2224443084a109362ee220ec4fd07ab0f5495841a78c120d9c1b58989130e17bc565836d15f20d14029841d004200c405a8ba705f222145dd81a724de010406892a300e9069e1b58367068a0db457c888517760d845d983ab12d205dc3cd879f0f4e1e345af8b4f0bbe069c5de80e90aa204725afc5c506d60d841b38bb306ea064c0768b5e883b17bc1da80c90c1200fc03c805306ce0dac565836d15f20d841a2807516d22eec566855702f21e6c3cf87a7108616045de841d0792118c27884ef0d46132c3a28713177d1076aa4841c8b0317145d985df0ba62d3c2c08c3f86ea06525b4cb692a9249c22f7c3b30ae217ba60bc17702ea01645668a850bdf00bc09842fb8bde0dac1b38aad05f62ee41b08bb306da2be409a83450f5247f40ba85e1182e2ed43048c1f8ad215c45664c17868a17bc1b5836106ce2ecc1b68af9026a1ea48fe817700a61dd455682fb17721d8c0da83b50ab217ec25784a9095a2a145db8bc1018e196c446c49308d517be1b58367155a0bec5dc836117660dd41b68af9026a261c4c483b50bde16f42e085b717762edc5df85d50856229c3048bbd0ada15a45658bb501da0bf40c987ab0f1a22340108027150a032c031800b09ae169c38c87170c2d2ab61b5836106ce2ecc1ba836d15f204d455685c1176e12fc25e84b3150a2f045dc807d032a2e1c3d64aad893e0dac1b0836717660db457c81350ec606d41d987b1182e1e9c40085590a9e15745da8bbd159612ec97d8aad176d305e24f8bb306ea04d43b181b5032a305c8fe884f0ab2153c5da8bbd0faa130c5dc807d1509305e5d98135068a200e0bb801502e91ec65d981350ec606d41a28bbb0aaa213c2fd91fd0eea05d40528acc85f70dac1b0836717660dd41b68af9026a1d8c0da8345076a1ec45de8c1705f61e6c8fe87a7032a01e403e8a85019200844018bbb0aaa21fc4278acb094600bc5da4c1786ce0dac3d88bbd06da2be42de8c170ac22eea17dc36706d61ec45de836117660dd41b68af9026a1d8c0da83b3068a05d461f8bbb159a155497d80a501d20bec60f8a84987f0d9c1b587b116bf2ef4401c5dd11811ec61b5836106ce2ecc1ba836d15f204d43b181b507660d141da854f16be1ea43d3877523fa30fc0bb892d1002014c5da84a7094a12845428bc1176e032c401865b0f6130fe1da83b306ce0dac1b68af906c22ecc09a837516be1eac424854f075616f42db8bbb177e305c2fe856d0ad22b2c5da80ed07c2147436387130ebd305e1b5836706da2be42db88b3177d2d7e2a78763036a06540c9807900fa03a40768a8515960324010802f176a128c1f083fd101e216c2de93d117752cc635a8702955b03a41b5836106ce2ecc1ba81930f5247f43ba87a70c06127c1b68af9036a0d142e0817700b22a1426284c309722f045da8bb90eca24b44008bbd0ab2156c5e18acb0d6a2d7c29a84fe92d304d409c8b4f177e17640d642fb868a1ea48fe817700a61dd43d3836b06ce03944c484e5159a0db455683b3076a0bec0968131005e2ed42a98c170bf61d945e084c518ea4aa4598865b12d211ba60bc36b06ce127c25484ad176e2f04401c65b0f6e11ba17dc6030ae615c42b380cb17862ed45de802d0ec62e9c49682fb17721fe4a738273175902965d98375026a06cc1d98345076a064c0ca80e900f204b409484ab25f6180c2a4857117862ef45da876301e22ec40528a85005a031c5d3805305f605dc3d187a5075224b41398bb90cf22eb2052c76317660dd409a81b3068a01ec2578bad109e47f40bb80a510060bec4458ba696632b340728bb70f521e9c8fe817700a6032c01783d7176a12a41e5855319262002566cacd159603645dd4acd81ca035c5664a6194c2383c804821f20292ca660b8b31164e16c45944b318b6616e45984c178b7a17042db8c168ddb15543764c1f8366129c03e8c0c9823132c2e38b1a981b174494346c585421b9427286a90d8a0f2c0728f5e97a30c442b99214979f0e040d74baf81fa1f425b4d27107aa12ec304852b18211b8625f86e096c300fc9a2836900e12d7e2b983110e0505062e68140957b06dc2ae886095371b5c9d04a998dae15942ee8c0c92d712c44b54a459532291489982211c892a668588e25043e420a522c21d043639a2517c2f5153525a627283f524b50bde17b86f0911b03b408e485f8d3e14b4271470ba3a620ec44d829d099e1aac3854809809a21523e1d3f50f9a1f0417347018c7a11644044447897205520f5c0490346066404b8211298e0cfa0e3c1c70bc207aa221c2a713890e5e2b784b50c110c16620860883d7071c1878701188618220f4cbaf179e22c20e9c2cd24a5071e22381d30dfa0c3c185830506221c0437c860918aa07a40e3862100761ef448e89b8838f07a4188830503a61c043048c55072e1be422384430dfa0c3c18581eb038e1ef65b4885f1aa5071e1dc81d3072e0c44182830b061e1bf422184470e021be40f580c90196182417583b311f626e44eb89e5038e023444641eb8f2a182462a85c50c26001c001860f038a0bac1d983b9075a)))) (q (q (ReplayFast.packedGroup 6 0x1d940588bbf0b6e035425f84bb09662a145da8bb90b9205545de854d07c2216440681a707f905561b5836701622efc05380d509662ee42e484bb176a12fc542836d15f216dc3b2849f036a05545e1855910c221ec965415586d60d9c4c3898907660eac54c40d586d60d841b38bb306da2be40588bbf027216dc053849f068a0eac5db80d50b8e17242e58bbd17722d3c25c84b5150a2ed402c828302ee51243d080790ee24c7c0598027159503561b58367176e0d845d9836d15f202c45df81390b6e1d94053849f036a0d1406a8bc3155a2d3c0b18a8500b205540bb924d1779058e1b3836b06c22ecc1b68af9014e127c301876501622efc09c85b7036a261c4c484c309722ed45dc855908422184400887b10a22e7c2c68bad099219dc99584fe82ab1d940da805902ee51248fe8079109e54dc2ae8aca81ab029c35a860312121402058c71306d60d9c0588bc3014e17fc24f83ab01aa12fc25d84b3150a2ed45dc82830ab205543a2864708a61a0c2d388710992134c4238bbd07c2173428b86c70ebd05561b580a701aa12fc2ff836d0e8605542d385ad09ee4944236415586d60d9c06a8987131210b499540d586d60d9c05880a70bfe261c1b68af913120eac5db85c101aa1ac40aa84d30b4e57343af415586d60d9c5e18765014e180c2ff849f130e0d845d98989068a0eac5de80bb0ebe4b9c33a867717722eb42e6837304ee2ab45678b4f0e522b2a06ac36b0cfa05543a240b18cfa029c1b3836b130e262435a80b10e8a03540aac6330ccd03562ff84530caa08b42d340b18766029c3018b3106d60d9c4c389890e3248b2053c36b06ce0db457c80a70b6e2efc2e08bb70b7a2eec4c389890756175c45985690ad615b45da8bc3159602c45e0865b0cda1282058c2fd07560dac1b3836d15f216dc5df85d70e261d7c36385bd177617c44c3898902de510c447827710ee2eb433f86770c8e4cac3a240a7814e02c430480d507561d0450a811f8dee1d7a06ac0a70162047c06a83ab0415035606a80b10c1103561b5836106ce0db40aa8471014e047c0588163068a0ed41d583a901aa0e8e2b9862881ab2eec2a48bb315f22efc09c8bb5178212b40da8acb159a0e8c9848bbd0f4247f42b28877109e2f0c96580d50b9621fc542802112b90ea61b58367014e2ed408f8bc1095a02c41b68af906c20d141da83ab11820f520aac36b06ce029c5da811f178212b40588163130e0db457c8361176626241a283b507562ee41d4820b177e0554460860907ab2ef42b683a315950ea61d5874128262854368875e84171c4c3af8c370e8905565dd8553095a06d409c85c910c217ec43d87a5238a4b2c9848177174e2a145668053005a055208fc0b102c60dac1b380a7176a0db457c81b5130e0d845d9898907660eac08f8bc30ab219b4338866f04162eb45dc84a307aa0fb41d48bbd09422efc2e487b10bf62d3c3d29309159a144607f92fa89431c4c3af92e70e890ea625183e10b9a2164400880d10560ff40a0802100f201fc1d443ed86d60d9c5dd8bb9176a261c1b08bb313120eac3a0865b0ebe2edc1eb861707961b745de83ed07c2453c20ed189064244821eac36b06ce261c4c4866d0ce219bc396932b26de1d121d4d3251509047e058836b06ce261c4c4811e874f1bec30442fb8dee182208fc3ab023d058e1b3836b130e26241d587631786047e30486f70ebe1c3c388861681630d9c1b5836117660db457c841d0bfa17140538bb5036a02c454285e5169e047c17d81630bf6128c1ea416386ce0dac1b08bb306da2be420e85fd176a1efc2eb85dd1772058c5de83e107da326217dc36b06ce15342ee8bbc823f0d141da87a50eea05dc61f805300f2031a058c36706d60d845d9836d15f210740538bb5036a0ecc25783a905f62b2c2ad811f0bfa17141ba84a1032a1eb43d3877110020e9c05842fb86da0dac1b38af906c2029c5da83b3075212bc2e285e5169e029428887ad05f61dc45e1896b01622f0413f8623174d14462fe84a0875317f40d3c021004e04c456540a7868a0d9c1b5836117660db457c81a7150a029c304841d100618241d485e5169e128603e83d58f7e2ee21d4c79b0f4e2ecc57c841d0b8a30fc08fc5e5169d029e1b3836b034e2a141b68af906c22ecc1a283ab0bfa15242b785630ae2307c5e18bbd15960bf41d48079014e225c08f805300b21e3c5db877112d62f0432d841308dd0ea605481750f3e1e3408d886b01d206bc5a740a9826625a2053c36706d615c4565856f17860bf43b18563177a0db457c8c1f0a9217f40da836117660d141d5807907aa016405380a9176e0ea40ba9309026604d45df8b4f035603a43c085cd17721c4c9d943a98f3e1e8c8fe878d0752213c43583730b9a2d3c5d6809717710f562b88acb004a2e9c60f81790f421dc497886251781069e1b6836b06ce2be40da836117660d141da83ab0bde2b2c0d385fd0a9215bc2b18c1f17862ef43b182fd07aa008406580c900a605e43cf87a30f1a21ac5a7808d175a0dcc28883a9178209cc3128ba687ab0bf43b192db112e04cc09a805312d22d3c065808d035600c45d680e9174e0dcc1398190834f0d9c1b585ef15960db457c8361068a0ed430481a7263a032c03c802100622e9c17c84a107aa2b32250cbb315f2107496d81750aa2) (q (ReplayFast.packedGroup 6 0x38b47008e54969f391c59dce6f043a389a32ac6550e951c6e38d874a8d6f0c2c35b82b494ef29dc22548f19022174c4784af98ac6159450a4acd8bfe180c29f4acb897a1822556c61d1d7a185a54cc4510c112a1634c95ae94e317542ec80a081230324048829303b5262623e93bc8cd719ac025882d09024fd24b5c52b0c11145e13d851692d30c8c2c5842910361e5c8e9813f01c20a724aecb0700e124ee25a84c3013524b6240843091770fc448283ee8e0301143804895892a2cea048c4b90121223e2c391cf23c2524a442c187248d217630c8dd090b3174c2d6485186420ba2421c6191a0d21061e292a690531a841e391fe9027204c00e8019002633c2409c8131a5a00346fc4813802a003c67e480f803a5622406c5890b1644ea402d06320c2053c82e48038c3245123e8c6032489018e0fa80628f630a1411b93f904691e962ec93ee8f4314c43c2c4e309be1e068f995410baa53e43044347854a45c4274915686530d1c14c88af0fea0ca23bad0f303c62ada394c5710ada180c92d84668e330d6c44a471181ae0d44402879d02e91c3e2ea84b30c111bc62b7870287fb176c3f742ab96161edc11d85610bb60aac30440fb8ad65792044c45909a9018e0ed83c1082e1edc95880fb007212fcaf8808900c60ff236ec46325611b461d583b504d91ac634f84df0a421822048c09110b91a1e14381fb075a09b2342c45709a919de0e382d70dc519b60b08bcf02cd17ee45d84e08be302f404d45efa3e655043df45eb8baa169a2e2c38f0fa116a607e81ae8b1b0a5418083be8b0303642de947102e9145e981805718b50506251814085ef1aa417b4511811e160a278c68700524daa250c30d03f5112e2e1835902ed0ffe06c85bd02e50ff614480c687f70cfc15d837f0419074e5c281d31dc50fb61c6875e87af384c5388e1a87ab187481543a98cc654f43334275a3be549418793a1271d08b62b18608828b051480441a7878e0f140b1c5d70b4d0556257855b004e0bd406b92cc81f34b2c979896a81ab00242f185db021502c618783be81535594a1c8238814f06d42e1940b0cad02962a983cb1081021e209925a80ef0dac1b3836106da0ecc1a28bb315f206d4053849f0c0602c45dd85bd02c601dc54284c5098612e425f8bc1176a2ee45db87650796021c566812d026208b4010885b101e0ffa043c36b06ce029c03b8a8509862ed40588bbb097e2edc1e584c517821d9425c83ab068a0ecc1b08bb306da2be40b185bd0bfe127c0da80a50bf621643d2884302ea4c242778133026a02a45df84c9169e021c2d485ab0e3210c2052c36b06ce029c03b8a8509722ee42618bb5098a2f041b68af901622eec2de85ff093e06d44c38361176626241d98345075617342e485d1177a2efc5a78713153252143af8bc317621b1c179837102de47ec444827723fa2eb40ba808d015101de05880a706ce0dac4c3836d15f20d845d9898907660d141d580a500ee17ac06a8bb5097612d42608bb717722f0402c93050b9a172414187a1177a2efc3b8871315324bc4a428bc300f22ec417980a906e2489206ac3ab068a0db41b3836b06c22ecc05380b1014a2be45dd85bd093e035405481750f4221dc07c8bc105061a1207cc34506da0dac1b38af901622eec2de8361014e02941d58bb301aa02a40ba87a1104a1e7c42183b300ee058c25b84bd17722edc2e4805907962efc43384f10e26191c351874481ab0eac1a283b306da0d9c1b583611766029c05880a500ee17ac2ff849f15f206d44c3898900f203545dc85cd0b922ef45df8713153252145e18bb105e60dc407c8bc1097a19c45db84d5175a01642d682750266489207cc28323f5035625984b7176e2f0402c9447260901de57c8163177616f4301807702622b2c06a8765185e2f0401384c117690356301849f036a4a042fd80590f4a2edc0ba84bb01522ed403c81a727e501de57c8bbb0b7a127c0da802100ee2f043b2885b0bf61dc43d2896b01aa05d203bc0a317762be426084bd176a0f5c5db8077079601646fc40a581460eac1a283b317662be40b18bbb0b7a180c24f81b5159a04b40988021014a2f0426084b7097a2ed41eb8bb9176e01dc1e5822d00b231140aa85fa814b2b341d986030262008409680e907560d145d98163177616f424f81b50eca03e402c8bb7097612cc5da8bb9045a200442d87a7108e203c0528b4f01fe2ef41f083fb09d21462116c5cd0ba22ef407f8b4e81f30a0c3b28bbb0b7a17fc24f81b51312055405985fb0efa47f40bb8133026a04e40548b4f177e03fc07c8bbd24ba17342408bb882c72eec2de86030aa6155c2a58bb515962ef425d84c309822edc5428bc102c6305c09a8511169d058e5c387a08163029c1b58367076602c45e084c1097a2ed40b185590ab62f0c56586b51275058e1b6836b06ce2be405380b1178212f45db85c1098a2a1402c84b7177213045da8603093e0d845d983b3068a0eac0d381551052058c40983c907f6112c1f08bbf177a024e269809282c70eac1a2836706d60d845d9836d15f2029c24f80b11782131454284bd176e01642e083b30c0613045da81a702aa12dc5dc81b5170213f435a8bc30ec617ec49685c9177a134c5df41558f4a1e140bb80ad01ab01e405440b1814e180c24f836d06d60d9c57c81b50766) (ReplayFast.packedGroup 6 0xc0c120c74f05c1064e31784c10c5504de3a78243026e27cc00381c300060b944ee8193147a090413c8299138a0adc18f82a12aea057a15bc1c51d7a0b2c7e84279832628f412081c31fbe186c7da424183860b942c8419383860b944ee8243026e27cc4af8007000609e41208713147205a40c9813b2af5090637281c305ca27744f98613147e0adc4e286bf05321a9c12042b7947e257c0e182e513ba03ac48686e513e6184c0038003186e55d451686bd02be24dc35281352af6411213cc243026e27cc4af800700060adc38982d104f255d40af8b89126d09e651f86e50c2609e44e242d183860b944ee89f312be001c0018299138a55d40af8937026a0a8215bc1c305ca27744f9895f000e000c51c8169032604ec150cf8b05963e62121c95f026e27cc1ba81b305d6071c51e8243121a0a844e2830712f60b4415b8349069a265c51f83538cba18aa168c273050226bc3388a3a856f15743b1934b11260adc15c42a18386110c1508243121a071c51e813713e6184c4ee8b730dc60a640c98713147e09e635f94e88487071c51e813713e6184c0e183030612277437189c50532064c3898a3f0d7e1a9c7ee8241a1ca0b3c8bd419393e6257c00381c3000628e40b4813b208e3e3c167901c826f1c5451f8193026e0b445b9890d0486071c18482408487064c38a8a3f026e0b445b9890d0d462e944e286ab27a228b209bc39912be0e0c38f8a39026e172c38a8a3f0b6a1c1413c8a3d038e096c4ee8379239a27141a982ed048509e61cc819312be0e0c38f8a39026e172c38a8a3f0b6a1c1465789dd16e60de4179890d04f2090c1a2835305662712121c7610366070c0e28737114222b43d3934b032a09bc03c8243196d09e63b081b303860714184830d138a25ec1a98737114222b43d3934b032a09cc13c8079135e045c4cb439983260e0c38f8a390e2a28fc2da81c30e0a0e6434a8a3d0e6627740c782df0e320bac18189c5121a0d4c2ae8cd08e67071475e8613057e0b2416786e3223d1a560e3825b0b232dcc255890c8733071475e819312be0e0c38f8a39026e1c5451f861305a227745b982c9059e2434816911f06621b8c3a881c70ae62f441df8609083207dc34a862c85a3070c172818f0db21c64120ca3d0d4e27120c9c95f07061c7c51c81370e2a28fc003861309c60c5400181c50e0a064c7e68fc51f3e3e340b082410d4632c2120c613038607147e7824113ba0b9436c91f4848307147e28ebd059652820c9c95f07061c7c51c81370e2a28fc6578cbf13ba1a8c1208192826f0714099813706760d7c49b419386f2172c2da870503261ea43d588a310a61fc439b87330b220e640a782d0997f257c65789dd048232f415c89c4997b3e8465ccbad1dcd32be0e184438e9e0b92120c379057e1c7c51c871507061c1465784430582090415c89c50e9e2f7a120c5cb147e16d418a81c50d4609044e2835b067604cc0c9829d0f521f8c45187c70e6e0d5c10142418d4628fc3b081b30c26070c0e282a106a61afc39b81c7114222b43d3934b032e09bc1208079196f0efc36889ae8887184c0e18fc10dc6071c37981c31f3a3efc5d28442995f001c309871f09c61c5451f831503860b2c7ce8fbb195e3efc658c2a723aa27143f38ba523c2071c26686a5147932be0e180070c261c7c2718fbb1f3a1c5418a8caf05421b0c35f856b0bde5702657c29d0fce1f8c8f087c7099a551c272830b1f7932b6af487f8995727ec0ff89b49937326c15282a71ed5326eab88f1299332da45e082a516d1117622e83d8992b070c7eb82cf21bd324e1f8856f03e132260e193d91d6d321e58b8ff69903071407882c913e60c7c75e4c6b838631aa2dcc5bd0b7224c2560c54d07c2128cad388008c9f19343278a48951b2a345604c7f897200e263dc419290131ce243860898e316fc2e0894095bb2b7409c813512c131be3b28763148d31b62eb872298d70df417047ed8f7650843f6458f8b9a228c2c74a85830a140c5b980f111f5213e30184668b1f06e42a6884e86172a142c786990e7a1af4185953e98d3174c304458f8c6a1cf42c74c678a1e0b3c4ee46ad8c3240a201ec03d0aba4b1408d42db8d5a0a7216ac2db05aa0efa631cde5043e3ac2173c45705ce15a41ee4c6196be0aa41538df098b71b64a704c498d3e138a622d2e1064a2a8261bc30927a1181e3038fb6985f0cd41df4c1fa4c230669ca906e982f00fc05a94288e431cbc39085f49177101445d4bf18e7a19921c5c09b071602725edc3c70d3e504a5e1c00111f12f0686182a921292cce7758b331de52ef65de8ef11fce13a47fd4bbd977a3bbc2768fe4977f3eb47d082a91dc12ef627584e71dd111262dc84489777023c0d74bb997722f141a48bec97730d5c1a9834d17652ede5db8bdb069e2fc25dbc35706a62eea5dac5fd2801213e257884e96d70f8403e8ed69667142c7774a2f945e4dcc9804b2b8c3a2daa224c4a908911f5e35580e50fad2c9e5998b270b7616f45954b2796662c9c2e18c18966716e42df85c1166511261e5844897630234a6d4bad854a0ab47ee46b786ce1ada5d3c65b08c902960d980a4973f035c06c89c2970b2e147734a2f8aae28ba552c273004a4f82052c4a90b720292551caa51546450a5c3cf4d1ea2139c7a34b699e2e3dec1538f4c96bf))) (q (ReplayFast.packedGroup 6 0x233c41591c700f205023f9c64b06ae525c43988a30e6a1a9c15c88c68fd713145b342d1826e0ecc01995410006183c16884b7097a1304338868b152210c403983d9013a53ac9ed877b0fd6265c50b8a23135e016c03f8a6f1bd91fae3078003086207143f5898f132626145ba807f1dae3b4c760814f1da11fae1ec860f000610c430981c5148a1f3c46283e114211f3e02d8a6f15b11dee0e288d9117e234c467873787c229122c7c0ef06990b4609b82d1000e184c38984e3038e180c3158629060e103cac142af855e19342a6c9ed097627aa193c14f1af10abe1a4828303720dc414c80ab115e21dc3f587f525420abc10e832685a304dc0e386130d7e0c1c0c941378bfe00cc1c7800703861c14170868f16ce0e54351813729d603cc03c8487017e0efc121873f0e6e550424f81c3097618b40fd802105a249240be836506be014c2a680f9015a28ec5138a0b0ef620ac0a0454d8c1e199446c88c911ba238446988cb119e22fc46383e10c960a648b042d185a2163c46e88b511c2234c4678765036a170c3e785cd0a9a502a2c7c0f9127a29245138a0b0b861f3c3b0858e842f22d453b88e0826f00cc1c7868f16ce070c30781c5042e12cc25d8adb0cf618b4143826d033204da10bc033072a0e3c3478b670006183c0e282170f460efc39f83690cc601c411c47a3850a0a346218c32842f00cc1ca838f0d1e2d9c93f821702921fdc1da81828e6f31ec263421780660e54351838f012a085a1cdc68f0c5618a414384b518650e5634786030c1e1c0c3ca862b048612d4143867a842f000c03a868f0c1e199c9ed813300662d9caa0849f038a1c141688af3042e0cac49888b5124629344fe432b94ee1f3c52d88a926ea237210bc1330d1e180c382826f072a0e6c1df833704860dbc3fe87030d722c9c39b88a1115222ac3f988770f460cac5b5844b14b6085c45f4b6b927a4b2c45a4b678c1e12e4562808d0cf502560038003012a1c4c0b34b4d8d0e19ea579c60f0cce071452488e1143e2bcc4cf49fd948a016c56c47fd93fa27b449587fd13192cce4e789bf130e1ff44934af380b619345228ad99cee142c7394ac58386183c0e284b9068619ea559c771105e21dc0578479088a4a82544c2c52ad5259e54485b3273d255e01080f89173121c001860f013a131433d40bf890e000c12b80bf013921268b2850d22e50b4651d88d9147e4b2c49b887311461f3a121c68f038618ac314841903f504de0e1862d03f612ac01b40a78f9e170c5594033838604dc1689541014e090c019874f05ca2bcc25585908be3070c00181c5050e07ec2f8826c8ea31d444a5807f11711d46040807d1185144e262930c8a0f1314260803880671d3c3a885130486029c16895410c0604dc0e182e50b22064c1869215004200cc016850701e2274c4648629096e2dac4eb45078a0e25444b3895705e618a424f84b712b20f84956475185a2000c49d86cd0ce218a238cc1c3038a3f447e082471d2d1b36001809909720282289c2d10486029caa0874f15e5090e00382428a0f153c2a68a0c814b1d844e689c3129e26f435280a486eb16ec2df8a12814f001c0e186c7169a1b1c1689541093e04dc309800703860b943a884c927b653240f784df0e261c7c1ba85910a2a144c28386cd014e325481e895113a204d449440a7838a1c14166895113d227443b08929026a029c818814f20a51b360bf83b327a10dd636386cd06e9146630784b3096e198a1bac1c305ca000c0e2895113a20dd44eb86790972268c464809900f62d921bac95106ea070c0e2851916ca020438c451992a2173c00180791276065c4e987ab0a9a0f8442485188ea31b1c0e182d12a822b1409b471980fa268c464838d06870a2413642d1826e184c00381c305a204441a1875107e21c642b981590dc61fc430d8a849593184c003815903862b1630d87f0950b184c2b986e30386001c0ac83f10fe215b492d861d216a22b600f918691272b7c36047f196ce1fc487f850d22191fc6287851521f51e4e16582cf18591d461a185710e310d360e18b6718622ba21a1c34307e2102c2f7434385a20bec09b8591000e04441a68793069a1d441a1862905a20bec09b8591000e04440e188ad11261fc47dc48ad8ea20d0c31482d1026e164400381110fe23f5a449c2cb1fde1fc63378ac48f27070c365875595ea3f021a6c2d111f61d444f381370686274c3148591000e04441a6866f13ad0d3617e83e109463e9400d80110f250d0e3a882d105f604dc2c8800702221c1434a87550e261c7c2eb86090a9215a4043834311f6279c4ed89e913a20bf41a685bb14d50d0e30986bd03862d9c42987f10f520d0c27382cb1fd1214e7ee82cb20011d5609b82d10b220bec00381110d2a1d523eec7dd1f5d1fc651a8ac90d961f7600f8fe88eab070c5b38ae9185a0b2c3aa89e08f533ff41658fda8eab1d543048569010e276c2658fa9003e3f923a8c2d105f604dc2c8800702221b9438cc7550c111b9630980070ade15ac04386fb07e2137c59982b9177a270c5d68bbe85f7184c3a882fb0dc51a5600381ef16821f722c8ca8516e6239a168c00703860b44181810b08850e664a580ed11e50b461c4800703860b7c170810b0ea21b6430482b78ae2049213ccad90c5d04de0038137048704440e183890216) (q (ReplayFast.packedGroup 6 0xecc0bf4a11812a0ecc0e383ad0066001c508874d089e17942e280f303de2d743154a119422184c0e383070d8204dc01985e50c12284e2b48628911b23ac4b8897b16ee0d3204ac095111a19bc508c1c70c55192e48a88ef0c962462189cd01029e341a04ac31305fe22340e381370066184c04a86c10bca1dd646c8608812b00cc1d9809511560c4c17f888d0772071411b81c705d604dc309860f0e0a1d3463686090a9218bc20d84130d2a15a43ba8a0f939a249c4e78bb9138616f4535477587661d341dc81c5046e070c5468c47123a27f43ba8ab7154608744b649fd838e0bac49a8a37146a170c3538cd091c32b945b7890a812b1d3c09b8033038e0c4c2f28609163a04cc17f888d07660ee40e282370c26070c001870505ca066404a86bf0c5e106c20980c917ce119402e88c516650c4e01985e506252296338862a8627223409b8609038e0c4c30982b9114a1af446cc5690c5d22960e38007075a00cc07986130dc60252446c3ad0066001c180810d111a22942f18bba914b00cc2f291f307660ee40e28237000600cc09b8007060e223446c80750602043430981c70dc60eb430480f3035e15249ed8b1d016a11940438413105a1d344708999151a229430c8c9a914b0c0449e81c3038a32e44528ebd029e4382452c301038a319c16788a5223124f60e18bbf127a41b46339094927b2efc0e18c99127a319c7854999838627144dc89558f261fc249ec1c317822efc1548c6720f123864aa88e1126335f40078f1c91c32d648f989871daa08748d548a5860e0c040e382eb13ce262c4dc892913d21a9c10e88a491b30ee40fc80ca911b001c1838301021a184c0e386e307660ee40e28237075a04dc019800300de23842f181af111a2362470c00307660ee40e2823700de0eb409b80330c1e23842358435163a16640d548e180060ecc1dc81c5046e01bc30981c70dc600cc46cc05d0c261c142e28133012a2ccc35f88c598c22d7c5588e208e6f1cdc483464f838a0eaca98405d8c9e01744c848af838a1ce46fa48ab838a4f72454c60f2b7d21ce25a84b9007221cc47548a1854a3b5209bc74f026d00f617e803c90e712cc5ee8bd68e6f071448689010e6e23ba0a8c00700060542438ce3d10b7187473447fd800e000c3fe482596ea263a3fec7130e2a059a3fac923130e035c47743299c3216cc536897280bb193c02e8922836b266c4c58923131a22fc4c389990eca0a0c1b881b502720ca23e7c60f0cce000c037800702ce0714530864f0f9e2cec32685871ce60874714464d943227d4520864d14d91f3e0e28e471c8239242c38bcc8c9f1f3c02b864e8f9f22d402d89308e732aec10d821d1bfd19de46482991195113e309860f0292113a327c05d11a119260f0862c89f7193c27d45b3838638f471581e31a09017652d805d117d09f60e2823904fa28aa2cac8bf004e23ba2aac1c3052600b40fd444b82e2112c5434357838a248c5b88a4484fb071451f899f0e6e283a0f7c6130ced04de3478033071e04dc0e383b90386183c0e281ef00f219220f7c137038e07bc523827d07660ee40e28357133a08dc11a8647089b014ca044357826e071c0f78a4704fa0b4456d8a1c85a3016c326940883df09f40dc8137038e31bc019838f0fd60ecc1dc8603093e001c00181c5089a21ec43b878306ae10dc39c8079090e131c3e782d10a9e4f6c0f785950e2608dc039818118e21fd2168c13704fa113443d878306ae1ce403c87cf006622e4243843710ee06e40e38c6f071e1fac16883b307725504301849f000615543fe805300e64bc41098a270b6617344b347fd886e06e430781c5075208d43a68af30b7e1fd642d85cd1326289c02d92f08f9f0ecc1dc81c514764bc4029805b046a265a2aac54f0aaa13fc516473980660e3c09b81c70772070c30781c50c9309b433d84b50c510d5e226887b04fa06e409b81c718de00cc1c787eb05a20ecc1dc8603093e184c003860f038a0d5c3248991142e08dc2a786630e26138c50c85c710c216c427f8a128c93071c56d435790e6228c019838f0fd60b4409b81c707661c1456d8356889f051c39143578426000c3078a1b00e6199c3a68a1f0c960d5c32b8739126216d4aad8a18889b09f422692cb1475113613e81370a9e113496581c715b6286a226c27d026e071c6378033071e1fac16883b30772127c0e180030c1e07143828437089a1924109827b00b6113c039866711521d343b8864f015e4a847258e3d00f2091c13689b28c9310dc1d983b9038a16cc95086490c8e08dc3a6899e8b670ecc1dc860f038a266c5208b3f046d113e21b80030c1e0714109805b00e6199c3a6864f2542392c7158a49043216fc39c444d886e06e4aa0849f0c26001c001860f038a15dc2e385b309c654ec42d8825089a084c02d80730cce29143a687cf0c9e0f24227444d838a113432382370e9a13ee4cd8649133d11362d98603093e0714950899b046a014c227844d0792108427d8a27146212d41e58a0a84fb04dc019838f0bfe1fac16883b30772180c24f860f038a1c1446c88dd04fa22fc11b82350c8e118433188d10e26236c2e385b30fea21ec33f47f5838e237c637849f157a22c43f9c30d032509f60e388df11ba0ecc24f860f042609f43f988e10e9a191c3338683096612ec438867b11a6) (ReplayFast.packedGroup 6 0x2a1a04bc13710c618245928097026e218c30480610c2603bc2b8856f0ad20cc415c82b30e7e1af2198c1c300c200cc2d8819f05be4f6c09b88630c12184c360851481df1d3c0778003012e029c01985b1011e01bc9ed813710c61824030800714b60d1c2b5925b0b8e059c19882b3069a0174446884e869b00dc001806f03861cdc1a68517133223840e98df68b8f04dc4318609014e00cc04b85b1011e0d1c2b5925b00c2296c0778037000601bc9ed81c30b4a119c02e8737069a171c93585179252262c4e989db119212bc06c85bd004e145a2e3c6191c1516c60538863026e001c001849d0b4a19b22c7c8e311de015c458434d8e6e383468381151c050d1e17d80a681df025c09b88630c1215cc072c0ef01c909662b9827881df018430981c30ea60b7c37140e5826e218c304856d0ae62b7c030803314b6163c30986c1147a277449b8a2d138a039435489fe812f029c9ed813710c6182403080330c26070c3078147089e09f41c783bf04de03bc2b985710ada0acc1f8925b0d821d34323834d05be06bc28886e300f2025c446866f0cce1ca40298a230b620d1c54289dd145a28ec12c8680868f266449e82cf18ce2da4156834713b516c6309813710c618242b981c300660e3c03082df0dc615c42b6925b07e22ef4516858f95922a121a6c199093a55140c140ef956204dc431860901de15a42b78033071e018413e83bf04de051c0a480a727b604cc30981c30e0a0664047809705be1b8c9a3866f0d1a31bc372858f069a24322c7c2fd0b62163c4cb89f3135e0d241b881ff195916c64ee898b13a2268c4f289e11192276c1a483730b8e16c42588ace869b184c37188fb044a1ccc1a647378386243447d88530fe11b960dc86e481df00cc13e844f028e029c09b88630c122ac40cc87370aea1adc07747378ad60bee337862881df04dc43186090aea060c029866f038600cc1c7806105be023c03c83bf04de04dc431860905f61bec3a68647187203bca0486810dcb06dc45840ef9476245407786e48d031d94340940910ee231c05588ca8897160c3a78a5b0219029e03080331576067c0538129957a0efa053c3b500c22aec09b88630c1204a42b78573014e071458e8033033e09f43fe87370472513492c80030ad6496c2328071011a014ca9f83450386066416f807923e64f6c09982fb1492184c3618775173e112c3cd882b12c6277451f8a2d138a1aac4ff4963943e275c0a089d28eeb24dc50f89288e6f15bc2b5925b0ae6000c3078231109e198c311803b01960d5e338809c814f04dc4318609025215ac019827d0ffa0cc4053836f06160ae213ec36d089d029e58e813710c61824094856f0ad6496c2328331068a15cc8f9813300061c143fe807506de09f439b835705721a8c53b80a701b22972094ca1102521a8c30981c300662aec0cf806103320b7c8f993db026e218c30485490e0a2af419b83bf0fee0d1439f81490d7e1af42b685690eea07ec4b18629289a1cdc1ab827d0ce2170c34682fd19a11dd609b88630252184c0198abb033e018455e83bf0e7e1dd435e4a118252184c0198abb033e018455e83bf06d60d8c35f4129857204a2429c7931c1a0b2472b468d8c261b8c0e181c5147a279c4da89fb133a1fc40ff87930e663f42094c12910c604dc304868d0ae218a2346cabb0066218c0cf81c300c2066416f868d089e47cc9ed81370c12284c28ac6130dc614542ba41298066018455d819f10c6184c0e1819905be1b8c346844f157a0cdc1df836f23e64f6c09b8609038a19c4508823923962b1c31781290ad2145628a8852942319c439645158a2a284255ec0030c1e095c9e5468d8c1e1ff41b683bf0e9a095c3464abb826e218c30480330b062ac407e8124956300cc2c1838f00c2001c543c1c3048309040864a6d8b623042535c8e1173e23da092c007021a51f42b9812494b7070c90448638bca00ca030c137006601844318571142d218e03081c7061a18ba34ac1e9117a2f6447540618d2a00cc1d680070bca03cc0e3886300c1225e4e1890b126a23841a88a5d112d288e0e181c51d7a43cc4f8899503fe26b250bc5e50c111a560e38695063201823ebc8f71216238c3eb89189423001c0868a3d13ba28b44e286a915ca27fa34ac0070602043430981c70dc60c1c9ed8061026e00cc2f285830c124d1c34a85690616214c28a8a3d13ba28b44e286a901be27fa28ac58f13ce26e44ed86a901be3dac77885151f0922362498b1c90a7001c08686130dc6070c486891711ee242c47d87f10d521b2c8d691bf0a1a214a34ac1c7142a018204acfef17be3b52030c1c707660ee41d681370066001c00181c50e0a08dc04a8a110e9e1794338866f0d2a182418083070c4a152408680f30b0604cc9ed8149028e2c7404e8ce9111a06dc0308a1f142d01864f389e113aa1d8c03089d6943f47cc0e187f10f2603bc7f78faf1fbe22845c2488d800e04348f981c5121a240448388fb044a0f843998fc88d2b04dc0e38a110c5e1a543a78095076600cc309800703861c142f286710cde18248f985490ad251bc50f81330292113c58e874d08ca1b0417f810d111a288c524c90d14aa1fc2511d1f3036e296c50bca3d1472288c5248a1694b706dc0e187f116c6163c4f389e113aa29263b18060911b001c086888c943f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188c0fd8287122a0ed4479876506ee4894549845d0c961ad404b42af82ca016410b8037055d04de0b28059042e00cc01b8125026e0abe01985df0aca182424f81c70266059430980070386000c30787050dae2a6c3fe86a3167a1b0c629868f16f22b1c0fd86650b3e13dc491899f04de11b41954217806615942ef82b90d724fac36b8b3d0a7904de2ef85650c12127c0e380370dca04dc4de89b9124e231c15b82f100ae05566158312826f071c0998037026e05544978057119d05562ef85650c12084c02e84b3097a0bd424f86e50a2a156c0aa802708861b5c5e54155869e04cc45a88dd11a6035c3b285bf0cee057446d85b70b92492c0ba4137869e0bd401b81c302aa14540da802b004e22f445a81fb01ae09bc09b41b5888633d41528cf082ab0d3c17a81c313a624bc46780d704f604de61d85bf1be60b1491240598266059401b81250386071438281b5055e016490b829507660c1c11a8329026e283448089d3125e233c4de805701ae16fc2d88df2826f04940b28705026606d41578059006e485c18381c5052a0ecc11a8329026e245c46f893f042e273413d8154826f04940b280370e0a04cc0da82af00b2485c1758307038a0a541d98235065214541aa85c70b1e23dc3fe81370d4e24622e3c1c3038a009c45a88c701ae16fc2d88ebd1be6086c78545bf838a37dc787821b1e6916c616482cb0079145647d88c9125226e406b886e86ab145422185590ec61b941aa88b111c612bc18945158386071475e8d6b043633da221c1c51ade365410d8cfa86ab0b24165947e865300dc0e1898b133a263c3fa898711de16546928d271a560a9c164877280b300dc37281c5130225c44ba88eb117a24843b182fd004e12bc189896d00b208e2189c1c306aa09ec02b80b319ee2a2467d40598c8e197432f898312ee16fc1ac865700b22fa2157c1652a25085e0e288df127e016402b8a1d153a26720dac62902cb00cc30787d50bbe158c30484c10cf600cc2ef85630c12071422181650332066c10b81c3073609b20b2c5b102ca0c4c01985df0ac61824260821718de0ca422180ff0c1e000c3ea84bb0862127c1fa81250c260714382851511561c8c1c794eb00f202741d4953d0e9a01740da86a30d8229845a787cf0c9a13dc2e38abd0d021aec1df8a6f05d6275415789be8a2b177c2b18609076a0ecc28a9259032516c6189848582fa09f40c141658626085c1948033088603fc30785df0ac6182425d84c10c261c4c33186bf02ca05240be4165838a08e430780030faa10c402e816507ba11744578dfd1bf237fc21e899082cb134c0b24313800600cc2ef85630c1212ec03983130982183c331864700a6085c637844301fe1b9424f87d5071e1c4c24281ad00f216c435d9409148e2454513868d14351aee37288df1162234c468868d8aba17244b346818b8e5024469842111a1171e5138421143516c646d9409148112161c7860f038607140cc844b822e19ea1a9c2770506230a189c0030066177c2b18609097601cc038836909821f5430781c506a5085e307800300661f542ef85630c1212ec26081c5042e01c4039836906260d4e11b82850cf50c4e0e3803311522a6a10bc0330c1e1f542ef85630c1212ec26081c5042e0ea433d421786a60ed40e28239038e0ca4019844301fe183c00187d50bbe158c30484bb0862130438286d715361a8c33d80bf0832103c667862727de112ca7f813327d62cc40c1805d10ca0c4c012821686a7071411c81c7065200cc22180ff0c1e000c3ea85df0ac6182425d84310982070c28a92590dae0e3c54d83bf0d4619ec207873f0da2112c0cc817d00ba21942d98313038e00cc2ef844301fe145492c81c50472183c00187d50ac6182425d843109820e3c54d83bf081e1cfc1a9844a865300cc22180ff0c1e000c3ea85df0ac6182425d84310982070c0e28485038e1adc331953f00e60ae452793d505661ae402e835b07ba1b5c28a867b24b20c4c22586d103320ca41a9d45709f60d4a189c1c519f20c4c68245158ac610643044485890a00cc30780030faa177c2b18609097610c430981c5071e0ae428a86bd289e4f5c36745158066177c2b1860905721d3c30980070d761c4c270840916f112162218199033600cc30787d50bbe158c30484c103860714527951a8897071411c88ef11d6240c22588b088bb238453589268897016c53785b2888700cc2ef85630c121d3c204854486a700944684137923229dc47141258066070c0838442812f2e0422e874c80c312141f74033806601843a78a5b012e04dc4318609024a17121a6cc9b22c64bfc84843478572243448b88f71202246448386a707c2326c8b14331946a24fc46f899d0b7a4c0a15bc0210056009c4b788c705264962072c6eb05fa51ea053c38f0ae61b6407940978066029c1c78061012e0da41df828d089e197409b88630c1203942b7862c81cb00cc053838f00c2025c1b483bf051a0d4c22740a780c200cc00380e5089604dc4318609014e15a42b78061012e0394a9f803303324d1c1984241958e18ba053c0e500c200cc00381c3014e066c12040a7812e018407280a700660fc42d8808f006e2b1c077c66f0c59039609b88630c1215c41f88573056e039204bc13710c6182404b80ef056f15cc15b40ef800e00cc04b819b00c2) (q (ReplayFast.packedGroup 6 0xc33681670a4e0d8419b849d060e4a0c360874c84fb00cc2ef8055016e059425c81f90c12158409280070c2613842b385650a921f541fe81c30006183c0e287050e46113c35e85110cf20cdc02c852708ba12743378433250601ac13e8aa321e62a3c67682471d0e2bb4740427d976e27f44e141f98c12159c13e417180b21f5c22e86130d7a0abc0fc8bb702e224d20fcc1c5156e2a8c1ff8219124e250449f86a90e69059605b8055071e00cc98f81250bbe0a2c9928297102a07e40b2428b816e01541c7812914b109f606380c505262052094c1c3038a0d0a092d4eb016f00cc13e81250ace158ca2680b70aca1584309862f0356485c36083b315f21d3205bc03304fa15942b38563024a513491d803304fa158430985650d7a0ae405b85670ac6177c1c78b490c061fbc2a48055011a071438283b305d604a4074819902fe0cec22e8a0f188e27f455b8aa3170e0a9c0a84129806609f402a85df071e2d24047874f0a8102de019827d00aa049405b81c502522be411b4129806609f42b38565024a158ca2683b324750496019827d038a049457c8238824b00cc13e85610c26159409486bd0bbe0e3c5a485630c061fbc2b38055011e000c30781250572121422e836f05160c4c38f84352aa619a439c9533131e26544ce89230d8a261a092c03304fa1584309856502521af42ef838f1692158c30187ef0ace152409281c30e0a0adc02c828b065623bc4c5899f132a2674491898705e21a9c87982cb244d0cae019827d0ac2158c2ef86030fde0e3c5a486130aca04a435e8567056e0164145845d0626015430787390cca0a5c2bc83bf065307e440a4313838a3c34551934113850abe1578986856f113c0c0428b8c261af402c828a825300cc2ef827d071e2d2402a808f0ac6180c3f785670ac20adc189832902520db41b3873f051711741454329838a0dac3e94313856e0154047838f06260d9c094431380aa023c30780030e2610d438a80330bbe09f41c78b490ac6180c3f785670aca158404681250c261b042428bcd08ba1ff42e280e90a5219ec32e8a2306260b2c4f388fb1372276c3548772856f0154019827d0ac6177c30187ef011e183c0018713086a554c38a838f1692159c2b285610a9202340928613038a0ee41d982eb01961f4c0108815060e1b042428a2308ba1ff4594828b0b8a225c5e680e90a522a8c11281190f1647f415b82cb06273c1c7ba85871ef90ade494930913a10abe477899f145e2652145c5bf170e265213ec055011a00cc2ef88b90c1105960038003077e0cdc13e816680ab00cc2ef816500aa03fc2b38609051601843a78544852338ac72982a71ce90a2e019953700a902b605694090efa282c5188a1b1042219a10bc8c72812272a057c6d70a8901560b280330bbe015405783650516071c2b282170c120e3ca7580bf077d0a2e0b28037015e06ae87e923a826f070c6f38deb059637ba08dc0030cba196c03940af80aa059401985df0c2602bc1b6811b026e4fac12086c10e9a06ac57c86088483159436b8b3d16f104de02a80af06da059401985df118204dc3a681ab038e2a6a0d5c6930c5104de01980550bbe02bc460836d02ca1ad40c18003026e2b6c03941378cba18a208dc055123e02be02a8165006e00cc2ef86130386113c05785610c12046c35f81c729d602fc0fd8c528237113c01985610c26183c0be8b8f0a021c8c47883d8815f00dc019861303861b0c0bf83b5076607ec09b405582ca00dc01985df0006071402a807100de025c148865f097a08dc30483b30aca090204bc09701570a3431640598c261af415c405580aa0ae402a8165006e02ac02c86b70c5d016601985df00b201540578165006e02ac30980030c1e1c8ca75862d02361af4453944f096e12f4218411b8aca182433888b8815f0714500405580aa02bc0b28097806e070c31481c704a9015602c80330bbe000c02a85610c1212dc1ab94ea80ab0e3c22e8055042600cc2ef80970c1212f402e868b115d025e02c80330bbe06ac07480550426025c09281650a2e159422e82f1172a046c3c591fd04260cc42df925b038616c4785801f1e4902be02c81650066177c00183af035a02bc14a828b013a12dc13fc609036b159431740af80b200cc2ef83af035a05943148565017e182202ac16500aa02bc14682910c59015604b8165006e263c45f89230b2a06d405582b900aa03648d78994836b248c3fa805580aa33c20aac0330c1e1cf418592330cca158456540af82ca00dc01986130386183c0e28239046a2a7c1d9874103f61c8c0578137953618ba057c0330616314c453409780b2059401b86e5024a00cc2ef81c3038a1c1447d89011162238c04b88ef0472191c05788f705da0d4409b8235153e0ecc3a088fd03f624641b888eb0ec2195c13f93e2826f09bc1468285052223ac52a84f1122902be0e28363149e08d204bc901116212bc47180370dca015c04b80ab11d607a417781548157070c1838a4f03f5025e45888e300ae09ec1098901095e00dc37288f7036a07a4475809724b20eb41d981c7035a22ac48b807911fa1d8c05787710155025e0e283b5050e22ac11288fd0532390202cc165006e049401985df038604cc02c81c70aca182410b813711f622c447188f705da0d44157821304f6015c0da81e911d6) (ReplayFast.packedGroup 6 0xcc035826f8faa176c182406b806601ac13784bd182509be03580230066177430481b5897618b2035c02300aa00cc001806b02e206d42ee81250c5906d6001805515ce01ae035828e826f0dfc57b406b814a01ac919860f000610c402a81c3038a127c347874f0cf61d5c8e386d1025209b4170807304de06d41388947132622fc4cd899113161744559813706f21eb402e819502660602138cc63043608746f641b5838a3aac7618ec5155e37a20c8c60f0cf613140b24179843608847624155876a05fa030c61d183d008e02a8033000e070c00181c50bba1d5c3a78b5d0c12008c143867904da17c449d8061061a04242a24023806617743048c3300aa00cc2ee86090d9a029403581550e9e2d743ab800700061f5425c84b3090601cc1ec93270a8a04241868191077e008c02e8179115e05f600d801d283905e64c5898502f204da011c0a506be05f42d180228323001c02a8b5d02120c340fb8130814b00cc05285dd0e9e06441dc8342832302940da8055006617743ab874f06561822052c0a5057206d402a8033000e070c0e285fd0ac2159c2b1845d0eae1d3c5a9810904e200dc14981910cf209b42a080b527d605f20c8c06b014a0ae401985610ace0d4402a834f04e200843a781b50eae2d4c22e856324b60cdc0c8827d068a0ada1a8c98711de037c4ca434f836606dc4734271800e015401985670e9e06d43ab8b530212029415c856108ba158c2b285fd242e0ecc314817f0cde4fac2a041918e9e06d43ab8b530066159c2b282b900aa0cdc4a789b9139a23dc4d0837901d61d8c1388190866f001c02a80330ace1d3c0da875716a6042405282b90ac211742b185650a9217f4001891d006e0cdc2cf851f27d605f448f8c1700d20cc43e8834f11f6246448589030ff623ca1a7c0df12b6276c5028a21135a28dc1bc80eb094602041ba8c0c85ef0bdc57086a513990d0e1ca86088677071c9d0433785f615020b9c1c3038a0dfc5a140a580aa05cc0da80330eae1d3c19b86090aca158c314803302e601540da87570e9e0cdc304800716a6159c0848003038619bc33880a106760294061433b9d16186c73e433786560ee41ca432b8c062d4c00381c30006183c0e28395061a04241958b3d0a890cc63b0876314950cae3ea8563024a182404d84c12a3506d601985dd03690c4e27d8a8c836b00cc0da85630c12183c00187d509821d3c02a893b0cf6471c1ca42f78d562b8215bd3eb02fd0abe01c8507017b02f456241b5806605cc0da8c530c110a2e797861d1ed509f60038109129e26e44e188f701d62ef20bcc94700f622fa092c5630986182208cc2c90cb101ae019812500d6158c2618c12818725444eb8081134502960e98f530c363c8a035c119024a0a2c061803300d618a42b28c1280d70464092828b016a09f401980c30cba05cc30485650ace019c2b0805908ba184c360806b164e1524010805300aa2be4548835d068a19bc0bc89c1129e26fc4e785d1014905e61ec82af02f23c447278f46855f24044978b39140905e653281790f361e7c3d3876f055e256c4d68a2113e202042e88135187d0abe1e582ae85170a2c56382970766071c50a8a9085170464092828b04fa02e4019862f0aca0a3e0b986088517049414780550066000c36680a10bb60a2c30442af85ee2872147c28f0c1e4c9406484b90cf50a5e56381c70c510a2e2b2828a824b00cc09285630aca159c01b828b851618ba13ec1c3038a09f2145c5630aca2b1c57c862907662a42092c0550386000c0e281250cba0dac0b8827d0066183c0e2867b0e9e1f543df879509661e8c454823682e3026c24d8c72824b046400181c502e6182409284bd17f201c41b4868b046d04960b98609023201540e180030c1e0714092864f02e212cc04d844a82e3000c08c8173024a07140388369046e1e8c30441258c1e1184331411980aa070c001860f038a08e408c865f0cc205cc0b881250c12146404d867b04fb0e3408b4171824a05c2120c5250c1105ce2ee803282e3071411c81190cc2184c307828f097e2a7c6368608824b071411c81190cbe04940194119838a08e434481c5047200cc30783a90232176c33d41658ea22564469807b1355046601981190c1204962b285630c5104660e282390c1e198c1b587a3046902de4a988cb00f6269202ac27d00aa00cc2ef80b7023207e426183ef0c06059409285a30e9e14f2092c60f18ea2ec433d4119816e53ac01981190bbe015430484c302ca168c26282410c5104660298165016e00cc2ef80030c0615242b085650ace158c92d8125026605242c180e9033605c403a9463004220543dd845d0ffa2c9c0b981191206245c47188f712161b1448041738f164b0c8fe889102e6249c49f82f7126905c605b858300a601540358165024a052401985670ac2158c92d827d163a180c232830b0572117432385a3026615942a480b700aa1c14074828b264a2e9c01087d702321e2c45191fd02e10a2e02a80b7024a066c0948a5904fb02dca7580330bbe015405b84b90c1205942d287d10a4e14420b2c0b700aa00cc2ef816509721f543048565051609f49928628851700cc2ef8055016e059425c81f90c12183c0348511189a149c3e8427d8066177c02a80b702ca12e40fc80c104fa18242b388150aca15840928613000e))) (q (ReplayFast.packedGroup 6 0x13842b08023038a16d45758aef07dd1dae4548023038a0aec0e1901d15563af2167c023038a0aec3098007038643848ae89410ed650d47ec82e522da0b3c4e8493d926e184c49e89410c2a183c0e28aad1152008c0e282bb03862aac47049419152071481f8325222d24f649b8023038a0aec4fa861d1152070c870858b203924de01189358bae16b2478d25b07ba158c3ed4341925e22a40e28aa7064a23c41a0492f8046071455c907e925b0ae40038003137613744f9814d01da32f2494c5850b164102490c61d0b6923c6156904491d70ae401181c5057616d4473c34d1375238630e901c91a7187484848c388c6527245bc61d1e9122d64548023038a0aec805907f1556424a454c023213a228e00d8f54912f184c00381590a4604f408547fd83861ff2446c88d112e452481b489786420c7c833488da23645e419290428c17161430e8d410c163434a6a83d1057e350c959924f07ce4a743f3460b8c3a35040e1858508e6141421484e51036226c9ff8d4707820f743058b8b2826350c6a78321174255dc6a8460b8c16353c23188968c1722a46a088a31a86182c6a484730c32354c34f869d0d2e35346aa8d510b0a0c84350c70b23ed182e3058d4d0d421a6c6aa8d510e2a34fa305c6110c26182c4468d55245a053c6a948a98c3622a2457c43709ca109c455d20d251522a66a9869f0d3a1a5c6a68d551aa2161439387d71a411a0615386809147215402188979a7e005c679488da7fe351c43bd38f2776140c23894ce90e70674304486f8a66033c30248699756518a260c4c10c111ac634f86b10b2613823bcc04512b9097e068825f0ef11246191829c8903120424844c5898a0272432c0cf23d9218e02287c290a70aa416d431da9a61f0418e478b8c7a10c4219847f0f1520a601188288c0b18140884851846e2cd411c484f89e61e2a422cf691ede1c9c7b545b58b6a4454a8890308b6b16d43ca832522cd16d681e832120b505b60b68c4489b713dc34d84da86b3023c01b413986b216d409c8c5918ba05da3cac323063e44e229bc5370a3e11f44b54537a77a147c4b54411882239cc10d90c08823087c3ca8e28880b1f546ce42418a6e09021c5c4110c1106fe20281be81970e2c06593e7075e327a41ec02324e518de31b845318d222da26cc02309b1208638491228097012c4964815908a05d23fec69b28251fee319872d0d12098c1d447d789d60aa441e47d3aa822d541f84469803e11a23e7c4d123d64d723ddc015002e003469247a38c363b3a3cfc589064a4cd23cac221043a39223c5c5930c111df622986088eeb41443b9c773064a0c8481d4773a46a40ba384c3210231122e78580171be50ede2458709076e08ec4094761843e086c8644753855a2f023a8c61b203d1d368898ec9048e43720bcc2711bd205e4755474787de47cc29c87da8e7f087c10e8e228e7b10148ec466b816a2d82173c45705ce0f7433584fe8e73161419095d90642161499a40b1851a02c2054c36900da02a4924473780961cbc2499331014206942d54735a126404485c81131f4d1cce2b486088e531b4433d472385963dca38fd48529c647ca07bc50d01ed1c6e01192668e2b0a9c2e3470f80a2215237ec56718d11bae2b284bf18d11b3e1e1927a805b00b447b800a8d8b08ac02194c48d77011c05041d78602075a35cc5630a7d1a9639685f905a718cca3041ed83da076a037c06f00e2084c16941638bce058c0b44693a3d23674a0f856909231244304464f8c9e1a4650186088807100c28f83f08d17003c6b5468186461c9c2c595f48cdb161410486618f961f9c23dc47b2915197e804814f202101de03b87468cb3123c30446578022005c67d464f880653da326c567289906a6a5381a90bc647ca325c64b22ea162c8b4464b8b0e16248b745c986aa00e22e3c21d10a116fe23883048b63005c72d45a98022351a2d2cc0309a1168e9ce94e48b3f4d84927459580363d822c7c61b215116060078d708af300446db4381870202622add3631ae1152e9968f108a8b10dc5d143fb87f6083a2a0c6910c55149e2b488b28a4b0e1ca0643d794e60f5c72083231c99075e14381d703f50b7616e811085b70c8439382da8417175c10545178a9629b228ac3c124cd141e25b887285430e6c15045018aae1602278c0e91c7112be31993cc873703a4abd42f789ca0bda121c39b0485129e2538aa4890b179455f446d878a5732230cbb50e1d113e1c385a888970e1c5d74443819a25321ffc00912910e562ea93b286eb0d8438d43718ad21f6a1b7c63f15a906ee1e881ba86c71bcc34b86bd06ce565a1abc0cd021507ce0f986fd0c550d5611c828d10d100c626180312b6d0d0e000826301410cde2b286088657000442a4305800209a405042b78022003c41f87e910721f1c004800700020a3c787861927863c749338f1f056e0afc16a924f16423c3215bd4a903be3c3411f948a851f003c30e826f80223c2a0c8c5d50856169c06893b2826f19cc31440a580d211ba019c61d0c3644da011c033004602942b286130ac21b0435e873f0ac643f4159406b863e2a84102402380461a3c14740558386071409b40238066304c011841904de17fc03580790eae070c3a780550322471c1708033000e333c9e985448047008c316426f804609bc019406b8046) (q (ReplayFast.packedGroup 6 0x7143b98b650f161f6c512896100fa236c4068081136120361c681288fb7008c42c478b8dd603640118613000e24d4271477381b2008c49a877287330e644d74781831e54523b9c6eb0e9a008c309800709c624444b080eb290a27823a6c613000e2cdca5384e28dd70364a7584d387c6008c2d781f9038a0aec003800309a627d426e85fb02321ac42c585891fe61c2476c46b18d62161c76f81871ffd1ac676d81871ff1046601181c5057616bc4fa85fb07c607e43588f9b02323a9a358c6b11d4a1c247cb46b18b0a3e5408c8ea28bf7008c0e2851f14f240e228fc1c5101a008c0e28a7a89a7008c2d781f9038a10ac26983232282451c7e98ec70b0e061c4b044d388560f8c01185af03f2070c0e288ed20723e348198e9d0b0a0b24512896113c202040c78a7e885707e4011831f06422ae400d8f0887c7008c2d781f9038a0aec0e190231d7a27d41b8c31f2add036601180030c1e10d406c85d70b550d065b982c90b222b4a06cc60f000610d4218859301b21f6c30484bf006e071425e81c30c5a1a1c61942218d2a343206cc60f000610c40118613000e036427a84df0aca1b0435e83670e960acc32d8b9281b307145a083ef0046183c00184350b26225c06c85b50c0607e40e182b904423b5414c82cf031e0e2416f83010076554434a891c859f2d1c4eb42218572183c00184350b26225c06c8b410046134c290822108ba05fc1d5875e8443070c17281c507de008c2da81f903a6275c1f189d281b32d041f7860f000610d40fc8023038a0aec00381c313d605344f780d9057223ac4dd83e113e6134c29089f105ca037c0e989d081b3180c0fc8023038a0aec3098007038613d426f86b113e2159417286bd13a2247c0e980d9125507e601181c50576184c00380030c1e0b3c2fd81f9047e08841b88341086219ec25e85d729d618242d588e102b2225c26f84f512590d060fc8371044217ec1678023038a0aec30980070386000c2ea83950b561e2c26f815909ea225c09e82b9125a0d044e288f7129e03b47da8fc5048e3a421b8c2cf0926088400386130bf6008c0fc823f085616ac26f82cf0c1e57bc0e282bb000610c404e88e106e212fc4f589ef13e618241f084f511d510ae0018a70844307e411f85fb059e008c00185d30b56147c2158221090a0282110c2cf0bf6147c21581f90046174c2d584d3047e001c307867b097a1bf4358875f07560eb415981f902fe1174110451f8046071416785fb0ba616ac269800703f2070c26a861304921d3400e822086a30d4411f81ff044a0c5e4f880df137508860e181c51e6a3c8c1238e7e83f317ec1678023038a0aec001860f03f20c5c2e9851f08621bac2b2863710660882375c5fb062e000c167860f0a3e10c43758adb18d11bae2fd83170046174c2d581c5057607e44d2852107d9147e01181c5057607e42fd83170ba616ac26989f10c26001c12482cf03860e543ea847f13da27ac30483cb0a3e4374329c61d229d056e0ad8608844308e44c6822120fe194c84b4221838a0fdc88d82211c810fde10e821b1ca50c5e2fd83171926008c0e282bb03f227cc4d282cf0c26001c001860f0bae19e42d5843113de137c1b8856b13d61df441983e1148a0f9611c898c862f008c0e282bb03f226942fd82cf0c26001c001860f0bae19e433885ab0862137c1b8862883f317ec16788a90046184c00380030c1e07142eb85ab07ca134c12487730f0210c40fc83ed0d621b5c56d41f980060b3c30785fb07ca071445486130046175c2d5800709a609243b9878108621214a13894b062e40b475f813502ca249425f806903f10c5e0e288a90c2617ec01185d70b56001c1f284d304921dcc3c08003059e183c218881107de16d44d383f7090a509c4d68325062e3a7c0b284bf03f21bac03486fd136a249443f88f28f03008c2eb85ab09a60e5433c87d5135226b41e589a687cb17ec01185d70b560b3c30980070006183c0e284df0f0216d447084310cf226bc39983e5134d1cce25a873291c3071401185fb0b56001c30984df0f0216d449782cf08560dc4494877d1066238444683d7047208845ba4929838a008c2fd80070c26137c3c085b509ea0ae41a08ed491c3008c0e2877d106622341eb82391d9522d601181c5043608741eb9283111917ee1678003116a20c42fd48b5859e10244548023038a0aec0e188e10c2a184c30781c5116a27d41928aac916b070c2c4861d21c517ee16784091152008c0e282bb207a16d48af858913e9102630980070006183c2fd84e2859f22a401181c50576184c0038409127a0b3c3b588b511fe24a481e8aab222924a6309800709c2158444a48b588121dac167893d1152008c0e282bb125227d42da848311520b3c49484090ed625043ea81c500460aec4fa8937116a1fbc00f87729283071449e8023057610243b589f50b6a1f4c49bc4090ed60b3c49e88a90046071415d8613000e176c271892913ea12542da476b8046302a167c93d004645744a08aeb0b5a0b3a204c023126e16bc4a0876b0c3a10224a0c0230b5e071415d903f1282192c4fa44099152008c0e282bb0ed624a44fa85b507de47cc2b184090c12090430d8b16926f22a401181c50576184c003893709c224f4167894713de27d42c58421207a27b4575837107dd251e003861309c6) (ReplayFast.packedGroup 6 0x27c209ac08100ae008c0e282bb0c26001c001876b026a10ac26e89f5134a06cc2e5837b092a3a8c7538195189e16142bd87a704c201f447f817908aa1f54750849f097212dc4f58801119627e41fc80f8892b125409a8023038a0aec21589a500ae02dc12384b907c601f422a44958046071415d80570ed610ac4fa813501023a742fd80b700fa12e422a442b80ae020401181c50855120e19082471d4d10ae0bc85b5079f18740bfc1f90046070c0e2956f1d7905e624a848308a904d633c80568117299c1f1408180ae07e401181c50576070c040831f011604d43b58455097253ac56e892b02f202dc368817e82f3008c0e282bb010207e418f813500ae1dac0458455097212dc4fc84b313da53ac56e892b11960b44a4d898c826b022c02b8613000e04d40ac847f0c1104d604581f901020c7c01181c50576184c2d5830913ea18242b3856d0ae215cc4f989f113d6496c4fd84cb29d62b74495927d026a1b0435483cf2325022e2f08056810307e402b8023038a0aec040842b0ed6022c28f89f50646127422a85e315ba24e493e81790269127601181c5057627d425a84b314120f6450c83cd0ee91156304849d0ace15c41f8442b8102071475e81f900460c242158323228e1154304856d0ae2496c3ba87af00261e2c0918bc888ab123c02b442b80ae020418483d5038a008c15d89f50cb2071404080230576159c2b6857113e627c492d89eb09960f3c89243d58baa1502184c0230006183c2ff85ab2a75020602b80230c26001c0ac807d0c12020423f85ac8103015c309800702b201f430484b30046071415d80030c1e54ec270874d15ba022c0408135263649f4184953f0a3224ac4918a4d111904d64dd894f0276271a045c1f90046071415d9579211a42142c589f4810307e401181c505760a94040832313ea162c79d4081804629f203ec613000e533202bc1f90046071403e805708aa0204abc831f0646022c3758959026a24cc93e89c102f30a947a2408188aa05e402b808100460f5421585af0bf62892215c1c5201207e4309800715e210ac4e08c370a5e4402215c2a51df10f560e2807d004610ac2da81f903860c841ea4455838a01f4011842b0b6a015c0fc8455097a0c84753847320bd12f674e84732065115601181c5063e0c8c8a084731d8d10ae0bc805715d647cc2ef853909a505e602b807d010207e401181c502f210ac18f832322823b1c239879515f6114e6678608885705e402b807d0102008c0e2842b1d3a40cc80484730b6a2bec304934d003e1dd2215c42b00f905e601180570b5a01f45128179030310ac2fd41798046015c2d6808b144a01f40fc8613000e070c0e284e109c605e481c8ea72056091c4d580810046015c2d6874d000e184c271807d290a0fb440685350f1505e6011800700061c1c51594852636239414c89c08117289402b807d010207e418f813b0bf61d344ac40578c1e000c21a808100ae175c2a040578c1e000c21a843100fa020401181c3038a17fc3018455097a12fc22984bb0b5608e41eb83ef0b6a296436891c70f4a06041f6838d0be20abc90a85350ef62dc402b882480fb020401181c50576000c30789ef011610c421a807d134a130437e854108aa114c0bc83e48dfb022c31bc0030c1e175c21a45418046184c00385ab02b218220bcc21323e6000c3078431038a115425f8453097605e43bd44c18006071437e85670c6e115425f8239119626340bcc07f02f101f63078003011610d42188023038a0aec4f7808103861b443d8898d000e000c01181c505761e9426e86130bae0e342d5812902b2232c419877d00fa05e2045c023126a53ac040808b0ace177430484c10ace30cc30444c18bba008c8e383ed071a1b5c2f8819281171dcc0e280070c26138ca7584d30222070c36c808b2a2a027c2a0408b8ee6020401181c5057627bc4f980070c26138c4fa91f301160f844f585710c1e19ec3ac84c08ee7020400394eb0c26138c26981110606070c5a5474d8c26001c3a680ff09c5020606c80808dd7008c2ec85ac81b3008c00394eb0216030ea4281088103036401181c50576001c00186eb01860534040893513e9020600380030046071415d874d09ba27bc3b989a5010220447638e9d0b163b0a408c023038a0aec4f7800700061d3426e8773134a0204309857709c6216443f89d101d6204444bcaab1d2921fe01180070c265214271485993de269404080231d3203aca4289d08ee715dc00380030046071415d874d09ba070c368878113a203ac3b9881183f2001c0e18f9505423a3423994351f251dce56e817f1255030e375874d01b207e40118007038a1dcc2bb878b01861e044068ebd0592275c4a8813b20663a7423985b515d650d41f6480d800e184c2bb84e309c215840fc80230386071418f832120be3a9c81582c913ae2544210847300fa27542da88c9097e2e323c0c1c3038a1e02061c78b0aee1d340fc8023000e070c0e28811063e0c8482f8ea720560b2412380c31356203417248118f16001c309857709c61d340fc8023038a3af4164881106463a74a4280c290231e2c0fc81c51d7a0b242bb874d0046001c0e191411d8e40e4061813b05ca2564406d43508e616d23c5c1f9004607143c5831f06463f4a3c5c1f9004607147c683211f351dce375874d01b2)))) (q (q (ReplayFast.packedGroup 6 0x27c43ad86c70006028c0dc84b12852145c29489f2805307140fc8023057602bc4e8802704ae01ac3ad87590c26022c05d81c7077e0d14075867113f21d9406c80b7011a232c0dc807901da25cc17787ff058a3af400380a70c12183c96580f910f621f4014878303ce27ac97884bb00a6086c1d483e481db255c92c40eb8046071415d802701b20234465806b0eb2184c057875b011602ec00380a70c1202dc33c89ef13e6173433889f9094a01e44178ab30282153206cc023038a0aec33c89ef011627cc2e6806b0eb2184c057875b017627440138079000e000c26e837901e2065c3d6882f028227ac2b7893b0c11022e01181c5057619e44f7867113f212943b2806b0eb202bc4e886c7004e01e400380030dae27ec179808b09ba026c0d985d106f204944f5816f0ab2221c448882b0f4e218423c8195083e15f42d689f48117008c0e282bb00d619e43ac80270006183c2e28485267a16ac5f5808b13e902be01181c5057603644fd9485015d036636c806a815f02bc01181c50576036433c866f134a09dc4fc40d980d61d6c05780270046071415d81c3000603642e282df01420c043388973050227e206cc023038a0aec4f7806b0eb227cc2a780af0d8e009c03c8007000603a407589eb01b202dc085893b0ae2182206cc60f134a19ec139862512e502de0138023038a0aec338808d13f20a0c46540af80d61b1c01181c50576001c00194850db227cc4fd80af089617140a682d7016e0bf40db85c501d21d8c2a7806b0eb61d64363802700f2008c0e282bb134a22e430480d913de2af42e683bf068a03ac4f58b410ad216ac39b89f113ea0f8c26585fb0a3609149a5884c81d717341f081411096147206cc1b70b8a03a43b1806b0d8e009c01181c50576124c337808f0ed627e446589f509620a8428b89eb0ad227c2057c023038a0aec03586d913f652144f9854f004e1d6c0038003015e096c08580d90142026433785550c55036603586c7004e008c0e282bb000619e433889ef013627e42aa84a512e651044ec40af800e000c01181c50576137403586d913f61d8ca4289f30d8e009c03c81f905d60c0c17f814d01da26ec057837b134a02de33c867113de27e42529442815f173c0d981970f561e9c3c687f9054621aa035c0230bce07e401181c50576184c00381c300061374057867907da0e342fe85dd0bae17bc4f9806b162a138ca9489d10fe203c41658c86815f008c0e282bb000e000c26e802703f2070c4d280a101321b34249849b0cde1efc3b594e10ebe27e42a489f513a20eb41d782770b9602041cd80eb1902159c47e40818046071415d89d1134a0dec013807903f2001c00181970f561eb43c687d904960b040e789730aaa490452b814c80d7001c0e1938505c9015e15986c0804f008c0e282bb015e01ac02b87d50bb6009c23f86090aca020409b89a48103008c0e282bb015e01ac02b85db004e11fc304856113e215943ea83fd000620c40408007029a0364a5384dd016e274407589eb03f2070c09a85430e32102416583951f6e0f2c4f6413593f61b1c33789f904ee0a8205bc023290a01aa057c02703f2008c00181c5015e0c7c0bf861d106216d2057c1c5004e008c30a86130006183c4188aad0b6901ae0138057091e0364013808100ae07e401181c50576184c00381c3000604f41a780b70992102426f8577072a1ccc1ec80af029a27cc26e89ed01da27ac2a885cf095204ec1e68f911f6e3a4c63e824700d61c8c09a413b838a03641e68fc6826b170458d40af8102001c09e80d90f1604e43c08399026a071401180af168a16d209ac1f900460c7c09a40b7815e001c040813d0046071415d85ab016e03b42da81790a1a28e44af813b079d05e60fc8023038a23b418f8323228d03b6003800301da053205bc1c301b2015c0408007027a009c184860902f206040c787810c1e000c01185ab0866071415d878b07aa11643e68391047202dc4c682711d1d0f560e182610cde1d6c16f83a3860218aa150c4ad288509862b586f5177a27c20c0c6130dee1b8a0bcc0230b5602bc0038081027a03640fc81c50576070c17281390f1627d44e889f305421fc43d482cb0b12401209ccb730b22243206cc08101b10466180862e804f015c33c802681db27cc07684dc804f009c02b876b0102008c0e282bb0c26001c00187bf29d603643e894f909c20f8c09c878b09ba26944fa81190bf61ac412388968273184c02b876b000e009c3df87d129f213841f181f90046071415d82c9015e52144e8818113c102be02b85e10fa5009e02b876b010207e40118613000e17fc30184b9096a53ac06c88950272316c01380af11fe0d041f14027806e008c0e282bb000e000c3c58ba9029a27ac01388ca82734a7c02b4135890605fa040d4eb0102015c09a8179027211fc32c81c51d7a159c2b883f10c3a40c20bcc13500ae11fc339848f0c1215c41d14139826a020402b81f90046184c00381c504c205e40bf8483129604e40ac807d0c1211f4490413980462ae420f80030c1e0c241ea8433116a26c44c285cb290649244db8925002e04e20bcc023038a0aec0e189a5016e091c25c83d5091e10244fa8609204a159c2b6817884c3020402b81f90046071415d8ea70642123c23f83d50c1210244fa85670ada3a940bcc9f30996) (q (ReplayFast.packedGroup 6 0x291c52188df0962145a05bc0b70565050601181c506b60cf209dc2f715c21a9c51a4137838a3d0488e82a52111049601181c522f6470c190914a805b049401680a3023e0e5c1c4825b0cde0e8a092c02d0faa184c09281370dc50496016812503c204ec2b7813d8cde18aa09dc02d096a1efa09bc5e1072d0496016813712e212d401185e10f7e04943af41378046179c2f08137005a12d43ea8023072e18242b8859102761b2c3af8125130104ee574802c824b070c1d683af024904de01684b50faa008c30981c30bc21efc1cb80bb0cde0eb41d7943712f6049620d81fa811f12d40138023000e070c00181671516058404583b50bc607ec20d860880fb11241e58822805b01f4047802d0ae618ba016c02d00fa17840478125075a182463f9214824b008c3098125017604d6181825a824b15cc5e882af0c11023e03e808f0f7e15cc17d408f80fa0c34301812c80fb00b409d808f097201f42f08383026903be0e18c871f8101f604784b9023e18240e1813b01de0a4c0fd807d005a0fc40138023000e000c33c851102d2057c23083d9026a0eac1c48181027219bc31481250ad61bec10382b5177a288c13e8a2d13b61e4c5ef41358046184c0e182df017604d43af408f827601f407780270046001c00181c5006e023c92c9217075e0ed419e811f026e04d445c847f035e17ac0b44137838a04ec077803724b20ebc01183b5067a04da09dc0ef005a008c30983ad038e0c0404586e3026f047c3af4125823e009c011800700060d6409b407d85f60494077802d07e2008c0e180030c1e071c311807d096612e401b9259158e0ed433380730e9601ac6c6861d1b89049601680ef07e2008c0e180030c1e008404782fb038e188c03e9259158e12cc25c83b5031e199c039874b00d622e40928feb0c3a3ef209bc1690926169a015c97b121a00ac503407d8c26001c03e815a826b1bdc3df41258b0604e208fc027000e000c2ea85e302d100b62ed802d04fe3104016c1e5005902065288313130d01ae307866709f648f2016c02d0102176c0138023000e070c00181c500d6182425b84b3097200dc34382970c5201cc0e39241075e0ed40d7833d2831037e1a88225135a037c4d0410b8c3a0d32016c081120a176c01380230c2a184c00381c300061e04a5882e5031e1b6c051830102d2057c36381fb004218a425b86090482229c2a485670a42498c01b8a15040e4c8c35e9575144618741a689bd005a27344df84a905fa4ab2079c22510ae32ac4ce40f1970623ea053c1c30f7a360c0e187bd17a63502051c08b06fa096a047c1c3050e04dc0e381fa811b086c9fb408b804607140454081890e0202045c3ad07660cf2040c5db0c1201ae2b282fa8053008c0e28fd71f920c847f84027811600a401380a701160714014802301e203cc04580290046071403581e3014608ec040406b811a01ac01380030216023c44581d7034a4cca047c10b00d60a1c08f808d01e608fc045802903f231543c582c903aa23ec3dc91d3160a023c0e3830713ce26e42ae82a5024a186c42b4125802203ca047c029021601ac143808b004607140479258823f0c3452f410b811a022c01481f9000e047c08582bf05921e2c2ee81108217023408585fd011600a401181c512e204943c587471241049604580290046070c0e280e905ca54b4490411f804e06942e2410b92ee000c307843112f202342fe808b005207e401181c50216047c1918124823f022c0148023038a047c8194125a282047e210897d0fb607c4490410b92ee000c307843112f2023401481f900460c7c190905f0842175c4be40f3805207e401181c52af2051455440a3805207e401181c5179232946ad408d811600a401181c5011a18246678920811b0234035802704d6028c0e280230052022c078c3ef124103b6011811f0c51028e01186130ade106c2b181d7017502360148023038a02340e381930c5e18242058080811b01ac013826b04ae00a40118003038a0efc051808d01da18243478c53247e12ec3ba8b3500320f5a076c06b004e09ac00381c301da18bc2b286f70ae60b8407940ed8ade2292051c06b004e09ac00381c30006026c057860901460b8416f85290dee042c075c5710c5d02be2618c52814701ac045802903f2028c2b286f70ae62c541a0878a81472294035408f84762482035c60f00d602bc33d4081811e16d2035c08b038a00a401180af00d647cc490406b8006009c057802901461e2c050808100d6182401180d98a52179a05bc36700b102be01480270116029e01181c509322482051c0270052008c0e280a3011e12642da40a381d2009c00185c50141023e30e808b805207e40e28ebd063e05fa035c0270052008c00181c50bfa17940508481092e01f40354081800612dc262406b92420f8a014c0270046071415d8613000e000c03580af0eb21d6c01488b90c1202044fc866f0142171429480a70175020601181c5057601ac30980af0eb2009c01488b90c1203ec4f8854913a226941bb86c700f207e400380030c1e19f413b867b09261dac4fa84e107c60b240e789730116232c047829309ba172c0cb80810f56071c183876f13f61bb44dd408b8046071415d80af13a207e401380290c1e19f433d84930c2601ac3ac88b90c1203ec003876b09c20f8c16489f50eca) (ReplayFast.packedGroup 6 0x1d240cb85a727f2060a0cbc613000e2d04290815909ea15d20c0d50304d905fe2f285d7016505e650a8744823f00b48f989b9059e3db48b282a52169046e011861307660bfc36087488203007c87a40ed8046071456140b3804e008c0038003038a05840b4836d0679015e1c780570c12024e01380070006024a058c2cd054a26e202bc38f00460eac3a4874b005a009c00380030bfa015c27a80b127f2169c1c1816881630e3c01383ab000e000c0c1838302bd015e01183ab0e920eb4018861300ad02b613586ba81270e0c039c5d702d100f6309856d112500e62fe81308063024c01886b50072008c01e856f0c12019c5788027000e000c0e28073067a058a039c02300721d2c01686d4807b008c01c874b007a01ccac34097804e008c0038003012d01ce0e3802d00e5025e1c1816280cf00b431b403da902008c01c874b006200f40c186fb0c12025c034806705a502ae01683ef014e0b3c6a44097805a008c3a581c30c1e071401b811b010a2d3431640938de600c2042c02d18a101f60d0809a807b00b401180390e96071c01e803b00e707dc36a83be807b009c01686b700621ad422e86fb0c1216740e3800724b6008c01c874b0006183c0e2803d24b20a4c3118ac7075e4944333833d08ce166c0b3403d800618b4992865d0cb601c402e80aa807300c4013800700060db41b0815f02ce17641d34031805a009c0118613000e000c30787490e8a0eac1b6836102be059c2ec86090ade15942b584df0b4e10c432d80ec805b009c003802d0062071c01e803900e606040428097007a00e4039803100fa1adc0e380230386183c25b84b30972024c333803700ba1d143a586b5076a11740fd80ab8d2a33c204bc03d007201cc03e8181004619741b587490156182425c8096815700c401680070386159437a86fe80fb01cc0c0803d007200c40e3802d004e001c03e80ab0a320212055c073030200f401c8031038e00b40138007038a08e4042809380e6000c2598ae280fb024c28c807c812701cc0c0803d007200c40e3802d004e001c042c6090aca0d5c08686f714b501f6039803d007200c40e3802d08e2009c01180070386071425b84b3097249fc01b805d00d619245348e4b1c7a141c042925906ae04241d786db16a501ce039803d007201f42ed80310aca182425c8037096e071c0e183b504a901ce01e803900fa176c01885650c1212e401b84b3096e000c0c18073052e18b203ec031038e00f401c802d004e0d5c003810d0db2296a01ec0310faa02c41cb4039806215cc01680270046001c001860f038a00e42ed80ff0c1212dc25984b900fa01c40af80930a32199c1b0803c8127000c016803901fe009c003807d02c2057c01885730bb6182425984b906ba0dd402e80030bb6182425984b900e212dc018802d0c26024c0d981950d860e7c19d407d806215cc01c85db0c1212e425984b7005a03fc0138613000e000c307811f02d201f40bd836906da0d9403580930cce1b0c0dc8a8d00b501f601885730072176c30484b90966071c00181c500fa060c03985c9026101f601881c7056615cc01c85db0c1212cc25b860f038a199c03e80ab046901f630780310ae600e42ed8609096e12cc333821302fe191c0038027005a03fc001811f02d215dc25c849f020224140e38471038a014c0988021015a233c46a88dd11a2231c33b855301660f2c03e823f0402444a056c679015a02cc4b2807b1365047e01181c5011d00e6018857300721824058c11f02f20d7c0c04039805a065c0188573038e009c0118613000e070c00181c5096e12cc25c83d9007206dc058932306aa49fc9ea818300d60eac1af81b900b62a34361951909fa0b8427181490221073e4c5898d13220a6421f405b918e261c02d89be8373008c7158e5314d237fc15289ba816306dc0cb84b9007212cc25b802d0062009c003860f0a32199c1b680b103360e2408840b386a61a0c43d8783104e02cc46788d510ce23420dbc197097200e425984b70006183c0e28071036e1464333836b044d06de00184b3097201c425b83f1004e008c00381c5047201740ca874b07560d841058166832b071411c81c3032906ce00184b3097201c425b8031038e00b423880270046001c0e181c50d6e0acca9f851906b60174035815f1c9629a40428e3c832f5204018419580d621c20c0c02d004e001c001819d0baa0582042c185033202146f6417f896612dc01880230c1e146435a93c482f300b40138023000e07140ce811f022205be1be833c82b70bdc09d89c282a30c0490b414d838a270c4dd89a1130e07fc55140318cde00c43144145928a05a209ec3af076a0cf2047c35f07060cf201eca9f075e0cf2018c4b50f7e1f5401680e9004e04cc0118007000615c42b48b4128fa110c1ab819b0cf204f41808b5300621b1c372866f164a1f4401e8a3d122e28d40a2846102ba052403885b902a224fc3f68711139900f6013802d0faa15c4221813d164a1f440748357000e51f4180819b16a61b1c337867902b6023c0ae841b0ad215c492c8ac7029a293c485845d0079056e63785690ae2009c001860f028e0524219860102a228c44f889ad1216265413b83730692298a0a8c41b029b2d042b485710046184c0e2925908260ed452786c10e922a8c17b80df02a105166378a3d146a))) (q (ReplayFast.packedGroup 6 0x9c309800709c2165c19b84de813f00a404787590c11023e016856f0aca0fbc92d8ed52301017e4dc89e90d56276a02cc1c7000e15ac02c860909fe217c3814059804e15ac304859709fd00a60188027038600a402c838700be028c17282df06020bfc2c181a10c12023c46c815a811f152430986bf0d8e027c46c808e813f008c0e181c51ea23d047978f871e360c844fd88fd12e6078c42b408f81da006c01181c52132433c190908880bf01640188613011e0b5c02f86bd016e056c04f80a500361102052cd3700223c6a04fc05f00b2009c014819d0c12041c20d857480bf00a402c8027033a041c04782d70d8e18242a4802d01d200c41988569013e0ae4aba86a30356008402f80b101ca243448389011232029447140b1866200b4514893f147a283452580a58b9a170c560409f80b2023c3638027005206743048549005a041c8f98199070e00c430981c50d7e0d1c0588129013e00dc34a891d014902c601680590052041c8f980310c261afc1a38027033a18242a4819901d2183c33d80b10076031499282f903d2047448e878f138226844638771094d02c601680590052041c8f980310c261afc1a3808f0d8e009c0ce86090a9206640748387026605442c68295004200dc063805302f602941a682f516e2047406b879d173502960168ed5138227344de82fd09464ab202cc029004e008c0038059033a043406c860880b300a401880270046184c0e280a50aee05242ec860900b21afc04786e301f61484281815b08ba3d047c389ff1ea24a547bd408f811e00a202cc029014a176430480310046184c02c80fb0bcd02960148031004e008c30980070006029415c86bd0bca18242b480b114ea059a058d0fd2ae9029601886130d7e00a42f28609011e1b8c07d815b11e22ffa047c0230bcd00a60138023000e000c0e2802902c2023c0b44029806200b401380230c26000c30780290ba6229c1ed80b30c121af415c815b014a02c422e815301e614a429185a70862180406f838516a618ba06fc2b9029a037c09b40f38c2600c401488a70d7a0ae405985d30c12056c05280b108ba00b401181c30006183c172818f0c5e148444581510b4e028401b843100d2031a058c02d07de070c14540a58052229c01886130d7a0ae40ad802d01660fbc0e1828b006200a445380b30ba6182400381090c261af41ed82b902b600b401380230386000c30781c508ba054c07680b10c5e14842d3827d086204dc30080df050e0e34338826d0cca029404d40b185720494058861b0386071475e832121c903b618b88fc8163008c8be90030162433a036cf750c323d92014c02706ae00a40798027000e070c001811a805300c4036802706ae001c0e180030052028c0c7815f02f60e242938119077d031615c802d23e625bc5e3834c8053009c309800700061b8c06286130dc604e4018806d004e0d5c01691f30046054c0bd85d70a4e02ec1d682b30d7e03b401488e681db00b40e182cf1daa2efc65c8bad03a5025601691f3012901b601383570c26001c35e84df02f201b409c86e301da009c0a982b9005a008c00380030c1e175c0b183ed086247a4050806904fa05943288bbe80db184c35e82b9000e137c01680270046070c001860f0146063c0af817b0bae0e242d383bf086247a403680690136471c0b2814d027619447594179804e0d5c00381c3000603cc08dc0a302be060c1c483b305bd03ce01186130dc603b40c183ab299503b630986e3004e001c00180c588ee057a059c5d30459015e0168027018a4f9c35d40318062015c0bf860900461d7c309811b01f602cc12d83b306020c643a540b380ae05fc304811b0ad2008c01880b3142a1d2a059c023000600b4307805702fe001c07680270302059c01886090ebe02cc0af81b3023615a40cc8179032e169c21894830d4603a498d83c90d8e15240e181c5076a1b443a1846f17ce0084079956c82f3008c0bc411b8062015c0bf860900461d7c001800701da009c0c0815f02ce00b430981c30c1e071408d94950a5207bc0cc85a7086202dc36087490e8a1b4432d867a823700c402b817f0c12008c001800701da009c0c0815f005a184c0d78abd036e0ecc08d874b15f202ea0dbc02302fe184c0e183bf05be0d9c0db80ba8367184c0e185670dc60c0c07e82de830300c402b817f0c12008c99181810062015c0bf860900461d7c1b687492646184c3608af90c26481c37140b38046015c0768031004e001c00180b302ce0db499181b305660c1c18c41b38046001c02b80ed004e000c059816706da1d24991803102fe182430986c1030315a450a40b38302015c0bf80230166169a0c0c03100ae05fc30480230ebe2d040cb8178816700c402b817f0c12008c3af80b3004e184c0e1818107660d9c0d9819905be02ec07d81b78d822be43a241b383020d9c1da8023000600b430784312906015c0bf8831004e00c4304875f01660524363854901da184c0e181c5035e09b407485290cf61b8c32d844f0e8a1a8c3608527105a18bc0a8802101e63cdc890911311424202079c0f3044a1fd40728caa8303008c02b8003005a183c2188031038607143a5865b0cf60604016802300ae1d2c3a480310c262af41df81b30d82149c50a41b3860e18aa059c0ed005a009c0118007000602cc0af836d2646) (q (ReplayFast.packedGroup 6 0x71434a84bb12ee0b4401280390c8e11341d4403980060714428402b800e00a4301921517a21fca003c0290d1e00ac01485ff005a009c01180070386183c0e2867b07da0e3401c819904da0a1c01d810d0dae064a012c8ef117e00944b6403b805217fc0118c5b032500e601580270046001c0618356806300b40138023000e070c001860f038a19ec368838d067a045c0af927f030500ae015802f8d1e00a2015c031005600a42ff802d004e008c00380030c1e19ec1c6875f0a6a00e49a484bf0862169c0174039805a183c011867b071a00a42ff875f0dae471c1214031800e00ac0888303005217fc0118c5b048500ae0148603005600c41dc8130806300b4013819b033200a40e181c504da30ca015c0ff004e066c07e8199005a47cc01485ff004e008c30981c30c1e071405d85130fd619ec368826d022e0a1c15784bb24fe199c0c1874b00a900a601380070052015c01c803b005604440918872805700ec016805723e600ac01480270046184c00380030c1e12ac37180730b060164304875f02b215b42b8803d00620eac1c1809715be496c4cc815f08620d340c1860100d20b3c51181650596322202cc5fd2a9e0162018c0570c2600ec01484ab0dc600c40e1856d0ae200f456f815b012a047c88882c922f501ce02b8613007600a425586e30056008c8e3812d0bfa0fb2033c2cb05923fda02cc0270046001c00181c50126175c948405580ba065201dc029060600e401380070386000c1c482df024603f430485d702d2058401d92788073015c014861300aa00e45e886e3071204d201cc027000e000c01c80590c12023c0394059805215cc2b88278807300a40e1803b094200e4304857301d500e602b805503de00e401440558052016402a9215025e096202ac3ad0116015202cc057000e2d440138023033a066c3af40578052159c609402b805200b40138023000e000c01585670c12177c2e986bb005f2d5c0b4402b8052009c003802b0ae218240d08085005e1814095402b8052009c00380030056015c2b98609034201ca02bc02b005200b40138613000e070c00180590dc60c0c1c482df2526066499893490bae057c111860902f6048c02b4059805a009c001805900ce067c0504067871a01660158055804e008c00380030bce01cc3af402b8056184c02a80a30dc600b401380230bce11dc5ab86ba80ab022c0168029004e4cc49a485550ce218b2015c0290ae603143044029806200b401381c30c1e00a40e38059015a00ac311803b03f6189c11d8055289a031454f86090cca15942b586fb010e1bdc22180a5174a11bc635806b151a26648e04055805200ac056802d0c46183c0b9867a8077008c0e2813c805702b402c8029006200b400180b300aa18242b2856b00ce00ec05086f7005500ee033803b004e008c1bf8b570282054c05840678076009c011814702ba29d4058402b800e00a402a86090aca02b40e38c6b021a15ac05280b3007600b41f781c3179e04e40558695005603c406487f1051229545278a1e80ab02cc01d802d07de02b401481c70eb231ac62a862d00ce01549928695014e275c46489a300fe346c2ee82ce80cf02b401481c70eb231ac62a8067016600ec01683ef004e008c0e181a10d762d5c04f8597027202ac077802b12aa03c2059c0ad005215bc30480b3018b00b4013802303421aec2eb8b56816700a40568621005a008c0e1860f038a02cc394833c81670e0c056c007004e000c0568169142e001c0138003015a05a40598028815b02b401485d901661822058c61303861b0c22e80b1018a3cbc0f18f1a8167008c37b85e68163184c361845d1a6d02b62eb8029013e009c1ab81c7015a096c09c8059004618242b580a501621d7a056c027005a02b41d780270052027c1ab802d0c1e175c1c4838d0c1204e42b7867b0c46554401d8165044102c62b7856b24b6008c0e286f504c2400c7e783211fb9027e2e9833680bf505441f40598052017c3518058811f009c0ce81a10b05017e04786a3005200c401381330046070c0e280a5057202c44e788f71386155c2dd80b31efe3cac79e8f4d0e4e1cac1908f791376027c063892702ea1e6c42380d700be0bc4164850081af00b44e081c70afe028c63589c501d21b1c2e6851a818f0ae40138023038a051c1af816f04f9027e15c89cf138616ec01381330792027c2778815124d02ce35182b91386071c01681c309ce02cc7a38f2324b615bc3788609140622da059c6a3057200c44e780a50166270c27380d70e4e00b44e081c7000607140638aa31e7e496c1ee93f50ade1bc421b8f3b0c12280c2c286c907ce3ce206bc2b90046070c7b18f3324b6189c4b787b703c634ea063c6a30572270c273802d1382009c001860f06420a743f387e323c2226406380d7086a166c2bb860909a215bc1f383ef24b63d5a06bc1c7005a070c7ac8f2924b618742b786f10d223d92063c321016f161438640b38d460ae44e18023038607147868f0b1e3e3c3c55b832124b60a7431387e312de1f1c0e882048163023c35180b3054e070c791861b0c3a02c47a940b38d46070c785861b1e3a1874058c8790699023e351802905720164047890b01b6270a04fc60f24b60f7430086210cc9023e01486a300b2029415c84ed09d61d4c01480a5038e023c04f8702814b) (ReplayFast.packedGroup 6 0x4d63dd8cf5001e37c2097cfd5004d04b671280151e2504ae00d8f368193518c0aa80c882530f1460d80ba823f18648ac40258c3a0edc00d80111a5e007c00b801b1bf63d5c3208459189a16640128d9c822f133c91c813e809711640258692821f1164a0f8c4d0f820f6207ec641078a03f2083c61b230d03fe00f80171c8503f639080688107012413194d680e30fd4659842280af1864a7a4031808657c2015c0cf012900a601880290056015c01c806301fa020c03888bb07a203fc0968107021e045c466850d0022182a087c0111a1d03fe80c90131f12403c01e8e9a80e300ac038802f005103f602b8071263200a60158057007201c4014812b0062047c094808301fa043c031812f01fe143446692b300224aec687412f80c6045a07ec063020e03ec07680fc821f018c0088d3c810704ac00d8efa806300ac06f8070805301c4015805700720624018823f021e047c06f8029025e04d4041801100c6062411f8d692b5211ccaa18d0e8107416c2da808329161f2c3e491e10e164a2c82b84e52ba504d600880631ac904be06f80290022018c6ae4029821e062411f90192026403c80580292b51047e015805700c6047a096c0111ac104ae01580571dea003c0318d5682371a2413a40718056015c094811b00e2018c00886191ac104a645d802a823f3be40078d5a8237405c00880631acd024e31d80ac80574c3c00f802a807b1434466402b80ae00ac01e8093003e186482740f984a64f02049c1290079016619781ec807b00f402c801f2091016602b801f2b1603e201ec03d201a403c02b805904ba530c9ff4059a02e00e4264812b202a10f432f9105084e206c41d85a527fd00f601e930f00ae007c01540318a6a00c2015c02b17a900f601e811b0126186407f403d823600f400f904a807b046c02c8057023e046c096803d209a04bc1f581319abe003c77e412f8d3604bc4a18f9120760b3431f902f0eea08749a7403d80ae00f407c412f8d3600da096c01f0235047e08d80590236047c00f86192091047e08d80571052412c08f8805206a215402180171c2d047e01e80131ac9046e8069017023e01c408d80568257015c01e93fe823f404c80b811f00e104a630c9016824b2074214411f80ae047c34d9015037a1e142958b2d08a5047e1e387fc823740341f593fe80af015c803801b1ded042634f8080820b0f0405140efa4b613e4613405780ae03bc082861d0072037c084811b0106416c0088d61023b1edc45792b0823703bc30e810905560466008801b1a45045e0088d688213403c1558d57001e3bd2082c0ef00ae1874082901320aa0aac083c0111ac904162f6900f01ff006c77f40fd80363c247828efb1df21c5478140fb8d3e02b427b83632bae19541ee40f98022357a079c697006e19d4a3940f1854a0a6a077d30f003e016a001c003253103b60018bda81d7000c23640e5800649ba06fc0030a290366001810480cb000c03240d780061ba2063c00325810316001922c8187000c60e40bf8006300205ec0030dcd02ee00191c88167000ca0940b180064bba057c003251902b600192028157000c90940a780064aa2052c00325b9028e00192e6813f000c96940978006487a04ac00326a1002e001800a80d3000c30b405ba01a007477a405780d240a402b80951ab20aac02d409580d20044803409380363c1a040c0030782504a034c08100ae186c03482ab0022359a047c0032791022e00183ba810b561c65a8a148103186c80b407f80060e82039d4e30e5901c630c900e80d7084c35240698c3a416202ec003058d016e30c902080af015c80b8059803e413a02bc751003e56f202ac0032b6900f60fa840d2b0d00eeac381b1063100e6808801b1e0100de00192e48063000c34f83c7019e312430b85d70e3a16b2017c69f073900b634f87a0805707d4611900916f6402ca61823f057e48640a5874f203100a623995431d35009e0018840804b10541c54023872600da003c56d0ad200da001c0030052008c25d84bf006e001c30183928047008c016802f0c1e19ec1c68003017a00a2011c02d005e000c0148419098d000e014868f000e00a42ff849f005a009c01181c30006183c0e2867b07da1b1c012868711160a1c015807924b20ecc0e3808b060e2b6c31484c312761b94018805324fe01c41aa81490c8e00e401d867f281221d4458946711bd00ee6378029093e00b448a8a27148e1a345204039943650244684031805218a420784c3000600b43078adb08621b1c24f8023038a08d41d4874b00d65464018805b0102073c4818a1b11a2287413d944280630a4410b4025805202bc0158025007200b4307867b000e00a42ff8b2f0d2a12ec0184039838600b4307867b071a071401281170da2001c0148027004618b425d927f0cce1d2c0358d1d1b56353c6cd8ddf0e123632012c029005a000c3078025036a10c2012c039005a000c01480bf004617fc307867b07da0e340e2803b0d2a12ec5ce862b247e071c1df8b350ff608e43a2802500d616cc02e8a5106ca2a344df403b807200a431684bb005202fc01185ff005a183c33d83ed071a001c0e18003038a2e7431581c7077e2cd43fd82390e8a01ac6d58d4f1b36377c6c68d790b660b240464039805202fc03c802d0c1e19ec4bf88bd01f222f44bf80290c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x64e00d8f6282a3082430d81e880ab08240a883c30e362c2c281802d039a064c0af83c321520b2c0a790a500aa152c85341518412057c0e6802d078642040c98643161605440628503214e44b47884209ab16082410b8019078600b40ee80e5003a37ca10bc05f00510826ac58c1882ab086c10140f38b0a082202fc2ab00be08b4110909280bf08b402f80f3005a077412240f381e6017c121822d02aa0f0ca2a919104a60b2460192e282ab08b40aa80f384aa03ca02fc22d00be085c12c861b217a08b4099802d15061cd212cc05f045a428210bc05f01e708b4ac5907280bf007c12a815f048608b409991910eea2c2c28180f32a12017c8c640f3845a0954079957d1d9903ce891815f042e1c8c7f180f3231d095600f822d2b1643b2122c3c30489094e5418fe2848b48dc1034243855600b4116918b003e42e2116c2ab045a5584016929a8483007478b4235aad21ea47dd422daac208960168c2083ef010c42a4059866a097402c4193a1de057c851402d832614cc9a3802c83a7007c00c8e1c832700b4aaa81928387162c1929534832700b406c802d0326070c39e957d03ed070e30d822d032600b439e957d03a5064e016873d2afa064c30d802d2afa1cf411681c321ea004c6c841c3805a1cf41168607005a55f439e8225045a070c41482351b1243b211ac02d2afa1cf424c80af059a0dc440392190fce1f8c11f91cf0e5a09040098d931ab208d46c64241a03e43dc87881ff8b1650fcac241c3805a55f439e81c283f307e415281fe846b10f4ac2422d9f6600b2112cb2d005a4ff4112896a842f45444109190835330a46ba402d842e08b40d48217005a17b41558dd1001e3dd2116c53707e247cc244840083531b1c0d48216844f42ac00c8e30844b11f440b4223802236d2110c01f22a1025e04b8206842f0edc01682172b36428210bc02d076e065a105c69f00d1081ea2e8e5d002e42820ded56d037906ce0d98d2b00223c3a0d9c01b036508066f9800d1a4d04d609a87bb0022006c67841ff855241e20fcd39b1e1500b6414802c83cf079c00f801d1dc107a60fc801f003a3c720f3d4dd1f4506f60959080837341bc00b8e34826316a49b3402d805a14c4585802d0bda06e40f881bd02620b8c0f34131a7fe04c20dcd3ff0371070e9ff81e8835b1ed49aa402d805a14cc58581ac836b2c0c60a8eac835b00b420f81b503fe070c0d6417d97fa05f40e88df8838700b42998b0a835b00b420f81b5078600b4067800b083e204c0528043005206b49c381f1038607a439190a9002236f20f4cd97002242020e1c01f002635f43918d6c835b107c0168813014a00a41e180cf0016010c29993ff0eea07a48f981ad08e221940dc82bf038506e60dc90aa805b0804155802d0416081c359801f0f45082eac58200840f3aa400f8eb8840300b40fd41ff83fe344400f8d1883ff00440098eac83f707ec688801b1a1507ee008800f1cf507de8ac80131b5d07c69ff81e99b46003c7a341d39b06004c86e419383264ffc6de4193801e004c7b0402d805a064c7d0801b1dcd064e0e981e90036064a0e9c1d31f3a22ec20f84c907863e8c9b3801d003251dc703923701623e7c0f7cc8d0051074e0d48011003e3edcac58d46837f5194854402d805a06a60df81d2805b00b40d4858f003649520d4c02d003a007c73540b3864607ba016c02d0166437484780112b16368a059c01f002641b4ac58d6e805b0f0c0f88c1f005a06a434d80b303ee0b340fcc595215107de20f81f9215642048528321249e4d3c3f381f70e7d07e620f801b03f202c40148775030e4b642c58f6283f3005c07f8e611cca08749fb41a9805a107c0d490a9233644ac8cc80170642475473187e703ef02c43cc80290b1656aa0d4c02d035202c40fb41a9859a107c01482bb03521dd40c3871f16fd07deac5881283e3307cac593fe83df162c96c41e39f5e078c7d541e98c363eba0dad28f036a30120e9c27525be4e3c34781d2835b178c13381ac83cf162c99b832310390796238933683c7053c7cf41d7863a0f620eac1fd0821024625c809081ff03fc9df413d827a52e20e9c4f312d5074600f93de839f168412f4003878e000a0e3c63517e1071619181c3a58e4cda0dec69f01a21e82016c32b295200b438f41b9802236fa0dbd337285e206c11f91d30b3d06d6203840310de178c3c440dd8e2a3cb206cc3c301b1036e06e92b7099a036c58c41b3801e35ba0d8c587063e4e9c96493b125b106be0d588bb1ecd06ae7b381dd1eb5068696a8c26833b006c7a4419b802237120cbc01f29750656004805c806f1a7401b41938c363bca0c7c04702c5060e8bf80951ccd0606396931705a505fe00b943082f31874aea4175803e005c72f415f8c3a004400d81750782186c0af88bb0e3637220afc3c10556057a0bac01b003e186c7b0871b07863d5a0b9c61d225d05be00d801f0c3a3d5a0b2c61d222904e61e0813882c70f0400540978082025a0afc71b1ed9057669c8e030dba3e0a0a9d2b102a61eda0adc043012d05668e78b1282ab186c8c7415389ca151203fc69d00fd05461e1883c829b1874857414b8c3a44c20a4c01f2241051e3e08d9c8283006484f413d9faa52d209dc01b002e37ea09cc0cd001504de84f81131f49009630e80250c360f141db871b2169) (q (ReplayFast.packedGroup 6 0x47c1a38029025604f423a91cf29aa034c081830508e24cdc625413d823e0d1c03880290256535415f8269236a0c7c9858341269d04ae03882f1218e425484390b929aa0afc92780b381661f9c0c291cf03ca0c1208fc071023e5094a6a82bf04d20bc4038811f068e0bfc17581330642493c3f391cf18964d3c109821d00361a94a34411f85e204cc0388f17218e4254843826929aa0d1419082bf291a0a7c3f3800f002a4d3c8e78d771c52084c8e585f9268901c67d98070816f0fcc9af40a7a57a427a038c3d1068e0bc47ea8071014e02dc8a78fd5224245fc8c48585083a3d5c15282e9053a086c10987e71cb6473c92f80f7a96e109a05bc2f11faa04ac1788fd5016e04cc88485af05761dd413494d517ca0afc07b81331faa55fc08f40f785e6464400d8214816f0bc47ea94d50052033493a82bf2976064c959850d03cd029e038834705e23f5400090a1211e09fc84f90ab29aa0afc0d892b30a1a04f2038c0b700e20c341a38071014e02da06dc01101b5029e62b80a70339036e0318da4814f535415f80db061101c605b8347014e01c403180111b2901c6178807129aa0afc07b858925c60c8c285850d053e1f9c8e791e1099e13941ee84372b0a3f2caa1913e81ef535417881332afe4532038c02905f2535415f82090b0a03dc28682cf280a061441b8839060a202c40c847100e20fa207bc0cd05cd029e05b834705e20964053813329aa55fc30c801b1ea5029ea6a82bf063e0a7c3f18899014e162438640a7a9aa0afc18f829f0fc2202c92187e723c203dc00081b1261605548dc8ff9014e30f212cd4d5057e096445182ef0b0a0bdc28694cf05ba0b3a17bc01b192d0bbe7a5800f00c6369a12cd4d5057e096419082ef0b0a4d3c0e4c1c904a90bbea6a82bf249e1f8440592430fce478407b801b1dd903dea6a82bf0a1a03dca76818509ca0c1492d847128bd0b760c285be84b3006c00880631a75095614e91e30fce13948e7825481e3476c07840f5819a00a205bc34705e2535415f8349016e424484190ad01b7161418340b785e20d1ca6a82bf069202dc06d907f05ee48bc97140db82660d1ca6a82bf05e255fc17782590676426a05bd4d5057e09a416e8029019a0c5c92787e723c202dc06d846307ba139494594ed295d036e07a850d2566036c78a40f5805203347038015190502de07a80b6862f3c3c00780631add03d60008321249e1f843f387e32486473c18b850d01ee4acc07a81851e2a04541418098862f52bca878585287e109a05bc0b72126388418b8445212d02de190924f269e1f8c15a8899016d0d26000909d217e423485b81b11e3e566428680da868f0bc41a2c26929aa1cbc249942702ae17942924341842646f423a91cf0d49092e44787e6843318647314215864a162403c81cd08ea4b649a7808d0f3247841bd8219042a04fca7d824b0b7a54820aac31f053e1f8c3e3831f02aa39c41798e6c8677142c3cf4337860e4242177c2ef21590cd630c912a86630c84645431d8c3245ca18cd08d23de42fa18bd09d1f42424c28693fa83bf077c0cc81da83bf077c5c8838703b7011c35d8099088e076a189d083061b006c79c430980363dba183c3212036493a17fc01b1efd0bf68e7847485f7006c79a42f980363d1217bd08d20fe5354aa182bf16023e7a17ac6190022367a179c88f08e90bc613494c3026a0b4601f82d084b306c401f88830a160962177d093217e42f428592e285d7006c79e42e780363b92171c61923650b7e05a8c2485bb42142c28f0d29aa0afc13494c31ada0b747cf95432b9d0b7628687ce85af186449842d180160f040d642cf8a1a4872163c16924f205820f1c1e31f4d0b1685a814f21610b060678272857b089485c42b5a10a389c10f90ba82db3894522816c855f575c1b1874a85533c340078d6c854742b478a805f001e35d2150d51f1e250a660e9906e84e309c46bf42978efe105c0114291986a34fa13ac68b1e15093634f80d1049213cc1268c490b2e182422f8908849b14b413a88f483db010c15e824d10da0cd40f6422984520832145c00d1c4d0a26091852908850a0e05a8d748503038ca7d427fa1023f54843427d8176204a13dc535031209cc3d282dc84f3187483742778c3242a213ac40f118109ce29a8c48814f0f0405388c284e3003c78f426789d65362130c6192189097e00082e70f85096e05d8e2484b33c7400a8e2e84ab4ebc21342538022364210dc21b05d1015645d8054848b07dc4094055883e01543da42438022007c6db422d9aee003c78b41d5843a075404a8edc844b22ec20f802d00be0886407802d214600b42bc805f805a025c1109169044a025c110909300be00e41e180e5002e3942112cfd505564542110c2ab012e08841128b0b0476140c238822d194e057c00e94cf1ea908b6847815f299e456a112c02d259e454a110c2ab0442025c1128fd52b164372112c3c300be00a407280972b1641b400b8e328443025c016958b21c5025e155805f00aa00e40168097003e088204bd0a103ba025a110c0552975085e190943a8413006c79d4055855601520a8c0e50051015602a805f00520f0c01681dd01ca074202ac055042e08240a8817d044a0f0c04f80e504423c447d18b0b04760b24281932d2b22429a110c225161608ec2818471299e) (ReplayFast.packedGroup 6 0x4f20a0c1510526009c7128141058f3894031800d1ae50b160068e2485270544149802700c60ad600f85b08527054462f813d8c82043c09e4283994600446e3422188ae2db20a8c151076e025c01681dd0442088e45d855a84430edc45d802d03ba025c0ffc055044505460168283076e025c1108031050607fc1db80970786204c14591f902a10a2e9ff90a083ff0a0c1db8097002201540ff4283805a02cc1418225076e0af40088dca850700c405983b705160a0c151428ba3f200a40558134850701540598c3c806300c4141828b229e007c848428b80620a0c06d9090850700c4134c8bb04c104ae095907e84c30edc02cc05f03e100c6018805904c20cac8414261805a0984195827e84c30aac19582a8828f0004a0f8459028e10ca018c0590062420c05982a8806308249c6820907823c4c00a80311c49082645d83b7041108ce1458d7480b3016411982610619099600d8ab484c3025c12cc01b002234a2119c059076e0c3202cc059076e016445d80590413025c0d641ff803e36d202cc0590305079e0088dc080b3097402c886d008604ea059c3b700bd01ce036805705e2033c068807304ca02cc13481ff03ce05fa0ffc05701a209a4067806d04ca38840f3cc17036502ce0298073002e02ca0f2d269211d02ce710808d802a3c3a039c06d00ae01cc1e38c6480e701b402b826503ca0bc406880cf04d20f44a6a834701da0afc014807301660824046930b002239bc60b8dcc80e7099400b801b1c0a305c03941e580da099402b8269068e550c0f282f101a200a40598f1f04e2305c00a8e308167535415f80b283cb535415f9543068e0f44134826500ae132485f908506420a7c3f187c703ca0004068948d1e2a50a40768c8f001e0a0c15a41e5868e015c1e381e50176081a0f2c34707a2421402b869f012a020415a820283c3006c0088d3880db01b4414805683b70674848406da8a601b40d94073802234ea036c3d100da015c0168073061a0782039c1e103b601b60f3806d29aa0afc13481e1083e015c016807300360794014930b1ed1079e03694d5057e09a40f0841f00e60794014930b003618647c141e183c20f44036841f00ae00b4a6a82bf03ca00a4abc829f0fce1f8c8e788e903fe18640f341ffa1a207fc86541e7a16e162c19b41e5815e015a0f0c26900e65352036c1e1068e015c016801b00d9078e3bf860883c30d1c02b802d161e42b202bcfb300ad06c602f81ac80e3005c0088d0080af01c42f48056827b005c081c01119fd03e600b80111a0501ae00d80111a65015e0388103001203e402b915f0e360c7202bc0f900ae42bc00f80112302018c6e14057820601c4004871b01f2200c08180f9036201c4004871b29aa0afc1a28269027a015c18f829f0fce473c171806b269d015e0d8807100121c6c00d8056827b006c09e930b03cd04f609e94f4836301c4004871b04c104f67b8814f28d103e607c8269298606ca07cc10300e203e4189935303c2535415f80090e3606541a28fd50002078c09e8029063e4c2c0d8829f233e45fc8d087df002e1ecc73393390022118c10993451b81078e00090ad216606c4af38f1309e24cb207cc07101f2002438d95cf03b7006caf140f980e2002438d834504d203e409e802905e6076a09ec0090e3609a40668757172103e603880090e360654a6a82bf068a03e409e81e3005104f6000813c83c703340f1850d0c3243349968f1c83ab3f5495e41838036047e0088d2e820701c408f8103212a457c18e80df003e454a081c11f00e2060c84391311006037c0814183abe6047c0f2919d030607547f641e5830609a4038811f03ca037c00f94c30af107960c1811f003607920f3c6192375079630c8f7c83ab535415f826900f2063c014831f08ea4d3c8e782130d4a07520c1c07104d2047c857826101be32ec851411f823e060c0f28269298607c20f2c09500c6195a0c1c11f00e2424430c874f2135052600f914e8257007c889411fabe604ac0f2811f005209a4a6a82bf030608cc0a494d5057e09a40f34233a106079e21d92c8830742b400b801f0305072e2c3830b09ca2e8c267843710722c34919411f80e207943a794d504d2072c9a98047023e079a0a4c149012a005c72241e5825657cc038874f0436077c00d81e51e71086e62b90ac842b460c0a7918683cb3da40a78f6c83bf0b148414185829e42d2095d5f300e204ac0f281850e9e00a4179826903bd0616038874f008e01c40c2826929aa4d4c08f81cb03cf026414982c70c6a1a24a6187130cca1b8433141e580e204acaf9874f04d2076e00894c310b9061609595f300e209a431d81850d3a530c05681ac830b09a40c2802903b60bcc0efd4c305e9076e0c2802929aa0afcaf6930b0c3246da0c2c269023e530c13482d103b5055600f8222825757cc07c812a827b06c4587411f84d2047a07cd4d5057e09a40e580710c7603e4396868929861d3c3ab8471077e1d04332823303be00a458792c92b9d04ae09580710c321d3c845412b84d201c4af994c3035a09a4a6183c1012a1c6c095800d1c4e38bc0a78e2a825735d41938d7c823f06649bc407187a201c2081c01f224901c67d9807105e2047c081915f29aa55fc18e410385e201c408f83470052535415f8103228e44ec059c32301660a7a081c2f100e2))) (q (ReplayFast.packedGroup 6 0xa7c14e84cf00f6038c2de82ed06321c2c158412581f201140d4403d808a030c07c813503ee00c401e800f028211cc0a78fb11f3e16141908124829f143446682708283011478a40f9820604d2061c031008a037c16b403d9afe35d401e8d3e815b123c54c4045808a02b40da40458036007c02280ad1e8d01160188045018603e40568197078e13240a08bfb0052053c239801b003e3d8c0aa858b064648dc3b481872955053e0a78155991a06f20a7c1ed02710506056817c81f3030c00f80450062050405680f902ea46540fb8331224903e600f801b029e11cc7b188cd0b0a1434214881b23a603e40fb8b7b057e493c19a8c771f8d053e00f9191040e07dc1989122828300c4056874f027318640f44119991603fa07cc01f2835030e02280c3015a1c3c07c8b7b29860afc11f9433037903e600f819281870f1432094110036007c01880f9018618647b040c396da006c00b8459018503e63878641003e00c405680f9004e066c0ca811925061c5c36986190426413c895948f2331046630c904f2256465c651919881f3005c00f82188187186470140ad80c60112038c0d100c901ae0268138808b07ec0d987b5008a01ac0688011003600c447c807108e604d448982b9105202b40768118815b34ec69b8d350e8a1c543938bef1a5206ec12e836f16fa2f8403d94d1152901c609a810f187901ae3da80ad0c8e01c41e080110036005c0228031026a027c03586190e360572056c13500e20f040228031013e02b4035c011003601ac69d803d1a4102b602294bd01be004400d8d351a52053c0f04071808a01c407c8c3c80e301140188071015a30f4008801b006218f406185f7023318640f040c3922634d469485c71a7502b600880ad01be2172056c011002e2db43a78459108501c60088017009a18fc12e8b21074a0844199825d0c3202b4061836f00e23742056c63f047a341c0c686df015903e602787c28193118c25740b7810e2a62038c2d503b20efa022c1b3023207ec008801b016e00c4022825900e203243da85091a6210dc23982fd08490326008801b1a620bcc035407180e20c7c008801b1a6e47543f391cf1a6200ec4148d3a80e30c7c008801f00e2032407c824302aa36ec12591d481f30c7c1e0846307ba139407c85f30282375c6e58ddb23aa4afc01d4141828211cc58f8505054e378a0a0cdd315fe373a07cc0f90c32376207cc6191ba2062c6f040c98192246c1798dd480e303e417980708193191c6518c911236375c3e5847302b10116008801b002e09640e580450f6a050467840458396187c3da8135008a11646ce842f01922c1ca3141cb863e004400d801f1a6e328c8ea87e70f32072c4098db9008a116c9418b110aee21a20e5c011002e072c4318134839718f46828ddd008a11648ea8b1108661f9ca3185770f322eaa0cdc3c50c7a01a20a4c2a7092103ce34f80ac816f005c00880f3016e0912079c1fd121e215205bc0310e1e00a4008801710aa010c68084732952186415f8d07038a037c684403b88e64cda018c03b006202dc0798149212242dc1989082829300ec05b82a081e702dc01d8f13002a07dc71240b784d202cc05b803b03360edc0a4804110aa00b415e82a301e61f2c3f3847b0551052601d83b70052052401682bd11760a2c8fc81ab9ada004c840419b807600c4138414983ee02de059802d007605241db82bd016e066c119800d01e6198470f40b7876e02dc119419b9aea19b46b64149807600c4718800d1afd02de112841f2952202415f80b7005100ee01d8149033905461e09236829305440cd8331029200ec186419b8076060a0a8c03100760c220a4c1f7007604ea0a0c4f723d104f60d58fd51ead043e22c85a1039e10143984103804e18f40a340db913e4752061c645021d02ae00b8e6c80770edc02f803b117607c202cc01b1d0900ee00f83b7012e22ec0ff4031807600c41349090807700c401d81490062036c01dc03b006222ec20f8058807700c41db805f0022369a018c03102a2030c055803b027a42b408181cb201e0c2c272863b0d124f0c0f995bf0fee10dc2bb9210807702ac0a8803b027b42bc045938c80770544055813d0282427c3a793ff03ea00ec5bd41418992018c6b98215058904f605581510062030c856810383fa1d3c0ef40ab8186054401880ab0306040c0f780d11991040e0c1806303a902ae08180ab02a2023c4148fec820702ac08180c302a200c409e80290282018c5fd8fec828305440c1413d863e322c141819b09b200446e140ab820600c40a8813d01562e5c0fa81e719160c540a0830b2a72149c45986fb0c5d0506031814083cf030c0a88c56815704f408180c302a200c40f38293015600a2149c6990396024c0a0413d8062054409e806303ea2deca6182bf047e0a4c3a7803a8527007c8c2918327121f94aab413d8206054409e80ab8156317a10ad46b08c6104c27f83dc827b00c40a880c303ce040c0148c5f0506066c23183dd09ca04f20a0c01f0e9e085209ec5872b66133a081c151056a054400b80630205030e32081510282030c41490af1faa427c0a382c681870f14320883d078a19040a094110062054409e81470526030c7f642939faa461415380111b6607d45bd94c3057e08fc14d87e30f8e555c01d9182827b054415a815100c6) (q (ReplayFast.packedGroup 6 0x142406884370052053c00b808c829f38847288e5907ee053a057c0af031207f415d82b9047238844628a7307ee2eca0c4c01711a505f630e909e825318f42498128816f16243cc91e1050204fa03ec451105a02da020c041016a126c03e40cb82fa032a087c1890c7e056205cd1e909e6043c22c84810e62213c05c8778832700fc64e418d805a03b4019407b8e4e01ea0c5cacd0d721fba0c4c61b0c3a461a0c3c61d1cd9060601f80b504d602640cf8c0e82fb0f7492d84151531028e24680a282eb13a40b4c8ab0761057631e8159878e082a03dc07b042d05560b4875d0b4d053e192858b23a1051e37a86c08283017c6d3413b876e462a09cc0191c8904c60af83c111761c6c07f412f8bc21cb2096c61d2bd504961648fae823b187485841198c362e62081cc790f2103fe0e6861b00c642d207cc61b236103ce23481308163074c0dc40a5827604b2051c9890c9d012e0258146812f015c83a403d80f200f2039c073006101b6036803080cb00b40ee405780ae00c202dc63f0005001e00380311d5218740038e7b1d5e06d400382ab1811001e02d803d000e42bc1db82bc807b001c018803d00ca307a045c0151c39019683882ab04e900f60038065011600f49c6863b014500f685b8097215a18f430d803d020a42d204bc0972719028e0828afc8117022c31f83b70786019402f80a50c36028c0df40a5811618fc0328105076e017c30d893081170f0c032805d000e022c1db82a281170edc052802901e60aac0de80b1011503ce13882a90163568cac640a5876e017c09a83b700be06cc13882a9014a1c241484065800e02c403280e3a71a037c57e40b19176019401281b081031a3c2354065800e019404090b3216e1614058909f09ce006471287872516141421b843d107211c485887c703020b4c1179082816301940038081216e025e15080918b0a0472040c06500b6020455b808b0a0a11c411d81ac8117577c855408180ca0aac43b827080f71f1497b40438c72010a032c00700ca42441db909280cb001c032803d215a01ec850403d876e00f203dc0971eed01960038065117642b2032c3b7000e040c096400780b600c491580310c3a001c032808f183d019630e8007006241f403284730b0a10a440d883b00f641bca958f0a80f741f430c907b0d46567423980810a0a1394157406580621874003806301d641ca028c32d0d89001e30e8031183e00c403180df00b600c49158007006218748378299025e022a003c05b006248ac00380910062014430e906b20fa41e4839832108e616143504051800e0244018861d20d601440818e1c80a341f4190800d1ad641f483c80e3256241dc21b87272876087c3b3400780b600c403280070c3a41bc83a8fd5004e00c40e9400780ca014431f805b020601ec95887b708a218c4003407b806218740818e1d001a35aa003c00709fd0196018807b0c3a019483e90730b0a11cc2d18f0a8087010c231933f045e01d4334835f0e91022e30e827900ca41f483984e708e6141203dc05b006248aa032c61d20f1016e01883c700b602c403d805d005a13dc83883c7099242dc0328ad7292a420c0228709212101ee02d808b00f50196016806480f702c401690b7216600c4838805b099201ec84182470c3642d408490b121221c24190948b008a1f240678273113615dc5d0407b80f61a7c1ce805a80f702c403d40e388ae12ba058c03100b602c431f80f300c5030e07680628163016c018809100c61a7c04980630c3a1a7c040906b20ee41f419080b120f207e415c87450e4e0b6c5f684e50576034412440b189ee0aba048c61d006241b203dc02d0062019202dc05b0c3a00c49d2407181da00b4031806595fa41c2031c61d0e49016e016938c808b3ea40168fa4807b427c7ea802707bd00ee008801b005a34ba018c031008a07940188063036500c60188b03008a00c4756806303f600c6022807b01c6016c01e803b006201949ff8071066201c40188045007601ec01e80e300b601941138bfb005255e464240718062011401d807b007a038c02d956d00cb42ac850908108e60c840db80290162024202dc03d00e200c4022863d01c600f403d803b00b6019434f83ff2af206b4013811880cb55e40d68277191655b201ec07b008a030c9ff80e3007a431c1989086807b011403d80e3007a030c00e93ff00622deca6182bf047e019463b80f91e3e2334a19850d1f3d03e685f94332109019600e8f1508e6186484595a921a100f607180c327fe011403d803b007a019419890c680cb011401d80c327fe038c01e801900f63f54032802707ae322a071c07b007600c4022870f295220240fb82bf0052081c11384730389030e022807b007600c485590a30186428423988cd0c32161428690a908523e8c0c4881f263208fc3b6948b2101030e022803b00f642ac38790810642322c0d640919916204a03dc74f007604e4018403d84fe009c07f403b80c604d407c807b007a0f0402280310122030c067809f005209ec587861921a2422c17e803a818704d401e80b10122011403d80f9006200a4abc81a908e609c44428290812307dc09a407b811600f601e8045045900f6061813500a60f04018804501f207dc01e809f005216bc15d91052af204942398b130ed2301c40d80910f2e474c41d8a97027e) (ReplayFast.packedGroup 6 0xf7405c84db0e0a16b42ec8191178602ec8368031860a00c2060c0731e4502ee0d9817f00364d0c0188f228173050417d907e816b050488b409d80e602740478f33016a003c6c940b589ee1eda04fcf27054a437a04ec02d013a057c04680fe813b00b430e80fb01f1000e21680028137050486f409980121c6a033c71b21fd014e00d907080a308740fc855e800b001491b4047a0f2010600d8f2e806b00d4839403f800a027a01ac01b1e51008e05d800583da008c01a803f000a17d41b781cf02421d3c020400584c6001201fc03f0255001605a80050c1a472c0f58098807f01440238035016a008c1e383c3000a0f140a7803f0052026c15d805303e6076453389f680a7019c029409b810617d411580b880cf0f1c1e083c30c3a3fb2029c3c70786053201fc289007d01463a78047806a02d401183c700ae0104090812300a601440238199078a00a403385e7078e0f041e1870502be06ac0de90a921460c7c2c391e480cf0f0c00f80fe80a30f1c00483c3000a026c08885db0a79010605a83c700ae0024650944d00a25404086804100a707bc1704051800a069406a809a808f0f0c1e2812c808300240908301021900d600383c1078605ba011c023075a0ecc020804703be1be402883030602160c01a81a7114a077c00480050c1a014c108940f041a0cfc66d816080a7077c0048005028a0cf408940518df2184437187590d9e049c1944047878e18441e1804703e21b8c3ac853f0d721932023c30f06223282020c61b07862bd41e3805705ca0f0c2a1861d22ca42d4164805313bd008e1e380570786014417280230082186c0238b5b078e0f0c1e2861d22ca46c48d182c90b0a053c4f14041878e0144011805705ca0f0c2a180070082277c30d805387860f1c0238b5b07820f0c28688ac808f0f0c57a4041878e0f0c1e28041008e0b2c03382c9046a3fbc74b88cd2009011e1e1817880830f1c1e083c30f26010416487dc80830f1c1e188491fbd008e02883c503be057c01180290eae305c11f80cb013a04ac18f9219276a0492011c1df016a0014011819f04d60262011c1df02be010405a823100a6011c0658285046e19ac06086030976008a029c1df016a014c30184b50045014e0ef815f008208c402980c187820f14232866a80a7077c0af804103d20efa020c0b500f20f1c1e083c500a64d140c9817b05be06041df9505052a0104243860908ca4b5432381c7156e235ca048a3280a3001402880c1028e001c05a91cb0132067c3a78009000a04da0a3c0c100a20024002815f029602d48e58099033e04de0d38137090e19bc1e086110c1a0f141df82df05660a343df934525aa119433281470e91052e0af80c100a20024002860d0b06052c0aa83bf034e08a40a24155801200140bd81a702c1052e1e3858302be03040048005078a0e0c0aa40c180a2052c0ef80c08297001405a85c50131030602883c5078e16bc06082bb0227052c08989f682970f0c49040c1800a183410894c707060cfa028c0c10196077c0a5805104a1032e002860d049e08ac065820e8297052c115825082970014306820f07f60d6c1b083c3000e0f141e385af0052052c32589c90c3a54641a6414b878a0f1c2d783c10786044c4e482a51655044e1e383c3078a299a060c113078e015c3ad826d01820a1c612411382261d3c1e38009000a0f1412b826b029e0efc09bc17b1502064a089c3c707820f0c1e280290256027418f811302be187409b90ae82270f1401483c7078216bc15d89f72206007c884409d878a00a41e383c107860274089814b03e70aec1e283c70b5e0f0c2c3892113ed04ae1e08141025507c61818301194107be00281ee83db0f1c02b81ec83df0e141c3809883db0f0460f41e9851a0b7a0f3c50f03cd00ae651802a83cf0b3497541e5827e39f20f0c3c70582027c49a41df82be001a0eec3470061076618f83232281044e7e591172246044c89d41d58376435a05cc0b9067d074e010800f04010746693801519ed073e1978c2e82e30f44018409d82be00940d59084807f02d401f819902e102163db8417142a15ac0424047808e02720e5c05720d506ae30e80e38356057c00380d901c506ae0af80070e0a06ec39e841f00be06aa097c12f0ebd071606c8006837f475ca9187e72702579a027c48f009e166ca9441bda13e057c8c4417d803e05f20ddd08302be44e207ec2630bea03f4249872f0e6e527a0dbc02d1f7218640768fc0836b181c7dc82ab1a82003c77141ad835a1c0470441ad802a3b8a0d4c58b0646036a0b5c01b091505060b5801100560edc02f816b02be36c40168da9028221dc0f8406f816a00fc2c5832500dd05ae01581a9035a001c1e18fd502d506b601682408353088cabe80068313001c016873d214500ae015801f0311065e05d8e82831300ac30e938282fb001c00c825a82d702ec0e8402b8c3a00ac0ce8006827f006c003402b8056234c09f861d257904fe09f861d0112029209fc61d1992315c07bc15f0036060c0488f6e80df01bc0b5813f188a1e5c109881b01ed053e2d780410b4d032e1af8192817309ac1c040af8172033c06880010e5e124c26a84d70b261144065402b805603fc049c01b2b8d00ae0ae802b02be05f4046c69f012500ae329808d005606cc05a8296811b03b4057865311f2)))) (q (q (ReplayFast.packedGroup 6 0x106028805b008200b40bc805b00d20144020814100b600b40b2404180ca0104028805b005a1cec02d8051005a019431f815901fd0196028861d00c901a600483bc80cb006c020805b005a3ce4028815f1ede034477f8001273202940018075009621147b581a91ec9010602880370592016c068802d00ca010400b80691dfe37ec9858f6927321b740c1406980360106032805100b600b4020938c80cb1874028c07300a23c2c032805b00a203440078d6b00d220a483e4069800e401c01b80e900d200d4094808a80d3001c4b48471002a387403791cb04c641aa032c05100e641b2028c07301c2016c068802d00a200a4810815d0d59014602d802d00a218fc0ac801b2b890146744805b00ca05ac028809d0069014618f803700a20794239801b110a20a4799405180d2307c00d800300a23cb2034c0d1183e006c00888c31a4d019602d805f805a4e4202dc05f212a01a402d805fa84a006c03481ae80b7022402d8065215d016e02b805f00b643ea044c03701d251d406940698c3a01a202fc05f214501a604b80572ab1017e00d80410036187405c4041805a03fc01680d1000e02bc0148009011a1a7c5c5861d215a029485b82a100de420a01ec8bb006e03a434b86f30eb2062c371403780be033c01e8041006e01a48c08225027500de01b803d00be033c00f909500ca0532034c61d006f010401e80a300be033c01b94a4808322ec01e805f019e01040a68041007a017c0678096808300f4051804100365292020c03d1176006c30e9572807b00f445d803d03620edc01ec0a3016e307c034801b016e028c02f806901120334000803d1e5a01d40b5403d80d202dc06080a7014602fc01a80890c7e00f400486191e621c6c0828f330d02010205fc089016e01a4051804b02d5022603480b70112028c7444069816e029c0448fd50146032c01a806921aa3c840a9800f1b0101a605b80a3019600d405f80a7007a3f5402f80cd00120004785800720de03cc31f82630bea1f9c03494c7062a512c023959d011e4d5c19f847103460d0a065c0b70112017c06780cb039502fe05b80a320d9012e322804a816f187401e40a7807a187404480a30a76028c02f80cd1faa407c051805f019a3bdc071863f009602da044c03d1faa028c02f80cd019e187404480a7203e3bdca6f82a501c6097c81385c72b3e186405f902881c703d402f40a7811200f430e80a3014e00d407180f30f96039a079c0a3239e47849bf8c1e81cf0c7c2c3861d0146323c0e48c1e81c700f430e80a30112038600d8f22814f029c051803d0c3a022404ec09d272d029e044803d014618740b54089807a18747ea80a3014e56c48368f0b000e41bc18f80890d0a1cbc70e90770aee511490d91e6816f005470840a7807a187405180351faa56c48368f0b20de0c7c2c3825503f2023c05380e101ce045a053c29d04aa1f9c05b90be807b3f5405380f901e600f407180a3013603ec78980f71ec903ee00d90ad0b0e001c18f8009037e095485a834d0e3602f485b90b1001e070c6b9806f1c4903e6079803d0146026c7ea80e3063e43e48758f270b0e0954152907081e7028c9c9803d01c6028c04d805f019e03cc09e8f130306516405240f39faa029c01281fd019e097c00d8007216e02242c4816c81c7017c06680e2807b017c066803d01c7549caf0403d9faa029c02f80cf007a027c18686450096029204fc00701fa420a01ec21b007a00242c3809f01ee001c8488f132106038c2fa90b7062a0b640df90b315ae42d204fc0a320e2437c86b809f1d76516c12a403d807a315c051801b01ee3c9a051c05f019e015a02fc0f90226028c02f80f901f5017e7f0805f01e504860398f9c82371874771406d821201b2089c0f90226028c7d2805f0521044e07c88bb021903e6039861d1f3a006c77140a381f2028c089861b0369044e07c861901470edc051875481f301b4051c0a301f207740d6411180e63ef2051c0f90222001c051861d1f49044630e83b7021b006c77540f981f2044407dcfd501f60194086411181f20edc7f0410d803a55ca07dcfdb005a3f5a07cc6190c3a03e40398fbb02ba3f0207ccfd51d6a132402b40d596460aba065c0fd000d015602a8f2a80eb118c99f822f171e01d205dc0911b01027631e804a80b722ec87740558036025a01bc01d21dd004e02d809d02be009431a80130c3600dc1e1805f018a35f201bc15f0e9e03fa009c01300aa18d40af861d0c36427c01b90a8816b438c7ea90dc813b015460f4085802a01fe00c8f2480b7015c1e3805a80ab02ec05a807f0782016c04780550236437a02ac09d01760f0402d808f044200d405a807f00aa02149d6409d813a02ee03f808f02be02d430d811b216902e60c490ae816b18741e0805b016a023c02340b58782016c351807f0c3202840078f30814302146c8409d8782016c03f808f010a09d202dc5f300d901660e981d0807343a430c871b21cd00c6836801b0181000e27b87b70a12000c09a845f0bba078a001c4f709b60f7400184f70d360f7426d8577013a1c149bd819101a2016c5e1802d0b5a176405c8039006200d201cc0390e0a02d40ec92f90f9205ccac68205047e028402c800681734dec068809d09ee1a6c1ee84db086e15dc05c80292b0a4be440d40b9813a016c9bd80d109ee) (q (ReplayFast.packedGroup 6 0x8c044400b8006002c039800300c1013e007802d009b026c88a4043878e0002020c00f005a1dda01bc02d00063daa017c01b1ed1003e002861d0c3600b41e3800f216a1a7c1ce80198002427a007c005001e00b41e38019077a046200cc049003e01f4002802d021d003e002861d005a01440178005008200b4049400b805a0142002c171001e00e4005808f0032001c9c5800501610066005800f0072023c9c380230161004e0488034801f0034009800b001e017401a863f0032001404880b080334e1c0828834801b0084008800d270e001c01e8e1c8017002c009c08700a9002e005804d008e18fc00390070bea020c18a801320de003c02e80350032027402740198782161c031888f018a22745d080388027017401a920f0032028a005c0130782002a009c03700fe004a01bc01500270134023800f00ba00d40338037003a38d41e080131c7a186471f80430e3600e2021c5850e4e1f5c719403780ce013401b805d006a001c83780832806028c0ba80388027004c0218e1c80cf3c2c026c00f00ba00d4008801b00ce013460f8d2700d6022c77181e50a1a11cc46694bf007215dc0098547067201bc05492b080cf0044023805d0052029c01c800f00ba00a401a888f0fce052403340a7801e017401a8011003e1864053801b003e037c79240a79b22054c87a40679b06054c60f400f80ce07f4053800f003e071403340a79176019e0338037278d021e01680872725028e02e8035087a387404ec22f20ed021e04e83c7010e02c204ec619013a00bc798409d805e0262005c04d0015026600d8062800300040be40958002065a045c001031d0226000827c810f000491b407d8002058a03cc00101c901d600080c680470004011400b8002002a037c00102cd019e71b80151e4d0176000831a804f0004013405b83060a82028d3992719012e3848140800b0004002404180f2001a01ec001012900e6799801b20f900de00081508063000406b400f837200040ad90d4801313ac42940018012016c45d805100e600c402084c9006e03a401e804700021fc401c932d001e2f4a01cc001007201cc02895c2800302640004039806e0144039800900b622ec6c38f27022a00043828041006243fc01c81e680130004004805d008200dc018805b0f6e139402594ed107e1fa4286841700a201cc26480e901a62f8c0fc82b9026615242b5856d0ac2559c95b829d17ea2b4416186ef0286055c4448b0917e647f42db834b02ee0054984404b80b61edc2728001117601440398031008200dc0049071007a011c153956700cd00f60ca800180b622ec0288073007a41c4039805100de011c025803d00b600c402084c9006e143403a803504be000420b87b717c641dc0fc82b90e8a15843938bf680030104264805b00a201cc03a803504be00040378047009600c401b8d271b1a4dc4440826680eb012c02d80410122000401e805100e635aa000c04b000201cc028805b11764ee2037c05b11760144039806f277201bc0258001856e0002037c03d00b60144039803701d2001c6b5841701de013e0458f0a809700f4028807320f900f603a803700820224286806f00b601440398031013a00f4023804b21b2000439382b7087232a46c0404b806200dc020850d00b601440398001107e1fa400d91d5002e0c546f985f5009607944668034800300dc020850d00b60144039800100f900f601b80410112143402d805100e6000401e804f00fb53b4a0284d109ca00d42bb83dd010e02b4a94404f80a200dc02d8073008213240748009014600d408181d700fa013c06940a3907e1fa402080370012014456b850d00e600c4466858503ca17d418a951d2a463cc201ec03700820224286806f00b6014403980310992186486d80eb007a00d479082bf01e2501204ec03700820224286806f00b6014403984c904be00d4466940503ca0adc04e80bb0082132401b80e90012098c2fa80bd025e0ccc069409d80b60324028809780e605aa044c07300b622ec028939080df016c45d805100e64e44039801700a201bc01a8089003637ca044c70100b501be020803100ea1ce4037407580e6014400d8f3280df00dc020850d00b601440398031099216141908091280a4acc12a82b7057e0a9c6c7803d1b210196059938680b701047ea807318320146028805b0c3a00c40208fd509923c4409e80b30f69016e30e8051003601047ea909f01661602028c031006e0b2402084c901d222ec02d861d00de001c0328d73026203fc20b87b7034242dc02884e51c4a097c04f80eb21624fdc429876080df006c02d4065801e016e45d861d1e26016c27287b71176047a02dc0411176187402d80650fce47849458f6500d31c040524065806e187430d8f6d00b600c416480090536493c1a68ad71e71014630e88bb043622ec02883d9086e496c272804102d2187402dcf1302be3dba028d25b117600dc074861d00360a8405281a1000d00e60188009054a0d3402e90b6806300c40288039028222ec0b2403980e641b401c80111b0500e6039906d0062434c02888bb0136002400b8e3328b200d401c8037008200c403990d300a222ec04d850d280a024415b8d8280a300c40208fd50992444c0a08057016900c60208fd5006218740288261229d0146018861d1176076a018c32b0061) (ReplayFast.packedGroup 5 0x1cc0e08073001618740018f2507821c6c7858f3302d651640094003827e187400880730006021400740038002000c795401180e6005400740038046000a007c001004618746f98e3b003a38d4001d2b1082e000c03a8a15010218a2005c0730c32187404c8f30800700043db84170ad62f8c04786af0072066c009400180761874039804f00e600b4007800103aa00ec010801903be00940058011058215dc00f9121000644d4393801701b6391412685b4802300b400780330075000601d8025004200640ef802d078e0504008861b0016018400d80011a5e009c01f8029005600dc0f0918680430094010802d005e187401dc07300764e5c012401f803e009201dc073004a003c7448073105200e40018047004a00ec02087151e45010603980211e5900ee00d8025800e0066007802d0076006439d803b0c3a008402e802d001e00ec52280190376057c0218239004a448400191351e721c9c156807705722f12012c02d0032017400781388033017401683c7004a006402280011cb50066012803b0032057c0a0804300ba00b40018c610b8e061a012c017003300ec012802d078e187400c402580760504021805d005a000c012832114a6087c08582e8804b00ec022802d216e00940468040808b187401d404380760084016811d002e00ec02e8021005a216a01dc05d008601cc016803b20e1010e02e809680830084007802d210642c40c290ac8077387400a92aa804300ec0398021005a010487580ed020d01060168043007701cc038861d00e61864010863302b20402010c06d008a00ec02080210006186407680a0808b1874020c06d001e01140c6802d00060104036804f069a136400783c7009616d419080790155012e022829d0fc61f1c8f8802d078e006c04a8060808b00b49c9403b808200ec03680410c3a1864319815904a50106036802d018641c4016810901fd002e039800b00820114007802d02ba00ca022c0450016010402f806300960182031c02d078e001c26a800100c2116484f405f8c3a0106005804102d601d40034041804e002e005802d008241c4020800b00bd0106020800b008a018c033804b82be00b41e3801b012a012c7b7406780c6002c01680070046016a031c00b00c300b405240418016003c01683128017002c020800b0c3a003c744400b8c3a0a3c01a800b008e20a401c832100c21f9c3f191cf0f8e522c101823f04261a94031801b01b9018e6b5800720ee008c03d8e1c80c307e414e404580c2003c022807329310186022861d00c201cc09082a5036e044441485c71f85018602280730235011601684c9021a011202ec03d078e))) (q (ReplayFast.packedGroup 3 0x447b280692731003e00080030412003c7b3801180360022007c00b0012057c00182090612082400180510412000c00840098002000c104800b215e03fc007909f07821c6c85b8009215a0046048805a80130004104800b000603fc007909f07821c6c85b8f13000e42bc342809f01d642c400490b2801f000c1049382801b001c06c849927764202005c00d00160192006c00b00064f1a005c00b00063c9c155826f1a4d002e00188bb00a5000e30e8073001a01cc30e800300b20004039861d0006349c6c5801d1b0a0f04005871b00721c0401a8585007a079423985050b46139406a804680070004039861d00aa) (q (ReplayFast.packedGroup 2 0x2001c073001500060098001000a073400482688003004c0008003002a001c7868075006213a484283d31c3d00060008015210d000e0018011001a0056132800311760042009c0030023000402b8011001e0132008c011033a0144003804900f9004600281cd0011003e00080570013000c1048009001e) (ReplayFast.packedGroup 0 0x780030282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40956 : (runProg 6 (evenMask 217) (s40956,get4 s40956 0) p40956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h74 h82 h89 h110 h114 h116 h119 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s40956 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3618,Z7395,(R u65 Z28 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4556,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1845,Z5693,Z1845,Z1845⟩,⟨(R u112 Z2476 112),(R Z6914 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z320,Z3848,(R Z7502 u82 82),Z320⟩,⟨(R u32 Z1219 32),Z4779,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,Z6274,Z2007,Z2007⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z7043 u74 74),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z548,Z4082,Z7604,Z548⟩,⟨(R u96 Z1444 96),Z5103,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6723,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u116 Z3098 116),(R Z7194 u74 74),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z721 u110 110),Z4302,Z7734,(R Z721 u110 110)⟩,⟨(R u96 Z1601 96),Z5253,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2306,Z6806,Z2306,Z2306⟩,⟨Z3395,(R Z7284 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z7414,Z141⟩,⟨Z1114,Z4622,Z1114,Z1114⟩,⟨Z1873,Z5879,Z1873,Z1873⟩,⟨(R u116 Z2671 116),(R (R Z6948 u82 82) u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3873,(R Z7523 u82 82),(R Z352 u67 67)⟩,⟨Z1307,Z4907,Z1307,Z1307⟩,⟨(R u48 Z2032 48),Z6338,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2936 113),Z7073,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z599,Z4126,Z7643,Z599⟩,⟨Z1484,Z5145,Z1484,Z1484⟩,⟨Z2218,(R Z6748 u74 74),Z2218,Z2218⟩,⟨Z3150,(R Z7215 u74 74),Z3150,Z3150⟩⟩,⟨⟨Z765,Z4370,Z7773,Z765⟩,⟨(R u32 Z1637 32),Z5303,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2339,Z6828,Z2339,Z2339⟩,⟨Z3455,(R (R Z7309 u82 82) u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3708,(R Z7437 u89 89),(R u65 Z225 65)⟩,⟨Z1149,Z4694,Z1149,Z1149⟩,⟨Z1932,(R Z6046 u82 82),Z1932,Z1932⟩,⟨(R u113 Z2724 113),(R Z6971 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z391,Z3992,(R Z7547 u82 82),Z391⟩,⟨Z1362,Z4929,Z1362,Z1362⟩,⟨(R u112 Z2073 112),(R Z6393 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2996 u114 114),Z7109,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4182,Z7666,(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1517 u89 89),Z5198,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2238,Z6766,Z2238,Z2238⟩,⟨Z3193,(R Z7235 u74 74),Z3193,Z3193⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4438,Z7846,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5439,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2363 48),Z6848,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3514,Z7330,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z276,Z3762,Z7469,Z276⟩,⟨(R u119 Z1189 119),Z4754,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1966,(R Z6175 u74 74),Z1966,Z1966⟩,⟨Z2780,Z6996,Z2780,Z2780⟩⟩,⟨⟨(R u2 Z476 2),Z4042,(R Z7580 u89 89),(R u2 Z476 2)⟩,⟨(R Z1408 u89 89),Z5062,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2134,Z6557,Z2134,Z2134⟩,⟨(R u127 Z3044 127),(R (R Z7174 u74 74) u82 82),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z666,Z4234,(R Z7700 u89 89),Z666⟩,⟨(R u96 Z1549 96),Z5220,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z6784,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7255 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z989,Z4494,Z989,Z989⟩,⟨Z1770,Z5519,Z1770,Z1770⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6881,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3555,Z7353,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R Z7399 u82 82),(R u65 Z32 65)⟩,⟨Z1089,Z4570,Z1089,Z1089⟩,⟨(R u116 Z1850 116),Z5732,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R u112 (R Z2487 u110 110) 112) u128 128),Z6919,(R (R u112 (R Z2487 u110 110) 112) u128 128),(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩⟩,⟨⟨Z329,Z3859,(R Z7509 u82 82),Z329⟩,⟨(R u96 Z1235 96),Z4803,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2014,(R Z6294 u82 82),Z2014,Z2014⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7050 u74 74),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R Z559 u67 67),Z4092,Z7611,(R Z559 u67 67)⟩,⟨(R u96 Z1451 96),Z5121,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2201,Z6730,Z2201,Z2201⟩,⟨(R (R Z3128 u57 57) u63 63),(R Z7201 u74 74),(R (R Z3128 u57 57) u63 63),(R (R Z3128 u57 57) u63 63)⟩⟩,⟨⟨Z736,Z4320,Z7740,Z736⟩,⟨(R u127 (R u96 Z1605 96) 127),Z5261,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2314,Z6810,Z2314,Z2314⟩,⟨Z3427,(R Z7293 u82 82),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z160,Z3679,Z7421,Z160⟩,⟨Z1124,Z4638,Z1124,Z1124⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5951,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6952 u82 82),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z366,Z3877,(R Z7529 u82 82),Z366⟩,⟨Z1317,Z4912,Z1317,Z1317⟩,⟨(R u48 Z2041 48),(R Z6353 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,(R Z7082 u82 82),Z2962,Z2962⟩⟩,⟨⟨(R Z612 u74 74),Z4142,Z7649,(R Z612 u74 74)⟩,⟨Z1489,Z5160,Z1489,Z1489⟩,⟨Z2225,(R Z6752 u74 74),Z2225,Z2225⟩,⟨Z3164,(R Z7219 u74 74),Z3164,Z3164⟩⟩,⟨⟨Z772,Z4386,Z7781,Z772⟩,⟨(R u32 Z1642 32),Z5323,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2343 u110 110),(R Z6832 u89 89),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3462,(R Z7313 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3719,Z7444,(R u65 Z232 65)⟩,⟨(R Z1172 u55 55),Z4714,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1945,Z6081,Z1945,Z1945⟩,⟨Z2748,Z6975,Z2748,Z2748⟩⟩,⟨⟨Z404,Z4002,(R Z7558 u82 82),Z404⟩,⟨Z1374,Z4935,Z1374,Z1374⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨(R u51 Z3007 51),(R Z7118 u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z648,Z4196,Z7681,Z648⟩,⟨(R u32 Z1521 32),Z5203,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2242,Z6770,Z2242,Z2242⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7239 u74 74) u89 89),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u2 Z900 2),Z4452,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u48 Z2403 48),Z6854,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3522,Z7334,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z288,Z3810,Z7488,Z288⟩,⟨(R u119 Z1193 119),Z4761,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1973,(R Z6193 u74 74),Z1973,Z1973⟩,⟨(R Z2785 u114 114),Z7004,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z512,Z4056,(R Z7587 u89 89),Z512⟩,⟨(R Z1412 u89 89),Z5066,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2145,Z6641,Z2145,Z2145⟩,⟨Z3056,(R Z7178 u74 74),Z3056,Z3056⟩⟩,⟨⟨Z670,Z4246,(R Z7705 u89 89),Z670⟩,⟨(R u96 Z1559 96),Z5226,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z6792,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3324,(R Z7260 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R Z1014 u52 52),Z4506,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5539,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2458 48),Z6889,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3561,Z7360,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3658,(R Z7403 u82 82),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1094,Z4590,Z1094,Z1094⟩,⟨Z1857,Z5744,Z1857,Z1857⟩,⟨(R u113 Z2518 113),Z6933,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z336,Z3863,(R (R Z7513 u82 82) u89 89),Z336⟩,⟨(R u96 Z1242 96),Z4810,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2018,Z6310,Z2018,Z2018⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7057 u89 89),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R Z564 u67 67),Z4102,Z7630,(R Z564 u67 67)⟩,⟨(R u96 Z1458 96),Z5133,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2206,(R Z6734 u82 82),Z2206,Z2206⟩,⟨(R u127 Z3133 127),(R (R Z7205 u74 74) u82 82),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z740,Z4334,Z7747,Z740⟩,⟨(R u32 Z1627 32),Z5265,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2319,Z6816,Z2319,Z2319⟩,⟨Z3437,Z7297,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z186,Z3686,Z7425,Z186⟩,⟨Z1137,Z4658,Z1137,Z1137⟩,⟨Z1920,(R Z5974 u82 82),Z1920,Z1920⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6958 u82 82),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z378,Z3974,(R Z7534 u82 82),Z378⟩,⟨Z1333,Z4918,Z1333,Z1333⟩,⟨(R u48 Z2050 48),(R Z6365 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2978,(R Z7090 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R Z617 u74 74),Z4154,Z7653,(R Z617 u74 74)⟩,⟨Z1502,Z5173,Z1502,Z1502⟩,⟨Z2229,(R Z6756 u74 74),Z2229,Z2229⟩,⟨Z3176,(R Z7225 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z777,Z4402,Z7796,Z777⟩,⟨(R u96 Z1646 96),Z5431,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),(R Z6838 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3467,(R Z7319 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3733,Z7452,(R u65 Z239 65)⟩,⟨(R u119 Z1178 119),Z4735,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1951,Z6129,Z1951,Z1951⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6984 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z450 65),Z4014,(R Z7566 u82 82),(R u65 Z450 65)⟩,⟨Z1383,Z4985,Z1383,Z1383⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6474,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u127 Z3026 127),Z7137,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z653,Z4206,(R Z7689 u89 89),Z653⟩,⟨(R u32 Z1531 32),Z5211,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),Z6776,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3249 127),(R (R Z7245 u74 74) u89 89),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u51 Z943 51),Z4470,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u2 Z1730 2),Z5469,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2410 48),Z6861,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3530,Z7341,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3826,(R Z7492 u82 82),(R Z295 u66 66)⟩,⟨(R u32 Z1203 32),Z4769,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,(R Z6205 u74 74),Z1977,Z1977⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7015,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨Z531,Z4064,Z7592,Z531⟩,⟨(R u32 Z1419 32),Z5070,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2162,(R Z6714 u74 74),Z2162,Z2162⟩,⟨(R Z3078 u52 52),(R Z7185 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z692,Z4266,(R Z7715 u89 89),Z692⟩,⟨(R u32 Z1573 32),Z5236,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R Z6796 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3335,(R Z7265 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z1023,Z4526,Z1023,Z1023⟩,⟨(R (R Z1815 u67 67) u115 115),Z5636,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),(R (R Z6903 u74 74) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3575,Z7369,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3665,(R Z7410 u82 82),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1100,Z4602,Z1100,Z1100⟩,⟨(R u116 Z1863 116),Z5800,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6941,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R Z347 u67 67),Z3869,(R (R Z7519 u82 82) u89 89),(R Z347 u67 67)⟩,⟨Z1255,Z4883,Z1255,Z1255⟩,⟨(R u119 Z2022 119),Z6315,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2924 113),Z7067,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z587,Z4114,(R Z7636 u89 89),Z587⟩,⟨Z1476,Z5141,Z1476,Z1476⟩,⟨Z2211,Z6738,Z2211,Z2211⟩,⟨Z3139,(R (R Z7210 u74 74) u82 82),Z3139,Z3139⟩⟩,⟨⟨Z761,Z4350,Z7766,Z761⟩,⟨(R u32 Z1632 32),Z5287,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2335,Z6821,Z2335,Z2335⟩,⟨Z3447,Z7305,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3701,Z7433,(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1144 u82 82),Z4674,(R Z1144 u82 82),(R Z1144 u82 82)⟩,⟨Z1925,Z6029,Z1925,Z1925⟩,⟨(R u113 Z2714 113),Z6963,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z383,Z3982,(R Z7539 u82 82),Z383⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4923,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2065 112),(R Z6373 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,Z7097,Z2988,Z2988⟩⟩,⟨⟨Z628,Z4170,Z7659,Z628⟩,⟨Z1512,Z5184,Z1512,Z1512⟩,⟨Z2233,(R Z6762 u74 74),Z2233,Z2233⟩,⟨Z3182,(R Z7229 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4422,Z7811,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z5435,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2359 48),Z6843,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3503,Z7323,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z262,Z3758,Z7459,Z262⟩,⟨Z1185,Z4740,Z1185,Z1185⟩,⟨Z1957,Z6158,Z1957,Z1957⟩,⟨Z2770,(R Z6991 u89 89),Z2770,Z2770⟩⟩,⟨⟨Z472,Z4026,Z7573,Z472⟩,⟨Z1403,Z5057,Z1403,Z1403⟩,⟨Z2128,Z6533,Z2128,Z2128⟩,⟨(R u127 Z3032 127),Z7145,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z658,Z4222,(R Z7695 u89 89),Z658⟩,⟨(R u32 Z1535 32),Z5215,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),Z6780,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 (R u119 Z3254 119) 127),(R Z7249 u74 74),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R Z984 u115 115),Z4484,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5490,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2431 112),Z6867,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3540,(R Z7345 u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z300,Z3830,(R Z7498 u82 82),Z300⟩,⟨(R u32 Z1212 32),Z4774,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2001 u55 55),Z6246,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u127 (R u119 Z2833 119) 127),Z7030,(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩⟩,⟨⟨Z539,Z4072,Z7597,Z539⟩,⟨(R u32 Z1430 32),Z5089,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z6719,Z2176,Z2176⟩,⟨(R u116 Z3087 116),(R Z7190 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z697,Z4282,(R Z7726 u89 89),Z697⟩,⟨(R u32 Z1578 32),Z5241,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2300,(R Z6801 u82 82),Z2300,Z2300⟩,⟨Z3388,(R Z7273 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u116 Z1035 116),Z4538,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1827,Z5658,Z1827,Z1827⟩,⟨(R u48 Z2469 48),(R Z6907 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3614,Z7376,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3619,Z7396,(R u65 Z29 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4558,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1846,Z5712,Z1846,Z1846⟩,⟨(R u112 Z2481 112),(R Z6915 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3852,(R Z7503 u82 82),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z4782,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2009 119),Z6282,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2864 u55 55),(R Z7044 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z550,Z4086,Z7605,Z550⟩,⟨(R u96 Z1445 96),Z5104,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z6724,Z2189,Z2189⟩,⟨(R Z3101 u128 128),(R Z7197 u74 74),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4306,Z7736,(R (R Z723 u74 74) u110 110)⟩,⟨(R u127 (R u96 Z1602 96) 127),Z5258,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2311,(R Z6807 u89 89),Z2311,Z2311⟩,⟨Z3397,(R Z7285 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3674,Z7415,(R u2 Z152 2)⟩,⟨Z1117,Z4626,Z1117,Z1117⟩,⟨(R (R Z1892 u33 33) u53 53),Z5883,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2672 116),(R Z6949 u82 82),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z353,Z3874,(R Z7524 u82 82),Z353⟩,⟨Z1313,Z4908,Z1313,Z1313⟩,⟨(R u48 Z2035 48),Z6342,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,Z7074,Z2946,Z2946⟩⟩,⟨⟨Z600,Z4130,Z7644,Z600⟩,⟨Z1485,Z5146,Z1485,Z1485⟩,⟨Z2219,(R Z6749 u74 74),Z2219,Z2219⟩,⟨Z3156,(R (R Z7216 u74 74) u89 89),Z3156,Z3156⟩⟩,⟨⟨Z767,Z4374,Z7774,Z767⟩,⟨(R u32 Z1638 32),Z5304,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2340,(R Z6829 u89 89),Z2340,Z2340⟩,⟨Z3456,(R Z7310 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3710,(R Z7439 u89 89),(R u65 Z226 65)⟩,⟨Z1151,Z4698,Z1151,Z1151⟩,⟨Z1933,Z6061,Z1933,Z1933⟩,⟨(R u113 Z2725 113),Z6972,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z392,Z3994,(R Z7549 u82 82),Z392⟩,⟨Z1363,Z4932,Z1363,Z1363⟩,⟨(R u112 Z2074 112),(R Z6394 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2997 u114 114),Z7110,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z645,Z4190,Z7670,Z645⟩,⟨(R Z1518 u89 89),Z5200,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2239,Z6767,Z2239,Z2239⟩,⟨Z3202,(R Z7236 u74 74),Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4442,Z7852,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2364 48),Z6849,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3515,Z7331,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z277,Z3763,Z7472,Z277⟩,⟨(R u119 Z1190 119),Z4757,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1969,(R (R Z6177 u74 74) u82 82),Z1969,Z1969⟩,⟨(R Z2781 u114 114),Z6999,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u2 Z477 2),Z4050,(R Z7581 u89 89),(R u2 Z477 2)⟩,⟨(R Z1409 u89 89),Z5063,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2135,Z6569,Z2135,Z2135⟩,⟨(R Z3049 u115 115),(R Z7175 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z667,Z4236,(R Z7702 u89 89),Z667⟩,⟨(R u96 Z1556 96),Z5222,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z6785,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7256 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z992,Z4496,Z992,Z992⟩,⟨(R u51 Z1771 51),Z5534,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2436 112),Z6882,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3557,Z7354,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3644,(R (R Z7400 u82 82) u89 89),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1090,Z4574,Z1090,Z1090⟩,⟨(R u116 Z1852 116),Z5733,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2515 113),Z6923,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z330,Z3860,(R Z7510 u82 82),Z330⟩,⟨(R u96 Z1236 96),Z4807,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2015 119),Z6298,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2869 119),(R Z7051 u74 74),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z560 u67 67),Z4094,Z7615,(R Z560 u67 67)⟩,⟨(R u96 Z1452 96),Z5122,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,(R Z6731 u74 74),Z2203,Z2203⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7202 u74 74) u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z737,Z4322,Z7741,Z737⟩,⟨(R u96 Z1606 96),Z5262,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2315,Z6811,Z2315,Z2315⟩,⟨Z3433,Z7294,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3680,Z7422,Z161⟩,⟨Z1129,Z4642,Z1129,Z1129⟩,⟨Z1899,Z5955,Z1899,Z1899⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6954 u82 82),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z372,Z3878,(R Z7530 u82 82),Z372⟩,⟨Z1324,Z4913,Z1324,Z1324⟩,⟨(R u48 Z2045 48),(R (R Z6357 u82 82) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,(R Z7083 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z613 u74 74),Z4146,Z7650,(R Z613 u74 74)⟩,⟨Z1490,Z5163,Z1490,Z1490⟩,⟨Z2226,(R (R Z6753 u74 74) u89 89),Z2226,Z2226⟩,⟨Z3165,(R Z7220 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z773,Z4390,Z7789,Z773⟩,⟨(R u96 Z1643 96),Z5368,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2344 u110 110),(R Z6834 u89 89),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3463,(R Z7315 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3721,Z7446,(R u65 Z233 65)⟩,⟨(R Z1173 u55 55),Z4722,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1946,Z6090,Z1946,Z1946⟩,⟨Z2749,Z6977,Z2749,Z2749⟩⟩,⟨⟨Z405,Z4006,(R Z7559 u82 82),Z405⟩,⟨Z1375,Z4953,Z1375,Z1375⟩,⟨Z2084,Z6413,Z2084,Z2084⟩,⟨Z3009,(R Z7125 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z650,Z4198,Z7685,Z650⟩,⟨(R u32 Z1522 32),Z5206,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2243 48),Z6771,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7240 u74 74) u89 89),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4454,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1723,Z5460,Z1723,Z1723⟩,⟨(R u48 Z2405 48),Z6856,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3524,Z7335,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z289,Z3813,(R Z7489 u82 82),Z289⟩,⟨(R u119 Z1194 119),Z4762,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1974 u110 110),(R Z6194 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2786 u114 114),Z7006,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z518,Z4058,Z7588,Z518⟩,⟨Z1413,Z5067,Z1413,Z1413⟩,⟨Z2146,Z6649,Z2146,Z2146⟩,⟨(R Z3073 u52 52),(R Z7179 u74 74),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z671,Z4248,(R Z7707 u89 89),Z671⟩,⟨(R u96 Z1560 96),Z5228,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),(R Z6793 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,(R Z7262 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R Z1015 u52 52),Z4514,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1796,Z5603,Z1796,Z1796⟩,⟨(R u48 Z2459 48),(R Z6890 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3564,Z7365,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3660,(R Z7404 u82 82),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1095,Z4594,Z1095,Z1095⟩,⟨(R u116 Z1858 116),Z5745,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2519 113),Z6934,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3864,(R (R Z7514 u82 82) u89 89),Z340⟩,⟨(R u96 Z1244 96),Z4827,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2019 119),Z6311,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u116 Z2878 116),Z7058,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z565,Z4104,(R Z7633 u89 89),Z565⟩,⟨Z1463,Z5138,Z1463,Z1463⟩,⟨Z2208,Z6735,Z2208,Z2208⟩,⟨(R u127 Z3134 127),(R (R Z7206 u74 74) u82 82),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z747,Z4338,Z7751,Z747⟩,⟨(R u32 Z1628 32),Z5266,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2332,Z6817,Z2332,Z2332⟩,⟨Z3439,Z7298,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z187,Z3688,Z7426,Z187⟩,⟨Z1141,Z4660,Z1141,Z1141⟩,⟨Z1922,Z6002,Z1922,Z1922⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6960 u89 89),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z379,Z3976,(R Z7536 u82 82),Z379⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4919,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2058 112),(R Z6366 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2979,(R Z7092 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z618,Z4158,Z7655,Z618⟩,⟨Z1506,Z5176,Z1506,Z1506⟩,⟨Z2230,(R Z6757 u74 74),Z2230,Z2230⟩,⟨Z3179,(R Z7226 u74 74),Z3179,Z3179⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4406,Z7801,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5432,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2350 48),Z6839,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3488,Z7320,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z247,Z3735,Z7453,Z247⟩,⟨Z1180,Z4736,Z1180,Z1180⟩,⟨Z1953,Z6133,Z1953,Z1953⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6987 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4018,(R Z7567 u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1394,Z4996,Z1394,Z1394⟩,⟨Z2110,(R Z6493 u89 89),Z2110,Z2110⟩,⟨Z3028,Z7140,Z3028,Z3028⟩⟩,⟨⟨Z654,Z4210,(R Z7690 u89 89),Z654⟩,⟨(R u32 Z1532 32),Z5212,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2253 48),Z6777,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3250 127),(R (R Z7246 u74 74) u89 89),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u51 Z945 51),Z4474,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5470,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6862,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3533,Z7342,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3827,(R Z7493 u82 82),(R Z296 u66 66)⟩,⟨(R u32 Z1206 32),Z4770,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,(R Z6207 u74 74),Z1990,Z1990⟩,⟨(R u119 Z2823 119),Z7017,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4066,Z7594,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5071,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2164,Z6715,Z2164,Z2164⟩,⟨(R u116 Z3080 116),(R Z7186 u74 74),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z693,Z4270,(R Z7716 u89 89),Z693⟩,⟨(R u32 Z1574 32),Z5237,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R Z6797 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3337,(R Z7269 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u116 Z1024 116),Z4530,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5638,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2464 48),(R Z6904 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3589,Z7370,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3666,Z7411,(R u2 (R u1 Z43 1) 2)⟩,⟨Z1101,Z4606,Z1101,Z1101⟩,⟨(R u116 Z1864 116),Z5838,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6945,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z348 u67 67),Z3870,(R (R Z7520 u82 82) u89 89),(R Z348 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4904,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2023 119),Z6317,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2927 113),(R Z7068 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z588,Z4116,(R Z7638 u89 89),Z588⟩,⟨Z1480,Z5142,Z1480,Z1480⟩,⟨Z2212,Z6739,Z2212,Z2212⟩,⟨Z3141,(R (R Z7212 u74 74) u82 82),Z3141,Z3141⟩⟩,⟨⟨Z762,Z4354,Z7768,Z762⟩,⟨(R u32 Z1633 32),Z5292,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2336,Z6824,Z2336,Z2336⟩,⟨Z3451,Z7306,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3703,(R Z7434 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1146 u82 82),Z4678,(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨Z1929,(R Z6035 u74 74),Z1929,Z1929⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6964,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z385,Z3984,(R Z7541 u82 82),Z385⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4924,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2067 112),(R Z6374 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,Z7098,Z2991,Z2991⟩⟩,⟨⟨Z634,Z4172,Z7660,Z634⟩,⟨(R Z1513 u89 89),Z5185,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2235,(R Z6763 u74 74),Z2235,Z2235⟩,⟨Z3184,(R Z7230 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4426,Z7825,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z5436,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2360 48),Z6845,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3509,Z7325,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z263,Z3759,Z7460,Z263⟩,⟨Z1186,Z4746,Z1186,Z1186⟩,⟨Z1960,Z6162,Z1960,Z1960⟩,⟨Z2774,Z6992,Z2774,Z2774⟩⟩,⟨⟨(R u2 Z473 2),Z4030,Z7576,(R u2 Z473 2)⟩,⟨Z1404,Z5058,Z1404,Z1404⟩,⟨Z2130,Z6537,Z2130,Z2130⟩,⟨Z3035,Z7151,Z3035,Z3035⟩⟩,⟨⟨Z659,Z4226,(R Z7696 u89 89),Z659⟩,⟨(R u96 Z1546 96),Z5216,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),Z6781,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 (R u119 Z3255 119) 127),(R Z7250 u74 74),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4486,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5492,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2432 112),Z6868,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3542,(R Z7346 u89 89),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z308,Z3831,(R Z7499 u82 82),Z308⟩,⟨(R u32 Z1215 32),Z4775,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2002 u55 55),Z6253,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7039 u74 74) u82 82),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z541,Z4074,Z7598,Z541⟩,⟨(R u32 Z1431 32),Z5091,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2183 u110 110),(R Z6720 u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u116 Z3092 116),(R (R Z7191 u74 74) u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z705,Z4290,(R Z7730 u89 89),Z705⟩,⟨(R u32 Z1580 32),Z5242,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2303,(R Z6803 u82 82),Z2303,Z2303⟩,⟨Z3392,(R Z7275 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R Z1036 u82 82),Z4542,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1840,Z5666,Z1840,Z1840⟩,⟨(R u48 Z2471 48),(R Z6908 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3615,Z7380,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3620,Z7397,(R u65 Z30 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4562,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1847 116),Z5720,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2483 112),(R Z6916 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3854,(R Z7504 u82 82),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z4800,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,Z6290,Z2010,Z2010⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7045 u74 74),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z551,Z4088,Z7607,Z551⟩,⟨(R u96 Z1446 96),Z5110,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2192,Z6726,Z2192,Z2192⟩,⟨Z3105,(R Z7199 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z724,Z4314,Z7738,Z724⟩,⟨(R u96 Z1603 96),Z5259,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2312,Z6808,Z2312,Z2312⟩,⟨Z3399,(R Z7290 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3675,Z7416,Z158⟩,⟨Z1119,Z4630,Z1119,Z1119⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5895,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2673 116),(R Z6950 u82 82),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z356,Z3875,(R Z7526 u82 82),Z356⟩,⟨Z1315,Z4910,Z1315,Z1315⟩,⟨(R u48 Z2038 48),Z6346,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,Z7075,Z2958,Z2958⟩⟩,⟨⟨Z601,Z4134,Z7645,Z601⟩,⟨Z1486,Z5152,Z1486,Z1486⟩,⟨Z2223,(R (R Z6750 u74 74) u82 82),Z2223,Z2223⟩,⟨Z3158,(R Z7217 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z768,Z4378,Z7775,Z768⟩,⟨(R u32 Z1639 32),Z5305,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2341,(R Z6830 u89 89),Z2341,Z2341⟩,⟨Z3458,(R Z7311 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3715,(R Z7441 u89 89),(R u65 Z227 65)⟩,⟨Z1159,Z4702,Z1159,Z1159⟩,⟨Z1934,Z6063,Z1934,Z1934⟩,⟨(R u113 Z2726 113),Z6973,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z401,Z3996,(R Z7550 u82 82),Z401⟩,⟨Z1371,Z4933,Z1371,Z1371⟩,⟨(R u112 Z2076 112),(R Z6397 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2998 u114 114),Z7113,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z646,Z4192,Z7671,Z646⟩,⟨Z1519,Z5201,Z1519,Z1519⟩,⟨Z2240,(R Z6768 u89 89),Z2240,Z2240⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7237 u74 74),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4446,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,Z6851,Z2401,Z2401⟩,⟨Z3517,(R Z7332 u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z282,Z3764,Z7473,Z282⟩,⟨Z1191,Z4758,Z1191,Z1191⟩,⟨(R Z1971 u110 110),(R (R Z6178 u74 74) u82 82),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2782 u114 114),Z7000,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z478,Z4052,(R Z7585 u89 89),Z478⟩,⟨(R Z1410 u89 89),Z5064,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2136,Z6581,Z2136,Z2136⟩,⟨Z3052,(R Z7176 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z668,Z4238,(R Z7703 u89 89),Z668⟩,⟨(R u96 Z1557 96),Z5224,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),Z6786,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7257 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1010,Z4498,Z1010,Z1010⟩,⟨(R u51 Z1773 51),Z5537,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z6887 u82 82),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3559,Z7355,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3654,(R Z7401 u82 82),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1091,Z4578,Z1091,Z1091⟩,⟨(R u116 Z1854 116),Z5738,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2516 113),Z6930,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z334,Z3861,(R Z7511 u82 82),Z334⟩,⟨(R u96 Z1238 96),Z4808,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2016,Z6302,Z2016,Z2016⟩,⟨(R u119 Z2870 119),Z7053,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z562 u67 67),Z4098,Z7616,(R Z562 u67 67)⟩,⟨(R u96 Z1456 96),Z5127,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,Z6732,Z2204,Z2204⟩,⟨(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R Z7203 u74 74) u82 82),(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R (R Z3131 u53 53) u57 57) u63 63)⟩⟩,⟨⟨Z738,Z4326,Z7745,Z738⟩,⟨(R u127 (R u96 Z1607 96) 127),Z5263,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2317,Z6813,Z2317,Z2317⟩,⟨Z3434,Z7295,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z184,Z3683,(R Z7423 u89 89),Z184⟩,⟨Z1130,Z4650,Z1130,Z1130⟩,⟨Z1905,(R Z5962 u74 74),Z1905,Z1905⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6956 u82 82),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z375,Z3879,(R Z7531 u82 82),Z375⟩,⟨Z1327,Z4915,Z1327,Z1327⟩,⟨(R u48 Z2047 48),(R Z6361 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7085 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4148,Z7651,(R Z614 u74 74)⟩,⟨Z1500,Z5167,Z1500,Z1500⟩,⟨Z2227,(R Z6754 u74 74),Z2227,Z2227⟩,⟨Z3166,(R Z7222 u74 74),Z3166,Z3166⟩⟩,⟨⟨Z774,Z4394,Z7794,Z774⟩,⟨(R u96 Z1644 96),Z5418,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2345 u110 110),(R Z6836 u89 89),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3464,(R Z7317 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3724,Z7448,(R u65 Z237 65)⟩,⟨Z1175,Z4733,Z1175,Z1175⟩,⟨Z1948,Z6110,Z1948,Z1948⟩,⟨Z2750,Z6981,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z443 65),Z4008,(R Z7564 u82 82),(R u65 Z443 65)⟩,⟨Z1376,Z4959,Z1376,Z1376⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6417,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3019 51),Z7129,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z651,Z4200,Z7687,Z651⟩,⟨(R u32 Z1523 32),Z5208,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2247 48),Z6772,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7241 u74 74) u89 89),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z936,Z4458,Z936,Z936⟩,⟨(R u2 Z1725 2),Z5467,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2406 48),Z6858,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3525,Z7336,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z293,Z3817,(R (R Z7490 u82 82) u89 89),Z293⟩,⟨Z1195,Z4763,Z1195,Z1195⟩,⟨(R Z1975 u110 110),(R Z6197 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 (R u119 Z2815 119) 127),Z7008,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨Z519,Z4060,Z7589,Z519⟩,⟨(R u32 Z1414 32),Z5068,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2156,Z6678,Z2156,Z2156⟩,⟨Z3075,(R Z7180 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z676,Z4254,(R Z7710 u89 89),Z676⟩,⟨(R u96 Z1561 96),Z5230,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),(R Z6794 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3328,(R Z7263 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z1021,Z4518,Z1021,Z1021⟩,⟨(R Z1812 u115 115),Z5606,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2460 48),Z6896,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3566,Z7367,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3661,(R Z7406 u82 82),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1096,Z4596,Z1096,Z1096⟩,⟨Z1859,Z5796,Z1859,Z1859⟩,⟨(R u113 Z2520 113),(R Z6935 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z341,Z3866,(R (R Z7515 u82 82) u89 89),Z341⟩,⟨(R u96 Z1245 96),Z4836,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2020 119),Z6313,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u116 Z2885 116),Z7060,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z567,Z4106,(R Z7634 u89 89),Z567⟩,⟨Z1466,Z5139,Z1466,Z1466⟩,⟨Z2209,Z6736,Z2209,Z2209⟩,⟨(R u127 Z3135 127),(R (R Z7207 u74 74) u82 82),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨Z748,Z4342,Z7753,Z748⟩,⟨(R u32 Z1629 32),Z5272,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2333,(R Z6818 u89 89),Z2333,Z2333⟩,⟨Z3445,Z7299,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3697,Z7427,(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1142 u82 82),Z4662,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z1923,Z6018,Z1923,Z1923⟩,⟨(R u113 Z2712 113),Z6961,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z380,Z3978,(R Z7537 u82 82),Z380⟩,⟨(R (R Z1355 u82 82) u89 89),Z4921,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2061 112),(R Z6367 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,(R Z7093 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z621,Z4162,Z7657,Z621⟩,⟨Z1507,Z5178,Z1507,Z1507⟩,⟨Z2231,(R Z6759 u74 74),Z2231,Z2231⟩,⟨Z3180,(R (R Z7227 u74 74) u89 89),Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4410,Z7802,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5433,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2351 48),Z6840,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3493,(R Z7321 u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3739,Z7454,(R u2 Z258 2)⟩,⟨(R u119 Z1181 119),Z4737,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1954,Z6137,Z1954,Z1954⟩,⟨Z2768,(R Z6989 u89 89),Z2768,Z2768⟩⟩,⟨⟨(R u2 Z470 2),Z4022,Z7568,(R u2 Z470 2)⟩,⟨Z1395,Z5007,Z1395,Z1395⟩,⟨Z2115,(R Z6497 u89 89),Z2115,Z2115⟩,⟨Z3029,Z7142,Z3029,Z3029⟩⟩,⟨⟨Z656,Z4212,(R Z7692 u89 89),Z656⟩,⟨(R u32 Z1533 32),Z5213,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),Z6778,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 (R u119 Z3251 119) 127),(R (R Z7247 u74 74) u89 89),(R u127 (R u119 Z3251 119) 127),(R u127 (R u119 Z3251 119) 127)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4478,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1749,Z5478,Z1749,Z1749⟩,⟨(R u112 Z2429 112),Z6864,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3534,(R Z7343 u89 89),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3828,(R Z7494 u82 82),(R Z298 u66 66)⟩,⟨(R u32 Z1209 32),Z4771,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1992,(R Z6221 u74 74),Z1992,Z1992⟩,⟨(R u127 (R u119 Z2827 119) 127),Z7028,(R u127 (R u119 Z2827 119) 127),(R u127 (R u119 Z2827 119) 127)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4068,Z7595,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5077,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2165,(R Z6717 u82 82),Z2165,Z2165⟩,⟨Z3081,(R (R Z7188 u74 74) u82 82),Z3081,Z3081⟩⟩,⟨⟨Z694,Z4274,(R Z7717 u89 89),Z694⟩,⟨(R u32 Z1575 32),Z5239,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2292,(R Z6798 u82 82),Z2292,Z2292⟩,⟨Z3339,(R Z7270 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u116 Z1025 116),Z4534,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1818,Z5640,Z1818,Z1818⟩,⟨(R u48 Z2466 48),(R Z6905 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3591,Z7374,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3668,(R Z7412 u89 89),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1102,Z4610,Z1102,Z1102⟩,⟨Z1866,Z5840,Z1866,Z1866⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6946 u82 82),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3871,(R (R Z7521 u82 82) u89 89),(R Z349 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4905,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2025,Z6318,Z2025,Z2025⟩,⟨(R u113 Z2930 113),Z7070,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z590,Z4122,(R Z7640 u89 89),Z590⟩,⟨Z1482,Z5143,Z1482,Z1482⟩,⟨Z2214,Z6743,Z2214,Z2214⟩,⟨(R u127 Z3145 127),(R (R Z7213 u74 74) u82 82),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z763,Z4358,Z7769,Z763⟩,⟨(R u32 Z1634 32),Z5293,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2337,Z6826,Z2337,Z2337⟩,⟨Z3452,(R Z7307 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3704,(R Z7435 u89 89),(R Z192 u67 67)⟩,⟨(R Z1147 u82 82),Z4682,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1930,Z6042,Z1930,Z1930⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6966,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z386,Z3986,(R Z7544 u82 82),Z386⟩,⟨(R (R Z1359 u74 74) u82 82),Z4926,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2070 112),(R Z6381 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2993 u114 114),Z7099,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4174,Z7662,(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1514 u89 89),Z5194,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2236,Z6764,Z2236,Z2236⟩,⟨Z3189,(R Z7231 u74 74),Z3189,Z3189⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4430,Z7826,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z5437,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),Z6846,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3510,Z7327,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z267,Z3760,Z7461,Z267⟩,⟨(R u119 Z1187 119),Z4749,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1962,Z6166,Z1962,Z1962⟩,⟨Z2775,Z6993,Z2775,Z2775⟩⟩,⟨⟨(R u2 Z474 2),Z4034,(R Z7578 u89 89),(R u2 Z474 2)⟩,⟨Z1406,Z5059,Z1406,Z1406⟩,⟨Z2131,Z6541,Z2131,Z2131⟩,⟨(R u127 Z3037 127),Z7153,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z660,Z4228,(R Z7697 u89 89),Z660⟩,⟨(R u96 Z1547 96),Z5217,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),(R Z6782 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3256 127),(R Z7252 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4490,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5499,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6875,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3543,(R Z7350 u89 89),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z309,Z3832,(R Z7500 u82 82),Z309⟩,⟨(R u32 Z1216 32),Z4777,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2004,Z6255,Z2004,Z2004⟩,⟨Z2840,(R Z7040 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z544,Z4078,Z7602,Z544⟩,⟨(R u32 Z1432 32),Z5097,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2184 u74 74) u110 110),Z6721,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u116 Z3093 116),(R Z7192 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4294,(R Z7731 u89 89),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1599 96),Z5245,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2304,(R Z6804 u82 82),Z2304,Z2304⟩,⟨Z3393,(R Z7276 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z1042,Z4546,Z1042,Z1042⟩,⟨(R Z1843 u52 52),Z5674,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2473 112),(R Z6909 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3616,Z7381,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7398 u82 82),(R u65 Z31 65)⟩,⟨Z1070,Z4566,Z1070,Z1070⟩,⟨Z1848,Z5727,Z1848,Z1848⟩,⟨(R u112 Z2485 112),(R Z6918 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z328,Z3858,(R Z7505 u82 82),Z328⟩,⟨(R u96 Z1232 96),Z4802,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2013 119),(R Z6293 u82 82),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2866 u52 52),(R Z7046 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z557,Z4090,Z7609,Z557⟩,⟨(R u96 Z1450 96),Z5116,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2199,Z6729,Z2199,Z2199⟩,⟨Z3115,(R Z7200 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z735,Z4318,Z7739,Z735⟩,⟨(R u96 Z1604 96),Z5260,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2313,Z6809,Z2313,Z2313⟩,⟨Z3424,(R Z7291 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z159,Z3677,Z7418,Z159⟩,⟨Z1121,Z4634,Z1121,Z1121⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5943,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2674 116),(R Z6951 u82 82),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z365,Z3876,(R Z7528 u82 82),Z365⟩,⟨Z1316,Z4911,Z1316,Z1316⟩,⟨(R u48 Z2039 48),(R Z6350 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,Z7081,Z2959,Z2959⟩⟩,⟨⟨Z611,Z4138,Z7647,Z611⟩,⟨Z1488,Z5158,Z1488,Z1488⟩,⟨Z2224,(R Z6751 u74 74),Z2224,Z2224⟩,⟨Z3163,(R Z7218 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z771,Z4382,Z7780,Z771⟩,⟨(R u32 Z1640 32),Z5314,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2342 u110 110),(R Z6831 u89 89),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3460,(R Z7312 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3716,(R Z7442 u89 89),(R u65 Z231 65)⟩,⟨Z1160,Z4710,Z1160,Z1160⟩,⟨Z1943,Z6065,Z1943,Z1943⟩,⟨Z2734,Z6974,Z2734,Z2734⟩⟩,⟨⟨Z403,Z3998,(R Z7551 u82 82),Z403⟩,⟨Z1373,Z4934,Z1373,Z1373⟩,⟨Z2079,Z6409,Z2079,Z2079⟩,⟨Z2999,Z7117,Z2999,Z2999⟩⟩,⟨⟨Z647,Z4194,Z7672,Z647⟩,⟨(R u32 Z1520 32),Z5202,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2241,Z6769,Z2241,Z2241⟩,⟨(R Z3206 u128 128),(R (R Z7238 u74 74) u89 89),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2402 48),Z6853,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3521,Z7333,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z287,Z3787,Z7482,Z287⟩,⟨(R u119 Z1192 119),Z4760,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z1972 u110 110),(R Z6185 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2783 u114 114),Z7001,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u2 Z479 2),Z4054,(R Z7586 u89 89),(R u2 Z479 2)⟩,⟨Z1411,Z5065,Z1411,Z1411⟩,⟨Z2144,Z6609,Z2144,Z2144⟩,⟨Z3055,(R (R Z7177 u74 74) u89 89),Z3055,Z3055⟩⟩,⟨⟨Z669,Z4242,(R Z7704 u89 89),Z669⟩,⟨(R u96 Z1558 96),Z5225,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z6791,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3318,(R Z7258 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R Z1011 u52 52),Z4502,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u51 Z1782 51),Z5538,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2456 48),Z6888,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3560,Z7359,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3656,(R Z7402 u82 82),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1093,Z4582,Z1093,Z1093⟩,⟨(R u116 Z1856 116),Z5743,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2517 113),(R Z6932 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3862,(R (R Z7512 u82 82) u89 89),Z335⟩,⟨(R u96 Z1241 96),Z4809,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2017 119),(R Z6306 u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7056,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R Z563 u67 67),Z4100,Z7617,(R Z563 u67 67)⟩,⟨(R u96 Z1457 96),Z5132,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2205,Z6733,Z2205,Z2205⟩,⟨(R u127 Z3132 127),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨Z739,Z4330,Z7746,Z739⟩,⟨(R u127 (R u96 Z1608 96) 127),Z5264,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨Z2318,Z6815,Z2318,Z2318⟩,⟨Z3436,(R Z7296 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z185,Z3684,Z7424,Z185⟩,⟨Z1131,Z4654,Z1131,Z1131⟩,⟨Z1919,(R Z5963 u74 74),Z1919,Z1919⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6957 u82 82),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z377,Z3881,(R Z7532 u82 82),Z377⟩,⟨Z1329,Z4916,Z1329,Z1329⟩,⟨(R u48 Z2048 48),(R Z6362 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2975,(R Z7086 u82 82),Z2975,Z2975⟩⟩,⟨⟨Z616,Z4150,Z7652,Z616⟩,⟨Z1501,Z5172,Z1501,Z1501⟩,⟨Z2228,(R Z6755 u74 74),Z2228,Z2228⟩,⟨Z3167,(R Z7224 u74 74),Z3167,Z3167⟩⟩,⟨⟨Z775,Z4398,Z7795,Z775⟩,⟨(R u96 Z1645 96),Z5423,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2346 u110 110),(R Z6837 u89 89),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3465,(R Z7318 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3725,Z7451,(R u65 Z238 65)⟩,⟨Z1177,Z4734,Z1177,Z1177⟩,⟨Z1950,Z6111,Z1950,Z1950⟩,⟨Z2754,(R Z6983 u89 89),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z4010,(R Z7565 u82 82),(R u65 Z447 65)⟩,⟨Z1380,Z4968,Z1380,Z1380⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6422,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3022 u57 57) u63 63),Z7135,(R (R Z3022 u57 57) u63 63),(R (R Z3022 u57 57) u63 63)⟩⟩,⟨⟨Z652,Z4202,(R Z7688 u89 89),Z652⟩,⟨(R u32 Z1530 32),Z5209,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2248 48),Z6774,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 (R u119 Z3248 119) 127),(R (R Z7243 u74 74) u89 89),(R u127 (R u119 Z3248 119) 127),(R u127 (R u119 Z3248 119) 127)⟩⟩,⟨⟨Z941,Z4462,Z941,Z941⟩,⟨(R u2 Z1727 2),Z5468,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2408 48),Z6860,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3528,Z7340,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3823,(R Z7491 u82 82),(R Z294 u66 66)⟩,⟨Z1201,Z4768,Z1201,Z1201⟩,⟨(R Z1976 u110 110),(R Z6201 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u127 (R u119 Z2821 119) 127),Z7011,(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩⟩,⟨⟨Z522,Z4062,Z7590,Z522⟩,⟨(R u32 Z1418 32),Z5069,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2158,Z6713,Z2158,Z2158⟩,⟨(R Z3077 u52 52),(R Z7181 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z679,Z4262,(R Z7711 u89 89),Z679⟩,⟨Z1570,Z5233,Z1570,Z1570⟩,⟨(R u112 Z2285 112),(R (R Z6795 u82 82) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3333,(R Z7264 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u116 Z1022 116),Z4522,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5630,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),Z6899,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3572,Z7368,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3663,(R Z7409 u82 82),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1098,Z4598,Z1098,Z1098⟩,⟨(R u116 Z1860 116),Z5797,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6939,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩⟩,⟨⟨Z346,Z3868,(R (R Z7517 u82 82) u89 89),Z346⟩,⟨(R u96 Z1247 96),Z4854,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2021,Z6314,Z2021,Z2021⟩,⟨(R u113 Z2921 113),Z7066,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z586,Z4110,(R Z7635 u89 89),Z586⟩,⟨Z1475,Z5140,Z1475,Z1475⟩,⟨Z2210,(R Z6737 u89 89),Z2210,Z2210⟩,⟨Z3137,(R (R Z7208 u74 74) u82 82),Z3137,Z3137⟩⟩,⟨⟨Z749,Z4346,Z7761,Z749⟩,⟨(R u32 Z1630 32),Z5280,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2334,Z6819,Z2334,Z2334⟩,⟨Z3446,Z7300,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3699,Z7429,(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1143 u82 82),Z4666,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1924,Z6026,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6962,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z382,Z3980,(R Z7538 u82 82),Z382⟩,⟨(R (R Z1356 u74 74) u89 89),Z4922,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2064 112),(R Z6369 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,(R Z7096 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z622,Z4166,Z7658,Z622⟩,⟨Z1508,Z5183,Z1508,Z1508⟩,⟨Z2232,(R Z6761 u74 74),Z2232,Z2232⟩,⟨Z3181,(R Z7228 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4414,Z7810,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5434,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2352 48),Z6841,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3495,Z7322,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z261,Z3756,Z7458,Z261⟩,⟨(R u119 Z1184 119),Z4738,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1956,Z6150,Z1956,Z1956⟩,⟨Z2769,(R Z6990 u89 89),Z2769,Z2769⟩⟩,⟨⟨Z471,Z4024,Z7569,Z471⟩,⟨Z1396,Z5036,Z1396,Z1396⟩,⟨Z2116,(R Z6501 u89 89),Z2116,Z2116⟩,⟨(R u127 Z3031 127),Z7143,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z657,Z4214,(R Z7694 u89 89),Z657⟩,⟨(R u32 Z1534 32),Z5214,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),(R Z6779 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 (R u119 Z3252 119) 127),(R Z7248 u74 74),(R u127 (R u119 Z3252 119) 127),(R u127 (R u119 Z3252 119) 127)⟩⟩,⟨⟨Z967,Z4482,Z967,Z967⟩,⟨(R Z1759 u114 114),Z5483,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6866,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3536,(R Z7344 u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3829,(R Z7496 u82 82),(R Z299 u66 66)⟩,⟨(R u32 Z1210 32),Z4773,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1999,Z6234,Z1999,Z1999⟩,⟨(R u127 (R u119 Z2828 119) 127),Z7029,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4070,Z7596,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5083,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z6718,Z2170,Z2170⟩,⟨(R u116 Z3086 116),(R Z7189 u74 74),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z695,Z4278,(R Z7724 u89 89),Z695⟩,⟨(R u32 Z1577 32),Z5240,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2295,(R Z6799 u82 82),Z2295,Z2295⟩,⟨Z3386,(R Z7271 u74 74),Z3386,Z3386⟩⟩,⟨⟨(R u116 Z1034 116),Z4536,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1822,Z5641,Z1822,Z1822⟩,⟨(R u48 Z2467 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3613,Z7375,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3670,Z7413,(R u2 (R u1 Z45 1) 2)⟩,⟨Z1105,Z4614,Z1105,Z1105⟩,⟨Z1871,Z5875,Z1871,Z1871⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),(R Z6947 u82 82),(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩⟩,⟨⟨(R Z351 u67 67),Z3872,(R Z7522 u82 82),(R Z351 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4906,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2030,Z6322,Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z7071 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z591,Z4124,(R Z7641 u89 89),Z591⟩,⟨Z1483,Z5144,Z1483,Z1483⟩,⟨Z2217,Z6745,Z2217,Z2217⟩,⟨(R u127 Z3147 127),(R (R Z7214 u74 74) u82 82),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z764,Z4362,Z7771,Z764⟩,⟨(R u32 Z1636 32),Z5298,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2338,Z6827,Z2338,Z2338⟩,⟨Z3454,(R Z7308 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3706,(R Z7436 u89 89),(R u65 Z221 65)⟩,⟨Z1148,Z4686,Z1148,Z1148⟩,⟨Z1931,(R Z6045 u82 82),Z1931,Z1931⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6969,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z389,Z3990,(R Z7545 u82 82),Z389⟩,⟨Z1360,Z4928,Z1360,Z1360⟩,⟨(R u112 Z2071 112),(R Z6389 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2994 u114 114),(R Z7107 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4178,Z7665,(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1515 u89 89),Z5197,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2237,(R Z6765 u82 82),Z2237,Z2237⟩,⟨Z3191,(R Z7233 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4434,Z7830,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5438,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2362 48),Z6847,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3512,Z7329,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z275,Z3761,Z7467,Z275⟩,⟨Z1188,Z4751,Z1188,Z1188⟩,⟨Z1963,(R Z6174 u74 74),Z1963,Z1963⟩,⟨Z2776,Z6994,Z2776,Z2776⟩⟩,⟨⟨Z475,Z4038,(R Z7579 u89 89),Z475⟩,⟨(R Z1407 u89 89),Z5060,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2133,Z6549,Z2133,Z2133⟩,⟨(R u127 Z3038 127),Z7157,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z665,Z4230,(R Z7698 u89 89),Z665⟩,⟨(R u96 Z1548 96),Z5218,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2266,Z6783,Z2266,Z2266⟩,⟨(R (R u127 Z3260 127) u128 128),(R Z7254 u74 74),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4492,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1765,Z5503,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z6877,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3553,(R Z7351 u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z310,Z3842,(R (R Z7501 u82 82) u89 89),Z310⟩,⟨(R u32 Z1218 32),Z4778,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2006 119),Z6257,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2861 u52 52) u55 55),(R (R Z7042 u74 74) u89 89),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z545,Z4080,Z7603,Z545⟩,⟨(R u96 Z1440 96),Z5100,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6722,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3094,(R Z7193 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4298,Z7733,(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1600 96),Z5247,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2305,(R Z6805 u82 82),Z2305,Z2305⟩,⟨Z3394,(R Z7277 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z1044,Z4554,Z1044,Z1044⟩,⟨(R Z1844 u52 52),Z5687,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2474 112),(R Z6912 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3617,Z7382,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40956 ok40956)
