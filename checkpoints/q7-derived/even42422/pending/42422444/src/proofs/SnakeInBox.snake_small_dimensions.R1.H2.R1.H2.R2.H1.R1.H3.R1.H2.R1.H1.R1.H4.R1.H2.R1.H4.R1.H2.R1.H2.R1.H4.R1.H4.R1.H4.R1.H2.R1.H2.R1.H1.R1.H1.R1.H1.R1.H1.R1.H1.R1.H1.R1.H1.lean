import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40594 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 963859940119330832) (lf 13153894422) (lf 1589410)) (node (lf 31339638579237) (lf 6198817656675055681552) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 7896017206044386557996) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950812216) (lf 9003056017858387312648) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6493974569610265067656) (lf 878304192522305566) (lf 129749620244516) (lf 6493974569610265067656)) (node (lf 138001528610971) (lf 6715389545532692463640) (lf 138001528610971) (lf 138001528610971)) (node (lf 1777753) (lf 9371900864724097204300) (lf 1777753) (lf 1777753)) (node (lf 1056893) (lf 9076680866765797359628) (lf 1056893) (lf 1056893))) (node (node (lf 120409073885339) (lf 810743601377476654) (lf 1108013059601661990) (lf 120409073885339)) (node (lf 1548465) (lf 9297978754052024352796) (lf 1548465) (lf 1548465)) (node (lf 1777825) (lf 344097) (lf 1777825) (lf 1777825)) (node (lf 3391797) (lf 115458251046926) (lf 3391797) (lf 3391797))) (node (node (lf 101166882300040) (lf 963880284506996808) (lf 7748524331441874059332) (lf 101166882300040)) (node (lf 1053955576194228418) (lf 9298122870339612098590) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1135039063399415980) (lf 1044909887320145928) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3178857) (lf 7748524305053594992660) (lf 3178857) (lf 3178857)))) (node (node (node (lf 900812294652559497) (lf 810737553325326360) (lf 1108013059601661974) (lf 900812294652559497)) (node (lf 31339772796967) (lf 9371702673355143708688) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995625029) (lf 7600959373956556062766) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302006923448) (lf 666609713215078412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3556974613) (lf 774711505823563816) (lf 13556596772) (lf 3556974613)) (node (lf 12685107381) (lf 7896107267041817853976) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 74769341095944) (lf 16711885013) (lf 16711885013)) (node (lf 3293453) (lf 135249326424076) (lf 3293453) (lf 3293453))) (node (node (lf 720662262378037388) (lf 837768497676632116) (lf 1098986069003108394) (lf 720662262378037388)) (node (lf 116561924366530) (lf 9371900838335818137628) (lf 116561924366530) (lf 116561924366530)) (node (lf 6912794663) (lf 1098993765584617505) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 891794094777614356) (lf 3547567) (lf 3547567))) (node (node (lf 59926403915789) (lf 1144026466477916236) (lf 9076861042636729712710) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 9297942731852075089960) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153054011328954544) (lf 1098953083654012936) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3342709) (lf 135249863294996) (lf 3342709) (lf 3342709)))) (node (node (node (lf 918828892453732493) (lf 1134996726496591896) (lf 1107970178647621658) (lf 918828892453732493)) (node (lf 1515577) (lf 7822257235954015617040) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 7527172400960118521908) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135045110511911098) (lf 8707556834106585333772) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 5838675991) (lf 954855490918711336) (lf 1126034055449444388) (lf 5838675991)) (node (lf 4228309039) (lf 6715326497336932417564) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 1098956383061966862) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391773) (lf 693632410356760590) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 900819991971561526) (lf 1108019656671526954) (lf 1318945)) (node (lf 57729259986953) (lf 7527046288075924013086) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 639585916695986184) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342667) (lf 1062930883167944724) (lf 3342667) (lf 3342667))) (node (node (lf 12752126127) (lf 981902377450422358) (lf 9076861061328427384936) (lf 12752126127)) (node (lf 1695823) (lf 7896107275837910876200) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 891787497708011528) (lf 139104933028053) (lf 139104933028053)) (node (lf 3416479) (lf 134148203511830) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187857) (lf 963859940924637212) (lf 3355754532) (lf 1187857)) (node (lf 12416622745) (lf 7822122132363240767512) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003799) (lf 9298239977124063477814) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153060609606975676) (lf 9395552268) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 119309428007049) (lf 837764099630121004) (lf 1107993268392067110) (lf 119309428007049)) (node (lf 9371806279240076607646) (lf 6862963500321660567580) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 17248239642) (lf 6376087583) (lf 6376087583)) (node (lf 3326245) (lf 1044913185855193102) (lf 3326245) (lf 3326245))) (node (node (lf 1324114368627277863) (lf 954865386523361338) (lf 1044950569250865202) (lf 1324114368627277863)) (node (lf 114912455598217) (lf 9297978755151535980574) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 7231790284410349322248) (lf 15906726091) (lf 15906726091)) (node (lf 3391835) (lf 1098959680723828756) (lf 3391835) (lf 3391835))) (node (node (lf 11879702697) (lf 6198790635077291409424) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 9298113868637915480104) (lf 1712209) (lf 1712209)) (node (lf 113039213253971786519593046) (lf 8560172030501967134728) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (node (lf 878288798419763216) (lf 129749620178966) (lf 878288798419763216) (lf 878288798419763216))))) (node (node (node (node (lf 40134926016521) (lf 1134996725959720976) (lf 1044943972181000214) (lf 40134926016521)) (node (lf 64324987412501) (lf 7895918111459421437968) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 7822257251347178405932) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554777) (lf 134149546344456) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7674638256168252833928) (lf 918841536971112478) (lf 1044942872669356068) (lf 7674638256168252833928)) (node (lf 137451705688218) (lf 7895981166252251250712) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973401625) (lf 8855392031758801862734) (lf 5973401625) (lf 5973401625)) (node (lf 2105597) (lf 8707773006888699510796) (lf 2105597) (lf 2105597))) (node (node (lf 119859250954395) (lf 918829992434565166) (lf 1108019656671526950) (lf 119859250954395)) (node (lf 1630403) (lf 7896107269240841109532) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1318962) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 9003056021156922195982) (lf 3424567) (lf 3424567))) (node (node (lf 32438747504683) (lf 1117002669690388552) (lf 127556503011396) (lf 32438747504683)) (node (lf 51132458688581) (lf 6641602578033813061672) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974385) (lf 1107960283042856968) (lf 1974385) (lf 1974385)) (node (lf 3178861) (lf 111060607123476) (lf 3178861) (lf 3178861)))) (node (node (node (lf 42334217707533) (lf 837759151089598488) (lf 16375513110) (lf 42334217707533)) (node (lf 30239992635415) (lf 7822194185559232315408) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 7822338317239982850094) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827377979451) (lf 81373255860236) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46731190542357) (lf 810740302842593320) (lf 1098993765584617508) (lf 46731190542357)) (node (lf 12685058221) (lf 7822338305145354944536) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 891787501667663880) (lf 16711884953) (lf 16711884953)) (node (lf 3408145) (lf 9002677718788222386190) (lf 3408145) (lf 3408145))) (node (node (lf 1302559) (lf 918841538447507508) (lf 1062960569982205994) (lf 1302559)) (node (lf 1468229559387750471) (lf 9298239962830412316700) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 135255501365446) (lf 630578717038575624) (lf 135255501365446) (lf 135255501365446)) (node (lf 3162439) (lf 1098959680723664916) (lf 3162439) (lf 3162439))) (node (node (lf 103365905588364) (lf 1080977171206242382) (lf 127556905664586) (lf 103365905588364)) (node (lf 130305886871749) (lf 7822230227550390878248) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986896979) (lf 882780298319020040) (lf 7986896979) (lf 7986896979)) (node (lf 3375481) (lf 84665750994966) (lf 3375481) (lf 3375481)))) (node (node (node (lf 43433863553039) (lf 756694358065217564) (lf 84665751126042) (lf 43433863553039)) (node (lf 8120639543) (lf 8855337954478412857360) (lf 8120639543) (lf 8120639543)) (node (lf 1098997070630109332) (lf 7822338320538517733428) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727732084797) (lf 891789696731217932) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3691241495) (lf 981877088682983464) (lf 108856349179942) (lf 3691241495)) (node (lf 8523341871) (lf 9297870667660967264284) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 1044916484390002708) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 78068144439310) (lf 3522845) (lf 3522845))) (node (node (lf 270353) (lf 927848737836482614) (lf 1062957271447273522) (lf 270353)) (node (lf 99135754527527676485877768) (lf 7527055295275178770462) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 7453124191697502322696) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490125) (lf 882786895388786708) (lf 3490125) (lf 3490125))) (node (node (lf 1450033) (lf 1144031964036055126) (lf 9076897092324469669996) (lf 1450033)) (node (lf 12322848423588720623686) (lf 7822338313941447966760) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 138555110105300) (lf 9127149576) (lf 138555110105300) (lf 138555110105300)) (node (lf 3539325) (lf 108856349081622) (lf 3539325) (lf 3539325)))) (node (node (node (lf 82209907429036952849072140) (lf 1134996726765027356) (lf 311332) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 6641539518842936737816) (lf 16711622809) (lf 16711622809)) (node (lf 103366625961301253300994070) (lf 9298077857433082495048) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827243728991) (lf 891789696731267084) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 972878685320454280) (lf 918841537910636588) (lf 1044943972181000230) (lf 972878685320454280)) (node (lf 499761) (lf 8855211860285916020764) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 107756703219745) (lf 8523604047) (lf 8523604047)) (node (lf 3260711) (lf 1125977980355821582) (lf 3260711) (lf 3260711))) (node (node (lf 26940786663461) (lf 981891933633462330) (lf 1108000964973576242) (lf 26940786663461)) (node (lf 128107132035209) (lf 7600959365160463040542) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930605) (lf 81372987424776) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375457) (lf 909808493555761172) (lf 3375457) (lf 3375457))) (node (node (lf 11879686289) (lf 7379382255796850196496) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 9371909852132142661672) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672215) (lf 8560181037701221892104) (lf 140204444672215) (lf 140204444672215)) (node (lf 783715955024183312) (lf 107756703334422) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 92919001391241) (lf 734173610880778264) (lf 945866977925742614) (lf 92919001391241)) (node (lf 93091568025198314593222676) (lf 6641584550441164013584) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107619411) (lf 7822338316140471222316) (lf 6107619411) (lf 6107619411)) (node (lf 136905775325369) (lf 639588115316588556) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 679957) (lf 963859941058854942) (lf 945864778902454308) (lf 679957)) (node (lf 4094124061) (lf 6715425574329711493144) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 9298239993616737894484) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 8707908114877520871436) (lf 3252619) (lf 3252619))) (node (node (lf 85837127537679366701088780) (lf 963865988708352046) (lf 115454224252970) (lf 85837127537679366701088780)) (node (lf 46734412161093) (lf 7896125283639350624284) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 945863679390810145) (lf 1597603) (lf 1597603)) (node (lf 3506491) (lf 135249460641806) (lf 3506491) (lf 3506491))) (node (node (lf 1417261) (lf 927853684363739212) (lf 135253084520516) (lf 1417261)) (node (lf 59928551710733) (lf 7822194198753371848744) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279994892218925104) (lf 74769609555976) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3408241) (lf 9076743921558627172372) (lf 3408241) (lf 3408241)))) (node (node (node (lf 95118293082253) (lf 918823944382414872) (lf 1126034055449444374) (lf 95118293082253)) (node (lf 65425170161703) (lf 7822203192758487072784) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530437) (lf 9298113871936450363438) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204713140443) (lf 882782497342144524) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 117108525703317) (lf 837761900606865448) (lf 15570108452) (lf 117108525703317)) (node (lf 16980091053) (lf 8855364980474223640600) (lf 16980091053) (lf 16980091053)) (node (lf 50033349713947) (lf 76968230133772) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522833) (lf 78068144324622) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614550798358) (lf 963869287243235380) (lf 1098993765584617514) (lf 86441664369572614550798358)) (node (lf 8486466157489772093634) (lf 6715371534432717832222) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642281) (lf 8559919828922833928200) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424585) (lf 9002704743684521541652) (lf 3424585) (lf 3424585))) (node (node (lf 129754989961356) (lf 1144027565989544014) (lf 134153975529546) (lf 129754989961356)) (node (lf 114912724033677) (lf 7822239234749645635624) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 1044909887320277000) (lf 2007157) (lf 2007157)) (node (lf 3473785) (lf 1107970178647539734) (lf 3473785) (lf 3473785)))) (node (node (node (lf 113810124972175) (lf 810737553593761820) (lf 891797393312727066) (lf 113810124972175)) (node (lf 3825541145) (lf 9298086833846011674640) (lf 3825541145) (lf 3825541145)) (node (lf 48934106587207) (lf 7896161325630509187124) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658288700) (lf 1098955282677268492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 1134999476013858856) (lf 409638) (lf 1253401)) (node (lf 12819325087) (lf 7379454319987958022172) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 2818842646) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 9529753614) (lf 3473695) (lf 3473695))) (node (node (lf 1319057) (lf 1080963977066709046) (lf 909835981346619442) (lf 1319057)) (node (lf 128106595147973) (lf 6862999530218191224862) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129196200) (lf 9002650693891923230728) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3391829) (lf 1098959680723795988) (lf 3391829) (lf 3391829))) (node (node (lf 7583703087) (lf 1117024659922944112) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 7822347321140702724136) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554908508340) (lf 945830694041829384) (lf 138554908508340) (lf 138554908508340)) (node (lf 3441023) (lf 311318) (lf 3441023) (lf 3441023)))) (node (node (node (lf 97316511015053) (lf 774708756708950046) (lf 127550328487972) (lf 97316511015053)) (node (lf 67624059232299) (lf 6715371531134182948888) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804250415315) (lf 7896161336625625464904) (lf 135804250415315) (lf 135804250415315)) (node (lf 14093889002893577273406) (lf 1125976880844193804) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 50029859676187) (lf 963864889196724268) (lf 1062960569982205990) (lf 50029859676187)) (node (lf 1056825) (lf 9297942725255005323292) (lf 1056825) (lf 1056825)) (node (lf 778329) (lf 1318948) (lf 778329) (lf 778329)) (node (lf 3195179) (lf 1107963581577969678) (lf 3195179) (lf 3195179))) (node (node (lf 57727112241161) (lf 1144016570873266234) (lf 1108013059601662002) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 9298059819944828796958) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429734148749316948012) (lf 74769206788104) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3490145) (lf 9932521492) (lf 3490145) (lf 3490145))) (node (node (lf 16174686353) (lf 7895891089861657165840) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 9372080988917983051816) (lf 7583965257) (lf 7583965257)) (node (lf 136905775308983) (lf 9076689871766028861448) (lf 136905775308983) (lf 136905775308983)) (node (lf 900809545336029200) (lf 127550328553494) (lf 900809545336029200) (lf 900809545336029200))))) (node (node (node (node (lf 92369178460297) (lf 774708756306296856) (lf 14093533206) (lf 92369178460297)) (node (lf 134153036562613) (lf 7600815242275805528080) (lf 134153036562613) (lf 134153036562613)) (node (lf 119860996235458) (lf 9298113870836938735660) (lf 119860996235458) (lf 119860996235458)) (node (lf 136904835801273) (lf 9002650696090946486284) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 417819) (lf 1116982328389730334) (lf 1098987168514752548) (lf 417819)) (node (lf 8389107765) (lf 7896017195049270280216) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 630578723279699976) (lf 14564384969) (lf 14564384969)) (node (lf 3514795) (lf 9003074034455920082956) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 1135002774548742190) (lf 909834881834975274) (lf 86322065875085)) (node (lf 117111747322053) (lf 9298086840443081441308) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 1107993268392067105) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 81366410772500) (lf 3440961) (lf 3440961))) (node (node (lf 24741897609229) (lf 981896879892283468) (lf 8707908146763358076998) (lf 24741897609229)) (node (lf 59928551661581) (lf 6715398561528040243240) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789224625) (lf 909801896485879816) (lf 132506789224625) (lf 132506789224625)) (node (lf 3506545) (lf 9076843000750429503508) (lf 3506545) (lf 3506545)))) (node (node (node (lf 94568470151309) (lf 963859940656201752) (lf 909811792090529818) (lf 94568470151309)) (node (lf 135252682408119) (lf 7822230214356251344912) (lf 135252682408119) (lf 135252682408119)) (node (lf 117112149942421) (lf 7822239241346715402292) (lf 117112149942421) (lf 117112149942421)) (node (lf 138004481663163) (lf 9395421196) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 116558702772373) (lf 918826693899681832) (lf 1126029657402867748) (lf 116558702772373)) (node (lf 4228341815) (lf 8855401009271242670104) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 78073982910478) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473689) (lf 945833992576483342) (lf 3473689) (lf 3473689))) (node (node (lf 855771900802187406) (lf 1116991674574110772) (lf 15838576682) (lf 855771900802187406)) (node (lf 1035945575865442498) (lf 7600815249972386922526) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196226605860044840) (lf 639585915353808904) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162443) (lf 882786895388770324) (lf 3162443) (lf 3162443))) (node (node (lf 34637770743847) (lf 1080980469741125716) (lf 9003056058540317540434) (lf 34637770743847)) (node (lf 936861435992506508) (lf 7379535391378320605224) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727329169461) (lf 1107960283042988040) (lf 68727329169461) (lf 68727329169461)) (node (lf 3219847) (lf 115454224138262) (lf 3219847) (lf 3219847)))) (node (node (node (lf 113260302041231) (lf 918823944650850332) (lf 7748515301152875118618) (lf 113260302041231)) (node (lf 12416639145) (lf 9298122862643030704144) (lf 12416639145) (lf 12416639145)) (node (lf 65426915254295) (lf 7896107283534492270646) (lf 65426915254295) (lf 65426915254295)) (node (lf 139105067245757) (lf 882782497342275596) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107194376) (lf 878297596391964716) (lf 945863679390810150) (lf 84628054252200188107194376)) (node (lf 17114325175) (lf 7895963154052764991516) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 2105366) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 9529769998) (lf 3195173) (lf 3195173))) (node (node (lf 160532187643941) (lf 900822190994817082) (lf 1098987168514752562) (lf 160532187643941)) (node (lf 128107668906183) (lf 7896017198347805163550) (lf 128107668906183) (lf 128107668906183)) (node (lf 8255266891) (lf 666607514057605128) (lf 8255266891) (lf 8255266891)) (node (lf 3539285) (lf 882786895388819476) (lf 3539285) (lf 3539285))) (node (node (lf 3288670225) (lf 1144050655733727352) (lf 3288670225) (lf 3288670225)) (node (lf 936862535504150670) (lf 9371873823335123632168) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528440148023) (lf 1098953083654127624) (lf 66528440148023) (lf 66528440148023)) (node (lf 734170311808974864) (lf 3355787286) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 114910844559503) (lf 810737553727979550) (lf 137447141097508) (lf 114910844559503)) (node (lf 67623924883483) (lf 7822176175558769311768) (lf 67623924883483) (lf 67623924883483)) (node (lf 118761685926086) (lf 8855401035659521736776) (lf 118761685926086) (lf 118761685926086)) (node (lf 1153061709118619838) (lf 1098955282677383180) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 50031738740763) (lf 1080958479508570156) (lf 1098993765584617510) (lf 50031738740763)) (node (lf 1564861) (lf 8043591149838238384156) (lf 1564861) (lf 1564861)) (node (lf 761889) (lf 137447141048353) (lf 761889) (lf 761889)) (node (lf 3391789) (lf 9076689875064563744782) (lf 3391789) (lf 3391789))) (node (node (lf 89464347826477860678582280) (lf 927851487487967304) (lf 1108019656671526962) (lf 89464347826477860678582280)) (node (lf 1486246156383649867) (lf 9298086841542593069086) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 139104396091565) (lf 882780298318888968) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195235) (lf 7748515297854340235284) (lf 3195235) (lf 3195235))) (node (node (lf 3959857203) (lf 6641530507245635469328) (lf 3959857203) (lf 3959857203)) (node (lf 14027448521) (lf 6862999537914772619308) (lf 14027448521) (lf 14027448521)) (node (lf 1117028512710705334) (lf 115457848393736) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 927831143100301328) (lf 135247849472022) (lf 927831143100301328) (lf 927831143100301328)))))) (node (node (node (node (node (lf 1122313) (lf 981874338628845584) (lf 1098986069003108374) (lf 1122313)) (node (lf 33538661834789) (lf 7379409277394614468624) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 9297969755648862617644) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445145505848) (lf 9076842994153359736840) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674566190327676371080) (lf 900809546275553310) (lf 409636) (lf 7674566190327676371080)) (node (lf 104466222637210) (lf 7379472332187444281368) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401685) (lf 8043744298613848326220) (lf 5973401685) (lf 5973401685)) (node (lf 1056889) (lf 9224254819355742208012) (lf 1056889) (lf 1056889))) (node (node (lf 120409073901723) (lf 819750800632234030) (lf 15838576678) (lf 120409073901723)) (node (lf 1515697) (lf 9297996768450533867548) (lf 1515697) (lf 1515697)) (node (lf 140751985574048) (lf 127550328553505) (lf 140751985574048) (lf 140751985574048)) (node (lf 3424565) (lf 9002956941965119864846) (lf 3424565) (lf 3424565))) (node (node (lf 127555698294953) (lf 981894680869027912) (lf 108864805060676) (lf 127555698294953)) (node (lf 1053962173263995074) (lf 9371909846634584522782) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1080994218401956012) (lf 1062924286098063368) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3211625) (lf 108861583835156) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1155085) (lf 878300893584719896) (lf 15838576662) (lf 1155085)) (node (lf 31339772698647) (lf 6641602564839673528336) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 7822320302841473335342) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854496202495295672) (lf 666609713483513868) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5704458261) (lf 878296496611885096) (lf 1126010965704917028) (lf 5704458261)) (node (lf 12685107373) (lf 8855337958876459368472) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 74775448043528) (lf 14564368537) (lf 14564368537)) (node (lf 3326221) (lf 666610813532012558) (lf 3326221) (lf 3326221))) (node (node (lf 846764701413228692) (lf 900818892459933748) (lf 945864778902454314) (lf 846764701413228692)) (node (lf 1630279) (lf 8855401011470265925660) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 16509747233) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 909808493555531796) (lf 3178821) (lf 3178821))) (node (node (lf 90673421238059478307602444) (lf 954876381639639118) (lf 134153707094086) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 9371729708147047514152) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445818463007429755056) (lf 1107960283042971656) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3211639) (lf 9076897043945958047764) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1171471) (lf 1144003925751349272) (lf 1125984577425539098) (lf 1171471)) (node (lf 3825655861) (lf 7600959357463881646096) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 7822320306140008218676) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144052309766652090) (lf 84671790792716) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 30238650343447) (lf 954870334661230632) (lf 1126035154961088548) (lf 30238650343447)) (node (lf 4228309023) (lf 7600770212876601507868) (lf 4228309023) (lf 4228309023)) (node (lf 137453652033738) (lf 81366276644884) (lf 137453652033738) (lf 137453652033738)) (node (lf 3440925) (lf 693632410490978318) (lf 3440925) (lf 3440925))) (node (node (lf 270367) (lf 900827140072210486) (lf 891820483057057842) (lf 270367)) (node (lf 57729259970569) (lf 7822194193255813709854) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 639585917232857096) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391821) (lf 9932406804) (lf 3391821) (lf 3391821))) (node (node (lf 11812593806) (lf 1080981569252753494) (lf 134155988795496) (lf 11812593806)) (node (lf 52232104534087) (lf 8855337967672552390696) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104933028021) (lf 909801896485928968) (lf 139104933028021) (lf 139104933028021)) (node (lf 3441021) (lf 135247849357334) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9346855575561) (lf 981891931620196380) (lf 107756703236132) (lf 9346855575561)) (node (lf 16711622837) (lf 6198817661073102192664) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907527) (lf 9372080996614564446262) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153060609606910140) (lf 1107962482066243596) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 828750302635262088) (lf 900814494413422636) (lf 1126007667169984550) (lf 828750302635262088)) (node (lf 516157) (lf 7379472334386467536924) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 2550431777) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 1062927584633110542) (lf 3162407) (lf 3162407))) (node (node (lf 1324114369164148775) (lf 963872585778118714) (lf 1062964968028782642) (lf 1324114369164148775)) (node (lf 128107668906181) (lf 7379535385880762466334) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250187) (lf 7305577260705321746440) (lf 16846250187) (lf 16846250187)) (node (lf 3490139) (lf 1107966880112787476) (lf 3490139) (lf 3490139))) (node (node (lf 11879702673) (lf 6346364587667236257808) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 9371900844932887904296) (lf 5436465229) (lf 5436465229)) (node (lf 113038991888536552793096246) (lf 8707745983091911983112) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 756694357259911184) (lf 344086) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 40134926082057) (lf 1144003925214478352) (lf 1098987168514752534) (lf 40134926082057)) (node (lf 64324987297813) (lf 9297870661063897497616) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855378520966094717072) (lf 7527172396562072010796) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905775554745) (lf 135249057988616) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 188437) (lf 927831144039825438) (lf 1062957271447273508) (lf 188437)) (node (lf 1548349) (lf 9371720692151699734552) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 9298239990318203011150) (lf 5973385289) (lf 5973385289)) (node (lf 2105593) (lf 8707809035685718540300) (lf 2105593) (lf 2105593))) (node (node (lf 119859250970779) (lf 927837191689322542) (lf 1126034055449444390) (lf 119859250970779)) (node (lf 1663171) (lf 8855337961075482624028) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 2105394) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 9076842997451894620174) (lf 3359035) (lf 3359035))) (node (node (lf 1342130966160048171) (lf 1135017068199903304) (lf 129755526299716) (lf 1342130966160048171)) (node (lf 59928551710789) (lf 6715389554328785485864) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132188991536) (lf 1125974681820774408) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3244397) (lf 8707809040083765051412) (lf 3244397) (lf 3244397)))) (node (node (node (lf 42334217805837) (lf 878304192119652376) (lf 16509747222) (lf 42334217805837)) (node (lf 65424633258023) (lf 7895981161854204739600) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 7896125293534955274286) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727731871803) (lf 9002677717688710758412) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 46732801155093) (lf 878300894658461736) (lf 1108000964973576228) (lf 46732801155093)) (node (lf 12685058205) (lf 7896125281440327368728) (lf 12685058205) (lf 12685058205)) (node (lf 9150562459341049888920) (lf 1044909887320236040) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3440913) (lf 693632409685639182) (lf 3440913) (lf 3440913))) (node (node (lf 17044242358287) (lf 927840490224205876) (lf 13556596778) (lf 17044242358287)) (node (lf 1468229559387799623) (lf 9372026939125384740892) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1908841) (lf 630578717172793352) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 1107966880112623636) (lf 3211591) (lf 3211591))) (node (node (lf 129754989985965) (lf 1080977173353726030) (lf 129755928952906) (lf 129754989985965)) (node (lf 112713566560397) (lf 7896017203845363302440) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896947) (lf 891787497707978760) (lf 7986896947) (lf 7986896947)) (node (lf 3408249) (lf 945840589646282774) (lf 3408249) (lf 3408249)))) (node (node (node (lf 43433863667727) (lf 878294296783290396) (lf 891797393312661530) (lf 43433863667727)) (node (lf 3825639465) (lf 9298059812248247402512) (lf 3825639465) (lf 3825639465)) (node (lf 1098995421161226388) (lf 7896125296833490157620) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727731888189) (lf 909804095509135372) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 5838725143) (lf 1080956280485314600) (lf 111055640870950) (lf 5838725143)) (node (lf 8523341855) (lf 9371657643955939688476) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 1098959680723755028) (lf 8389369947) (lf 8389369947)) (node (lf 3359007) (lf 78068681310222) (lf 3359007) (lf 3359007))) (node (node (lf 1319071) (lf 954863187500105782) (lf 13153894450) (lf 1319071)) (node (lf 99135754527527676485861384) (lf 7822203200455068467230) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117024664621465800) (lf 8559928836122088685576) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359055) (lf 945837291111497748) (lf 3359055) (lf 3359055))) (node (node (lf 3288719405) (lf 1080983768276009050) (lf 9224480056511715786868) (lf 3288719405)) (node (lf 12322848423588720623630) (lf 7896125290236420390952) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 138555110105268) (lf 1107960283043020808) (lf 138555110105268) (lf 138555110105268)) (node (lf 3359103) (lf 111055640772630) (lf 3359103) (lf 3359103)))) (node (node (node (lf 82209907429036952849072136) (lf 1144003926019784732) (lf 134148203528228) (lf 82209907429036952849072136)) (node (lf 9150418326558640242840) (lf 6862900447727854010392) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 103367511432038939215151126) (lf 7822347338732888768584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093889002893577470046) (lf 909804095509184524) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 7969822190145161560200) (lf 927836092177694764) (lf 13288128550) (lf 7969822190145161560200)) (node (lf 499745) (lf 9297933718055750565916) (lf 499745) (lf 499745)) (node (lf 6375989279) (lf 108856349065249) (lf 6375989279) (lf 6375989279)) (node (lf 3326247) (lf 1044913185855258638) (lf 3326247) (lf 3326247))) (node (node (lf 31338833174565) (lf 1080966176089964602) (lf 1062977062656868402) (lf 31338833174565)) (node (lf 128107668906121) (lf 7822320294045380313118) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722466349) (lf 9002677715489687502856) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408225) (lf 945837291111596052) (lf 3408225) (lf 3408225))) (node (node (lf 16174686381) (lf 7526956208386795044880) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 9298239969427482083368) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672183) (lf 8707754990291166740488) (lf 140204444672183) (lf 140204444672183)) (node (lf 810737552788455440) (lf 108856349179926) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 110511187435657) (lf 878288798956634136) (lf 1107996566926999574) (lf 110511187435657)) (node (lf 134702591025301) (lf 6862945479326081286160) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410953392339) (lf 7896125292435443646508) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641238745) (lf 639588115719241740) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 221207) (lf 981874339568369694) (lf 1044943972181000228) (lf 221207)) (node (lf 8389107771) (lf 7379508360984463310872) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 9298239994716249522262) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 127552744914956) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 981880387217866798) (lf 409642) (lf 85837127663781805736280084)) (node (lf 178125984563269) (lf 9298077833243826683932) (lf 178125984563269) (lf 178125984563269)) (node (lf 128658297077922) (lf 945863682545041476) (lf 128658297077922) (lf 128658297077922)) (node (lf 3350935) (lf 137448483930126) (lf 3350935) (lf 3350935))) (node (node (lf 26941055131685) (lf 954875282128011340) (lf 8560235114981610897478) (lf 26941055131685)) (node (lf 44535388872717) (lf 7895981175048344272936) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856721) (lf 74770146426888) (lf 132507057856721) (lf 132507057856721)) (node (lf 3441009) (lf 9224317874148572020756) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112710479126669) (lf 927831143637172248) (lf 1126035154961088534) (lf 112710479126669)) (node (lf 65424633159703) (lf 9297942718657935556624) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 9371900848231422787630) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204713140411) (lf 909804095509020684) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 117110136316053) (lf 878304193193394216) (lf 1108013059601661988) (lf 117110136316053)) (node (lf 16980091037) (lf 7896161310237346398232) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694811) (lf 76974471397388) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375385) (lf 78068681195534) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614550798350) (lf 963877534721294388) (lf 1062977062656868394) (lf 86441664369572614550798350)) (node (lf 963883583378350274) (lf 6862945487022662680606) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 62129453998121) (lf 8707493781512778776584) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457353) (lf 81366410887188) (lf 3457353) (lf 3457353))) (node (node (lf 1433647) (lf 963886879429279828) (lf 135253487173706) (lf 1433647)) (node (lf 130306155323533) (lf 7896026211044618059816) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727597867093) (lf 1062924286098194440) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506553) (lf 2550431766) (lf 3506553) (lf 3506553)))) (node (node (node (lf 113811198713999) (lf 819744752848519196) (lf 10335174682) (lf 113811198713999)) (node (lf 8120639529) (lf 7896161305839299887120) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587159) (lf 9298113875234985246772) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672121417788) (lf 1107962482066227212) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 1135014319756378152) (lf 134148203626534) (lf 13745439023113)) (node (lf 17114325179) (lf 7527028272577902870556) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 107756703195158) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 1098956382188896270) (lf 3490079) (lf 3490079))) (node (node (lf 29140078370853) (lf 1116992774085738550) (lf 945864778902454322) (lf 29140078370853)) (node (lf 110514274869385) (lf 7379508364282998194206) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255283307) (lf 9224011622776840503304) (lf 8255283307) (lf 8255283307)) (node (lf 3424597) (lf 1107966880112754708) (lf 3424597) (lf 3424597))) (node (node (lf 3288703017) (lf 1135039058432458864) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 7896134297435675148328) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 1044909887320375304) (lf 2023543) (lf 2023543)) (node (lf 3473791) (lf 134148203528214) (lf 3473791) (lf 3473791)))) (node (node (node (lf 114908697059469) (lf 878296495940796446) (lf 344100) (lf 114908697059469)) (node (lf 34638576115755) (lf 6862945483724127797272) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804250415303) (lf 8855392028460266979400) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093889002893308837950) (lf 891789696731332620) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 50031738724379) (lf 963877534184423468) (lf 13556596774) (lf 50031738724379)) (node (lf 401441) (lf 6862999529118679597084) (lf 401441) (lf 401441)) (node (lf 778321) (lf 2105380) (lf 778321) (lf 778321)) (node (lf 3244331) (lf 8707745986390446866446) (lf 3244331) (lf 3244331))) (node (node (lf 26940786647049) (lf 918844286085726280) (lf 1099008059235991602) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 7896125284738862252062) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944845393964) (lf 74769341005832) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3514795) (lf 1098959680723894292) (lf 3514795) (lf 3514795))) (node (node (lf 8855234388183685070992) (lf 9297843639466133225488) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416017) (lf 7379481350381815316524) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 8560199052099731406856) (lf 140204310192311) (lf 140204310192311)) (node (lf 900827137522073616) (lf 129749620244502) (lf 900827137522073616) (lf 900827137522073616))))) (node (node (node (node (lf 109961364504713) (lf 878296495538143256) (lf 1098993765584617494) (lf 109961364504713)) (node (lf 134152768102548) (lf 7822176171160722800656) (lf 134152768102548) (lf 134152768102548)) (node (lf 119861130453186) (lf 9371900847131911159852) (lf 119861130453186) (lf 119861130453186)) (node (lf 9445854497302812360920) (lf 666609712141336588) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 679963) (lf 1134996726899245086) (lf 1107994367903711268) (lf 679963)) (node (lf 4094009373) (lf 7527172385566955733016) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 666607520298729480) (lf 16711885015) (lf 16711885015)) (node (lf 3547567) (lf 9076861010750892507148) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186389) (lf 1144009973803499566) (lf 945863679390810154) (lf 103914386186389)) (node (lf 954875284611965122) (lf 7896161312436369653788) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7047274535) (lf 1044943972181000225) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 81366679207956) (lf 3473729) (lf 3473729))) (node (node (lf 59926403964965) (lf 1080976071694614604) (lf 127556637229126) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 7379481348182792060968) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153054011597586640) (lf 945830694041714696) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3539313) (lf 129752305074196) (lf 3539313) (lf 3539313)))) (node (node (node (lf 112160656195725) (lf 981874339165716504) (lf 945840589646364698) (lf 112160656195725)) (node (lf 16510288055) (lf 7896017190651223769104) (lf 16510288055) (lf 16510288055)) (node (lf 134704470319253) (lf 7896026217641687826484) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144052860663447770) (lf 1107962482066112524) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 954862087519273109) (lf 918841537642201128) (lf 16375513124) (lf 954862087519273109)) (node (lf 4228341807) (lf 9298239960631389061144) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855819) (lf 78073983025166) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490073) (lf 1044913185855029262) (lf 3490073) (lf 3490073))) (node (node (lf 87971601793166) (lf 1135006073083625524) (lf 1126029657402867754) (lf 87971601793166)) (node (lf 1646665) (lf 7822176178857304195102) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 5682236760618164142088) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3195211) (lf 891794094777729044) (lf 3195211) (lf 3195211))) (node (node (lf 25841409253391) (lf 1117009266760155220) (lf 134154512400466) (lf 25841409253391)) (node (lf 1062963875027697804) (lf 7527172394363048755240) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13724936103172250681428) (lf 1125974681820905480) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3244411) (lf 127550328438806) (lf 3244411) (lf 3244411)))) (node (node (node (lf 113261375783055) (lf 927831143905607708) (lf 9002893898167406329882) (lf 113261375783055)) (node (lf 12416639129) (lf 9298239956233342550032) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907539) (lf 9298059833138968330294) (lf 65427317907539) (lf 65427317907539)) (node (lf 139105067180221) (lf 909804095509151756) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101715094446217) (lf 810742501865848876) (lf 1044942872669356070) (lf 101715094446217)) (node (lf 12819226783) (lf 9297915703657241051164) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 135247849332758) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 1107963581577871374) (lf 3227941) (lf 3227941))) (node (node (lf 160532187676709) (lf 900827140340645946) (lf 1107994367903711282) (lf 160532187676709)) (node (lf 119310502125705) (lf 8043591150937750011934) (lf 119310502125705) (lf 119310502125705)) (node (lf 8255266859) (lf 666607514191822856) (lf 8255266859) (lf 8255266859)) (node (lf 3359063) (lf 945837291111530516) (lf 3359063) (lf 3359063))) (node (node (lf 7583703081) (lf 1144052854756982908) (lf 7583703081) (lf 7583703081)) (node (lf 114363102478478) (lf 7896161319033439420456) (lf 114363102478478) (lf 114363102478478)) (node (lf 69826975260727) (lf 1107960283043086344) (lf 69826975260727) (lf 69826975260727)) (node (lf 878285499884830736) (lf 108856349114390) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 97316510998665) (lf 878300893987373086) (lf 108856349179940) (lf 97316510998665)) (node (lf 94905178124558541550665754) (lf 7895963151853741735960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135254427492562) (lf 9298122893429356281928) (lf 135254427492562) (lf 135254427492562)) (node (lf 140754603163838) (lf 1107962482066341900) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 6107389979) (lf 1116987276527599660) (lf 1108000964973576230) (lf 6107389979)) (node (lf 1564857) (lf 7822239228152575868956) (lf 1564857) (lf 1564857)) (node (lf 663585) (lf 127550328455201) (lf 663585) (lf 663585)) (node (lf 3457327) (lf 8707773007988211138574) (lf 3457327) (lf 3457327))) (node (node (lf 89464347826477860678565896) (lf 954873083104755784) (lf 1126034055449444402) (lf 89464347826477860678565896)) (node (lf 1486246157188956235) (lf 7896161313535881281566) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132507057627309) (lf 891787497707847688) (lf 132507057627309) (lf 132507057627309)) (node (lf 3228003) (lf 8707745989688981749780) (lf 3228003) (lf 3228003))) (node (node (lf 3959873587) (lf 7379400270195359711248) (lf 3959873587) (lf 3959873587)) (node (lf 16174948559) (lf 7379508371979579588652) (lf 16174948559) (lf 16174948559)) (node (lf 1144050110474928310) (lf 9076743914961557405704) (lf 1144050110474928310) (lf 1144050110474928310)) (node (lf 927848735286345744) (lf 891820483057057814) (lf 927848735286345744) (lf 927848735286345744)))))) (node (node (node (node (node (lf 22541666230281) (lf 1080953530431176720) (lf 1107993268392067094) (lf 22541666230281)) (node (lf 29140480991253) (lf 7526983229984559317008) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 7896026213243641315372) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955257345633878072) (lf 9224416946743304585224) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850316) (lf 900827138461597726) (lf 135247849472036) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 7527046284777389129752) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401673) (lf 9371909871923351961676) (lf 5973401673) (lf 5973401673)) (node (lf 1056881) (lf 8707754992490189996044) (lf 1056881) (lf 1056881))) (node (node (lf 102265185861787) (lf 837765199141748782) (lf 16375513126) (lf 102265185861787)) (node (lf 9445588753034933305504) (lf 7600959364060951412764) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 194621209395302) (lf 127552006717490) (lf 194621209395302) (lf 194621209395302)) (node (lf 3473717) (lf 8707908115977032499214) (lf 3473717) (lf 3473717))) (node (node (lf 127555161366664) (lf 1080973872671359048) (lf 115461874925636) (lf 127555161366664)) (node (lf 1053962173398212802) (lf 9298239963929923944478) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135037413930401964) (lf 9126985736) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3309929) (lf 9002902902068126203924) (lf 3309929) (lf 3309929)))) (node (node (node (lf 24740957921293) (lf 819744752580083736) (lf 1108015258624950294) (lf 24740957921293)) (node (lf 65424767508519) (lf 7379472327789397770256) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 8855337970971087274030) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 666609714020384780) (lf 2056315) (lf 2056315))) (node (node (lf 5704687637) (lf 783718705078321192) (lf 1044950569250865188) (lf 5704687637)) (node (lf 12685107357) (lf 9298059816646293913624) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 74775448141832) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 7748299121773691174926) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228684) (lf 900827139937992756) (lf 1044943972181000234) (lf 846764701413228684)) (node (lf 47834058006599) (lf 9298122869240100470812) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 5239505895649074839560) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 945837291111366676) (lf 3293509) (lf 3293509))) (node (node (lf 130304007577741) (lf 963883580894396494) (lf 135253218738246) (lf 130304007577741)) (node (lf 130306155323595) (lf 7379508369780556333096) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986913395) (lf 1125974681820889096) (lf 7986913395) (lf 7986913395)) (node (lf 3252619) (lf 9224470996535902896148) (lf 3252619) (lf 3252619)))) (node (node (node (lf 25840603766799) (lf 734173611149213724) (lf 84665751093274) (lf 25840603766799)) (node (lf 3825655849) (lf 7822320286348798918672) (lf 3825655849) (lf 3825655849)) (node (lf 1098997070630109380) (lf 7896107282434980642868) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2072701) (lf 76969169682444) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 963862690173468712) (lf 3355787302) (lf 47830836387863)) (node (lf 8523341879) (lf 7822131141761518780444) (lf 8523341879) (lf 8523341879)) (node (lf 120410617757850) (lf 882786895388745748) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473693) (lf 84671925010446) (lf 3473693) (lf 3473693))) (node (node (lf 270365) (lf 918834390481076278) (lf 909834881834975282) (lf 270365)) (node (lf 99135164195684672269221896) (lf 6641611579735509680158) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803241) (lf 7231763262812585050120) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440973) (lf 1098959680723779604) (lf 3440973) (lf 3440973))) (node (node (lf 104465417232526) (lf 1117010366271782998) (lf 135255500439656) (lf 104465417232526)) (node (lf 43435743043599) (lf 9298059825442386935848) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641074869) (lf 945830694041763848) (lf 136905641074869) (lf 136905641074869)) (node (lf 3473789) (lf 2818883606) (lf 3473789) (lf 3473789)))) (node (node (node (lf 82208726765350394861289480) (lf 1080953531236483100) (lf 127550328455204) (lf 82208726765350394861289480)) (node (lf 12416524441) (lf 6346391613663047041048) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907479) (lf 7896125300132025040954) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153060609204256956) (lf 76969169731596) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 972865490711117960) (lf 900827139401121836) (lf 909835981346619430) (lf 972865490711117960)) (node (lf 516145) (lf 7527046286976412385308) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 3355738145) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 9529802766) (lf 3211559) (lf 3211559))) (node (node (lf 1324114369164197927) (lf 963877535123947578) (lf 14093533234) (lf 1324114369164197927)) (node (lf 119310502109321) (lf 7527109338470707314718) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 8559955857719852957704) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 882786895388885012) (lf 3539291) (lf 3539291))) (node (node (lf 16174686383) (lf 6420151563962208682000) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 8855401018067335692328) (lf 5436465225) (lf 5436465225)) (node (lf 113039213249465437307715638) (lf 107761266884616) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (node (lf 878294295977984016) (lf 134148203560982) (lf 878294295977984016) (lf 878294295977984016))))) (node (node (node (node (lf 1188989886728896521) (lf 734172511369134104) (lf 1107994367903711254) (lf 1188989886728896521)) (node (lf 93091568025198314593337364) (lf 6346436645261274316816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 7896107278036934131756) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 9076897037348888281096) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 221205) (lf 954852741804097566) (lf 13153894436) (lf 221205)) (node (lf 4094124085) (lf 7379481339386699038744) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 8855401042256591503444) (lf 8120901717) (lf 8120901717)) (node (lf 2105585) (lf 115458116829196) (lf 2105585) (lf 2105585))) (node (node (lf 15944730714125) (lf 927848737299611694) (lf 1126035154961088550) (lf 15944730714125)) (node (lf 1728707) (lf 9298059818845317169180) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 135247849472033) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 129751902421006) (lf 3391803) (lf 3391803))) (node (node (lf 1342130966965354539) (lf 1135017070347386952) (lf 9003074065242245660740) (lf 1342130966965354539)) (node (lf 42336231399437) (lf 7379472340983537303592) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132188794928) (lf 8559982879317617229832) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3285391) (lf 115458653700116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1207006484530069517) (lf 900809545872900120) (lf 16778215446) (lf 1207006484530069517)) (node (lf 65424633258007) (lf 9371720687753653223440) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 9371864819434403758126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827243499579) (lf 9076464693983683182604) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 46732801187861) (lf 819747502097350696) (lf 1126015363751493668) (lf 46732801187861)) (node (lf 16980091061) (lf 9371864807339775852568) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 666609719321985036) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 78067741671438) (lf 3457297) (lf 3457297))) (node (node (lf 86440483642843358226989070) (lf 954862087988478004) (lf 1126010965704917034) (lf 86440483642843358226989070)) (node (lf 118211393167559) (lf 9372080982320913285148) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500754985) (lf 630578717978099720) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293511) (lf 693635709831168020) (lf 3293511) (lf 3293511))) (node (node (lf 129754184654988) (lf 1117005968225271886) (lf 9003074068540780544074) (lf 129754184654988)) (node (lf 130305886871693) (lf 9371756729744811786280) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255332403) (lf 909801896485896200) (lf 8255332403) (lf 8255332403)) (node (lf 3424633) (lf 1062934181702746134) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1216014783430656015) (lf 774708756574732316) (lf 1062934181702877210) (lf 1216014783430656015)) (node (lf 3825639449) (lf 9371846788543219826704) (lf 3825639449) (lf 3825639449)) (node (lf 1098997070629994644) (lf 8043699249423435006004) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 114852675792889672658419804) (lf 1062926485121433612) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838921751) (lf 1080971124227833896) (lf 115454224252966) (lf 5838921751)) (node (lf 12819325111) (lf 6346436651858344083484) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1107966880112713748) (lf 6241869853) (lf 6241869853)) (node (lf 3408159) (lf 1044913185855143950) (lf 3408159) (lf 3408159))) (node (node (lf 1319069) (lf 963870386754863158) (lf 1098986069003108402) (lf 1319069)) (node (lf 114912455614661) (lf 9297942726354516951070) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621465768) (lf 8707502788712033533960) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457359) (lf 1044916484390043668) (lf 3457359) (lf 3457359))) (node (node (lf 3288719401) (lf 1117012565295038554) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423588720590862) (lf 8043699242826365239336) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135043461982617780) (lf 882780298319118344) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3383707) (lf 115454224154646) (lf 3383707) (lf 3383707)))) (node (node (node (lf 82209907429036952849055752) (lf 756694358199435294) (lf 135247849373732) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 6346436649659320827928) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215052822) (lf 8855365006862502707272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093889002893577470014) (lf 1062926485121482764) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1269787) (lf 954857689941966892) (lf 1107994367903711270) (lf 1269787)) (node (lf 1056829) (lf 7600842270470639566876) (lf 1056829) (lf 1056829)) (node (lf 8523603999) (lf 127550328438817) (lf 8523603999) (lf 8523603999)) (node (lf 3522857) (lf 9529868302) (lf 3522857) (lf 3522857))) (node (node (lf 22542605918217) (lf 1116994973108994106) (lf 15570108466) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 7896107270340352737310) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 9076464691784659927048) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440993) (lf 1044916484390141972) (lf 3440993) (lf 3440993))) (node (node (lf 11879653521) (lf 7600743184681767469072) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 9372026945722454507560) (lf 7583965261) (lf 7583965261)) (node (lf 136905775440087) (lf 108860778528776) (lf 136905775440087) (lf 136905775440087)) (node (lf 819744752043212816) (lf 111055640870934) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 110512261177481) (lf 756694357796782104) (lf 1044950569250865174) (lf 110512261177481)) (node (lf 134702859460757) (lf 7379454313390888255504) (lf 134702859460757) (lf 134702859460757)) (node (lf 981902380739748034) (lf 8043699245025388494892) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641238713) (lf 8707502790911056789516) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 417815) (lf 981891931754414110) (lf 1062958370958917668) (lf 417815)) (node (lf 4094074925) (lf 7527082313574408159256) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 9372081014206750490710) (lf 8120901657) (lf 8120901657)) (node (lf 3449251) (lf 9076842996352382992396) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736280076) (lf 1080959579020197934) (lf 134148203626538) (lf 85837127663781805736280076)) (node (lf 178126521434181) (lf 7896134290838605381660) (lf 178126521434181) (lf 178126521434181)) (node (lf 1892455) (lf 13153894433) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 693635708220522516) (lf 3375425) (lf 3375425))) (node (node (lf 59926672416811) (lf 954875284275494988) (lf 115462009143366) (lf 59926672416811)) (node (lf 59929625468997) (lf 9297933724652820332584) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057856689) (lf 882780298319003656) (lf 132507057856689) (lf 132507057856689)) (node (lf 3457393) (lf 127553281785876) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112711552868493) (lf 954852741401444376) (lf 84665214205978) (lf 112711552868493)) (node (lf 93696104730989123407757334) (lf 7379508356586416799760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530389) (lf 9298122879135705120814) (lf 119311307530389) (lf 119311307530389)) (node (lf 139105067032763) (lf 945832893064855564) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 117110136348821) (lf 900812295390167080) (lf 15838576676) (lf 117110136348821)) (node (lf 9298010295745849426076) (lf 8855392002071987912728) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072629275) (lf 882782497342234636) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408153) (lf 882783596853772302) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614550765582) (lf 981883685752750132) (lf 15570108458) (lf 86441664369572614550765582)) (node (lf 1035941177416278210) (lf 7379454321087469649950) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 66527500509225) (lf 76974940848136) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490121) (lf 81366679322644) (lf 3490121) (lf 3490121))) (node (node (lf 26941189349415) (lf 963886881576763476) (lf 8707908153360427843666) (lf 26941189349415)) (node (lf 130305886822541) (lf 9297978760649094119464) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867061) (lf 9127116808) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539321) (lf 3355738134) (lf 3539321) (lf 3539321)))) (node (node (node (lf 113811198828687) (lf 837759151358033948) (lf 1098962979258777626) (lf 113811198828687)) (node (lf 8120639513) (lf 8855391997673941401616) (lf 8120639513) (lf 8120639513)) (node (lf 65426915254343) (lf 9371900851529957670964) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852675792886373586534460) (lf 1125976880844144652) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107210772) (lf 1144006675268616232) (lf 135247849472038) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 7600815248872875294748) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 127550328414230) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 78068681326606) (lf 3522847) (lf 3522847))) (node (node (lf 1315079681447624741) (lf 1135007172595253302) (lf 1044943972181000242) (lf 1315079681447624741)) (node (lf 128107132035271) (lf 7527082316872943042590) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742795) (lf 666607513118081032) (lf 7315742795) (lf 7315742795)) (node (lf 3473749) (lf 1125981278890672148) (lf 3473749) (lf 3473749))) (node (node (lf 3288702993) (lf 1144046257687216240) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 8855364989270316662824) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511255) (lf 1062924286098292744) (lf 69827109511255) (lf 69827109511255)) (node (lf 3506559) (lf 135247849373718) (lf 3506559) (lf 3506559)))) (node (node (node (lf 97316511015049) (lf 783715955963707422) (lf 134148203560996) (lf 97316511015049)) (node (lf 32439015923739) (lf 7379454317788934766616) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116164807) (lf 9298113886230101524552) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578889919) (lf 1062926485121548300) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3959676955) (lf 981879287706239020) (lf 1107996566926999590) (lf 3959676955)) (node (lf 1056817) (lf 7379508363183486566428) (lf 1056817) (lf 1056817)) (node (lf 1056863) (lf 134148203511841) (lf 1056863) (lf 1056863)) (node (lf 3309867) (lf 107761669537806) (lf 3309867) (lf 3309867))) (node (node (lf 57727112224777) (lf 918844288233209928) (lf 16375513138) (lf 57727112224777)) (node (lf 1663051) (lf 9371864810638310735902) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 74769609441288) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539297) (lf 1107966880112853012) (lf 3539297) (lf 3539297))) (node (node (lf 32439284441139) (lf 9371630615761105649680) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 7527055302971760164908) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371723990) (lf 8707773004689676255240) (lf 1144050661371723990) (lf 1144050661371723990)) (node (lf 918823943845543952) (lf 409622) (lf 918823943845543952) (lf 918823943845543952))))) (node (node (node (node (lf 109962438246537) (lf 783715955561054232) (lf 1108000964973576214) (lf 109962438246537)) (node (lf 134153036538004) (lf 7895963147455695224848) (lf 134153036538004) (lf 134153036538004)) (node (lf 1744981) (lf 7822230230848925761582) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360888) (lf 5682263784414951669772) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 679987) (lf 1135014319085289502) (lf 945866977925742628) (lf 679987)) (node (lf 8389107757) (lf 7600959361861928157208) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 74769206878216) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 9224434963340837355532) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 819754099167117364) (lf 1062957271447273514) (lf 103914386186381)) (node (lf 112163609419970) (lf 8855392004271011168284) (lf 112163609419970) (lf 112163609419970)) (node (lf 7986798663) (lf 13288874054) (lf 7986798663) (lf 7986798663)) (node (lf 3506497) (lf 81367216078868) (lf 3506497) (lf 3506497))) (node (node (lf 59927477723179) (lf 1117004868713644108) (lf 9003056051943247773766) (lf 59927477723179)) (node (lf 100344237589254090412032012) (lf 7527055300772736909352) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1153054011597586608) (lf 1044909887320260616) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3178869) (lf 9003074038853966594068) (lf 3178869) (lf 3178869)))) (node (node (node (lf 112161729937549) (lf 1080953530968047640) (lf 1062934181702828058) (lf 112161729937549)) (node (lf 135252682408119) (lf 9371756716550672252944) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704738771141) (lf 8043618184630142189620) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144052860663447738) (lf 693631310845132812) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 116560313385109) (lf 927833893154439208) (lf 16509747236) (lf 116560313385109)) (node (lf 4228341791) (lf 9372062965723380514840) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 9529729038) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 9529638926) (lf 3522841) (lf 3522841))) (node (node (lf 104464343359642) (lf 1144013272338382900) (lf 16375513130) (lf 104464343359642)) (node (lf 57729259987013) (lf 7895963155152276619294) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757367775272) (lf 639585916293333000) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3244363) (lf 945837291111481364) (lf 3244363) (lf 3244363))) (node (node (lf 11142112670088899674126) (lf 1135023665269669972) (lf 135254024044626) (lf 11142112670088899674126)) (node (lf 1062962225558880396) (lf 7600959370658021179432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13724936103172250681396) (lf 74770146476040) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3375485) (lf 129749620129814) (lf 3375485) (lf 3375485)))) (node (node (node (lf 927837191354318991) (lf 954852741669879836) (lf 7453376403172240179226) (lf 927837191354318991)) (node (lf 16711622839) (lf 6346382606463792283672) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 9298086854736732602422) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664527037) (lf 1044912086343532556) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 119307280490633) (lf 819749701120606252) (lf 13153894438) (lf 119307280490633)) (node (lf 17114325167) (lf 9371702679952213475356) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 135248588226582) (lf 6376087631) (lf 6376087631)) (node (lf 3260709) (lf 78068681359374) (lf 3260709) (lf 3260709))) (node (node (lf 30239724216359) (lf 918836589504331834) (lf 1062960569982206002) (lf 30239724216359)) (node (lf 128106595147913) (lf 7379517371482252951582) (lf 128106595147913) (lf 128106595147913)) (node (lf 7181262891) (lf 666607514460258312) (lf 7181262891) (lf 7181262891)) (node (lf 3424599) (lf 1062930883167993876) (lf 3424599) (lf 3424599))) (node (node (lf 7583703057) (lf 5756068777307456864272) (lf 7583703057) (lf 7583703057)) (node (lf 114363102445710) (lf 8043735271623384268840) (lf 114363102445710) (lf 114363102445710)) (node (lf 69826975162455) (lf 1125974681821003784) (lf 69826975162455) (lf 69826975162455)) (node (lf 734172510832263184) (lf 115454224187414) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 114908697043081) (lf 819744752982736926) (lf 115454224252964) (lf 114908697043081)) (node (lf 94905178124558541550600218) (lf 9371702677753190219800) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135254427492550) (lf 9298239987019668127816) (lf 135254427492550) (lf 135254427492550)) (node (lf 140754603131070) (lf 8707745985290935238668) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 102815008792731) (lf 1135001675037114412) (lf 1062977062656868390) (lf 102815008792731)) (node (lf 1564849) (lf 7896026204447548293148) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 311329) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227955) (lf 111060204470286) (lf 3227955) (lf 3227955))) (node (node (lf 128104984289417) (lf 954873085252239432) (lf 1126035154961088562) (lf 128104984289417)) (node (lf 1486246157188972619) (lf 9298113863140357341214) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139104127393965) (lf 909801896485765128) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309923) (lf 107762072190996) (lf 3309923) (lf 3309923))) (node (node (lf 11289920815357227335731) (lf 7600761199080276983824) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14027448465) (lf 7527082324569524437036) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 8707908112678497615880) (lf 2039929) (lf 2039929)) (node (lf 954852740864573456) (lf 945863679390810134) (lf 954852740864573456) (lf 954852740864573456)))))) (node (node (node (node (node (lf 40133852274697) (lf 1116982327450206224) (lf 945864778902454294) (lf 40133852274697)) (node (lf 64324987412517) (lf 7822131135164449013776) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 7527109346167288709164) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554793) (lf 9076861008551869251592) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7674638256168252850312) (lf 918823944785068062) (lf 945863679390810148) (lf 7674638256168252850312)) (node (lf 137451571470490) (lf 7822194189957278826520) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901719) (lf 9371927886321861476428) (lf 8120901719) (lf 8120901719)) (node (lf 2105599) (lf 108861046964236) (lf 2105599) (lf 2105599))) (node (node (lf 119857371906203) (lf 900815593925050414) (lf 16509747238) (lf 119857371906203)) (node (lf 1614019) (lf 7822320292945868685340) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 409633) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 127552879132686) (lf 3359031) (lf 3359031))) (node (node (lf 127555698237576) (lf 1080973874818842696) (lf 8707908145663846449220) (lf 127555698237576)) (node (lf 1679437) (lf 9372080983420424912926) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 1098953083653898248) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3342697) (lf 9076689878363098628116) (lf 3342697) (lf 3342697)))) (node (node (node (lf 42333143965709) (lf 878301993096364056) (lf 1126029657402867734) (lf 42333143965709)) (node (lf 34638307680295) (lf 7527046280379342618640) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158293) (lf 9298059828740921819182) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979483) (lf 8707529812508821061644) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29139004497941) (lf 878297596123529256) (lf 14093533220) (lf 29139004497941)) (node (lf 16980091067) (lf 9371846792941266337816) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 882780302412906504) (lf 14564270233) (lf 14564270233)) (node (lf 3375377) (lf 81373390077966) (lf 3375377) (lf 3375377))) (node (node (lf 846764701413179532) (lf 918833290969448500) (lf 1062958370958917674) (lf 846764701413179532)) (node (lf 1468229558850879559) (lf 9371909845535072895004) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 16577781959) (lf 5460866824533992112136) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 9932292116) (lf 3342661) (lf 3342661))) (node (node (lf 130304812884109) (lf 981897979403911246) (lf 8707908148962381332554) (lf 130304812884109)) (node (lf 114912724082829) (lf 7527082322370501181480) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679219) (lf 74770146443272) (lf 7852679219) (lf 7852679219)) (node (lf 3277175) (lf 84664945688598) (lf 3277175) (lf 3277175)))) (node (node (node (lf 43432789811215) (lf 878288799225069596) (lf 1107970178647638042) (lf 43432789811215)) (node (lf 3825655833) (lf 7896107262643771342864) (lf 3825655833) (lf 3825655833)) (node (lf 972894631594852500) (lf 9371846808334429126708) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727732084845) (lf 882782497342259212) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47832447000599) (lf 963877533915988008) (lf 107756703334438) (lf 47832447000599)) (node (lf 4228243487) (lf 7895918118056491204636) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 945837291111456788) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 78067876003854) (lf 3490077) (lf 3490077))) (node (node (lf 270361) (lf 927841589735833654) (lf 1044942872669356082) (lf 270361)) (node (lf 99135754527523827993837576) (lf 7379481342685233922078) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789159081) (lf 7305550239107557474312) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457357) (lf 81367216209940) (lf 3457357) (lf 3457357))) (node (node (lf 12752117902) (lf 1135024764781297750) (lf 137454792163436) (lf 12752117902)) (node (lf 52232104534031) (lf 9371846801737359360040) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104664330421) (lf 1044909887320309768) (lf 139104664330421) (lf 139104664330421)) (node (lf 3506557) (lf 3355754518) (lf 3506557) (lf 3506557)))) (node (node (node (lf 82209907356971112272592904) (lf 1116982328255512604) (lf 129749620146212) (lf 82209907356971112272592904)) (node (lf 16711622825) (lf 6420178589958019465240) (lf 16711622825) (lf 16711622825)) (node (lf 65426780905495) (lf 8855355999663247949896) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 882782497342308364) (lf 2089087) (lf 2089087))) (node (node (lf 972878685320454292) (lf 918828892922937388) (lf 945864778902454310) (lf 972878685320454292)) (node (lf 516129) (lf 7822194192156302082076) (lf 516129) (lf 516129)) (node (lf 6376054815) (lf 8657453092) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 1098956382188945422) (lf 3227943) (lf 3227943))) (node (node (lf 1384489) (lf 981886984287633466) (lf 1098993765584617522) (lf 1384489)) (node (lf 128106595131529) (lf 7822257243650597011486) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 8707529810309797806088) (lf 68727060930637) (lf 68727060930637)) (node (lf 3318163) (lf 891794094777843732) (lf 3318163) (lf 3318163))) (node (node (lf 11879686313) (lf 6641512492847125954576) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 9298122875837170237480) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672231) (lf 9076680864566774104072) (lf 140204444672231) (lf 140204444672231)) (node (lf 774708755769425936) (lf 135247849406486) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 1188989886728962057) (lf 878287699444989976) (lf 1126008766681628694) (lf 1188989886728962057)) (node (lf 93091568007182266614972436) (lf 6420223621556246741008) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 50033618231379) (lf 9371846803936382615596) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775456441) (lf 9224479997138087886856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 417813) (lf 954870333990141982) (lf 1098986069003108388) (lf 417813)) (node (lf 4094124077) (lf 7527055291976643887128) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 9298122900026426048596) (lf 5973385241) (lf 5973385241)) (node (lf 3219847) (lf 9076743917160580661260) (lf 3219847) (lf 3219847))) (node (node (lf 85835946946058649289785356) (lf 954858789453594670) (lf 108856349179946) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 7822338307344378200092) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 891820483057057825) (lf 1925283) (lf 1925283)) (node (lf 3440955) (lf 134149948997646) (lf 3440955) (lf 3440955))) (node (node (lf 1342130966965370923) (lf 1144024267454660680) (lf 9224434994127162933316) (lf 1342130966965370923)) (node (lf 59929625469003) (lf 7527046293573482151976) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161131920359472) (lf 74769341120520) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3375473) (lf 9002956945263654748180) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1207006484530167821) (lf 900827138058944536) (lf 1108019656671526934) (lf 1207006484530167821)) (node (lf 34638307581975) (lf 7379481334988652527632) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400518164) (lf 9298086850338686091310) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114248065300118170422165562) (lf 76969169567756) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 99516339658901) (lf 878301994170105896) (lf 1062977062656868388) (lf 99516339658901)) (node (lf 12684992669) (lf 7822347312344609701912) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694859) (lf 76974471168012) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490065) (lf 78067875889166) (lf 3490065) (lf 3490065))) (node (node (lf 86441664234464075638292494) (lf 954870335466537012) (lf 14093533226) (lf 86441664234464075638292494)) (node (lf 127008023060679) (lf 6420223629252828135454) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 7231754255613330292744) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 7231817312605183361044) (lf 3342663) (lf 3342663))) (node (node (lf 1062952877965025420) (lf 1135020366734786638) (lf 9224434997425697816650) (lf 1062952877965025420)) (node (lf 130306155323589) (lf 7379517376979811090472) (lf 130306155323589) (lf 130306155323589)) (node (lf 7718199347) (lf 945830694041731080) (lf 7718199347) (lf 7718199347)) (node (lf 3449251) (lf 10334978070) (lf 3449251) (lf 3449251)))) (node (node (node (lf 96217938927759) (lf 783715955829489692) (lf 882790193923768346) (lf 96217938927759)) (node (lf 8120639541) (lf 7896125277042280857616) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 9371864822732938641460) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 9395535884) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 47832447049751) (lf 1116985077504344104) (lf 127550328553510) (lf 47832447049751)) (node (lf 12819325103) (lf 6715371533333206204444) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 2416189462) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 1062927584633061390) (lf 3440927) (lf 3440927))) (node (node (lf 1319065) (lf 981884785264377910) (lf 1107993268392067122) (lf 1319065)) (node (lf 119310502125765) (lf 6715425577628246376478) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110232232) (lf 78074452492296) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3375445) (lf 9932423188) (lf 3375445) (lf 3375445))) (node (node (lf 3288719377) (lf 1135026963804553306) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 9371864816135868874792) (lf 114912858300615) (lf 114912858300615)) (node (lf 136355885252788) (lf 891787497708077064) (lf 136355885252788) (lf 136355885252788)) (node (lf 3408255) (lf 127550328455190) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79724190736521) (lf 878294296917508126) (lf 108856349114404) (lf 79724190736521)) (node (lf 33539064487979) (lf 6420223625954293252120) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311441748167) (lf 9298086864632337252424) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634616894) (lf 9395585036) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437673631771) (lf 954870334929666092) (lf 1126008766681628710) (lf 32437673631771)) (node (lf 466993) (lf 7895990175650529263644) (lf 466993) (lf 466993)) (node (lf 778333) (lf 129749620129825) (lf 778333) (lf 778333)) (node (lf 3162411) (lf 1098956382189010958) (lf 3162411) (lf 3162411))) (node (node (lf 57727112241189) (lf 1135009371618508858) (lf 1099005860212703282) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 8855337962174994251806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788193594314407980) (lf 693629111150755848) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3473761) (lf 1062930883168059412) (lf 3473761) (lf 3473761))) (node (node (lf 16174686377) (lf 7822104113566684741648) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 9372062974519473537064) (lf 5436448785) (lf 5436448785)) (node (lf 136905775440055) (lf 9002902895471056437256) (lf 136905775440055) (lf 136905775440055)) (node (lf 837759150552727568) (lf 115454224252950) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 110512261243017) (lf 878294296514854936) (lf 1062964968028782614) (lf 110512261243017)) (node (lf 103366442524820) (lf 7527028265980833103888) (lf 103366442524820) (lf 103366442524820)) (node (lf 117661972979906) (lf 9371864818334892130348) (lf 117661972979906) (lf 117661972979906)) (node (lf 136905641107641) (lf 78074720927756) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 679959) (lf 1080953531370700830) (lf 13288128548) (lf 679959)) (node (lf 4094074909) (lf 7822230218754297856024) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 9372081028500401651824) (lf 14564384981) (lf 14564384981)) (node (lf 3482023) (lf 129751768203276) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736230924) (lf 1116988376039227438) (lf 135247849472042) (lf 85837127663781805736230924)) (node (lf 178126521466949) (lf 8855364982673246896156) (lf 178126521466949) (lf 178126521466949)) (node (lf 7986815079) (lf 1098986069003108385) (lf 7986815079) (lf 7986815079)) (node (lf 3408193) (lf 81366276554772) (lf 3408193) (lf 3408193))) (node (node (lf 33538124898341) (lf 963882481382768716) (lf 9076743949046417866822) (lf 33538124898341)) (node (lf 51132458639373) (lf 9371720700947792756776) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057660081) (lf 891787497707962376) (lf 132507057660081) (lf 132507057660081)) (node (lf 3482023) (lf 9003056024455457079316) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552966797) (lf 954870333587488792) (lf 84665751076890) (lf 112711552966797)) (node (lf 12752191671) (lf 7527082309176361648144) (lf 12752191671) (lf 12752191671)) (node (lf 134704470319301) (lf 9298239972726016966702) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204578660539) (lf 1062926485121318924) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 98966516727957) (lf 900827139132686376) (lf 1099008059235991588) (lf 98966516727957)) (node (lf 1564735) (lf 9298113859841822457880) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 891789696731193356) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424537) (lf 891790796242731022) (lf 3424537) (lf 3424537))) (node (node (lf 105014032031887) (lf 1080962877555081268) (lf 1108013059601661994) (lf 105014032031887)) (node (lf 1035945575462789314) (lf 7527028273677414498334) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282196226605860044872) (lf 9076428662987640897544) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3539273) (lf 81367216193556) (lf 3539273) (lf 3539273))) (node (node (lf 26941189349391) (lf 981901277938794580) (lf 127557442535506) (lf 26941189349391)) (node (lf 1062963875027697860) (lf 9371765736944066543656) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66528305913909) (lf 1098953083654029320) (lf 66528305913909) (lf 66528305913909)) (node (lf 3187075) (lf 108856349065238) (lf 3187075) (lf 3187075)))) (node (node (node (lf 95668115996815) (lf 900809546141335580) (lf 1107970178647736346) (lf 95668115996815)) (node (lf 12416639157) (lf 9371900831738748370960) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 7822320307239519846454) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105067245805) (lf 76969169698828) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107210760) (lf 783720904101576748) (lf 909834881834975270) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 7822176177757792567324) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 1318934) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 1044913185855160334) (lf 3178789) (lf 3178789))) (node (node (lf 160531650773029) (lf 1144014371850010678) (lf 13288128562) (lf 160531650773029)) (node (lf 114912455614601) (lf 7600869293167915466782) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 5682263782215928414216) (lf 7315742763) (lf 7315742763)) (node (lf 3490133) (lf 81367216242708) (lf 3490133) (lf 3490133))) (node (node (lf 7583703085) (lf 1135043456478969976) (lf 7583703085) (lf 7583703085)) (node (lf 114363102478534) (lf 9298086847040151207976) (lf 114363102478534) (lf 114363102478534)) (node (lf 69827109511223) (lf 9127215112) (lf 69827109511223) (lf 69827109511223)) (node (lf 3539327) (lf 137447141064726) (lf 3539327) (lf 3539327)))) (node (node (node (lf 114908697059465) (lf 878297595452440606) (lf 135247849406500) (lf 114908697059465)) (node (lf 67623924949035) (lf 7527028270378879615000) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108004270019068102) (lf 9371900862525073948744) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140754603163894) (lf 9395650572) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 6107160603) (lf 981891932693938220) (lf 14093533222) (lf 6107160603)) (node (lf 96718788214909369626001440) (lf 7527082315773431414812) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778273) (lf 135247849357345) (lf 778273) (lf 778273)) (node (lf 3326251) (lf 108861181181966) (lf 3326251) (lf 3326251))) (node (node (lf 57727649128457) (lf 927851485340483656) (lf 16509747250) (lf 57727649128457)) (node (lf 50033081294923) (lf 7896134291938117009438) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091597) (lf 74770146312200) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162467) (lf 1125981278890770452) (lf 3162467) (lf 3162467))) (node (node (lf 3691421747) (lf 6198808649475800924176) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 7822203208151649861676) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371723958) (lf 8560235080896750436360) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 918841536031588368) (lf 134148203626518) (lf 918841536031588368) (lf 918841536031588368))))) (node (node (node (node (lf 109962438312073) (lf 878297595049787416) (lf 15570108438) (lf 109962438312073)) (node (lf 1499191) (lf 9297915697060171284496) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 9297978763947629002798) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854497302812229816) (lf 666609713080860684) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220629) (lf 1144003926154002462) (lf 1062960569982205988) (lf 1220629)) (node (lf 8389107741) (lf 7822320290746845429784) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 74775448027144) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 134149814779916) (lf 3244301) (lf 3244301))) (node (node (lf 103914386137229) (lf 878301994975412276) (lf 13153894442) (lf 103914386137229)) (node (lf 116561655931074) (lf 9298113862040845713436) (lf 116561655931074) (lf 116561655931074)) (node (lf 7986798631) (lf 1044950569250865185) (lf 7986798631) (lf 7986798631)) (node (lf 3522881) (lf 882786895388655636) (lf 3522881) (lf 3522881))) (node (node (lf 59926403964941) (lf 1135019267223158860) (lf 129755660517446) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 7822203205952626606120) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153054011597390000) (lf 9127100424) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3277173) (lf 134150351650836) (lf 3277173) (lf 3277173)))) (node (node (node (lf 112161730035853) (lf 1116982327987077144) (lf 1098962979258662938) (lf 112161730035853)) (node (lf 16510337207) (lf 9297978747454954586128) (lf 16510337207) (lf 16510337207)) (node (lf 119311307415701) (lf 9297996781644673400884) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144052860663316666) (lf 693631311247785996) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 116560313417877) (lf 927848736896958504) (lf 1108019656671526948) (lf 116560313417877)) (node (lf 8523341883) (lf 6641539521041959993372) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 9530515470) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375389) (lf 1107963581577740302) (lf 3375389) (lf 3375389))) (node (node (lf 104464343359630) (lf 837769597188259894) (lf 16509747242) (lf 104464343359630)) (node (lf 40136939708425) (lf 9297915704756752678942) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 639585916427550728) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293515) (lf 1044916484390027284) (lf 3293515) (lf 3293515))) (node (node (lf 104465417232526) (lf 1144030864524427348) (lf 9224480037820018114642) (lf 104465417232526)) (node (lf 1062963875027648652) (lf 7822320299542938452008) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13724918087124272185396) (lf 882780298319052808) (lf 13724918087124272185396) (lf 13724918087124272185396)) (node (lf 3391869) (lf 294934) (lf 3391869) (lf 3391869)))) (node (node (node (lf 113261375897743) (lf 954870333855924252) (lf 9002956948562189631514) (lf 113261375897743)) (node (lf 12416622761) (lf 7379400274593406222360) (lf 12416622761) (lf 12416622761)) (node (lf 47834326425623) (lf 9298113876334496874550) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609606975724) (lf 1062926485121449996) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 119309428007061) (lf 878301994438541356) (lf 1098986069003108390) (lf 119309428007061)) (node (lf 17114325151) (lf 6641602571436743295004) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 84664811528218) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 909805195020812302) (lf 3309861) (lf 3309861))) (node (node (lf 56628540203047) (lf 927843788759089210) (lf 13556596786) (lf 56628540203047)) (node (lf 128107132035269) (lf 7600878300367170224158) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 666607514997129224) (lf 16846266603) (lf 16846266603)) (node (lf 3359067) (lf 9932455956) (lf 3359067) (lf 3359067))) (node (node (lf 11879702701) (lf 5829855753602429288464) (lf 11879702701) (lf 11879702701)) (node (lf 113813011087502) (lf 8855392010868080934952) (lf 113813011087502) (lf 113813011087502)) (node (lf 69826975031351) (lf 7748515291257270468616) (lf 69826975031351) (lf 69826975031351)) (node (lf 734173610343907344) (lf 127550328487958) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 114910844559497) (lf 837759151492251678) (lf 127550328553508) (lf 114910844559497)) (node (lf 138001394393243) (lf 6641602569237720039448) (lf 138001394393243) (lf 138001394393243)) (node (lf 135254360342726) (lf 9298113888429124780108) (lf 135254360342726) (lf 135254360342726)) (node (lf 1056895) (lf 107761535320076) (lf 1056895) (lf 1056895))) (node (node (lf 120407194837147) (lf 1144008874291871788) (lf 15570108454) (lf 120407194837147)) (node (lf 1548473) (lf 8855256896282189807644) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 3355787297) (lf 1777873) (lf 1777873)) (node (lf 3375413) (lf 9224281842053018107918) (lf 3375413) (lf 3375413))) (node (node (lf 128105521160329) (lf 963880282359513160) (lf 7453376426261984362564) (lf 128105521160329)) (node (lf 120410416455883) (lf 8855401012569777553438) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063399416012) (lf 945830694041600008) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3342691) (lf 9002893894868871446548) (lf 3342691) (lf 3342691))) (node (node (lf 1482805) (lf 7822122127965194256400) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 7822230229749414133804) (lf 14027432137) (lf 14027432137)) (node (lf 66528440393833) (lf 127552476479496) (lf 66528440393833) (lf 66528440393833)) (node (lf 954870333050617872) (lf 1044942872669356054) (lf 954870333050617872) (lf 954870333050617872)))))))
set_option maxRecDepth 524288 in
private def p40594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4296852809d26054c1e037803ca14b147c983809d21494c1e0cd85050ef61ddc3d287b70de61b5c0c681f902b54c160b781628aa715642ad855322514c0e115851f260314143bc80950f721b940b1816f1f71071e03780568387070c17e81c6a5ff1cac36c52fda3b2055a97dc7770a09106e186841a8e771cec1be5275a4ea0c9a97cd1e106254bde1038154a5db148497652f58bfe178a979c17102c54bc625e83848f4f1e343d35263833606328ecc50524c61b5a391c723062d1eee8ec87baa5df05bc0ab4d0b897a11e266cccd9012a342a976d1f302c94bae8f481648eff1dfc28252e98ef21412634c5090639319e6348c0b0ad2319a973c1450152094406c52b781b20d2435ed2b70d794b9600381d5004a4a7a280c68503b614cc2c841278a020aac09352e383d20212970c0db01790dc620481f1010d0dbe1b784ff06e148ee15986628d970fdc91d42e982661b2c3e686a70d7e01a41748114a5bf0ffc281458f8d0a163a96ec40701094b6e0e8858ca5b3171c33052d78d12098c2e1861ea5ab053409352d3853e194a968d28f0d65483e16f867d0cf6148c90752cf84b64aea966c49907f2140a965c5430a8a0072964c31107d60e82949c14307c6012c3b2c4fd252604d21a2c48b06220d1236ac131096e1d9436a52c78912031406a52c58292009c26b8116a587051414d8025022d4b0634084d10b72195295fc20704163d9a95ec30d08761062356c4fd0d5a035295dc49d01cd4ae629086eb02c549ee93d831482f7094c0bd46b18d624ade3908736a56b02a4269928ca5671e64357c7730d5d4ac60ee83f500d14a5626c929525561952957c14704aa125406a92990c094ab626c829f0caa044c955c7c70d8f1dcc363469b8d361b52954d1fb0b214a960a292a4a54f12340a2825501524a9606c86c102254a8e14f84d90ca249b4300528d828e4a3238cc2f701ae1c6435bc7af0d6d4a8638c82f6a4af495c17b529f828e036403687578d6e1ebc35546998d321d5a383c7cd0e0d4a765db8114a537095430080d925331ecc35dc7730d754a5e0e88590a52b0a7c08b52718b6a49c2949d28f0ed11ab635b87af0ed91a5e34b86ac8ecb1a6c3b252918f1e4a3e3e686ca86430c1c190528d81b21b0408b47a38f721e8a381c70304194a2e2a58182a51302d42e45287a5020c4a942c36706394a0e18b9281a4d2056293fc69b0d61477e8ef8504a437051490d527d84221c0435a51d38a0a474c1bc527ba4d2055a360c6c10f821ad23cac6970f2949e63d887338f2e1cca93bc7310f5e1e4a376c69b0dd949d618a91e1a3c21ca2939c1dd07ea1642938c2990ca949be14f84d90c0a1954936c7ab0f7f1f043df526b8b6612342688605085a1d443d552698dbe1c963b387248e071c0c3d787c2a4cf1a6c35e526589fa1dbc34b87950b191c8e282872324c71edc3bb5261871a06640318a26a3e31b8c34ec7b70d391bae37591f10651497e105815aa4bb1a1c2814b0383ce0602570cae105260a3c5754ae195c20a74581525b890e1a0c12482c10bb2496617b860324af1a5438c433986120ce292acbb7022d48c627e9231085d494e33f84c70c5a493e27e924f0cdd494627e9201249f489c3b4524d829a140a91cc24f0d0648e23e5c7cb0f9a1ef291cc28d0c5a48e2925c14d054a0b34182524985aa08da923c41709894916181924385f606fa920c49f0891168e34684050b45395e11682331cad48fe18c83b8a47b1a342d1523b86fe0f6238bc71705ed475628291d5031530861bf83ba96d32da40248047168d2da65b4804518410c7e183831ea47319bc914d22905ed48de1148f52957b19fc3418abc97df1a6c3ba47ad8cfe1a0c5f746958d2a1eb25dbc4fd0d821f043b54b99976e0b245cc5233898e48ca906d20d021d1be63e086f8a467136c9195235829a00dc09252338906103c27e842b24631dac3a8c7c10ea11dc634c877109f948be84d845f21551d263b98748a45b090c2ef922b85ee4804914c715244f1f343e550ad86fe1312851d0ad0962428a380c7c10e01489610882f70e021f0438b5223894a1882910c55f0b09487e0f3921d855206a290dc1172433084436192178f5e1c0a90ac2a90431484e15481e70609038e0a780e28273052c09c521187fe0c641b9520f8abe144a906c6c705ee1a6438e520b859a0a0a904c265240f128c37351e3a3c60632074c14f094e03a2373c14f01d11a9637387a50d4919ce33f84e50ce51c2e3e6870aa40b1494858433186120cc2901c67f09d219ca900c67f0ce547fe3e086c0a3fb1a142c791fb85ee1e543cb871a8adf1a04342856e8eb71f343ad51dd8f1e1d2e3e6874a8f131edc3c4472d8ece1cb2348c69123b947e60dd818e8def479c37146938d261bda8fbc55d06fa478c0c751f58d261baa8f9c6eb065647c6349872ea3cb0f142aa91e50a091cf63d2873c8dc31a4c37051ef86160eac19051ed82b647ae8f386eea3d3141437287b90ef1479e3db86d6a3a7474c39e51e58efa1cfc1be51e38dea1cfe3b3873e8e771cac39d51e18f6e1c8a378c06f00b51a3e378868f0dca0582286c50f0a1a0002670ccd9012633828efc7790e571ee439551dd8de606328edc7a50de5476634891d78ef614128eac6f323a71e943bd51d18de2473e3dc86e4a39b0fc40ed85330b1d) (ReplayFast.packedGroup 6 0x66c28691d725f6476c39e91e7031606cc87592ef21fe4a8c6da8739083212b43bc837d23ca0e441e08ed90de2398239cc439086e1dd229bc499082d143628e851721d10cbe29b850d0a0e1454292832f23ae4bec8ed873d0f02479c372926f25dd143629b931b03364c3c91a92d908de1ce486e91d92002147c1ae823323ae4ba419a91db0e7a1e8c1e0818d06fa179413684ad0cce143432147398ba60d4419a83c124de0de439c91e70f1215cc2b886450b12153c2a5816704ce055430f81ff086e174296cd18521ee0d4428f833523ae0f0439e92e6a46b4c6497d91e725d2473c8eb873d25de4c7c96c819b25ca36146ff823324694c7e87f92a31b6a4b661a9833507824b9a3bad10524be3d3a29bc19b25b2141c28a852523ae4ba497d91db0e7a1e043be91e70eea14dc37252d983360cdc99092d9263d4c8619c83c12632475c39e837d095a106c0c7531b8336113c98d852525b20cdc98fc35d23b343746f2851f23b24b9298dc44f2632475c8ed873d0f024c6c1bc83c10672141c372531b8336113c98c91d725f61dd48f392e90efa1cf429bc18f263e0ccc19d92ef06a64c8498d925f082e107421c8536a5df066c86e92ef23114c8621b8416a63f0f041be931d895a106a29bc5371f294c6e70492a32385063e98785650c4a063c87b53198a3e145c87f531780e200e298ac2130b9d4c4e2a5931187f6167a987c09d261b025c7fa530b86ce0c7a984c09d1fd51c9e14686d68d470c4c01686a30e4d4c06349818aa5fb0d3419a52eb87fa0f5a973d26f06f14b960b68156a5b3149496c52e38a3a43aa372c19b0dc94b7636982f6a5b71a543e842318da61c420b2c1bb02c9089611882250dad4b661a88336a5a7477c19452cf8716474a964c31f092e140a963c49b0c3d1e463bb86510f7e1e42960c1ab11fd178e2f1853502c54aee0cf83910dcb1b94256837aa56f06ec0c546e5831a15cc13686e48b7f17fc2df45378a2e14da958c27f25614ad62018086a5630a0418252af895202f2956c2b325a91eae3d587bf0ca14a9e16b813ea547066c94a529b81223d0a94bc45d08c23eda94ac17502ad4a161588664a3d747ac0ab5273858e4a4a2ddc19f072215ca29bc5ff0b76159c29b527187820de2937c387063949ae08c8108a4ab0f1419542e9828a0ba2916c2c52459494e24992b68dab050c36a523f828a4952906c145241948ee15f9252a4730afc91c52358a364c12911c3f325c9486e34092a2a427051494a520f852e486a8eac68124dd1f36341929a8f83096492447b9891e4ad23dbc4d3254d1a1e343920e8f5f051495647a58d0249aa3cfc48f25cd1e7634292da8f2f1a0c957434587d60d123c6c147258d1e2e26792c88ee71a0496947678d0649c23b1c685252d1c8612f92128c0b1a0c30246038d06180a08ac1450229044e0a28112821f05140874111828a044208bc145022d19be33f866e8ce319fc338466b8cfe19aa336c67f0cd901960a4806480cf052403346018d061802327c6810c9d01b60a4806c80d30524034458b8d0a162a2c8c6850b2103660a380d881ab051c06a40d7828e035a328c6810ca1195634086548c9b1a0432646538d02194a2c6c6850b191b2639086c88e6b1dcc3b147138ee61cd2369c7730da51a8e38986a28d431d9c350474d8f2e1d323a3c7970e8d1bee3cb86fa8ebb1ebc3ae47538f5e1d4a398c7af0e611c263d787088ec31f043b047438f821d0a386c7c10e191d7e3e6875e8f071e343cf47818f4a1e2a34fc7a50d3d1df63dc87828eeb1edc3ce476f8f6e1e02282c77d0a0913f63ba84fc8edb1dbc27e476b8eda13f23b4c76b09f91c763b484fc85ef1c7417b471b8e360bda8e6c307000104be0a1812e8263050c0984133828604ca096c143025901ae0a4806a826b050c09a450187e214028b0c52102c91a2634492d88d171a2c91150a58d1248ea682c15125c5340e0a892dc829f053c95d4ce785324b025f7c14925611dee34292728d1b097c581414d87fe48fa044c1510111020e0a8808281030544040408782a2021a091c14d02450c76183831c810b05440424121829a0482092c14d02490e061858380827f052c09f413d829604f22d0c68d0b41167e346859e8b3b1a342ce459b8d1a166a20bc30d082d105618684148ef315741bd47778d0a473218dc30706350cde184833686670c24199433586120cd220cc30d08310e16185838481d7053c07540e5829e0392073c14f01cd0e0e18583828ccb1a2433246238d16188a33ec6870cf9188634586208c3f1a2c30f461d8d16187230dc68b0c3504ee0a5813a8cf71a1c33d46798d0e19e233bc6870ced198e34486628cc31a24330465f8d12197a1b8c15106e11c7e18392848e2b053c96746f3855e48d2372c6450c811b5e17b84fd17de1c7a0c7d0a5031e45ac840816f0a3e14143bc87b90dca058c1198ff2831f147c0c7916120fa05bc0cd92fc831f147c36b818f033647520c7c51f19ca339c282877b0f4a1bcc0c5818f032a06743bb8231044a1c523bbc51f25d51b5e28f9301033614143bc877b0eee1ee43d287b70dca1bcc36b818d1a0605740ab4d03833606e40da930502c6340c682816b02b60a3438ac09b05ee09ec3858714a603025c7da51b58e2a0bda852c51f0456429404e930123694c0e17b87210e3d)) (q (ReplayFast.packedGroup 6 0x4d6e2fb85fb0936188a007c0d3001d4d6625d841aa6af1264966535585a204fa9a9c1e705460a229a8c42906294d3e1428104a69b16049a5c2ad0cc14d261fd81e50b411cb628c833d0a760c9c3968784a68f10042d05345892e0c129a1c4bb07054d06168810302794cfe157812286fb17c41be533d89361882902c49724094cee23d843b01cd4ce6053848901a94cde15c82430e2d4cd626c802b0ada04549558652a667093c2da8600a663009c088532f85b217cc33c4e8d87523a32996c4a904d203aa995c1f1011114a60b8853d0a52058a994c4a901cd4c9e08f80b6a64b1b0406a53238952188a990c3630aa14c7e285854ca63b12ec20c52df876a0c7266ccfef08463fa239eccd90e790c5e66c8316a5933364964450799b2141a958ccd925614b3666c92dea49b3364966524b99b24932390ccd90e41140e66c924a860b3364281428999b20c12143c27704f23cb210ec28705f20a2210dc21d05fe086a940d28106294c6e46888cb0ad2228298cc7d50ce1493e27682cb249d4c069138670a5f712fc08352f98826131297ac50f0c76040c31e52ef80de006a574c56715d14b9e08a8bef0d8b1a5c36252e584aa125430192e38b1e1e543d852d988ce08cc95c52cf8a42058295dc5f708f51ac63588348a5474bec8f38158a3a70e348e9529d8d2a1daa949c119007d49c628c8326a4df05b495c525f800e4a7a91ac2cb0ce148a696a8104a40b104c23d51eb828a0a6c015929ca3cb05bc0b04787841605621bcc55d06f114a68fa878686f314a41bc51d98b4a4bd28ebc413088906368f5818ca39f1efc3b451cd8ef64acc5f751a386fe130a3c7c6272435192e0e8879d0f1e1e643cd922726061dc43258670a12f1e543e950198ac20eb41c05001867a4be41934e8d8ac20e02177c1490eda1dac34b86b700d60bbc06c4d1d8242049415580bc99e70a940924cf184b608e2670c1e3011131a63df8716980b02547e84b9585a20a0a3d3c1bb21b91e8e25f841a8f2308cc759478985420a0a3bad23d060219923a0c30d00011cfe25f86428e7b0aa40ef83048e730e3c31e46f1879a47742c746e9880248f2372c4231ea11b7e1c8838b1cb11b5625180e68d3f07ac2cf4699812a4062348c7a70dd118fe22e83288bcb0fec19a45e3a45219c22f0c1f100b515be04e80911e8d14a698087408a0f105c23785028a0b18f416c867c8863190c31d82a70cc90e3e156866486fb097430f437b86fa00ea1a9c35506690cb634886da862f0c7c190841709324b7a11fc94d047708fc17d823a805f0d4c1c7851f23ae1cf4017838b06f612b428f85050e4a0c5a017c02f06a642341c7851f0a0a1cb4196802f212e3efc233808b06523d0c19d8439063d0df615781aa86a700bc294432d805e0e3c28f832d07164b3c28292e907821c948e787a306260cec19a8333240a113c7df82330bc50c5e20c841d062d0cb6017832d071d0d4621b831e865b14a428f91d725d2476c39e8781239e42346788cf3065a141c95d8e4f06a231a418f83b10862140a1a8ccf319e20d3c1a68502865b147c196833506a20d4c7df90b10ade367a196c3c106f20df4256926f065a106a2ddc4e10da915be11992f28a534c3c853438f805e41a207dc4bf083100be9878625033600bc1c7851f0a2e18940cd838b0a521b7c36d87250e7e476c3c08313062e0de41bd818d031615c41f284dd098e07442c7878f0ebe03ec25b452983360e2c0ad81570a521bd437787250e7e1e24189831706f615cc2b8848b014a131c2dc8777085a1a643cc4529833606340ad81f921a10e3e1c591d70a0a4bec39e87810e4a479c1bd85730ae20c4c18b815b02ae131c14c85b90f210d9e119822b1d650cbe1158d76863306ec6a7418f9fa2022c7a7402f865e00bc8f392fb02ab147c971402fa61e0cbc0aa818f0336174c1b3851f23ae141434f91db0e7a1e04396818d031606cc15d81bb036a00bc18c91d91cfe3bd48c186f107820cac1be844f26390c660cd92e5071e0e1c1bd85710dca12b42c4850708320c64218843708ab153c2a582670c3d0e3e38f8321087210dc6b4925f1c110d9e987832f02aa063c86e819b25c61ce48eb873d083212b43bc83870641063e8c2819b031e475c8ed818d03160aec0d992fb23ce1e0439e869f21ee4b940dd81b51bf23c0401783671d1a49bc93886f0831f147428f90e682ab0cbc0cd85650ba6063c18687750a3e475c28292e925f6476c39e87810f46479c0c6818b0ade4b9413682bb0a524bbc31f84ad097e1de41be8ce1070e0e3c2dd8439086e104c80083c302aa143c8e641558ba6055423384552526144c2f0863d0cca0be417f82b1047223fc2ef88dc8bc319f417c82fd05be06ac43841558ba6055431e866505f20c0417f82b103062e4c11c815d180916ee396851f0636105c19d844f09320ca468e8ded06c2140a0aac51f0ba6199c318867d0bc2179417c82fb05fa057411581ab030605545ca85b522e900be0cd8391005e00b42dd815706f215c40a2829f07d205bc0b591fc8c7f066c28f91d723b6063413692fb23ce4ba43d185050e5a1e048d183870ae615c4322863f083210e421b90010836199c28f844f0bc21794194822b0a5e45b28d1c72d0a3e106421c84372002106c227832906760c72800cf8324be468a3bac18f065e) (q (ReplayFast.packedGroup 6 0x155489546c98d921d62a2dc3d30609478e28d91e2a8b313049e4545785fa06aaa2ac55d2271514e2608382a8a316a4017512b8aae44aaa27c5f905b219eaa26c35908e60cdaa25c4c50c8551260f881ef0039511e168813ca4ab01b493f84fc8e770f1439d9254a88b1d1c3b6474586961cc43a25443a7ba4a6406b54338d2a4f72982c75308590c5628c8314a3c74c140b786e38dc6479ca1951d982de478c8ec5173841645ca9f8c1ed27e1340e00c8d03003d50de2129436a88310942118f9c8e6b1cd43e3543fa4ce1f22a1ec2051c5550ee3bb879b82f21bb43cd5439840e08147b0543788463d82a1ac4c1070950ce1028158a863148487f542f840a35928c5d18b0aae447a982c229260950b60378018a85701bc01c542985221ee29d8c16f2761509e19e8d9c8db741fc0b890608ae31b6c2b85283884a08149415351867e4d42370c6e10f0d478616d813c862b109419e831523c20ca622f8328a84b125c2235423823202e2a10caf9060a0f3c1c0541f83d607c401e52b580724ad401f541d855206aaa0dc219055602e277fc2611dbf127437347838f063bfc2ad8edea833025475e5417892e11323c0c2a1043115ce04e8f0082b7056c2b986db8f021b6a940c33f250150561d9807d007947b613a91eca7b70da400e4ea5800a28d261ec101281d2d6e166828895f30e9c1824af3a7b63a9255fc357003503ce5798af9157e03cc5ad4af981f22be2579caf3187a03c45a854138cfa18f2a08c2fb027d503e1528122a81b18d41538660a69f04fc9a7540b9dfa15747724c3b8cf617da5a7d39f06092a6627f844c952330ec5a780c5152129a65348b5901862a62755ceb31d6209d47554a69819e031c534540980760abc01e540785b604faa02ceed2807081c7874eef83c6021a751cea31d520814777540187ee0cd20e2c1e303894ffe16e867aa7fb1a6c3da41a7834e06941444ea3840e082c7515397893a007a28bc16f0a2d1a46250861a8a2f147c11981630d22145a9a1c47d082d12ee25d9343272e0e12774c4a1082d0d761ae83368f0715642ae8ee88dbb1e0c36e51ed833647b493153ef8c1a17d2773c2071dcd3c0e04e8eb29d4b3a942148f02a40f02dc90380bea7b7108c2128ea8a5bb051c96e522d8cfe48b29eac48f27b54eee0a393d4a553052495452658292499292cc14724b14ede0a493baa677127499d524f8286493a8f5c4d723d5494e0a39252a477137c91d523989be48e238dc2b90e351c1e1228706a6fb051c9db533782924df22dfc28d266d14a628d85288b4b16942df402f8aaa00ba911c4932445484e14f92128f9b051c3e653eb87ee4fba99cc1dd27d54cc626b9330a66b093499c51e5853a4cd28ecc51b23c9145e28b91d88c7f147431f47af8d021eba9eec49527b94f361fa93cca78b148c9e253c38a464f0a9c6c4d92719061e221831e830b061c1818184a6f712549bd53fb84b6039a9a1c56326854fe629083288a1b147c28652f1861a4bc23b9c4d90ee54f7e16993dea7ef0b5c09e53ab855e4eaa9d4c4a1275106c629281b0a7eb0b7c33c53f385be04fa991c26926450df624d837ca6571024995532984d24ca29b3c2d326cd4fc61fe8084a7df0fe418e53ed85fa0c0c11b439f899e0e7a9f5c3f500d24acc9e653e9892214bc30153e783be06fa9f2c1d10b1d1c6e14682430e354f8e16a81bea7c30c0c18082168e0f0b2424480c70bbe057406b82350e0e1aca9efc6370cf54f7612a8602a7b702a49ecc0d9085e1d4435a53d78d6e035a9eac49504aa1c629e9c4d90ca94aa60ee83f525514f46265864c95f303bc57c53cf88ea106a9e6c1dd0b194f2e9558114a4cb07741fa9264a79315841d683828d8b1b1403653c7899618ac25c53bb84a24eea9e2c6070a954f0e303854ca78309343dc525984aa125492c523589da48d23d5c7ab0c094efe2f4867ca77b1e549c253bb800a07649c880d8a773008c03653b78d06095424a929d0c054ed634b871aa5bb030c12392dd02694ece9bc8304a76314840b1508f99f63d14212908e99f7108c2138f38995706640ab4ca199f632ac0b78ca099f705b40ba8cfaa75f03fc09253ad803e021a9d5c03725a94ea613185c50c454e9e0f48088887b10f418252638aae498a9d2c33707f20ce29d1c2a9042d4e8615881df03514e7e1c183f707091df62af86570c811b661a18175252a14ec3be86d8a73b0fec2d0539b835a239a218c56308614e661a7831ea72f0fdc20d9345083108c615e827d046204ca0a8c1c100ad052e0a8814b07aa01628f1c6f702ad1de63bc855d23c54e560898131251e1afa9c9c0d527231adc950538f89da0b2c099538d853e19429c5c1150d8a01a29c4c6950d554da61fe9368a5b30cfc96c41b186ba0cd20d6c1ad060206c2351c38d0d454e1e00f80190932101c182538583ba0fd42c7538387f60f5a9c0c255092a035c3abc75700d54dfe02282c702694df61f784cf0ed54dee12a8600a6f3127c24b8336a6ef0b642f9867c8d130ab4344537587aa0e029b9d1550bca16829b8d1550b42102400e515f9dda457c1e29156a6df0b7c09c536d87fa02229b5c5b51fed4da60f1805301094d9e31b8678a6cb0b7433e536383ca48f29b0c25b046d4d7e2b083810b020e942d05155880a16828a3d155067e451a9aec3f707b5) (ReplayFast.packedGroup 6 0x4d840a3814900f601bc397407b824e0b5c0a087e100f621cc144811d027121ce29e81270fc201ec67f803105ae051c4098873000206fc40f4873a48a21be40c81891039207e40d8189103d204e414882b00011f860a381490e5f1f6c3ec8000824f204c29e872f024e1f8408c8b630162037444484032495140e0f381a889f30b3411b433388060ee2093c503255a049c281814325aa0abc43942eb83d206a2093c50304b60bac09380e685d71f8400980110a061c5412d872f0a7a050c27c82a505d62d4c5ac8b5103122d149b48b570666281227cc50325a90bae0a182eb1136227400042eb854a050c1758b3302a6330c0478ce485d70a9417c887b01da13e417582e7031221bc32987bd0e1609ec5048153198633bc67c82090abe33d411c85cb0bd618f2504c143166a2cbc59e936906662ce4502c325196e0664675486f828609dc672815310da21bc00047358e6a19424efc2cd0479140e3f0872f04b62814533811d0282004c03d80330a060a2416a81430a7a2d1c4ef825b14121b545354a09883a0c4418d8d14940b1c5412d8149028600dc0188a051412039c25384a314060c6c20b8a070622334c688846108be34646878527066d2d8e0a188730fc22d2e15781e9006206a2397c72f169601bc3f04b4b9026096c0928b4985f208da444c14300260c6c5a48885111e0c4444388890001223e447888d0001221644188850001204e0a18147102620440004b4796c606245a34b49996a06646744a6b96ce06245a549df969206245b2487b8336067c6584877855e06a2397c9df0e5e1f840088877015e050c4398a6b10de333c43d4a6b8286277c39787e110ee21cc00880af04b614f4000887910da4fb40a9850319be339413a888090ef1cbc3f089df0a7a048403d887704b6140c0a18a670312220643f88810001299e0a1887390e221cc00048778fc20484397807b14ce096c0a0814305120b5443b4a678fc2048403d814305f206fc43bc87710ea0002532c3870079277e53287e18292050c3f087df00011cbe0a381490286277c3978a65855e00c4092472f8292050c0a389df0a7a29943978a6b0312299c16a81c49a370a941414d058062341268bc033024933fe16b80fd027133569368604999f054c667809319bd332e16b9360998f0b5c11b4cc5998a344466384291a4133166658cc5084e345a665c423084a332a668cd1b19aa117c68f479d8556085a382c2af0512079c382472f854a482a382c1e9003114f667f809519a1146e12d8ede864f096c37340a582de146c19e90010e5a47c4193927507da1ca439791e70ede47d40ac853d02c6058414a82490b6e07dc052820d0e0a1e543ce51f1a00215ac39650a3858e04ca5adc25716b54276262877ca07710ec20b9375299e11f2007d2f302e247c40074a918a4a144a534ca69152140e61af854e8def05b40ac86f7259d02ce05980e6896712cc821903b095e40e2259d0a3096a12cc84e53b3a45e3f0a878d3b307b9396e87890d70732396a87cc0a92445437e2bd869e8dcb1b9486c90df084e3d22372d0f90dca3d2a87cc429084a43e2a73c47f08f6126419a54e58b6a4752a6fc28d29bd538e20485a0a9c317647e154df849646d2a6ec0af0245536e2e885c9094a098c31054d9892e2d3aa6bd21f0a9d53561fe8334a9a717241568216a9a3267c9cd85691335533e95785cea99b10142bf54cb8aa253262a581ef0301531e16b8238a98b4e7c92e54c38b9617242fc82ab04ae02d410b54c1843a0a141688106a803126c2f48305280211daa5fc25903014316285825f04c6154236ec92312560c9449844558a1611522dec6dd0b793f1686280951f890eae1d5831ca1ef06ec87b54bd922a235c2b48918a8bb108ca2e51138376444aa5dd2d1026549be19f926ea8f7148ca3d52dd85864b72939c4eb24e548b6272922ca003146480053d589a64f52932c68524c94aa634292a8a49f19fc9275455a8aa46aa25dc5630975484e3409212a5e7146c97951af8aae46baa2ac55528a95136292944ca8631464a1854b987ce4f921aec52506b9192e340864a87ab0c2c1ea54b782320412a5ac261043152ce2ab815aa96309dc87741af83ce0ac40d754af85460a0aa56c6570c750f560a5850b0001052e1ea814aa957095ca3752218cae4882a54c6570b01529e0c891d8a8a7158ca2954358ac650d2a52d27d01b1528e19e816f2571528624b85f8a93f1004a4d549d8aa2526e0f7859ea933181c2e445618ac2167aa4bc6570afd52560b7927aa9270bf433e5491880e0dcaa47c2df0cf9523600f801b03da060aa36c65728da1df28e3c6570ba115668d58559238d46be2ad855d235d522e24a87cca91309943734779871a06643bc548784ee47daa42c75b08d9520e1c68e36a90316ac2d790faa8ff07a4a0e45718ae2055aa33c22d28cd51f6223937482970cd40a58338a89f513c2fa547b8c0e4f142a881ef2621499e93387d6883f108420f86d69b4b09dc6d254798a921a2aa3bd201026a51d634d87d6a6eb181c2e7414b82964d5c9ba54738c0e17d2a38c4470b9d51be16c8236a8db18eca35c2d30cf951a6131933ca843158ca1054679f6208a4823509984124262a32c67b0bf5518e1198f74a8c300e41df52798c0649e41a4545f87660c12a2ec4291eb5003e1a1800ea257)))) (q (q (ReplayFast.packedGroup 6 0x16dc49d54d384360984a6954ef8a160ffc200854aa9db3c5c04b8f3ca9d7037405c54c9830a142c2538265299153a67998f391ab23cfc1a18171116953864dd89b3106a252c06394e0a9b30dbca6294d91b2a365c19e94d4a9b353140b89063068653564c485311309531646588cf0a5e22d2a3fc01b107e20b440a85351b3a00243ec545f803650740d580b705fe0ac40c088091316172c49d88d100123452a2ec9ad064a2622a2dc2a7050942061049080a11f3d040cf8e1ea10f423c84390a908523cf288dc1ad0546446a955d2ab02255156169867aa883082c71244b58aca06841c8939a84f312d413c543791da02b4426427984f2259a88dc03b03d206aa7acd45d2236109c7ac5421805639b2890d43722413cc6798820520a95006190803f1cfa3a642148e26a733123c12a85b323a94e1e0f39357854606a29a9c265007e00ec0f3934580220602982c57b035945be9828205041645ba982cf97040e3db266ac0ab01b11d9e12787670b6a33528b9c2b10af23e760f581aa9ef73deca208f8a9edf3dbc10291729edf3dbc1038f9c9eef3ddc1038fa4a5e7070448052cf840e3dc2966c1df03814b261038920a56302746de52af91a215a4465528185be04f293ac2df0cf54576955938ca2930a84a6050b9a2920e348ae4e67864a0d12723ce470336399c1c58e6a9c8f391c1c58e4aa0f339d413a8e6c9cab25744d086290f1239540d0819f20f11e2674e8789217149b62b687aea4bb05bc3d5524d85ee463e36381129ce325bc2b6895c9cab39540cd8e70a23b463c88e827722913a7674e8e7504ee39b2925c045109d48ae4b7896d0b662582826c85d0622216271fce3f034206648264e3f9c82066c71f520b91da00ac4c951f9932602a441851f5804a009c47351f399de06a28f8c01d0dcd47662998dfca3a321243ee88650a160cec0048533003a153c6d8832702ba214a8d6c50f235a06b28d7c4db081e120c982876aa35b15fc0f581a8a27705b4458512b80a20f6a894c4dd02830f8c0a050f1807651fc01f509fa1160664894838d2239422e845838d213d1e260cc913a8db30b443c4452d9e523d441148f728297142c9bc88ed0a5a126c24c849d08e623ec19a88e3103208ec0a588dd21e2339400d81ed03060bec12f813f25c2236c2e788710b6e02ac0618f288a5b142c9bc939911e20cdc252835b094e23ec0c28819114244b48d685f911ba44ac2ec80c70a6214b48028d890db23f0a8d6c50b066e129412b8caaa2c3508c10b4cab847608dc16c8caaa25b0614450881911f623b446d85cf017a16dc0558d151e8a05d47cb512b894e206425288fb11e2142c2fc88dd0bb2031c810414b87a60c142859379273223b4287814b1986126c24e847311c623ec40c823b11ba43c4672801b25de07b402883b90b4221c447388f901860c442978ffea1e3061445085350016425e6d88e030456374a800c2530a62180a76fc3db27924c42700c1dd00d5368613080e2862f10e418b4d21820e0a941424d1fa35a081c84f4d198566048a68acd151b2636841048d589a2b34546ec820b1abd345610382051ad534467008d9d040e374a687c3f706be0c722acc31d07ee334a2aac3b119a5154e8d785530ab2155489647e18fc2204c3cb896c8fc3343c3f081890f2e23ea687c81d0f2e245a684ccfd070600cc05c4abf8a160d5ca6a8abe8ac7158c0a54cff8a4247cc967497592e625d42894b45968a500259acb45166933f65a294d899f32d14a624b4f968a2d3a67acb4526892d6e5a28b5a99e72d148784705968a1c12677cb4528bd33ae5a2945a99d32d14a1044bb968a12ea57ccb4515f1069e5a281a6887b2d1421e4ce5968a4e1a66fcb4526ad335e5a293528e7b2d1439e4317968a0c5a669cb452591141e5a28506999f2d149584ccb968a4b32661cb45249932de5a2925c8e432d143904305968a0c12144cb45051132d61d1831c996300d49d34475968a149c2238475274a0c12655c5270be93166314921a96cf44aca2a432d83320cb46554b658376235a573c0a7153d29be968812c8dd7458429086ea941f2e6c507800714dd29765d08bd700962cfa0b2c16523f11a9656f8a5d01562b9a0b0c3a90639013602686a502c12d8e21192808c7318e42894aeb8332081446d4ae995d22baa5accb5918b203145ae4b59818e030c5b6418b8aba062a0b2d1d102c92d5e0c0854e96a706ec8ec4b51801627ba5a3c10705052d1666b80951a112cd621f8304966709940a74b2f89424aba535ca0901cd299e310933d1dd1282624e84a3082d02ce25180b2940b07b4044489d84ee40da444c2fb05f2085a43dc4e90cfe0774915487384c202bc073486f8c6619e2423c63327e9203e12181f504191f2e27286290cde1f2c3284761863a111a358c0b1029d12e624880090a6a1ac4035414186ee13243b48761097101ee0a0807a86930c941a4453d8ba608ea27dc32507990b9e27d82f305ce13dc2c790970ce101ee03d853c8e5f06ec67e453d828a050c422884700010506665807b028a051c406880f0001049e12b823680f701ec663812680f71cbc0a0807b024e14f418182591a0621bc07e8cf290df00640278147103f204c3f0c81f10de0002397c12705ae01ec1578237060606a20bcc1790ddb1bb43da41419996049a03dc12705ae) (ReplayFast.packedGroup 6 0x248c13388b52a52185430b82ff06060bec14182850e6a170432b897b035654ea39ac62501da248c2d885d11316111c14c840d097e260c2658735096d42767a495290c16185430b826704c60974134824105fe0c0c17d830504f302f421d80b7013e142c19a85b107c211dc8b581ab0352406408c8283027a131484e953516b209e46be8d8b917a22d419288c49afb001400587f084f3362c6be8d7504f235ba8b5c50b066a45ac9a189230dba47629a1c50b066a4a4c4a088e312fe1fc40a980c7000a35c2949c4930016036435a870123b254fc0a98295042147660058d971b5605bc929516b8a160cd49494f49aa52182c30a86170a1e142c133826304ba09a417f830305f63d2405e80b70876110c2e09491066a45ac1828409080611dc2bf81ab23b24a4e45488b52a8654e4a9951d98a160cd4287857f0356553c9a19293128a250446e89512a5615ac8ec53438a160cd449188db124e1b7449b800b0ad637aa949c50b066a143ca8a864105064a4c07e9342aa2b143c1c0850b066a131494980ff26870204a9a8b59008654e4471898b11060a540e9868125b945ae05b8825104220542858335105a47048b581f50112204c08c82829e9354a430586150c2e099c12e82691e9254941a89343105a209440a95150b8245ac18251c1a0fe451caa5516b9082143c2048403107a20c42bf85670a6647048b5822b21f95456a92882d106a0c142048403107a20c4299831121b637840b69088a687142c30b86151e92549419a860b05fe0c0ca8a81ab035200d4aae85c12685043e14b810eaabf123c249897aa85322a44918851125a002ca14555d8a1e5562aadc0a724255566a71857eaa2b3d2430b86152a5254941a8850b066a182c133826304ba0bfc17d954f2a2a0a0c23e87a2aa2b0bec17f825d04c6099c30a860b2a52185c7a495250a160cd41a8954f0a1e545425f80fb0b821902aa7c2852a9e247445489211246002c6d2954b1b7605bcaabc22b1c0536ee7e282771b75553eaa788ad116a22c40fa9555a28e37346e7833d1ba5451e8a3955386820d0c8a1507f9b2641ec1a0907eaa9f553c470893f12b2054c0058d932aa3368c1158d8eaa9f553ca95800b03ea238c0a986daaa9f36940a988dd03ea552e6d3816f1ba536966c88da51b25545630b95292a4a099c131825d05fe048ca8a885710a221244298855109a002c0fa81531b2554560a386170c2a54a47a4952504ce098c12e82412a2a552c05380a9123a22a449589211246236c49681d30572124c1f285c112761a0426c86d6aa970d44a74954b11522484491800b1aae357413a8d5eaa97552caa49245009e55440a988ad1162553c436555191ba2384438954f83ea030caa6c0ef1f51552eaa5815311ba2384471815d03ea002c6d3554b915a228445881f503123d5aaa4c8a502a6235a7a4c6171e92551e2018304aa5f08a41158f2aaa5722b400589409e9354a430586150c2e16c4285826704c60974134824105fe54ac18e83350ec211dca978825104220b44188835107220cc18883251e923fec1149142aa5f142c19a831d2a5e5504aa2d53d12455506a999543001636ac6e78d631b2e478c6f4552f8a160cd418e86dd2a7a54bca9692d5006254e4a9f95412a8722b406388c4aa83002c0a98d9b29d2365418a8d9caa7f23ac19288f0aa7b250445a897f12f6031ca8e80ab1aaa53a2a9dc8e30156054ca745539aa760c9445e953911d554ee46288f12a73002c0a98d7096b311fca9a953316b154d6a9a894d01862242a9bc50b066a0c74412882d106220d441c883310220c4419280cf1ff554d606280c710f954ce7fd9009068635ea5acc47f16b222d44bf951d1f6e05b46bd4d5582da3552a98c1f51e3954bea988325117a2644a9789a2aa6323144d989972a5f002c18893d4aa5b215c430832510b53e0605580a710b93d9e7c0809d1ecd54ae30b9524aa53185c13382690032549e00f9525880e0c12a91c02303524b5440c802b10195486181951f85f60702a8ecfc91faa11747e650c7902a057440e4f49a0c63d2410290c6a8532084a148920aa37030c7e8551991ba00c4429551782a653b2a8ac29105360a5c5fc551384e613b413a827728eb04c4a3a866eaa231a140ed91b4aa1f139c27689c8aa1b120425184a91296254ca85c5b7049e1802a84c0af042d541e04e91bc9a43117c8de421d843a0b3c6905505a8ea4802371c435082d058e37181629b43372c83b91171ec608147e2823b1fce08a4069891d1b422092444d3e111120702a81c4972a0303ec09e54fd929a0c944a054a784523f9aa4ac1e1037d14de24f8536a4670ed419044399ff253ec91994fd08720c1293dc08f1e5510e67ea8fc30676101c1ff847d082e1074a5384391b120d841b49005292a408221cc40707fe529c20e8fd51ff23f0c19d800302da49ec802843906be10dc79581850436081445454a79fce3f0c0c88199007a38ea919cfe729fa3f547e1850b060a0fe497e8407080a0ffc1ab8355200a3624810818502da1f8c46588b9071a0e2c71d9233294e00f2a7fc09d1ff153f67fc849f0932105ca7dc09d203953e60018007000a248c4548549030953de1f784d500d2194c3df86a8a46706ec99c4d13881e344c91954f58af600d40d654f3815a02ac4065437a86e236aa78c9d7137a)) (q (ReplayFast.packedGroup 6 0x13cc84b84f59ae205bc6b944f386e613bc7d984f182ea3f3a277c16d0db511de48e8821060a0ff41fc83fb1afa248c49b8533212d0f1e6d18d8f1b2e08ac4a04279829a0fdc1fe83e104d2168c41842119afa036435a86b90e021e54108827912821ddc4a842799afa425ca13816f0fe2241c65182c1276d05ce33e88d4829b182c133826305f605340b988bd09d2138c26e88d5118a232433c8631240a17420b9c617029a0c1427b84f509de182c2d8850b04c6097412082fb02e6247449584e909c6137449e8931126a19e49b386310c4a24842e8893b05720a4c209865108ee1f2419a9303080e07643f5417385f60904134825d04c6099c2d886150c1654a40a681730c2e0c1417f8f49078e13a413c43c7a2d6251c0fa873512be02dc141810101fa269c270888a84f31854a94825d04ce182c0a68617060a0bec120826904c616c40b98f4922d613cc278850f05fe0c0c26e8279080e0ffc79f86df0702076404f929f01b2008c35c81a90d2e01ac02183c700924914aa48d9884f3053426e84e304ba099c30a860b0c2e0c1417d824104d2098c2d8952902e63d2428582ff06060cd483390cf0e6a02f42218278a19f253c4ab894d0cf211dc318907f88261742833c50b066a1854a94825d04ce182c0a68617060a0bec120826904c616c40b98f4922d61024201831d20ce1cd44a089511b2e14cca1750678c2e053418284030812142c19a82fb048209a412e826304ce16c430a860b2a5205cc279850f05fe0c0c04f80bd0b8210ec2bf847703564a4c4bf4f49801600141b9872709d2137479f84072a56263c4c181f526ce256279fc7ed1016200c0fa93670fdd1c9e4bb84070ff11b6e0b8822b21650dce36d816d02ea433a0b9c4f709ea13bc4128821102a20cc27484dd108620ec33c93670c621894409884103ea0ae4146916b0ca21b6c3e4817326050536a94860b0c2a185c133826304ba09a417f83031e9205344128821102a1f6441983e90b4620c43938819035606a401b83b5076602dc1b987351d370024416472784d205347a488330fb20fa42d1883104ce2054131882104ba2094a94860b0c2a185c28581530e4e17449088335105a0024aa8907e8e4f099c134814d102a098c4108f4910661f641f485a31062097441295290c16185430b85c1017a1c9c39ad09d22d51c9e0048ccb1059195679981711e7d168e13487d904ce2054131882104ba2094a9486150b62090417f830305f60e1c2d185c1017a20d4a918655103200f40a992d529e6387a32ac1ab22e6159432b883d050a204c0fa82b9051a45ac95481750db5168e3ec81d90292090417f830310821a0414c84d5074220640d581a90aca008c32a87c50f921a5c98180690582010c922881c87430e1c287819102a600a42b6803d0b0a39320a6cf492a52182c30a86170b62099c131825d04d20bfc1818735029a22b445488bd0fc60fa42d181a911420a5466588b900521c9c2e088d1074215b472f8e7504563a6a393c8a9017a230496a848f0156133c4248cad247d168e133814d117a3d243f183e90e6a185c2d18ccb1171168e01182670fc6098c454825d115a051ca9486150c2e16c412082ff06060bec1c3803d03560e842e0865722e6230414288cb091e133c458868503ba168a1d0c565070e143c2bf83a111a1053690987351e9254a430a86170b62143c131825d04820bfc18182fb000a1fb43f587f9029a008c66587f5007a0f8c0d585650e4e1704404857f07430a6426a84050caa0dcc3e2830f0e8e0e82393c7eb028e17443fe865722e6123c2678285100a1fbc34281db0b470ae4393414d8fd606a43f381530db607d43f78283050a50d42d187f507fe05348e383ba8b471f9c1c392210b4620142b590af02e2419a909c7351e9254a430586150c2e142c13182690dbe02f421d844306e60dbca7393a49cab251c49581f512bd37464738e55133d259e4a7893503ea259a6d9c16f1b3136be1bb93c68dbf54a430586150c2e099c131825d04820bfc18186df0b8236bc45688a9118242740558d5e9b5f45ac6d7909d1ba2252c0558d6502de35626d7d16b123a1fac4959343125a0fa40ec8db91ab6123c11680a901ae214435c92d50d2e4ee236fc5b10a1e17446d78437060a0ffc20283810afe06ac01e92d5292245ac9099343124e36b436f8db2a42742744a287ed12aa214c4a891f5014e159c90954918a1e15fc45488d11172232c45088490ace427caad4daf9b5e22b4454909d0142357a84ecdd1045635b46d14dd19b1e08146ad4daf888e45ac6e894911b7236ac6c78d5b1b5e11dc102845d1261374628592fd06091cd67a495290c161854133826304ba1cd418f844306a237444a088b51afa427484b949102de364a6e8cdd1001654e600387e29ba34274a488d5f01223742a48d343292235b410288ad02de3592a48cd590122366a9a1c91d1152425c115816f1b4542766d3808f1ab51cd628583351e9254a4305861504ce098c12e909d0e6a52449a188ad0fc6001c6cb90972a2a08146b68d5aaa2b373419e8dce9adb08141158d6ca92324744548d7d2382365ca1395571b61509e0b78da9067a36aa9a1cd7d2382365c1028d6523b305bc6ad4d979b2e509c6ca4735aa521854133826304ba250445a89231afa1cd44ac81f522d7552c6c9473584c6) (q (ReplayFast.packedGroup 6 0x19fc1f692508ac315841bf8584aaaf051426c91cf0ee5151e0f78546aaa3122c1889230aa97150c3454d178566345aaa0c363063d54f61278604aa771704311552988261d82a93c027247d542e3068304a77b0c447be53958c260c122a3c54722a94e2e15e8132a6174ef436852c78aee167a8efc5d50cdd449e2e0861ea07b15dc374930b077d29fe71f8a7f01522ffa71fc0ad014e2a1a71ece3f1c7a40d40cf903ca12b01140e7806aa0df030c12380d6891b1234a854e7d82860fa402384eb0ec932c60ff85fd083a16dc2e68311015a3dfa1a2c26909521b9a172d3370e620d12171c2e505c64e2a5d9c40319612cc625482690c3d29c62ef866e94c7298c5988a7b019e29c2598c0c3018a2eca531cb3d14c6031c5984e6987da163227dc4e309f539262f492c69c03139c067939490df0b4c4374d8787ea380266acd8719aa449c0d08e689b0f4254724819f20dd33560cd81991d0930861268cd494d312741824a0587ee308239ac0ab0c7d1c6606280d68c7f0fcc126925e8b0f0e1c2b683110b0e0c6c73e45a98a3a16a48ef863e8dbf0ff4502460f8cfe12240a382cb018a1c62277c4ef065e183c5348d7289df209448e95350e6905366c3826704ba09a427788250c3654ac0a6461b894a05ce1fc8304829b098c12e84ef123a09a44128d8702e60534285826704820bfc181801f1a2a2cbc18283e107fa0fec2a786de89df361c0b9814d0a16099c131826909de0c141fe83f907f63cfc2a786190c3624dca9385331245549e6d895212a4705744804e9b904220f441685331a2118666be8e9b0fb113be0b9814d04ce098c12e82690c22126c25284a10c322cbc00f831f082e13cca48837309de034c91bc22d246d52462d1916aa42344140b791c3040e45b2882d105040e43426c3c2691b0e099c90891d7003d501618185a0a42350149088173268745ac04a84f4865f4d0c1978d88a85f076c0e988f8a80b361c30c8304a78f143c1c289a712ce457a9dccda70b4635ca9a1c5a30466376a949c94702ba242a863d0c7104948466c3921106094a460e0805aa42348440018173029a142c133826304ba09a4308849b094a128430c8b2f06720c7c20b84ef001654f2277c373104a20d427786e4a4270a3414c896ea423361c0b9826304d22084005892323af12941824db7a52204d26c3c17304c609a46c38db7104253e400587eb080e248a6c3c26904ce3cfc27f8173029a143c28582631b0e24ac9098335124648442048403126e153c1c0831d124e14cc6f08de91be60c4436e8377125a475c49a521184d2098c1338f3f1b0e097448e817306060bec908521384d2098c1338f3f1b0e097448e817306060bec203921183821fac495890100b605740248d3e9e7f0064203801e9b6f09a412e826702e63cfc6db81f706e5433e419800b12ed419e40e80050fd13ffe87f817520d136de134826702e60c0c17d81c104ba3cfc6db850f1ffe0cec20383ff06aa016c1c090670e4e07dc8af5067800a20cc7a4881c9fff142c2a784091afa016c419881d0fb23d260248ed89e7f2094a958005080e1fb26dbd0c702ba002c0028907080e1fa26c3c14d1b0d36664a891cd0fd9183e3078da68c3745ac307822909e9183e6db82071b1d05ce0a6826704c6097413488a90c36183c0b98ce51b0f367c6cc8dd68c1f186c1318267115209a440a814d04820bfc18186110c1e0c141fe83f907f60fdc1f080190fc622d446582791a2a124c0ee81a9013e008c94f460f8c22099c1348d872a4e361c308860f0c36098c13388a9029a0c14688850b0806101c18e8335116a365ca8a8d99840e38226c3c26704c622a40a6830305f63d226b8c7e3003222f440a88ad10da016406180471a711cd66b88d77040e361a30dc26704d2205413188a904ba053417f830305f61cd46cc86db0c36183c79f84071e913f3e14182850c6e03b4312912911913d263f188bd0382229402d8049280a3b4279fc8150db622f40a388ad0a160cd445a8493000e1f8c2048403119622e418e8685228e07d44588283050a03b43129129119218dc25f84790bf5186e1338269102a366436d873504ba22b40a6850b06060bec30d81c11e7e153c45a84092a713cfe45288bd0a1e101c1ff83550fc6016c1c0804922be3b641158f1082e7205445682fb118a550c10885df02e5366639a8304994708ac3bbcfeb08ba3fba39ac00304ce09a440a850b04c6097424d84a5094218645979543116a0cdc18f954108ef0cfc1a08ffe84233fe47e18207205d053613382690c2e0534108881508ee0c1436dc3fd07f218563f1860b800e22d223bc26704d2084440a814d0c2e0c141f083fd08ee0fe424988b488ef084413387e304c622a41348815029a54a4287824105fe0c0c1fd83f71196077413c81ab035215fc01185c1253e02ac46042799172232c3f1850f007a22842c180290ad634ca108c14d2a52182c30a86170b62098c12e826904820bec23b830507c20ff41fc83fb04f235f410886db09e91b7e6be916b0fda25044a881d9092614cc6ce8153040a237494f802303511b6e8b585a308fa25044a883230a66494c1e3c2051b3908461fe83f91afa45ac1fb831d07f6142c9d283c709ea08141019535027e01542d1894d091208422d1c22d045236e227bc0cf09e513d627a8d8089e7) (ReplayFast.packedGroup 6 0x15dc39a8e3f00464b540c383be942f07c40f281eb0602072417e8bbb0b3615dc5d38b9d14ee2e3c50b867d049a02ac14a83f3000e1cd45e792231732183c0118ad3179a4ebc59b45e38cfe178a50dcbbb14f2286c5d18bc89437286c00383f3175209345c8838700524a7c9c2809f15ae00f496a4bbf89c613945ec4bbb8916124c53c4bb9882a5014aa54ba583de168253aca7517762e8e2bb859a94eb10543488bbf1736133c53a85a08d2317043484b9b84c6170c30e4269895209a43104b8d84ce060a53ac2fd03920c0c0f581e503e207bc99e86212a962e6c5c68bc1090212a45d28a1514ea093414a814907de2e6433e8bc6973319fc16484e50dad10562d084151cd62d46304830495e72e6416282c117451d1e267848b0eda1d1c3c54a1180521cd2507c48f028e284450b8a21142a02ac26783eb062219fc91844158b3616840f781f103ca0c0c2f785ed0bce174c31286572646188c25084a5082a283c5ed8bb117c629e45df8b9f1436139406382c1207e499c3374a0f894212945068021060245745978d1518a22a5c61c8c550e0e3072506ca0d16a22912506c009000a2a7a3c2c33d1af110562cd85770b4207bc0f881eb0bde149c2f685e70ba6162420a8a0c8ce705b40b78dc68a7314e47ff8db48a7305b40b78dfe8a2b00843728f3d14e6284c0b88a0f14c606ec28a44158606195c31184a1281a129499183010bfa457420a451595e63ad220ac4150636145498580211e7a421c01e92d514e6284cab985390ce61e140cc87251c523a7c74393511cfd28362cd85770b420c0c32b862309421294240932303de07c40f281eb0bde17b42f38a0d0b36195c99185a10606188c250830122ba02f2540d30d22c9283632b85d3082e0c6c3728f3d198a00845398a1302e228345074a13a3863e5421391b6941b28345098189172529ce6f28d6908523822506ca1303122a045c680071419284e5dc8a73000e284a79ecf59224244c271fca7b1782287487c8ad899f73dac7b984231ec92e2e1888f651efe3de41038cfa959b421c8b7816f0dc92a065408a8b150a2a1c541867f09ca0b1426783eb24a119ce5c48b9717162e4c5668a6d172238fc241867324ce55b273ccf3d1f1e081c7b54673858a19ca728ce51287a39e2735c3010cc1392e7258e6aa41f00949074e4b9d12066c72545758a2615d42cd4d1387d60c440558d1297bb19fc15f930129bd2f365e684c9099e2f725e6cbcd098e2f22958c3eb198a1e2c2679444a2bb098c2e1821894ff0b2c3374115a2ba0452352ca7f0d49155666f85548f4313fc23c46e188020c122d2c20b0b4a05bc37087a09b8b12ec9588dc49b8337041878d911f8a371c0c2836f02de562e19e88b4a95b157ca564e8d887a0f447465589a8aa17daac3c119016d1b160ea86c4a67f00ec99f803ca0ff18d483f532da7c22d6a352c5cf265a1a929ecc48f27b1561617d82ff0509560e1fc840700b156061e883809ddf506c19a46ed87fa3bba0bdc535092254f4376817aaaff181c222557d867a55ee04e8dd2aaf30dc404395778806160aabac4ff07b11c361029167084a45322dfc28d03ea16fc386827aaae71b940b69086aae3074c14a82f6aadf129c25184ff063e0ee2ab6c247018e0352ab5c4d3004a0a6c91f556983aa13643625567859e335a674c67b0cfa0f741ed847319d12d6e1508b5a8d83029c14b93350d82044aab2c3f70609558e252861e95230c2454854a189425282a39c52328e54c5617c8301037d185e30b8441262955860858107054a4b52aaec3070002142c9bc831e9ddf014c777524383c2490c0c0418b8332062aa41c257047251de17c8218a8370c7418f83f716693eae04a8099013a3eaa9d0c36900354c9600f8019080e0db2985d41b01794b6e1cc81a102b54a1e1c59482a3bf041c9aa8108a3bb0c041818218990b0cfc0b69286865b09dc1964c83868605d49434699813a1a62632c43b01f530ae68e80b89827127405c4b73a74a32da588c4e523bd29c62728a70949f02a4269932502251c3e330934b056602fa362d2c3004a1b1213ec1e5185607c452781eb18260c040e482fd0d561c3c036806b212a008c012804316e62c4409c93af01fa03b46418c6505760a3c0c4827d0c4a18b433d8c84846b09140ae8234982b0fcc84a4c0787ca13ea356c14709a602a43564ae595ca03b427280ff01fa3054603840f0c5a12da572c4c709a6305407f8ae4a0bf16dca9e500180a24fca0bcc53102f240023cdc501001214cc3cd505b89da012ca3b505984ca06026dbd4b900960b1c6db46f187ce1bc21e6c3e7297247741e6504f89be0b142eb866f25b6180a08ac4d9053e0452821c2c309d604d281fc007048e124c06b5037aa5e48dc78c503585ba19e2798c57f2742160a797d30b271d225624c830490c70c34183809f0896218c82c905b084e24bc104904e90c7027c4318307061a112c44a8429125e082481b4969859a335a44ec2a70511225681f8863860e0c3404f844b10c6225482f84251e6224ba44ac20b085224ba431c307061a112c797905920b6082c213892e89670414186830b096625a444a886301de410c44e9034a70b0fcc2498007049a029c94f42f5804e029c69342f1a70a4acc6c342ef85de0bc417a87578eae0362aadc43b082d4f4e14f93d287db))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c20b9173114222a446088b5210e3cf4055819b17163dec2bb88b88df335f410746a589360c12348c0a7015224b2307c0d10c2a35c220ac041082a1a442f8860e8d2305342858b5126b519760f781828c1f142c20a85fb0aeb4fb42d04415a2e605341348691267a188430e954b14ce12042d8823b082a0f049a4841f0aea20e441088251086206440e85df052a072c9168cf71a1a0814666457584760c7c8b981470aea252c47689b3125a26fc4878295039648b22bac1470476142c19b91730aea2724478894d1262244414a82470156072c4f39037242e08322bac147047645cc2c48575018e2374481891d12ae0a540e582c9049a02ac33f84e505ee27ac35d8945034615dc37481ef2a5515d60a3823b2a3a15d446e8903123a255c14a81cb05920934055867f272515d622d80ab127a24042ef815d200a4084396900c88b754bc78e441f8476263c4bd8923128220b44bf80ab018e177c79544158476143c285859b0aee195c1c084c3082a260c4ba897b128225dc416897f06ee103c0639010882b143c2cd85770702142c19b831f082a20d441c883b106220cc1bb8311064a45fa20ac23b0a160cdc8b9865d0cae168417e81f103de0084aa740418aea01042d0434387ca19fc2748746847b02ec6cb8343067e424a0d1c48f184102ee6ca908902e2418a020c9e117722e9420a8691173609a417e81c906020c0c0f581e503e24cf4310861d004212042d88a0f0cfa010405d841f0496068c5468a83153e2a844f48aa705920a54272867f26062e8c54d83ef099e13f20d1c23d0346283211ec23d08b6183c512423d98ee308c6388707047a315a307cc210d6e116c6068c0f09ca19fc99b8ba31815116e125829502a6279220fc67d141e310c5498c45146a311c27280050cfe107c04f92d500462e8c62083ef099e495220fc00504a2036435b93371746310205dc5b10176283420f8ea51525107e12581a3150627a452f8153015a134c90741a3849600140558a4d145e289433f82c9052a054c91240bb8b6202ec4f48a350c1e289205dc0bb034609f46218a9315ea094414d80250f7109f60a98d5904fa2c1c0558a5e84fb02b457341a381762a0c5fd8c0f17e61a94571867f05920a5c9db4041882a0c0c310861d0b6212045dc8ba504d207c40108b9b03d64cf44f0869113c6002402081a3017609f4352820e84fb054c6cf420f9aca47646ac41a3974601044f0841504d22e6c3488bb906064cf45d281eb03e2008431084810c3a16c44f1800907e60bf433e8a0f03ca0c040e4831b041e09f420f806d0d5249fc37c845b052a054c0d185650b35116e5448a871516133c33f84e509f9107e1f9802300524b545448a871516027c18884cf0cfe1394918427d8496002413e802300524b54092809f01b21ae435b8697083e0c4426793d8883f306c5fb89e7182a0a345a180fd181109f6050863e841f092c00483f30606188424081e503d6072413489f5041e008c03686af083e1cd46088c2904fa320220fc24b155a2a14547827d859255c2107c24b00120c0c30e85b10c42120499e81eb060209a496a8125013e105c1078c1115520a540a994a4841f07ac00489f504960fcc0f281c9041e2ab45558a85151e139414a81530592365420f8d9a841f07ac00489f504960fcc0f280d90d6e09f422d820e93eb19fc64f8153182d116e27284db09ce116c643420f8012092c06c86b90d2e1adc1f9876b098e083c6168c87182a116e07f8b74841f002412580d90d721a5c359875f041e054c5fa8ae5182a2d02107c24b01b21ad4380820f013a366a020c9e1082a09a45cd869117720c0c99e8ba503d607c40108621090218742d889e300120fcc17e867d141e0c040e4845b13ea01045d18c49152a312c62782510cfe13944fc8023165e4b524fcc06d253e1aac34b809f0d6e1db468c8719098e2d5407f8c4c93eb2e8c18d4041801207c40f589f513de2e8c02049f5804627d42bb83be93eb2ff40128af688b700240f581f10042283c1c3831b08b601044f78029004e2b7a4f7cd291a6205bc695445b80120fcc0f58301039227bc96a809f082e116c54b8bff04a200a494f445b87e60c442678de71a5e329c6ef92310052116c60049ef83e207ac53249e385fa19f40f581f1141e079418081c913c6002c4f7860f147a28e451d867f09ca27d404f80a913f24b540118ba3063628dc1f583110e8e36540cd8dbe93eb19fc4f58ba3146d27be5148a23145628b4055867f09ca27ac5d18a2693d70fac267955093cf19fc16492a08c1f094414a815313ca28c4a52809f014e27fc68c8d910312290443780fd14ae281c3078a5293cb02ac93e8c2093c707c40f281eb03920bf44f889e713de278c4f2824b052a166c33e857713ea27ac33f84e505920fac26786d6941f05240a389e713c6054c6768c9d02e2338a4f0cbb9174a10543488b9b04d229d42d0830303e24cf430e8a0f0292051c4f04a0f8b6207c40f5830103920bf45dd8a1b142e0e1c1f58a110b36159433e8a0f14422eb45c4867f09ca00a43a34a2194ee29b2507c9e1141e13945104a77805229da536c4cf07d62e5c536867f09ca02acaa84a77899e0fac39a878b14fa1d0c33f84e50ed128465c98a7b1756284450e4a1783920c040f581f114362eec50b8b9314f62f2c5d58a1d049a) (ReplayFast.packedGroup 6 0x1fec4d588c3848a05743cd47f3930225f44bc87f3130e138c241898c8fcb281c46388cd11861f9424284e3131b134493248d3931a281c4694a1b84c619d4a6b8620942f157c32b81eb199e0a24508c63d0cea283c27f85930c41283e9ca85a0941b002436249e78abe195c31e94ad020613122f0c1e50bc10db6252836c93c71184119894c936b54d430786191aee02646b74995812e3c9a4adcb19165a2b245788b01058a416a4a1c187042d24ce04d8fa8925f023478e49259b123f0c8108c8320092396910855f0cae160420085c911ca0c14304946c91cb157c91086570b0210042e491c704c6249431e82a1042e24bc9ca88e4925f040418284a90171239620088e4924b157c91086570b0210042e483050c2618244924929a00e3ff46428d7e924b524c2d0491f89520c1247bcb5f16ba2d84479c4e307ca1a04aab48ef8542085a474c4d309a22c92472c5a105fa0a0a05dc00b017637840b78da891bf4f7424a88d9a532035245dc33f27f122de708819f1d9d05861d48161093e0c823c3ce510412081c70f476f8802437a059c26101651ca604e8fcc8d3b14cca1d400f8452003a347d35124d21e1a29dc1bb0d1e4ada291c6070a4651cc194c5f90cea08da111c1190071024e0498099012a3eba049cff50126414a0acc657077500360b883410a32117c19492b90e5208bc111869d23ce1dbc006929502b214ec0ea8bef052a4ed2459c05923c2016a457c16d02ea3d32455d0a9041241f23bacf210eea3caa451c8a31e52400c212901a9147212c79284291ff9218e0ba916e90bf3f047da82091e2d212e21384231e3d09f6267827c906f014409f482f905e300c1478c3e905f0a7414c829317f120ae4158c19052a314a415c29d05322ffa413c3f30ed1208e19280471df10f2619283e50791205e19295328fef2bec58d85df16411f6e1268297014e4864089477588ba3c92308cf91013a3dd22bcc1a3287e339a28ac2970a2915d673c809d19f5145612692a489670fcc184427d87d609f21cdc5b9015a1eba184c4e513f10bd617a830909a2134c589430985ea2c3c26c8c7e85eb133c26a84d7163d0a1e1f583ef148909f6188839a84cf09fc31e425d821204f2079c26705ea0c1425484a513ce007c4fa8b2f094203cc185830713c615e401e8515255a0a1c13e830904ba18242ba85650ee90c2600f830d060e1fdc25983090b6222ac45d9087040a2e2a12ec25d0c3a16c418488ab0fca205c425824d0fb515d625284a109522cbc01e92ad04fa0a1c28a801f09361204153830d060e142430486110cc2331431985fb059a0a2418481c9115622ec2ba88a28fef0c2445587e5115e205c42582430fb7001c9ea45758fca29dc5084309860e0c2411e8575284e37822bac00900161f6a28ac03d003a0c1c18480bd255a0a1c13e85150aea0c446cb80090fed09f605e801d124a239445b87f304fa0014417481b82921dc23ffc5c1088915e60f58579247915d628a857502a624bc18889288aeb23bc18888e88a2b230c18888ba81e703cc18244b3860e0c24aaa42f583e2538a133c1ef171903ce4f389f50936128425484a5165e03cc259826712fa20bc4ad80ab047620bc4c085751285099e259826701e627d44f38b2f094a12a4250849b061a0c1c1858ba5003e08ec17a8823247a15dc2bc86570a2a130c3ff8ca102a6206c47988e91a2623da411c2f503d6079428a87ff02a6237c40d88d911e6031c055815d1e311ffe46388b3102e22bc0558575818e54c217ac307061208f46cb82f5102d1456183830911de278446144b381e62e944f384a913ea208c252892509360c1c184801f1156002c6cb823b104622ac0058933060e0c2448f80c7284e3602133c0f313ea279c59784a50952128424d830d060e18743ba826704ba15dc00f84b3124a24cc49788231252247c4558311018e55cc6bc44b3803e0c1c1848d150966451c17a882703ea20aa259c30d060e25f456688b685eb0c1c1849147001622cc0fa88ae81e727d44f38b2f094a12a4250849b0c1218443ba85750bd603cc2bc8577255a00f4a0f94e281e715d43ba85790aee0c34183803f01e619845d286750c62007c14481092656079409e80570a2a0a1a079c30d06160be432d84c301e50a1e00f885f12fa20dc4ca892f11861ffc00582f481e704241868307061204f4259886301e645bc50682871e7a50e44da910f08be4442506c30d12ca3eac78e4965840a082c7fb4287861a0c1c1848287040a082c8b39159062a4532143c30d06123d9c7bb8e79050e117c4b2486390c63cb404a8f148aeb14242ba935a940f0c1c18489ff8a7208f24fcc67f24a1279e4f389f5855a45724f3c041165e0c124f2ccc70bf5278e2bb83b690df25ec4f088ec8e0f08dc2fd4415858e416a020c041029a19748b9850b082a1c1c182849b094212a425288211032205419b831f105a007c4f04707860a053432e91730936128425280d11152230438380ab0c1221bc11d88b12a8654c445640d181a2129400f84a1063e126c28583370e6a25ec476892d13c3054c11e473581a2129400f84a1063e126c2858337082e1cd411d85a3001655122d1c23b041e45ac27a80ab0b46247239ac0d1094a007c250831f0936105c2f58609159a1cb437284f5123a08a48b5472d863e002cab9897a8e0f)) (q (ReplayFast.packedGroup 6 0x250c4c0897d09c60f9418682ef14b525f658b897d19150bbe0a384e3061a2ca461b84d30152012417749819646324c4bec79f287e1dca4a1ca55163a32446468c8907e61a044a1495b801614cc486d57b1bed22be0b38021115e0fcc4868a61156a2adc5598aaf0d0a250e2719556921b0fcc0a4894315762ae44868ab0928700242998df7013636323abc6f30eae22bc54f8aa515422a8c54e8149128525260f4808505120b7c02f4757828e1bcc4a492810eae31cc5228c7118d631d46118b6b0d0a13644ad475789a602a43ab8a4918f231f46368c2516de1a044adc2c7018a39f23abc6850eae28bc5218a0307ce0b1c0258a47028e138c06287648eaf076c128800516d20fd43ab494993f62c2c5828b09161a2c1c4a1c3f5121b138c17648f79a6204346c648f39a7e352c0b78d3c918724344798a15178a2f045e18bbd09b2230a479c8f311ee0fcc34093d32aae1f143ca93cd17ca138c5ea48f3943a28644798a1e921b2b5456889f715ae2b6456d84e307ca052418648f797c22f9c5eb8beb09a6230e2719264915f27c44ee89ed13d223cc4f947538cae04a4a6d91c70b9209a413186210abe15fc3a9864106fe1f0e8e388e50552195c2e48263128625e401b80b9042d1d4e0d2812928d5195630c85ef292254d441245ef8c3213d20d2d1c70cae172413188e50abe15fc09486210c7a536c0d2897d238e195c2e4826311ca157c2bf812928d21884a5694db034a17bc90e41a5a95a195c2af863d238e239415485c904c613046678943034a25e2325c1010de517be1d68417098904a632b855f0afe471c47282a90b921824185812923e5179e0ee88c28663179c5ed8bb11676033c19845e78a4e19bc3e787d50f7e1b4c3b48be7176a2cfc52e8bd7019e410a293cbe917e22f645f68add09061a041f3955686632f8c59d8b9f082a2f42185c3a5060904a632b85c90c12157c2bf8129075e0c1211acac313fa0114576420f841e22bc32a412991ca077c0f481e7034a195c2e486090abe15fc18391c70552098c2b285b10c4a08d4320863d2aca179c2f485eb0772491c665851306620f8402d801d02520c2c4e1891112fe269440088c50a660124783430b80b60c2a236c8652a5a215c299919a86170d149f988111106222ca9a8816825304a40a18527020a139ca84846d09f60bb44d1881712f50bb6241830c846b23940ef81e903ce069417e86570b9218242af857f060e471c154823505da0c2c2898283077203ec1fb83ff066a11e4293c12900ae270c488897f10022314299836d808a3c1a185c2ed046a23940f381df034a195c2e486090ba6157c2bf91c70552098c2b285b10c4a179c29385ef0bda52b41b6830b0202559407683b9042e0f8404f864b191e31ec64a88e90916493a325c1430f5e2b645848b1515fa2c6c5918aef164e091424584eb0586192a176c23511ca069432b85c90c12157c2bf85650c4a0bb42f385270bda52b41b6830b02060404ab283b916fe2ddc5638b8316da2e045bd83e10d0a13a4384c48b2aad0bb647281a505fa0c1c8e382a90cae1724131855f0aca16c42898217013e0a0c1dc80ed01f60ffc38487af05da17a444880fd10c10bb607686570aca16c4a5689e702020bb2384c657138e226c5a289e6846b23940f481e70cae1724304855f0afe0c1c8e382a904c615942d88625089e0c2c10b809f046a18dc2f385eb0a262dcc182836d07c20fdc00e87090ea626f44d78809139e274c24184e3098e49923a9c0ed0f5e23dc24184d10ed21f0c3e287530f2a10b420789cb1306140446448f7911a03f442e470981da04a40a184e7020e5424236868109f61c2416181310d9a1efc9e88769136d1c264a7894b098e46ba27dc129089e54d4067882488db262c4d78955019e205a11ad1c711ca0aa432b85c904c6085c04f80fb01da07a40f381df039218242af85d30afe15942d88625295a279c08083052aca332c1f093ed04690bb644d87af108908d611a848305da23dc384846d058a29c43e787d30f7e1d343b48b71169a2de4505804909f523de241814309ce033c1868c5b176a317460f8c61147e0c9402285330de10bb624182ed08da050c273830d18ba307c20a8c6288db23dc56042ed85da1c241628a7109ca120c3e787d10f7e1d74236876916e20c945bc476989a21932384cb870f5e2b2a176c4830286139c161830d0262256c94784d31c020bb438e42358ed2139c48680cf058604c436786d30e121f545388be3046a30ca486cafb0f5e317a3b4cac50f5e2df2186c68109a21da2185c97d11c90c1e8e388e50552195c2e4830b061a0c1c486894912fb0bf4a57497989fe0ee24a4c26305120b4c26294ac921b157c262864091a707ac2d0436d86da0ffca6648cd84c64e8a463c67f117f13b44f547698ed21efc32648278292121441347fb99de487a3f9c0cf1b6d1f96581854e8a130b7439e43078cae17248e3826311ca0aa42af8a170afe14243f9830706161f9417e82d305be06a401b81048fe70c1c185855f0cae18f414087e5834e0ee2284c6570abe17248e3826311ca0aa450b857f08060ecc1ff85090c7a52b4080921f274602e400e83448a13157c2bf83ff0766100c1fb84ff061a142415482630aca2d1450d87210e7a0a242a7801d039218842f588d30fe61f944a4890d117e) (q (ReplayFast.packedGroup 6 0x17ac09385ce834b142c19b81a5072a12cc4d9888d13260a1c4df848509ce29fc1a1924f0fa6166c1fd83890e9a0f244d144b38622122c2108887132e1fd44d0814309650e568db833d23290d0e1f5831113661ff444689b9137e12140a484e714fe0c243e983950f2a4f3218dd18b230a452c8c19189211a43742d7943123d24ec20d2c97312f61fc4441897f131e133c0a483ef09ce120c4fc405d8a160cdc20b8021034a17ec2fc86750c120c141f0805d063625cc4bd87f11282220c4bf8985099e052406784e709061a147f19023203e3f447df87650ad62d4a02ec14d0cba0fec00e834500b90c6e1f0814d064200842058415063606b401d82af0512079c00e8de51bda55f46fc431b829a0c8401e831b0686006c00e88730306174418086310c66042c0924415800606141a286190db6205218dc3210636027c994801b068706146cb853904f10c6e0a68343068a0c6c00e81c903050d0e00d80b91ad10c6e01e814d0c4a4ca41a280bf003a170c10a818305ea078402b83df28a60a0c18d87e70ffa20243fa87dd0056161a18dc26306362134570884f10ca21a4422856900520114a7b431b8d8a47d4470887101de390a131c99f11ce55a442c41a58b6206940c2800300360994134865d0306173ca6981c903ce027c05782630636264c47387f510b20fcc26986c486370fac18d88ed0ffa217426b86c486370fac18884cf091610bc3ac875524fe1ccc1a5831b00da47d4014884c863720142978806860f1a1434189d084c725cc471897b0fe2220c42b897f130a134c27384830ad649920d2c50b066e00740d282690b9e534c130809f015e1b9c8788481035a098c183831b1282220c27b897e86370c84179904d09ae0fac18888ed141a1ff2183c887132e13dc4a242f3847a0bcc0ba816d21b50bce1738de084c722d445c88c110da1f8c46288cf109222841f584e70d0655aa0d2c01d0642195445a88b911821f8c53188150622001c6bc405d803a54dc30795350bdd008632b85c911ca00840f5805d07f6283a02ec021238e23940f586570b92098c154828905e62d6c16881a500ba102450741a591ca195c2e4802103d6150c8aa405d8cae157c8e388e505521724131802103d60a240d2831b060e0bcc16994ad142e15ec2b282ef03060cc418585ed00b90c2e289830b03510c6e8e388e50552195c2e48263004207ac144830705e60b4ca56857b0aca14fc2a2863903520cc4185c8b9117a230445a88d500460d0a179c55f0cae2842177c5a109fe188211ac2dd059e18f20d2c1670cae17248e3826311ca0aa40108a170af6069428591ad066a007401d95090c3208d424d847d11ca00842bd831b0cae526427a8dff05ce22144a080c310590b9ea138d96846b059c00e89b52a6d06964728021238e0aa432b85c904c607ac1448a17060e157c289853f0b4213fc31086750bda52b402ec2a9082e06a480c84c48043195c8e3855f0b920084a4c857f0c26017431e867d05fa239415491f280bb471c32b85c911ca017404f88cc82530b44081813880bb017432b85c90abe0084309949905ce0bca02ec6570b92471c13188e50abe15fc0108613060e52640d2954705de14ac2b285b10c4a04a437983e1074a51b431b864b00ba08d43fb87690f8a1e549238ccf039216445958aff0bbe2c8a11ac6570abe15fc2e480210c260c1ca4c95470de60e94a3681290aca16c411a405d8cae157c2bf85c90042184c18394992aca551c173830b28da2a442b285b100ba08d63d780ed248d01768d2805d23663c441e2823485db3c646aa8f168253195c2e480210c260c142b286570abe15fc2e480210c260c1ca4c9565238e2394176812905ce144c2a0826305de06942f38a910a560f841d2946d061618dc02e8505192630dc6308b85192e033c2ef84148a0b076c28485910f321c4c282804905e23b640b68ed08bcf31bc62e8c2f14a2179c645452780923a9a284ca4b14b228fc519832502ba43aa282cc31186a309c241800906910b9e32b855f0afe17240108613238e239417682e6861b057476c42ed8c26195c2af87fb0afd04a632b85c90042184ca4c855f02520bb4179ca9108f90bb632b855f0afe0b9e2858ccb0a9d04a6010852b060e195c2e4855f0aca16c431281290a82144c45e88c511a2230446583e709c60bb43b482f30f8a1e542c841298252195c8e3855f0b92098c010949905de153c285852b0afe23942b285b10c4a0c2c37983e108060b9c28483310a0a2f4c59e8bc117b62f9c275830c8a0b141427184e71671141628282ed17ae2fac5e28ba114ba0f3619283cc8a0b2ec459d8b9f17a21fcc5ef43318286052450042e78de60f8428280210a9e142c1858657238e157c2e4826329320bbc295857f11ca15942d886250c7a06943258af305ce2efc19886870d02149c2ef8acf175e1c245d845278a4e2f8a173cbd317d22f045ed8be717ca0b9c274830d89160c32379c0210cae4e542e4468797e2177c5da45058042195c2af949928d90c2e01083070d0e105c4f342ef93be14120d2c2cf0e7904a601086570b92184c2af830b0afd008632b855f0afe471c47282a90b92098c2b285b10c4a04a4310826928d2536c27f8481034a14243a987c3075a4d64a1a86f31292008490f88c280431bcc0b380210eae22bc0a3800b12b6) (ReplayFast.packedGroup 6 0x64c3978197042246d417b893d251e1aec21781bb02691cbe7f38fc30336064c66e86250b621cbc4ed829d18d2193a39bcfe71faa0a8ca5782fb05fa0b3c0d4891b02ba06ec46a8ebf038e0602397cfc31fce0a9c32b8283204a0bf40cd92c08e273ec43d194fa8a833f9c287863d12e207d413a8541127918e631280c9013214222e1c2cf262a0a0a217c2a101660a0c17d82cf042e244440e809f0f190e4e02e86251122227c11d887d058a177c53887d10d6e18e43898393102254d424482472ada035c7ea8fc3013e05b4102886d10f2097c477439380ba227c1c9888d0c721c4c4488625047621f41628a710fae177c33f84a3016621e42e18229085e195487645c3847621f41218cdb1faa3f0c10193031fce06d40c9816910ea21c443682652acd10be448823b10fa177c114845f20da170c1028207206e10ec2174713912208ec43e86878bbe03360668ff88c732244312889f00ba08ec43e82c514e21f5c2ef8393111a19fc287863d110218e4a9a8811016621e4146824303ea343486a9117210a4c0c0e4819302d221c4436917320b2004444b81dd0fbd195628593a5060918e6440823b10fa3fe47f381f504ea21e42a0cfb10b8e086c05a81048727227c448805d083a105c2a083931126103c11d85c3912221f42ef916921f608a480e4541913e224402e850f0c4a18f444d8541029a277c43e82c50bbe29c43e787d10f7e1adc2e185b10b721e0443c45c393be21f444d8483083a10bc2e882a1271a085c422809f015e55b440845419136107444885c9113216cc2ea842fa2f2442411d902f045221f21c9c41d082e2244241889f0cfe139402e86250c6a220415f85411132175458887cf0fa21f548ff87510d2a1adc24688790726204411d953526f6095480e842701a90e4e156841d29a6098404f80af043221142d88657028a0a442698771022e10bc1f0802307260c3c1df88868a83227c448805d0a82177c11d887c8a8327d443c86351102107420b889100ba019443e81f51ff245a4a9a845f1022456c1aec26906ba0d12032c23b00bb142c31285d30bf617d40a6854113ea019402e8891113e21e4272867f0c72105c44684830b8618d4440861b057e0c7c33787d10faa1adc32a84a90c1a18245978811210e1b949f681a302da060c4364655aaca0c1444383e107fa133c40d87de8b87143c2e1463980ba227c44884e500ca150428585f5029a17ec2e9850f0b8612842e0867f13ea21e431286352aca220430d8305110e0c7415f828d07f60ff454c866f112e1f7c04f87cf0fae07740a491ff26064b1412688450162204202ec50b0bea05342fd924900b90e7e1e881c280bb142c2fa814d0bf62d2428585f5029a17ec27c805d0a1617d42a080652a1e050c0a685d30a1e1894321861b066e18e4182956507c20fec1fe831d00ae0f7c1ba93590ffe1a1c32a852b0c0e19942b2858303ce06a4581802300061c4c53f87cf0fa61d0c34b87950e5e0e7c48790950ff91cbe4cd876312111c4e4ea898f134226fc34287468cab019418295650a1617d430d8541029a17ec31186570ca91c26241831b863625fa379c4d3099e2162343d50f028622c446a88c5116a230446588b9057a121426783ec8cab0ff41fd814d27da10540c181ab003a09e231cc50b0c360cdc4fa814d0bf6143c27f84810c1a12843048b2f07ae03cc20b831f0cca0dfc9f685650b06060c0d488d5116a230445c80230cfe4ac202ec0650a82142c2fa805d07f6542c079405d8a1601942fa85fb029a08dc166861b056e059c2a0854f0c7213fc1fb83fd0c4654ec02e46398a1617d428786430c360cdc0b3950f028627d42e9862507ae0c149ac837f095212843048b2f063a007c31c867f14fe489c2af81cd0caa55cc539465592c2537c4964639863a26844c789bf0bdb0c4417945e78afa00dc0d640658a1617d40a685fb0a1e01942e1c4f90c850f360b68ed880cb142c2fa854113ea17ec2e986250c6a170c15b82f905fa0b5402f80651102224444f888b10f221d4272866f0fa61e541e6886d039a2f74680872f19790f360a681830a561514a5c889680cb0534a8780650302060c001852b0a9215141e68a7f0fa21f4c3ea87310f2a1b4c2f3890b12ee26a41f893e48bcf179c4888907090a0f941a445e78bda52e44b543cdaa1e27244d8891b131e275402583cc80cb543c0a189f50bce27244b889b1127a235448d828d049607340258cbf29be4c0c17b928f0e6e1abc9c5813501da03bc062886b1086346409283450162008c00189bf00ca202c0098d17131e399c4d045e7828619fc53f87d5244e1b4c2f3855f009617b47688ed91dda2484458820302d208048da455f920222942af81db03a624548b988d68bdb012c9c58ee504ea3bb22f3c95f125622f448581cd29bd170e28585f5029a1c1a2afc90529be2292235c09d08d5150628585f5029a17ec28784f90c7914fe0808d1a8a27121419283e5290a1c72284d50f059651d2282c56b0ada274a27bcf6f1e82420485b4395872a2422259c8cb130a23e44f0893687930ff400e43a19dce3b721cac8a51202235c3f483a112310e267868e1707323bd21a1c38109890c6e245848513650a1ea5782a3020246b40d3911a834b135426b886880bb174c02e821f0a160cdc19084170042189418d81a50cea)))) (q (q (ReplayFast.packedGroup 6 0x19443de87c9251e4c0c09981cd03a6010c48893e711e10b2e31989c70d020b4c0a1823b27da08dc12c85d316b60704120825b118a24c4488883905320b1c0e6925726f50886032889100ba0b4c31b89c1032618cc4e384cb0c4a3f1411082cb138a0e4c4a693ed046e09645ad824104b6231449885cb10720a6483a849524b90e4e7e2850b043e08a411985f9222d0b2e7e2814d046e2534a9a82291072412488a84a92652041c43980b10ba108867e280651122017416986371382064c31989c70a1616c40fb894d2a6a08a411988392092445c13f85f9029a12a41a2932305120c141b4817d0b32153a0fbc23b27da17ac5ad81b5938a16d4498406580ba18dc20d80651fba02747ec419381da03c414182a510c1019602e8891032625340328ff4832718cc4e3823b27da17ac5ad89c51262172c2da902880cb0b0c10f8637138218cc20d82d30c4a01940c98221036a07dc4989029040e02747dc41f78a161e0410d814d04c2097c04f85f9138a20e44628fc302de237a0dac4e1138e132c0da893105420a0c076809d0b7506d62d889c70d02050c0ff82990b9619440a687bd0f924a3c9818135039206d402181c785124c5448841938c6e106c39440658c6e106c115872880bb143c02e8065038e064c4e4823b129a08ac11685d7138a05340fb893113ea18f43c085c5082e1ca20fbc23b03ee25320c9c05d0476064a0fec91b0baa245a0c9c1c700ca064c7e2822b0726017428784570842053416584a10c3e449c2e2863d123a08341ae81fd0f46556c535940f09f6209442980a71e350d7622e84611fb50b2e20b81fd08ba11841068fda83fb3f7423384fb06ba448a0c9c1c700ca0e4ca87805d0476115c21086550d26177c0fe81ff0bb616c40c986350b82253c4a58483081e131c165874f085a027c055932910490b2e312875f013212da0c9c23b08ae108434985df03fa07fc2ed85b1059609b40a6950f0a1e189431d85d112aa083425081930bba039c61e84fb104a214c9c6943f266917762d8955b0532177c2ee82cb0c4a193c3df864c8c9f08ec9c6864f10a6155c05884fb2a3a059409a464d8596189433841fd8bbe0b2c1368457084205342d5950f0c4a24740fe878113ea171415086fd0b6225544a5821723b6083404f864d0ce31f3c338464d890613443df87510c9a10b493192968d2708ec22b8421029a255c115822d0e0224f43c085c5082e1a4a380cfb3040a081c81b8fd32ab61a4e106951c8cab019402e823b08ae10840e3850f0c7a27d432a895712e207d449e465580ca017411d84570842143c31e89f5038e177c49f81f9123918e611d894b123a13ec41280bd01561dd22edc14d04762cc430f956309f62cbc250831f082e228c4a545c392e2246c0c488fe8b5325b40c489168a13142410282071f09142684c8f3a865739e445582051cf1071e032805d038e1424195455f927a175449c451d875e0c72284c45d08ce08ec7f784570f46105c2108fa90942053430f955b125d0cae0e3806507260174285823b06560cdc19c84570c36108222bc5d50bb2255a210c9d90bbe254a195c23b1fd60c6c23084fb12ae454c2ea841712a602cc1348b3120764ca20e3c06500ba071c4e4823b129a175c18d820d13890c6e7f58233219108362858337094a19520e3c3931392019402e81c726b2115c4e482cb0cfe543c0a18625047625342eb89c5029a188430f85b1065620e437380e7075626cc106893125ae0854a8489c711d221849c683050f8e0f841b4831b0ee10836010809f0b6207fc12185d1017e1964210820d0e021c5c0e481ab11e207540e9880100222312210c50f051a0a544b188f10c6a06b401b83828757027c2d885c10b8a02c44e3893110c2090c14c870327190cae4e485d7138a176c9ac82cb0cfe543c28780c31fde0cac2e0863b098224ca195cfc726b23fbc7ec8fb50a3a050c4d98021091e3fcc0cd855711e24ba43bf85a9035a1cac349833b07560cac95b8fe907ca10843b24457847625342eb89c5094212a425289b3107225fc18f80c31fd2336419e8ff70c263fc2127c7911da9071e12781c300ba0e4c12789110646071c02583df1349093e1c9805d0086071e4e482cb2a1e189411d894d019204d40c9c6d3263104ae12f878080cb0e4c02e81931ff203240c9805d00ca3fe41c9850b129a13ec09590570f4645a422f824f22b504ae02e8393032601947fc855f2a1e18944ab8a7f0fa21a544a684fb01da04ac77881c710a603c44a786350a1225548ad84d908be115c927916907c2282418241c7854a53740928283123a0bec167950d038e1b9a2afc94d09f6143c31e893f0a12456c22f91690f46105c82b80ef10a602c468c45098a16093a0c9c193082e0174a83442f819e08a44b182751f89093e19b84a70ca9064e1c9950f00ba143c3128193085e18f40328957129a29fc3e887d50fae489c34a86d3227e24fc28484fb0166247414682cb0cfe050c13a938f0086093c1208265248a4c0c0db855e849f02cc48e84a30daa449c0588953020a121c12790410a83081c3004509aa263f9a217c19307260174312823b129a032ca87823b12ae29fc3ea86d305963f547f38509026a03b402181bb0b86240a0c9c3932a1e050c02e82c30c7227240678fd519ba3f9c7e182210a821c4c076873711fe) (q (ReplayFast.packedGroup 6 0x10b4285846b029a13d418286092942129420b831f261652344518185085e230227ac14d085a142c3458a670c420cdc250951d063e52340c2842f09ea22d48a38d7689eb061421788ad102a22d4197822b16b20cfc802446b80ca0bb4216850b0bf213d42358185115a21b446788150586121c2ec82491ff23f0c27886b30f520354300809f040a16c410d88a889e3139c9478099026111ae28582ed0bf20194216846b1f8e13c419b951d0f4602647d3446b800613d428582ed0bf2019421685bb09f63fe48108655066e007c00d900d03da060c120825f0ce2122406b86bb0f6611ac44c854110f119c67fc882d10420c9419e820510664014a0d8f2a88d7139c24487190d661d6c23546558a160bb42fc8065085a13ec7fc85ff29f516969bf9365103913ee00184f50a160bb42fc8065085a01742d285ff0caa1ddc115887d104a254c45684e70912095438c801525a213ea32ac50b06b62dca2ffc5370609169617684f50b760194216805d0a160cdc00f801b03da060c12f85ff1fd63fc422e8fef0836105c3188305083a172c3718ff70b4a3c722ffc22b104a254c4a0891d040a081c3cb852f29c625422ddc0030a1617e4032842d00ba3f0c7da8fbb045621f44128953115a139c24482550e3217fc3598fc1251e13ec0f6801503060cdc12f92970b963ee4318841a89f721f43f6937f26ca240a27ac50b05da17e4032842d00ba059c2178019003e13c427a8fc31f6a3eec11589530a6225440f8937089eb059c216842f003e000c28585f902de05ac8108ff1045621f4412895309121c6435d87b30c0a16c4103891d043613ec1ad853709ea402227dc42f02ce142c5b9932520120c5c27ac45d202913c6032830506b614dca8e442f89ea13c42dd442d89f654d440842ed80ca142c21683030482053412c825704b608ec2e9830505da14dc00f85510b42176c21742ed8a1619c49908551093e0dac05e85cf0caa228c49688c110be259417646558caa421c3728a7302da21b406288148ce3168421785db003e0d9424f80bd0b9e193c32a86e5142605bc8434655911a031441a464f8b9e228c49689bb1372217c298916e8bb714e42ed44f182da13c2326c875018a20722edc5bb0bba031444c85db112d177641f883d0bb714c485845bb89ea3ecc0b88fba885f21b440a80c51f7e205445488cf085e531424f80bd0b9e23044b285b71e5110be7f8820511bd10b6a37805c884b173c18f8425210e08f44bd4425841e173c18f84251246218c68a44258b9e47041798205125a24e421484250a6a46e21d5c31f1e7a25ec49688c1047a50e48e042218a161544202931e836f06dc0b881751d8d083603c805683ef06ec87f41b79d9a05b476b41b59dda06ec8684193836a3f1207ac193038103260e1891080cb224402e81b701ea19d411b894d019201920e3c07700ad06d68898edc832701fc0e181e12b060072032cff500ca258c07a81b700ba19d411b81fb129903d60328963047625340fd862500ca06d44e2805d032618c40e38963138e0a4c10688911ff23f647e38feb0a3e03d425682bd0c4a3ea413d84c10e223fb4369855d0e7604b20e3c963138e0a4c11d894d1122030c41c8b3109524ca42d8809f038e0eac4d985d109a221cc32888610f8e03bc8c741c7912208ec4a680c31072258c114822d03ea10bc823893110e604120c9c23b129a258c44889c10216064c0fb8220836b08ec4a681b700ca258c448805d038e06d431889c10216064c0fbc0f928cd06d62fe823b129a258c4e381f71262172c0fa85b5036907de4e388910476253406188390bfa258c05982cb1366172408288610b6603bca339054838f17f40db806512c6224402e82210c6207dc0e382cb020a553443041c7938e17f40e3893083ef08ec4a68963112207d449882cb020a218407781f685970aac10b92890431088611d894d12c622444e0810b032603e40fbcfa704563ec20dbc89100ca258c15e81430a160bec18182ff048205344e281b7107207dc498825704be2534a9a85f9118a0b2c1108291051e0a4c43088f1138e06a401891730032153427942cb839a07044884221892a1a0c17b930327761aec3da800301aa13cc04f852b043616c430241f7836e20e40a689c50d060c0c17d889100ca258c15e828d03ee08ec12c85d3118a070448881cd24b214ac2988535138645544bf41f783fe06dc41c814d138a01944b1805d0a162534a9a85f903ea064c31889c7038f172c9b541b7829a2714032896300ba142c12d8261129a17e449881f5032618c44e385cb0b6a3fdc0dad0d3046645e20c9c9631122270408580f920ae3ea4119904480cb017431989c700ca06dc0fb95351072064c0a682610369064e032805d0c66271c0db81f72a6a20e42d8889105a618dc4e0819308361e0449885b90b6a26cc4e284a1088a1b5499183450e3e02c40838305295e0ebc1d88e3d11e106de11080651122017416986371382064c2708633138e132c31281c7138a053411b894d2a6a0b0c41c82cb12620a6412181b685970a84a848b46838f0884032889100ba0b4c31b89c10326138431989c709961894165894d2a6a0b0c1248839085a06dc1458299053e24c4a848860836f1a040a186510f7a1f2494793030266072402181b7038d10b6340814304c2099449888c50532) (ReplayFast.packedGroup 6 0x1024202888b0c321f7c44183250092351a34dcf3f044220542ed83fb080210242028833063a1864a3f882d064a509c6f4417983f204bc017850b009a4e9427f806500ba08ec216817904ca1b9c001801700221a6c06789410fda1c4c1fd8823128d1c4e4a089530a16152c4a881830a5e078488087119e1644dc0dd89028d37147c285887d1132220c124869b0a96225c297871322011a6e1f083fb0cba222c295832524f105e611d822103f61a6c001871110fa22641248487038621d40ae81cd02f2440444b8535080a220a389c22922e11c4611080cf12a6121c38881c312051c461298003039a19f417e937112a214c40bc8f0b037644da34dc4ff0dce116617d867c888f41b40ba910083f301340fc805c83f722b4067886c825f013402e812f03f3104416e8446825f070c097802f03f208ec7fc8703120607ec48241f9825e013402e850b0cea17e411b825904ae096c1108f3f085e22c445488a51fc607e40da412f805e013402e850b05a61164097869b122e1c0c2fc823704b2096c11088cf1e7e10ba381cfe71faa06ec75f469b83861166026805d05a61044223c50b0cfa07049f685f88823015c1fe805e825f070c032812f09b60134287805d0c6e4e7c1698633005e142c9d283e10822111c1fb83ff080253bc22c867d099617e411b825904b63cfc2ed8815298a4df2223c4870d06136c4cf88871212132c0a182c707be1d940258990882301942438683025e0134287805d0c6e4e7c20d82d3005e142c9d284c9082217e41ef823704b2096c1108f3f085e21b445e927311491046208901c825f017431b82d30c6600bc02683e100ca224c4e689cf0286139c3418487088e266426a84fd0ed61a6c34a9333126a0a8414180ed020e04c409782cb058e0b0c0218257248a240a223c06500ba18dc44984e7139a013416983f707fe10042a084468e0300a437ec00913dd169626684c910b1147e24384851311111e44989a71306272c223891288cb11b442444599136275c4c589af13a62464223c52f1b6d0e8e29787668637139c271888a826b134426a8992819713fc287844727d60e8c1c0402f8ba6142c02693a507c2019402e823b019610343d193590836105c3188637026a10b4233846508b2147c017831b20a221f449f80ef10a500be31285ab045a21f44aa893f0d02214c0779557209600bc82e451f8162048c17f86d4826b174c09a851f1f4e02647e3451f84563fd2234c50f07ee0fec2bf4135847621f449f8135128e4d941fe89030fda015c176c0451d5504d643e82bd026a3aac02585a4826b21f427380432b0604d44a086cf090a0c943ae84688197174c11d850b009a4e94032805d0a1e17fc2dd887d01960bb422e835d0a3e251c37e805900be100c20480731e6233540d688dc8dfb3adc0dd85a5808e240c3f682dd0389147e11d936507fa240c02b81bb1d6d0bb62ff823b1fba401c1768941064a251c9b283fd1206015c0dd8eb885db21f4ac1840707f20bb475c40cb90fa032c03242ed8fda011c4a3404d80ca017428582ed009a169419b8305095228242fc85ff0c7216ec43e80cb02c728242ff85bb1282147c251831f0952142c3bb86fd1f72401c7fe833f067a35fc80a80dd0aa21dd40b381628dfb252c22e840f1ff6253c21186310b92402a31cc50b095217e450483370c721a4ea7d8ff88d170cfc45a4639941218e404b91968c73282469046018b9e0374a6945ffaa3a17fc876845f21f517fe230846721cd16ee11582330eed169602684f1894e0c12235d51d194610e2026c05d0a1611ac026833706b22dca026c5bb00ba0bb423584f50a560194216850b0bfe15442a581ef0c0213c4243804c89e318042dd846b0bfe0bb427a8065085a18e4278951d0b4a3f2231cc5bb08d617fc17684f500ca10b47fc8feb0eee1696a2e935907ad13c6115902a809b059c2ec82491ff23f9c7ea8fc3201a180c11385210f524a3c2788811105a139c19281350b4a06ec02644f18c061ecc35d87a911be035c102800309e2060412f88788c0316ec235852b00ca0bb4216805d104a254c300841b082e18c4182895508661b8c10d891d10be16d44b287968c030bb441285bb12a60954032848910fa139c2ff894108d6142c2a8854b03de017427a842d0c02251c9b289030cfa0f7416382fb0086060409a800327ae1b3a300c3252612401a2ffc5bb00ba0bb423584f50a56019421686250bfe18043188637060a120424f954106d618e441289531296255449f825505261344338c5b30f5518e62e4951d0caa0cbc31c8671137653844de85d902da16d48068b63200919c632a8cd9084608ac80246399fee08ac817460180ca0bb4216805d08d613d42ff951d0b7614ac287860119f20e0c24f954106d64d941c386390caa0cbc345840f1076273448982470bb205747fc86711f851a2e4dd94e1106a1764124816d1ff219c646f9283200918e6a8e887d129e252c31c840f03fe24a47dc4601aa3a10e43bb822b129e0f5c30044398872404a32ad01d04563fba300d51d10fa251c182849f2a820dac4a58639081e07fc7dc9011200e3ff46bf8377190916ee176846b09ea019421684fb060915060e081c303c6016227dc14d0a16129425095410c260cdc20b930b0eea086c451892d12ca217a27ac50b2a1617e2235c06505da))) (q (ReplayFast.packedGroup 6 0x18943d783f707fa11a401d81ad0fe6010c02a869b10461fd44cd899f12ba2164484939b0ad247d40c48e6c904700ec0d687f71046213457088690052205a411c1ad23ea206c47e896f0a0a41e471e481b835a47d40d2829f102e23e4470881b0ace41e240bc1d50a0a53da3fbc1ad100a1fa440487ef0fba1f9c0c4856728411a6e01787af0a164e943ab850f0c821fcc02a804308d20ff41fb803b035a17e43b682df07c21894076873b0fee1a6c001801b2652027c131881710121f748f287e6902f0694001814d09fe0f8440b81830c4607242d8806b0d521efc8ff933115c219444344817834a000c295817d05120a2c40b881b00521b148e68864903723e4407884c902f06942828ae911f2203e8fa92e684c7098c3fa469b8c4a00ec0d6869b0a1617e40a68185068a060429181c923ba16fc90384f71a2a52f43fd85050312340428c47fb8fce001c40c47f787fa0fdc285854f003a105413c47f3a6de13041ef47af8a161d5c2fc814d0eda00bc28787af080615fc3e7c7c327e51f260f693448f87142c9d2807900ee01cc0c081ad0ec91ebe017850b274a0b7c3b6877f8efe1d623c8c06d03ba073c48a478d91c6138c4134785909a54b466a477f8a1e07040e192cd03c24c5c2c087648eef271c47e872f13151dd60a6850b0a9e21244688623053e16c4026476d805e0b7c1fd84090eba1d6239dc50f0a16238c4ba885723ca262a2ccc40907f6016c2008405063a143c1c0850b274a507c0f5859703de166439b81790eca27fc471897512ee1cec483476b8a6a08f43b4cdfd0336371a3b2c8c5114222f439788b48ec723044688849073622a23aec1e503811d6e16f830303821d6602d93f28eaf523c0174755805215ac99c4753a7e600ba3a8c0fd0c811d3e132874d8036061239ec8f90ace23f239dc0290092391c70a473790021f9c3fc87f10e5f0c9466a446b818e11aa395d2e30c091ca640087ed0fc61f64063842e8e171f7408a880884f71fb43f587ef051a09ea37fc6ff11e114664a2899b12ba146449346ff91f223d447388ed0d0a13248d746bd908e18c4084469d90a601344aa427b8572203c0fa86ff0e1609ea34dc96f12ba21548f288e08b7f24ec49388db23ca214228cc6850a270ae42df43cb8a6a44021c8c1dd02ba0914004869c85db1a5c3a6879500d20f2c1c893cc84e7089c9da41fb82da0bc2097c0f121da435487a9481220214642ae853525a503c6114908502de45c202ec5ff00ba44fc91780650452254c49f88ad0d06121c129827302de05a43018cd124ad01968ad845f22d101764f184670b7642448c9816f115901369c684d9255500be285805d00ca013427f93a5005e04bc0a680f104761884815842d068a000c38b83690a9e00449b284110d3503c6097814d0a1601349d2806500ba19d42f581fb0e5203c428982ed0ca707840e042ed87fa0fe41fb83e10a1e189420883df273e514c31886370afe0bb444b8887113622042b38ff31f5a09d47f042ed8d7a0bb4329872b1209194e27381431d560114483890912321214149865285db25ac17689148d7b139c0a187f50fe220243f7848505262014329c4d50d0a159c8e786528a27150420885131116242c4d4868503a21af43fc872b808a3af235ec94712160b040a1806103da1c9c0c08289090a000c008828b106641bc12393908a27150420883e11d7a0c6c20381ed0302060c1448003002214ac14585130096240c483881d090a0d2435e906e8a2721f443a889710220b040e88147048e47f218dc73b10ea01243ef40f587fe0e02078c04d0a164e94097805d0cea17ac0fd872900ca143c39580f5038e03c400e83f907fe0da4397838103f21cdc18d85130e763ab40b78eba8e77012c02387e88a273f2c1e28eae86371fe44859293008a3aba078c12f009a019428593a500ba17ac0fd86750e521cac79f9329013e03d40e3814d005e13fc287840708060ff403f807d0a9e0c6c14486230cb208542d8857f0ba206b405882b508ca18dc0a2851303f21cdc36e80f1064a54fc94981531f6503c6287850b1306262c4ba88e301e249b239bcfc91f6e05bc8044513916a232c45e88b90d0a0694289472b8a160d14395840708060ff42a7831d085e22d440b88bc8e571cacac183f90e5e3f447df816d1b091cbe43687e3117a011c75e472b8a16153c2f788150fc622d4307800707ee36046bd831d0f091ca61fd8409080a1c5c1a287130c1e18646c2460f8c1e2052389c14d0e251c5e204814d02f24b2c32e41fb80ba04bc2f58675029a142c02693a500ca10b41a2800301ea071c0fd801700221a6c389c5450cb91a6e34d887511061f7c44b871311160c940248ef68e27073c287862507ee0f7c443939f0c6218dc44d888109aa159c14986530f8a1e54734469b87c2143c0a184e7019e240c4a889410fda1a142428045182a1a9c34b874b0eda301c4a383f707be25149cf84d50c6225520fdc1c700060f840fd817903f2033c48189510d3600744a083fd090a14cc4a3834924ee52e234dc4070fda011417885db9db205bc76841f990fa21d40ae81f9080e0fe43ef8f49111507e644b8fc50a16220c2a7853303ee3b5a0bcc409080a0072097c50b009a4e94032805d025e07e40bc86750bf2070c11b825904b608843268f3f0d36031443685db07f6) (q (ReplayFast.packedGroup 6 0x2f42c184450eca16c4a17872f028e1a6c00589890a624b92397c839105a1cbc40c4453919e1f8c40a88b91192125422946ff87fe061c1de469ba91627144d6899d139a122489441a38eae04342f5821f0eda142c9d2802f0a1e18940d186ff0d3653bc110854b06d209643e083f906be2c0c1c0805b0b062d9c9b787c70f5e1d84282821504da1ddc72f8e6d1d0a14840b2469b8d36068c086802f05be1e341fb877e8f9f54fc47147c78c6218cc084478d85be1e3418e47c5909a236c05388188f7f232c2b588a08f7b39042b6907911611a6e0d1810d005e0b7c34d878d87f21dfe3ad8236842b13f410a884c8eef3bec779838d1c291d863d787f30fed1a6e017869b0f464a0234dc1a30eae04342f5802f05be142c9d284ff0d3611140938759817e4fec00d8185084a1f8c45a88a9102a001c68a469b8eae04342f5802f05be1a6c12ec5cb0c6218cc12e469b821a1a6c01746ff834600bc16f803900764b341fb86c780b604fa291c5b50229068e01782df034601cc09f41a38eae04342f585230c6200bc3b6869b0806143c2bf850b080e152c18e83fd05be06b40d187a302791a6e16f81268a471db43ab810d0bd6142c203854b08060c741fe802f05be4e9428786250836148c2bf8641223600fc3c284b1053e068c9968b5b23ba0a8404f85b1050603b402641a38a164e9427f85cb088a02fc9fd81a31e7e0964a4641a3830a068a291c02f0c66042494041a3884a1d92086c02f05be043431886330346097227ec4fd004a1b1a27ec7dd0052216226dd08f0332066c71344b78fda07d43f74453829244a20d1c1a30ea510561ef89a912a225ac49b81f522bd068e28587570bf2053401782df021a0acc14481c90c62106c4fa86330eda4e941f08625008601e494080ed0e961bfc96a932900461c043328523082a0fdc1ff80370762016c00d81e10e52052403486ab0d2e1adc3a8820f0c3245ac6f686dd10de068c102823d1059105603c80430392053428593a507c200f419092cd03ce1c141b7805b0e5210540a4806b0a321a9c34b927f0ebe1d44217869b22d6259c26d84c9096e117c2298ca909f91d4646588ad116222a4342871a8e030ecc0d3803c8dff1db428587570bf20434318841b0566053401782df051201e43a589f509fe02f437386ff0b621c023a5c14d09fe1704a9d87ff0cca343c1af83af08151bfe28587570bf2053401782df021a0acc1448079013e1db494080ed0232072427f86e701621bfc380c62306d205f42a746ff8c4a142c3ab85f9021a27d4319827b0292143c318939f0eda0f8401081ad0e020c7c1de86fe8e7b38dc04a8e748e0306b40a4850f273e0f841ff83610dff1bfc28c80290dfb391c74b45ed86421fd43f885ed0ff91a6e190899712fe17b44d9410d805e0b7c086846d827a114628780ff0ea10e468cc833f1bf9043628587570bf21db4017862508a21a6c1c8810d035a00ec03993f2821b189401787570eda142c2fc845107221a6c0b3803f021a0fe41fe854f08da19448fa86c7842a1fd2328c167003a142c2a7856d0a0a319c37e87f48a0b141439e456d9cbe39340b68d3288db059c00e803f0fba213442c870110ad0436312802f0eae1db428585f908a20e4401f869b274a143c1c0810d080e1ebc23687dd109a216c4348cd500520a7472583c5102d11b63d7803f042a208c3d78215007e189423691e50ada026473a446d8a1e0e043d7803f0c4a1f9c47c88eb0fe6159c31b8e8906ee23d210ad1f500561f9a086c625005e1d5c3b6850b0bf211441c8840b021a01dc9f9410d8c4a00bc28587570bf205343b6845107224e9434d803f09621e1427f81670a9e188c2d8846d063a0b7c10a820f01d6043409e873b0f460bcc3b091f90622482a10ac4d90b620a7c32887c50f2a1ef43a5850b02ce153c18e840b05be4e9404f804d01da4dbc02180790512085425986c711e223ac60388e28d8f00ac2b4850112e511b616f811501da04f21c8c69b02ce053428593a509fe0f841fb83ff0806153c00e86230b620e44a1780390e6e1e14258868109b24e343e287c70f7e1a5c363846d004a4b0c036809f01d61862236c8f10f1a23aa1c8c50b02ce153c16f92cd035a016c236802326de03b408a870b13a6262c4aa839112311a6e16f850f0d3511463b6802f05be143c228869b88d215fc2c08403259a1d62228c69b0c6e142c3ab85f90eda00bc16f93a50c4a11441fb83ff08061dfa258c1ad0eee26ba228c41b029a142c9d283e1223600fc3e784b10fea266c4cb899f10b226649cd86850ad247d426d8cd51d161144aab44b1829a00fc3e7850f273e106c28593a5096220241ef80431036213443481d50a0a00a414e94f6903747d440d88f911fa07742b3829f29ed20260a6803f0f9e143c9cf840b101222f442488a111920ddc8fa8e4a901305342a4818303c21d623e7c40707fa1f3a258c80510121f7440187e70ace00ac72591e509623a2a34dc76d005e0b7c28786250d36101c1fc83ff0afe00ec3d787f30fc6194c3fb47f38a1e15fc0d687f3109a1414422c0291d2d1fce287857f035a47d43f9882391fa206e2828e968fe7143c2bf81ad1036010c0e1936f01da4794475804911ad1ebe287857f007606b43fa899b133e21649cd856923ea3a5a34dc50f0c821db428593a5005e) (ReplayFast.packedGroup 6 0xa2416b82db0bf616743c6854503b603d23c6c4ff02f2088407589f50b8202fa3b6c129014a1014204840107f6018428593a5005e0c0c17f814d04b609940d585f503b6088401e87650eb2199433582151ca6398c0b78e948eb30bfc17d850f0c7a18ec0818282825302941fd8409005e165c3ac80a50b2604a427f865d02f21b9a094c02f00c202941fd840909fa196c32b8597025208643acc2fb0d8f070436344fd8a1e18f4168876c825302942c98409080a006c0c2859708020c741fd80610a164e9427f802f0cae04a417d814d038209ac02d813b0f46147c222875882530294200840922e600f432d86570b26165c28783fb00c2142c27f802f0c460a242fa82d705a20b6c0ed864300b604ec9d787a3016e085474780911c590296030850b274a13fc017850f014a053427e840708060ff418e812913ea1e342a787c903da060403b807d02761e8c28f80b70ffe06bc2c1865b035106be2878381035e1e143e1872f0d223e6c7c484b51c511cbe39788328f874a6c853478d80c200bc052814d0a1613fc3c6412980c200bc05284fd07fa100c203814d0a1e142c31e863b0afe04a43e180770f5f059c2a781718a724d0c8348171216113f60178061014a053427f850b09fa14ac3c6c9e50c411dfe28f8d188edb143c31e863b020604a45ca805b0e6f0c040e045d58a1e16ac32994a889fb00bc03080a5029a142c27f850f09fa175432985810cae279430f46538a1e15f431e863b05a2040ca5745d589fa0ffc1fb838700c202940a6850b274a17541d38653007206443788707259a153c02d83788e0f143c66b81e70c7a0ac414443799e0e46a489a919b078a07dc1bc46f185f2515a329c3ff07ee0184017851f0ca6016c09d4653805e018428f80a5029a13fc287850b05b607040b483010a9e048c5ca86232ab6512a2eac4fd07fe00bc03080a5029a142c27f85d505b605a42a787070c411756017850b274a018427e83f707fe17540d6873700b6194c01287850a3e049417c81388ca723fc47888f911d6238c46b84e503ba54fc02486f08bab06b4743876b0f9d13f60178061014a053427f850b0baa17ec310861f0b56194c0d6866b042a13f43b5ce4f1cde066c74b44fd8a1617ec47f88f111ba177c750421589fa085447346db89b6388a335c50f0a3e049432c82a50c79194e285803d00760abc28f81ab05fa079c0ef81390a9e0fe402d45d5814a0534663802e8b57143ca4b451f8a1e03fc07e864283470fe400d850f0b0600f40c2810d0c32147c6ce8d31096a37f2086c3f907fa007436d8814814b0184017850b0bea043421081db034602922aec9ad0a6226a2052c50b274a42f48d291070aba03d41e083f707f20c742a59191238a0cf4052816f24e24bfc0ab455da20e42f416d81c3259a05a4021931f238a05bc3f188cb298a22841ff8755117103d602d80f488430b5c67840f58a164e942878f11227e469488381bb1222242c19283c5120e03d48d941db83b610844e2450da2ee42f48d28fa108bb081436e41a3834609943e441a38a1e100c1fe8381080e0c74285854b0bea4e940d1823f00ee01f40fe91c5235245b489a918923363c1c749850d0aba0f142d591d28347142c2a585f508b9043628580610bea4e94017810d080e100c2a5831d03463cfc11f845d91aa233c46294c50ed508fe29c823e88af142c2a585f5119e2054a6281db2a86408211fd4d92161068e0f68185030601dca08410d805e043411f801b06d205a40d1813f05f60bf40c1423f82d2068c09f82fb05fa06020edc4571392175c4a6416985b6194a086c50b00c217d49d283e10a1e189479f810d07f20ffc1c0845d02d223543f188cb118a22f445c84e503ba175433591a523661f4c1e282ec82d3018479f845d263e142c2fa816913aa270c402883d0baa0764002823f1b4605bc6dc416980c23cfc22e850b263e17d40ed85310eda08fc0b491c4847f001411f476d901620043b5c5d52389117698f8807107e233c0029342821b3cfc030874d021a07f60fe89d10a6626220fec5310a6a2612086c0611e7e1d3430c931f0a1617d4701810d02d320e442185d5107d04366ce8db102d2371c28593a51bd201842fa8e03212e0f84017823f138a201c4a9846705ae08e40869521037607f211fce0300c208fc40585d5100108fe7019097047e142c9d28de900c20f84017845708ce117416b93811bee010c3d181388e9b4c7c28585f511aa233c3f188c5102a531445a85d5000e380a030c02f00c24a0234dc25511bd17ae30c93428a3f37cc6d98dac8347142c02d83f90a961d32086c25103b201ac9c086ab138a1adc28f80d680c3068c3ab810d0bd61db401782df0a164e9431280ed0f4603fc22882b30ea6010c11b93ed04b2095c12d931f0d361dac0308815103217740a988208ed7096c12c8f3f0bd64c7c12b8451056603f407f84ff10ee06ac0118031023215943be875b27d611141fc84250fc6232ca6291cc80c3096c12c8f3f0bd64c7c15985d30a1e01843ad83f707f200f42c1831d25aa199404f85b10db618644ff948b13111b6e1fb86db04f1018698f850f00c2101c20183fd0e4e0c742c189ad117a23ac3b0c00b0ed51a6e12d82591e7e17ac98f8257060e174c28593a509fe0f8428783c10eb6101c2018073063a4b540d484b3013e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c0038d108fe7112c96f92ac8f9f05343d882ff0606143c22885810afe02dc0d483b508951ec632b85ca88b3116407a41758bf219f207ac14d0e46142c2a8801f014a0c0c030802f0eb217d428f8657047609ac0ed821b02ea4eb407a85eb08ad05d60a6850b0bea08ec135821b0172076c2a8801f066e2cd43d8805101ea115c30c81751c051ec60a6850b0bea08ec18182fb03821ec207ad1730aee088c10a80f48f6305342858551003e0cdc181805b29c608fc22b47238f4602940a682fb005e142c12c825f0e461d6428f81db0cae02dc399924108960c7409f85770a961d3c02881288e67142c2fc87330f6220fc4108835104a16dc2ee852c8f631d344a9891d129616dc0558fa28e9b031c7ea845b04221a444284733938a25344d989310b6e53cc296472384b21166285814d0bf2116231fd00d04221b72052c30300c2167c052448792a6253c4a286832252251a1f3c50b067217fc2dd80c7201a3f0c7fc845d08b505ee3419128814b029417f802f02f619943ac8451250105ee05282fb005e05ec1f3851f02790f9e0a6825f0b9e0bfc030802f0a164fcc1828617093e4b542a592ef030905ee05282ff029a0bec017850b02f6095c10985f902460d2633e851e84bb271429889c282f7053498f85b105fe0c0c0d585cf04ba18fc00f867103fa50bc0a6824107ce121c0bd8605138626144d4883d0f62002c1f287330691121e243849112fd0f9e2858339138a262441f945d001637a20bdc3e712ee24ac47590cf02a605ea1f3c2410c0a1ec43ca873306060bec1f394b90382241c488881d00160d22338c14d0482205445e88a1119e232ca6283e703ae1254395463f80c216be24f830484bb05342e7841d263e029417f830303560184017850b060a10f4240861708664de424f92d5003e1f3c011803d09660e1c1db81e5102a228445494c5116a1f8c0eb80070c7e365c1028dd283cb007c98f861922d637140ba8de11bee37a46d88dfd0b5e14842ab872282eb4c7ca6c942729a9029617f830303560534030802f0a1602940f2825702ea0c1412e87590cca173c21e849f003e15443e7923d00721d3430c83bf042a27ba12ec17503ca095c052830300c200bc312825d26220c143f9849f05fe199424080b7060606ac0a682410fee236c49c8851115224ec4968937053614c433847f7829a4c7c17f8665060606ac27b931b0bba083c80080188ad320f440c856910811fce17f8665060a120405b830303560534285801f0aa248f43e187cf0ae2186468a47cf80a24eb23e1c14d0482233c454884911a2531498d94e484bb00bc0f28257029a0bec12e475b8f7e22e20bac2fb005e05d409e467189a619c235ec14d048221744de89bb09b216d43d545dda9e63e0441a45718072236c42888a9126e24ec3f580250ad215b20bac1e504ae02dc05282ff060606ac0a68061005e142c31280ed0f4650d418284810ae217d43ad93f30f8e167c2e5830702ea177449888db1256214449b893b09c60f9c2b495568bbb4c7c27b885f0a0a4c6c2ee859d00de007c1b283bb093e421c4c9459d9a2a034c1074175a63e172c2ce83bb00de1f0c8b78d150d7a05d445047c38a7222a235ec4f702a64aba2ced31f0b9616fc27b916f0a0a26744cd8531117115c611d81e486c717d411d41e585f600bc0a6850b0bf2079433e875883cb053417d802f027a1e8c28585f90d7a076c98791bc814b0bec01780a5106e142c19c82ff060606ac017806104be02dc05281e5007e0e1c12c814d0bf2059c17d8305027a04fc24087a3286a01bc1db81850a5655041b1843d0a9619942c485710f1a13dc2ce809d0655167612c86c70f7216747e290cd28a2432a3dcc9651e39167612c89e30466167488846c790be1b1c83089e320f91b1e42f832b0d8e278c799478d926224743b6c5bb0bfd1b1e455885f0412278c83545719b4215c4842809d215515c636384f70aae066c2b846c78a160ce446d86dd033646822cec25f04b20534120895311ba247442989550b6a066c8ea41e58a16053412c85f904be0c0c17d8089010a0054028867d0253142c19b85f903b61432052c25f016e0964285814d0bf20bfc18181ab00c200bc01c8129014a053417d8a05077e0eec33e8431087a173a094c2ff060606ac01c82fb00c200bc09483bb286a04f2094c50b05fe0c0c0d58039029a17e401780a5842a02940ed80f59cf6025471d40a58c4a4a0407686bd0b7e172c3c38e5128823912030c02f09fe018405283fb08021024202831d025203d40f282fb05fe05343ac8f9d0cca00f433582150b3a097c09e80b70f4651c22cec01b0a164e9411087650b3318644f741e5814a102420280f500360794094840107f6018428593a5005e06042ce859922e600f4397866b0eca35f410a8d348b3b02940f28409080a03d400d81810252100418e850f07f60e0403084ff005e14442ce863d0c760b4466787810a7e491c05b844c8b3b1024202801b08020c741fd850b274a45cc332838f007a0a2c159872f0eca02dc10a878504a235f43dc8a991a2a24b207ac0a503ca04a420483fb005e03d42cc866505f21b1a2ccc061005e1516287863d268218ea07ac0a507f61024030802f09fa1db405281e5025210242008061005e45cc32c80f5007a19aa0f2c1e50b3103d620483fb0a16) (ReplayFast.packedGroup 6 0x4bd432b815907c6271443089c9134a23c44618996825f143c32c8266801b142c01780e1026e029411b85f90cfa0174285802f01c204dc05282370bf2010c19c87a303b61c1c1ae83070a9a175496681ad00b6008c0379107234a40ac85e8d23237a47140068e0a80bb142c01780e1026e029411b85f9286a0ce43d18061060a120431288af03b601743839215025e4694690902a86bb143c8b981eb199e18f2097c50b0bf2076c19c89c5129a27244d288c51262092416284e9042219bc1c987d1025e1a54295860280bb00bc0708137014a08dc45781db0a3e018418284810c4a01744e2894d10c227244d288f10d0609240a282c509d20a6c33787d10fae1a5498186030392075c295835d0b36270a02ec8af005e038409b80a50a1e01741ae83bb0bc2160a1ddc0e1005e22bc28f80a5026e01741ae931723ba08dc0ed850b0bf250d419c8061060a55bc05b8733093e14321aec50f199e0a2432d863c80bb00bc457851f0a16038409b80a5046e17e4a1a83390f4603b403083050c4a0f8c1db83bb262e50ac01c8ccf05120604027828b264201741ae43e38a160ce42fc85ff03b6120401f88cd10c6085402783e311f6219c015899c87c700fc28583390bfe218c2408683049211ac475884d11ae239c47f84e9028a0b041f184d724a111ae285833919aa237ca9684a708d6203246fc145053600ac4c88909134213a416081cb0bc523364a9894712ae214c46e894511871a0c27483e323d522be285802f01c204dc0528175846e05d2449c5bb10c738ec1148e7a8fff08a4032435d8a1617e419c87ff127e240c46e81891fce0d747ee47ff8a160ce42fc85ff0ffe1764404d4ff0ca91ffe28585f9138a254c48b896d11f617fc0c485bb07263f9a070c02f27e60382348c9d7022a219a195c32b135a16dc423432ba2be0cac423842709fb081c7a14421893e070c3ff8808875722a498d84f681c3142c19c87a300c20c14052802f0a22147c07085f50c1212a430684a50942523405c818504360eac210804106e213f2210c1850172070c285833908ca09741078f4f0f9e3a9a12ec5dd0d222082070c0e1005e147c0308305014a143ca63813f26aa0adc17c863d04ba108443185c70431218e0308305093e1284017851f016e04a2210c3050172085c21084a5102f173c39944218172142c19c850c84bb120425384a30c7225fc4d98861139226940a284d307ca13a44fc40e1805e147c3d18061014a143c2e991df020618f4a63830501be174c285833903b627d42508b2f0f1a17747a78f2713c63e3206fc5d3095210840ed40a580c20294278825d0f460294030881701be038418240df829a09942858551066e098418284a301be109240bc0a500c20c1413288c504b622b40a688cf0bb218e23f9c5290c1718643f1860b10291c8e107864f105a248c05388568c9f002c11e8863104114a628585511a2a24e44548923124245ac29a8dc704ea36321b2d14706e622d21a4d16b013a37da052c0a504bb00bc17d813c82833f14372896111da062448740f59272208449d892d27322142052c0a500c203d40a085af0041050607a80610b5e050412b850b029a17e410d82fb005e0d2405c414181ea1c8c3d180ed014a053418182fb00c200bc182849f017a193c1b2814111b624b41da8f3d01fa24840c492f282830294449945900c21c8c07a802f029a09ac182864f06ca127c05e8481043e1e8c07686250fe603fc228825d007a44ac0a088351376264c4d189b7028e05ea0a0c481198a205c46788c5119222e40a088bc84bb127c05e833b006615dc00c8307263e097468a8823198a421c372881722de14a440a88c90fc6232c2db80ab098e0fd48d74823906a230400287fc8fe7224c03080a50e4603d4017814d04d60c143278365093e02f424087a301da142c3128039007e1fcca15805104760ce42fa836f0f8e208c295882b0d791fce24f85dd017a12042b2814d04820c0c17d850f037e55e43ff800306d615dc3f9882b137a1b0442e84d92549224e03080a50e4603d40a6826b060a193c1b2849f017a1e8c07682ff0a1e142c96a83b511260ee42c287c706c5224e3d1849f0bba39e42608893118a230420788c89127127c2ee88172a2e23b21dac0bd1272208445488db125a2144ab9829b0f6d0d9624f80bd029a0bfc181850b26420c841b2912d076a022496a886f104222a442888858d22083a437c5dd041e233c46087e3109216dc0128e2a8c9f03d40308305093e029417f8303035248cc17f83030a1606a407a8061005e0534391826b060a127c05e84810f460904312823b0ba617d44048823106a23044dd864f08a226f442e85b52435193e05e87c722e600c498f80190b3a193a423cf9f22ea20de10290ba9047205c40a88cf015616dc7cf48178dca421cab9816f1a2a0dac8b74809893e22a44969573210e1b940b78a1306d629ca3ffd31f0fe623044dd890f137214c48b7906520e206ec76647f3a10e3cf4372916f1d4605bc3e7c1bb1149097698f80bd138a231441c89b3126209742db80ab1f2d1b064108835101a0e6c4204459902a231445486c1109105062718683028103d60a687230a16154400f87a3014a0c0c030802f01ea0c14255845904ae16843d887cf0f8e1fccac380890bd61fde2858551003e205445488b5298a)) (q (ReplayFast.packedGroup 6 0x2b68bb8ff522ca278c86840a5808200bc0069281027a0b5c28794470c860be40308305014a144426283d7248e14dc21986e30942086409440418a1e00bc0069281288e190c09d8061060a144428593790ac6491a006c061060a00bc285800d008202b428f84510bce0b7ca2983d70cfa0cdc2528328815b03840308305015a127c25280a50082034405c93a30b9e00343d183dd07b60d641a7835b28a6061486f842081c3018418280ad093e1294052804101a202e49d185cf005e04dc11b832901c102b60688041001a1e8c0308305014a00bc2858337015a107425083290966531c09b805100362c0c33e83d725ea0d74a29857d08ae0e1c942843d03c902b6052804101a202e49d18061060a12ac2858337001a03b401784b3026e014411b801b1606043c2fd84f50c1202b4410892d0e6a22a2056c0b90bba02b410795431029043e02080a501a20034017850b066e12cc028801b160604dc03083050956043c30e854f0cfa0d72087c041014a0344006802f0a160cdc259805100362c0c09b8237008602e49d18061060a12ac07686130042174439481ad0f8e0ac4011841f05120fcc0e480690d521aac8ff86b702c61774107810f1091058e410892d10a222a4a7c879e81a301040308305014a12a425384a301a248549d180210b9253ac37887c7065208dc0ed83ba81a3142c0308305094e0cdc25184a90f4602fc1948162815b02e42ee8d15041e208c42484d308b1010602087a301da018418280a50a16034419b937906b20d3c1ad84a7094a02e40c28cab07c6173c05683b50e66177473c820f08c2228c46040d18082018418280a501a2129c252849f08ca0e4c1f1c21b042e19642e443938652029401784b3026e08dc2e780e18e6619f40ed40d1814a00bc02084b3026e08dc0068051007203b403083050a160f8c232801b01c20ca42fd84f529420f5c30487c7030a0c7ca29821b077e159436080d10ec503861f184650082003401784b300a200e409b87a300c20c1424080a5298e11ac250831f09f6042413f8ccf042e07241c982150a1a0efc2c58565004219f430e841f0a56165407083f10b221e6435d84b10e9a21844788025100112c6123878d0bba39e481b80d513c63d1a1c9c01b00720e4c258858b0f1a177481b8e2489f70184182800d005e0104259805108d6128418f80a5298e0f8c00d846500721e8c26083b9042a0e4c25884fb1cae162e42988dd1282252c3f683f30152134c00386c489f738d404e8e2e8967003403083d90982477a235c02f0eae4bd405294c703b60f8c030830509561194020800d0f4600e400d8da108d6085c258850d09663f0c7fc8aeb1e5512ce25984fa8a1b203440c80250fb113ee6fd809d1bb512ce069861089630e4c71d8d3701a638b2235c27f025e196c084844b140a0c72232c04100c20c14052850f016e02e42508441065208643c082f9055a504a1f1c0410f46018418280a5005e12a42518329298e058ca7583bb291e037a1ddc4a90a1653242a88639138a25344bf88c509e614d407891008653029428583290be9058e0308305094612a4a6985cf063e029401794c7015a17fc31c83bb02c6037a056c5cf138a253443089b3126202b40bac5b70a5901060308305014a00bc285851f05be0104254817487771e34363823313c639e4105870d12950106030830500821294017851f05be02942858174872720e441281af912617fa026c149035d0106017851f05be02941338451001a01841828753046e013425589f50081013616f850b294219f2020c02f05be029411b8061060a144425580bd25aa4bbc02683930081013601782df014a08dc1448061009a06141c9c4f50cf906be0a387d881c3270c41e80c709f50176342858b239a1e543f5871b0fdd0136028805503e500360308305014a00bc285833901c2010c09b8237001a12a425284a1063e06bc02682890392056433e84f50c125234985821b030a017407e845125aa03cc011807109661ca45f785eb02921a5c3a8405d80c20c1400684a9014a128401780e1026e06bc02682890cfa1824985821b094a08dc27a948d02b20c7ca1a850f0f8e4c5c02e89790b0901360d78061060a003425284a1063e12a401780e1026e029411b94350a160ce4076830104ce1f1c05c804d27460e4c1db81ad05ea4bbc0c083bb0a9e119412e820f102a550c22c43bb860202940708061060a00340269435005e04dc0d782670f8e1a7c1c9c4a509420c7c254850f034e25e42bf8713003e0224948404d80c20c1400684a1095200bc13380b9035e1f1c13f804d056a008410d426785661142026d43500c20c1400684a509420c7c1db827f051606bc254850b067203b431287c7017200fc15a84b10e5e1e1410d85b1022a0134054920a835f0184182800d094a128418f84a9005e038409b80a5046e50d428583390f46147c2fd92f5017227d4133830105621964153865b076e00fc0d7850b067200fc39780b9003e1d9404482510e5a085468a942884cf018418284a509420c7c052850f0512056498b897904ce195c2c185950c39099e0ac89f50942129425486650c26523402e415983d2077c02d405d830a02e42858339262e1d9439788850f09003601780e1026e029411b94350f4603b403083050902189402e800d115e147c0978289262e) (q (ReplayFast.packedGroup 6 0x165426a800b000e1f8c3ee8181014e072413d44d58a3a34a41028d26887b0a54126894110ae1fc405381d504f732b42ea8e21044e48320b5c0ed001e006c1e3862502d609ec26a8061030a07bc17f825f0a5606a405b8509087a2624416894110ae1fc44918025014e17542cc8e20887b0f1c007862501da05ac13d84d50036018412f81850a5607bc17f81a90a1210f441f880710ce13ec49c81d5270910f61e3800f00361894076816b04f61354030824104be061429581ef05fe06a42848595016e013434184910b2217743ec850d104207542898829020620ec82788430f8e10f42da88408bbb001c3ee87eb014e17542cc8fc51c42066479945d59c4a3cdc0cc8f568b3308a4115869a8b2b20943f68853123a029c91145918a4614742488683009a14643ec880d07e609ca291cfc51b1e0664695451d9b2636f40cc8d2c8a3308a411594428a1302dc00d88dd11f6238c3e288db10321fec6ac8d5b1abe081c114879689ab006c02688cf115a22d440a87e310921a0c12a800707e609cc45084d5035909ce14d81d5004a01b469582731a5913562b291730af6234445c84d5053e1dcc01393ca84f705ac007801b0a1e142c0b386190aa227bc13d84fb0a6a215c3f88027004a25d498288e289f7201c4338027004a267498288fa84f7003c00d850b02ce154430c89ef02d60f1c6e38d9d033209ec3f6885311ba009c982894484f7003c00d850b02ce154430c8db122d608a42f7416b801e006c1e3850b0a9609ec259856509ea18640fe916b13de36c46e38d9d02d6066428c85090a0213ec3c9883f104a1a5411593e88a1336c41e3894111c605743298509120d14666d883c712a223e40ae8653122a142616f92cc89f7124c28087990d76023c06c44f58036142c2a58185115a22d440a87e3298a232c003877b1b62374c3cc82290d7640fa259c01b0a16152c0c281ad096622d440a88a10fc653144248007004a34c2259c1ad0a16152c00d8619285e45ac4f7850d03fa36c46e38dfd033e23ec47188f911ba0fc411592e484f7006c285854b030a514c18e84b1035a09ec10a8599116a54e413c44b18036142c2a58185001a143c2bf85ab0b06196c0d491dd016e1fdc107825d06ba33d223acd1d017a099c96a446b88264902232c1d103ba1fa222cc1ad1c2e39bc3b58b651cc1114e4fa814d001a4bd422c8e48869b171c05c427b835a206440a883108c21f62007c00d09320c141ff840507c2330c1e3850f0a16189400782fd03920c04181813d027e03b4021805b02b205a42c1827b042e086404f85b118ca1e84a73834d06ae174c3738459060e17dc22980ff0c620854385843d0d2201a49c4937a88a7013401e850f0702114c235846508c2201c3ec88030ff21254894446591f6206423287e688d7267441887f508cb0014a4544598b8a27d422880b884f7003424c830507fe003c66182fd027e056401e84050a1e160c02d8169027a0c0c180850b04f6116437393bf0a3e4bd410a92070cca170407d832129ce51f4232825d8bba09744284465841e1b6c4504459801a12641828ce506d20d5c0a7932318ca11e213dc00d09320c141ff800f19860bf409f8159007a1014287858300b605a409e830306020f8413d800319ca0d5c0a78479013e03ec21d86b10cca110e10a83b584c6141439e427b801a12641828405060e0ffc0078cc305fa04fc0ac803d0a1e160c02d8169027a03b4181830103920e041e386250dce013422c8519076a03fc22892d508a6199404f80bd0b6209ec221846111b6238428988dc88c300a4723856c876b003424c86e7060a08841ff803d01da330c2858109240e12fc3d094e7069a11d4a38912d10de0ed222cc00d0932003c18186e719860bf409f805b02d20c141108405060e0ffc0ac803d0a1e160c09e80ed0c4a040c07e8453042a481c107876b0f89003e00684991986003c23d83550842016a22bc99d10b2148c4cf445388a622f221ec841022a203221bc0b101c90d56287813b27e64d5439f400f801a126418283ff080a330c1e3850f0a16108402d813b27e604fc9aa851f25ea17dc17c8643007627d425f81a90f421d2c10a834d06ae0d5405f8e391c523a4c73b8d351cc2003c73f442185b607021e3c00d254e0b5c9f683c719861264182840725210f1e00693f7047617cc28f82d7046e096c12b80b704b233943ac82ff0be203b49f692a70a1618942a881e5060a0ca423c84bb097e03ec1ae85b10f6210dc0d58393007e10841fd83fd021a08541e344218a1615442108409047e19c2210c03f0a16154410a83c7117a1eb422943c7885e1864107916b1a6234ac8f18d288727100c01c83bc86bb2a6428e86648653142c1e9833483cb142c2a8849708e611c42e78163884a00bc45441298a12456495f907a821f086c41c883f104220b442088330b6a0c94284915881c30a0c15282a1016d037e12a88d926f502b66888207067e4672052c3c722d501862858181030a07bc2a540418006002c00388a90fd607b40c0402f830a086c18f8d1506ca1424017897b0c9e2302017d0872ae645bc1a088b4801b02949ac80410a1e00bc0069281288e142c09e82d70bf618f40308305015a541c06f81db01c212844fa80bd0efd038606f81db094227d405c850b0bf6037c0ed878d09421774068c9951f19) (ReplayFast.packedGroup 6 0x53bc183818504d60a240e485eb06f1029600d804d0a1645cc0d581df060e152c0e481e706f2186410781fd014a36c4a91891c86f322b445485131161048605380cb0566003c006850f1a3209cc09280bd19ea04f416f864325f205ac1d386570de200f206fc81501be233a065c0a7001e00342878451019604842e58273069b114c31e427385a20384a074121801a125c18284510a1e04840b5863b0c820b7c070416b892e09ca090c00d092e048422685550639032e00d800d0a1e02f42e88123281e0c0417f863d030239243f940a7801e006c1e3800d0a16029c011803b0072032c05b834d06f217440b581eb0af610040d586e9060a0bfc24d8b030aa105ae12e80b70a3a07240f3816a86f30034287850b092e0c141d88401153250942e58413029a18ec58185e90a9e18821a6c0cb014e00e40c8803b070e008c007801b078e00342859173056215f494281ab0392079c2a7816b092e33d42e08af907620fdc19a8159047e53141bc416b8a16153c05b801b04ba083c40a88ad119622d43f18bbb048e0fc492f40cb814e00e401d800f019619144fa857d28be4a141a693e0819700340b5827b25ea04e424b830501964fca06fc49501bd05ae006850f0db218f49b780cb060a33d424d81398172172410d40cb87660fdc0ac941c814f003c006850f014e032c36c816b043630ac24b830502721904139c41325f232d42224139801a029c065816b043630ac24b8305001e006c2668273078e142c4fa82ad071e154410c856505f604e42ca84f50c3207f46e489ef033236722cac3fb0eba016a0b5c0a701961b64007801b099a09cc0c883c70a1e142c27d816b13ea171c2598551063e02e49f086e9247a08541fd86db0f7a0e0472391f910b105ae0068273032213ec05380cb0db2003c00d84cd078e143c31e864105be05ac9df85c919ea4be4286c3fb08020e020b5c50b0a9e12cc2f49468819709cc00783c7001a02dc286816b0196097428e80210db6136c7ae81a11e69147600d850b0b16152c28e8591830a09aa2c5c50b029a126c2c540cb82d6143405b800f00360f1c006850b092e0c14065844d063a0ebc259814d0b172d5c31140cb801a125c182816b0a1a02dc1398191014e003c00d83c70a1e142c27d84b3029a17040c0854f267a17a431e863b20fe032c97c416b816e029c007800d0a1e05ac24b830507f610041c0831d25f211342c585cb0cb22e5494086428b1700342878497060a10041fd838125f21704320863b05a24efa0b5c0b704e60644006825d02d600842e786db09361b8410a416b82d609cc0c883c7001e162c12380b704ba1754286801b0a1e164417c82fb05a20b7c0c0863d0cca15dc10a878728511646053813c8a4721bc454450d814e143228ec01b0a1601842a884d5841e1fda139c0a709aa09cc286c2fd0279142605b830507ee11a425885ab0a3914066ab8d5f1aba083c13a88b089ab05ac053800f00360f1c006850b11ba238c3f3884d0ff6091c24983f309aa140426688a103b2142404f8c2b253e125c10a8305080212cc2a793a88a1322840ff88e30a16086c28480a911da17142a888fb0a6a23da284cd571abe35646ae91ed1acd140642680b70f8a236c6b38d5b1abe35646ae8c9b052e155c11381f5276e063226ac01b09f6135445084cd016e143226ac4fb0aca1f9c47183f30926091c3fd800d03b2135410d809f18564a7c06c8497042a1ae418287950802140447c44fb801a143c32b80212442160424b86e089ab238c3fd801b016e1f1446d850d041e356c6af8d590f62181c6b6427382d6029c007801b001a143c0d6827303524d5c05b82f905fe196c0c0863d09aa392429486190c29135600693bf0f6105ae053800f003601341e38625104a20b43ec880d02d620640d6856504e62084121829709aa06a49ab82ff0cb620a40c0884105722054340877303b231a226ac1c903ce077c0f58815218e1e6c41e4273835a0aa40d482fd23ba077c9f081eb027200842d5805b088255920b5c82d0fb20fcc406801b009a00940b584cd102a18641228272899b097c030818123ba4f842e28c2a82d71f64406802503aa064441683f30036013405b882109aa186440a816b03020bec17f814d02722e5441f804310521a0c03486970e3505ae18081e1172a207c41481f51cc9029e007801b078e0034076816b029a126c182827b016e029c41287d9101a20841218297099a06440ea802509aa186440a8713030206140f0883d060214ac40e868505824834954825d0ad217041ae44cd814e003c0b5827b016e003424d8819099a06b497a86570a39029e007816b04f602dc006849b00360f1c05384cd25ea13ec28e85c104ba142228ec14d0036142c311850d22e61f92286c01b11c6236c3fd8d148a13195c30381ad030a1be445044fb801a126c0a6912701f611ea266c00d08a70b7c9df427b801a053422989f5042e4bd417c93be814f126c18283e1029a006c02680a71246247442887eb0082091c0128273993209ca053c14d01da006c13d80a710ae00943f840a789360c140c8821507ee100414a824d016e0f8402685950926029c00380250a3a148c84e885b10ca089c11585e910f621aa053c29501da1f7440287f9014e1a142ea84b70206200c26684dd087b2edc089427b852a093405b801b087a)))) (q (q (ReplayFast.packedGroup 6 0x334c05282df2a06126c03a85c9093a04bc05c813902420974143800f00a2143c26d8585066650d494042879e6a3cf4a1c892c816b02d446d412f88a20492090c5c9017204e41434075801a017405282df2a06003c028850b09320cd427f8cd3093a126c24b812f0242099c1a4828903da01d42a883651bad0d2615982ad0cb202e4143c25d0159099e15882ea824304bc007800d00ba126427f8cd300a2143c0528631070a0ccc319864505be540c24e849b092e12041e3850b0c4a04840ff83e3055a027c615930b051203b42d8877d03da01d40f894e716ce15442e9813d04ce08a414381fd1cba436c83292db21f90a1e2858551298a43fa133c42f01bd04f64128147090d0486052800d00ba127424b8120825f003c006805d09fe029424e849706060224672825f024311d4053c7c72501029600780510a16003402e8499066a13fc669849d0936125c1e3844f0bee0294672806f014e152ca4682ff04be4b8496a825d1f2a3e847b88f4f1e863e0c7be822b2945029e00780a500ea01bc006805d093a339424c84ff19a6126c24b85a10b3e14ac0bf856500424c2c10d847504ba029c199903d29ea4c7407a8e79013a02b205ac81911fa15e447640ad8baa33ec47640a7814a003402e849d19ca003c28784ff00ea16840bf859f014e18f431d858505a20a1a053c00f001a0174052807509fe167c24e8ce50b4205fc32d8289026e024a052c00f00a2142c006805d093213fc669849d0936125c1e3807903e24cac2d0855108da018405e87590efe45cc963803e80f3142c2fb83350a96029202ec00f00a20f1c006850f060a101c201840900f201cc03b8329063a0e0402e80a7029a162c33580ad05120b4431e834513ea170405b825d1ee2025479340ad801a143c32c812f0c7a18ec150907f0989029e285854b0bee02960c2823f11aa22b446794c50bae471202ec00f060a101c194807700e601e402e4067903e3f1202ec00f001a0c1420384090a160b7c9df854b030a0f1c23c928101f612fc02e8067086e02d4135406785fe0bac07684070812142c2a5818508060c7400686250f8e1cec0338eff0b7e172c05281fd23820bcc056823c814b233c24887c280cf1024201850f0b06101c285854b030a0c7403380a5014e212445c802b1141029e285854b03fa0e4417940a5880e1024285854b030a15a498d800b2685019e285854b030a019c2b4931b001627ba033c50b0a9606142b694c51d2101761448ccf04ce0422007c3c7001a143c2858625001e029424e830507c2017403380a700860ca423c847d0bee0b7c94080ed01f602cc2ca812100b60fdc09e8265166606140c186b1013e319400181e700761f1c1318583042a16fc282827b9c9a39d41038e98827b02cc076800d093a143c312801d0dce10dc18182ff00761f1c0d48585072a15c410a873b23a2115c328881b0fc504862108169060647c2053c05d001a029424e83c70a160d549f992ba80cf017400680a5093a0c14007850b0a9608841fd833502d211e402d835480bb0034052849d060a0f8400783c70a1e05341a2932900061c5c00e80a70a8a27d4090813b027a511c02188b306520be417e82db0c860fdc1e8847d03064be42958607017e19940928565004636640ad8067100a12dc2328d0700b9019e03391cd0d5226144dc899b0e861e2a0adc7eb239a24da090c00d014a003c24e80a70a8a27d41a2801d26520534287850b0a3e02fc2e0953b02fa333c32184bf08f23bbc22240a785be0d242f4847c814b003428780a7014a02d4090827b13ea1b641a640b5855602d4091821b0b8e1142090c00f0036029423681850c16029c15581ff078e142c18f812105f60bf416f8219042e0b2c2fb80210cd61914378803d0dd2056c45694c5212d056e8b581fd08a50486a80800f0036029423681850c1604842f5815a86930c14194813e82b70c7c182815b030a0f1c45a88c117760ecc20088b9062237920adc1850a1645ac6e988b5298a1794a8a4121801e0c7c00d80a508da061430581ff02420d242e48645089a37546e6916b1b7a364c0cd88b51182155c188815a88db142c86294ca889b0d2424084ff014e029415581ff001e006c1e3844d042e114c2cd81fd0765114e6e38d9d1bc237f42ab92db23da34c408c8d8c8767061440a88ad119e531412a83b2889b006c0c2848109fe0c0c1208617247a0d7440a88ad119e53141d9c5191b610d7610781fd012237da1a4c0a7014a0e3c2364121801e029c05282ab00360f1c2b2802123ba0864862812109ea18640fe8348824313fc2d040cb803613d430c81fd212e3662052c0a7001e0f1c00680cb0566048428f82df014a02f423a84530b9e1994a2c83b306ba0c121d9c01b0a161c041d9826b0763152c3a7435da91e0b7c00d84ff03ca11cc0b4813f07ae016a052c0a70242147c16f80cb0566003c1e3800d19ea0294332835d013e0ec40a68e488763159400d850b0766152c27a861903fa34441d889388767165c2c9859105110ec600d850b0a9613d430c916b1d3634446d8859912390296006850f014e048407f8cfd019633d424b851f05be03f4159800f078e142c32b85c1014a4b540d68c650dfe0de41fd83a7866a11e21bcc01b0a16152c2058185021a07f40d140a581da0acc00d804d0c4a0464052803d0802) (ReplayFast.packedGroup 6 0x70c03181ad05da15ec006850b0a9e04bc0a6849b0c4600842e2807885db337c00642bd87ee0aa61ee826788e60c12075ccd3077101e600681ad00c601e4075887705fa4efc00782af05d6077c0f3857b19be04ba09ec1fd027503ae0d680630afa143c31d864b0c7901e609e826700c606b42be8ccb04ea0aa400e83270a1615ec2a7800f0c4a0c141d78469074a0af49ab82fd060652bc07580ed020e027c31b807902e21dd215ec00f001a143c320810525f202fc07242a9835a018c2be857b001a143c2858265270e079c31e81a903060be49df854a84eb551c031426780c604f466580b704ce551c00d426780c606b42be8ccb0af60034287850b1766092c0a68b030a9e188c3109565004217a419a863b082611e2125c7b103d7142c2a581850fee182c107808f22d504f60d680630af6003428584ff092e126c24e8499004202fc2a5825d027a4e9c0c284d4827b523400d82ff05d5018e0d68565001a143c031917303d646b49ab887705f20bfc154863d259a04f4204932b060a33d49df94eb093a1264010825d291a19f4295847101ea053e4ca8e78827b143c31e8641001e003402b813d070211a418283dd08e619f209ec00f020a003426292f90042392433e80bf08e20c140a784050b26006c12e80610c16140207bc31b11161fe4022890a80c706b4287857f056206a418182670b560034031830519ea126c24e84990962023698592d480c706b42d5850f0afe0ac40d491dd03ce0c0c0e482fd001e3cc413380570aca06441f084ff00c652bc092808d01ee04f40b1827504961f7c40287eb02860af434283328497003c18d8565001a052417682bd008a213c480891512160a5c1258cc3255214cc48342ed801e0034312889710f2222c3428cc30a12144c193887c84eb0bb40a48275112e21d443c868505760cce125828d23f61632176c7df01de1f7213ac0ef2495058e43f87ef008a241209ec1ad0a1e15fc158812505fa52bc133813d02c638447658ec904ea21543f7802712b9058e8ee83cd1a8635046a88275259104f67618d3b02da3b0207bc86d0fc6229445c88cb115222c44248045051a03bc26b802725cd023627f800f00ae003400e835719860da4311808d10da1f8c45e88b11092011c0778ec4811b143c1c0800f00ae003404686310cfa17cc0fc93c700ae05ec18d80f71d890236287800f00ae003432192f902f602fc18d8ea7011a3b12031c4ff07c206b42d5850f0afe0ac40d491dd03ce0c0c0e4800f1e62099c02b8191001a1894a298075027a330c0b1806319ca0da4991817b04e70c6c2ed8f0682f724ac2ae92112161018e661833b00ae05c41af822100c60df40bd831b12564a4c882417b879a353a0b1c86d0fc622f445288d51172232c276923500960bb43e9413d8a16153c311812e827706dc6a5412f8a16153c00e812f03fa14e4858412f8a16153c02b886d0fc62294a62836c814f13fc1ab847880c7367c850908d1c9e3b4403186a280eb003c3198631021501760d682670afd003e02e813b001e029c285800d025e0c14203833500ea12fc23c412f814e01d402e83c7001a142c24d812f097e04f2088c6b50d7647fc3d9811110a2219c82f885c827b539c9f985f6825f017409d40a780ba04ec007805d07fa01d426083da814b0c1424e80a480eb01749f98074814b021404181ed19c901d602e850f26aa190a02ec00f014a01d4097805d0066029a02ec00d078e003c028804f00ba029403a849d09324bbc09786330c62058c16f95030a1613fc669849b092e120431282730a961544236917300c2173c01f82ff0282048c076813d056a05ec41a881f1e7905ee2e78147066605ec4c94333914633ec0698dd682f7268c4db817b13750ad611488a3125a07d44b04273801e014428780a5025e18c41c28633001a017424e849900ea4bbc27f8cd30936125c2408625030a09cc46788b5117a205446088b111722324341814706220ddc894914504ea4462139c00d00ba127424c807525de06141e3800f00a2013c0528071025e18cc318816305be540c285833509fe126c24b8425041e086c156877d035648f4033842f01a60d720b1d26b2501019e8638066825f01d4006805d014a0b7ca81849d092e003c028850f025e02e4228827300660d0c320412f801a017424b849b0b92127424c807525de029416f9503001e01442858335043604bc030855102c504be006805d0932126c285849d00ea4bbc24b85c904360f1c13581850a9614ac0078071014a0b7ca8184ff19a61204312928101da114412e859f0242159407a412182420a6414b886882431af484386e519f6228c10382290d3901d6006805d014a0b7ca818499093a126c24b848109fe003c02883c70a1e142c03a85c902424e9c17581ad03d221dc9ab800319ca0bfc1548565017219040c1825d0a56152c07a94f507020bd426280ed0d821454429886910ce16d42964121801a017424b849b00ea172405282df2a06126427f8cd3093a003c028850f025e0bfc985821b08ea097415a8121050e18dc1c283330b0a136c9cd88e311da23ec4268cb111b504be006805d092e126c03a85c9014a0b7ca81849909fe334c24e8481078e189409780b9027204841a4881911ba23f447688fb109a236c12385b50dca08ac90d4349801a017424b849909fe)) (q (ReplayFast.packedGroup 6 0x644007850f0a160cd41c080ef12d20b4c2fb8f27022e48dc0efd15f01b6242a08bc9532a32252c412939912a903be09c825d0b9e0bd4909831d022e03bc79c8f65040e3dfa08bc82d10ae4f044bd40efa09a045c35f86c3251e1a540ef888d121e268c4b0804b09d603bc9c541df8622077a0dac1b503f22c0c06582fb0eb907e60318021036a070c039800d0a1607e411cc6a50aa107e60318021036a1bb40e180730a160cd401a831d006207a4007800d0a22143ca7192cd05f20bec37882cf05ba08d42b28657020a162c90a8cf5032602fc1828529093a09743918cc9061506d6031802103d2003c006844f0a1607e41b88087036a032c2a783fd03fa05c445241fd82e207ee45e804b10d907e60318021006200d40f48023001e0034285862508220c1424b849b093a02e40fc855103f6083c12e8139043643c48b985aa83f702e418e88491182205445a88b901524ef20fcc49d092e02e424d8481063a0614581868d019614ac12e91730b3e0bd42b280f51efa07e44c48767131507e617a904d052e045c35e86c306221a540efd05f133906d601a831d03d20644285808707fa0cd405140cb8a160614581814d0a95028e6a78ed11db23bd477b816d02ae4bfc45d402180c6003c006850b004213fc24b849b093a1264669801b014606cc02b80cb0aa2152c236816703ce2c0c8b9876f0b3e173c05e82fb05fe00ec091831b28b219f41ed944d01ee353c7688ef51e1e3bdc3478ea6819706cc0c288d3025d028e00680210932127400d84ff0936125c24080630046142c05181e7030a2c0c346854b05f645cc2cf875d123215943f48907121e207448080070af1028e28585510146077c96681c30b421bc416a82dd008615942fb80ca832707f4a62417b812a10ba051c60b0fd2241c4878917103a22940ec83f304a6028c94f40f9920e245c29a88a481b706d40c940a790ea24543f4891b120e242448784ed0d0a026e24582e4804300340109173014e142c06d8cc30a960ac42a781e70356195c1be814d1c9211542b28063060a069c4fa85fd02ce0f0429580230322003c227850f0136010c2088ceb07a2056c6cc81b32ace190c25680f9220a05ec67f915682f7081c0fa913d23ee46c207cd0a120e6420c0fa91f681371914007850f03860b8431a8281169e0f7c9e7809b01f20274853409ba0a6026c8b240f981f202748dd40f98b4e081c2de92f681b7029c2958021056245cc0078059038603dc7688ed91dda036c37881ab250a0c0c0f393c304723c4411587ed12a207ec45640db801e01640e180f7004245cc7768ed1014e14ac03180230aca195c2be8f0f0076081c04c815b1d8a046410d40a780420ac48b980630046003c006850b014e079c0c2818304b206ac17d814d0e9e097c2b286570676330c02c901927ce03dc06d85f70c660c141ab841526720bb206dc44f1e0e3b4476c8f0f1d7a145c78840a7804245cc00680f9014e0bec37886570c464854125800f001a01640e1827302f5029e07c800d02e2007466f80f904ea05c4182806300764b3401091730562007400c8299001a142c1b080a701b602c438a8a990b5617040d585f706064cea06dc01d06ae0f84287838100760cec00c8003001e015c011862501f60a0c99f94dd01b60a2411b81c903f210540a1868505da1e443538697244e48d44ab893d0e3625c2176c7eb0e4e12dc8af40a7814e007214cc00d0c6201d418283ff0076048c05380b1083109d6006824b998600740b84115a46a19b444c85d710f903e601082b122e6018c01187e301f2077c08a81aa81f3232c1fa81dd001e21b431288a5008a01a43539227251e092c31986311162232427080f92145092e91a88d4822b00848b988cb0fc6003c4368063004600342b28657022a229496681c305f6010c02c8623239a330ca62411591961f8c02293388043018c011800f0c4a0c1408a8401283e0fec202803b00b20abc0d585650b26070c010824b05f61d3c18d937102e20cc446888b9119e22d445e82750d0212447e7427590da1f8c45288d1117222c40e78045052653da125c11500c60c14200803b055e008400783fb00b2507c0d581c30b26159401186250596060c9b8817110da1f8c45288d1117222a40e78045053253da010c30500c61004a0f81ab0b26143c1fd8381001a053417786230bd2008450b92f90c75045618280630046003c006850f0a16189412586f104ea00dc17683f700b24f9c199814d277e18f438394af003a153c07681710c46234442485b102290ccea77812f03ce1d3c0c1427580c6092c378830507c2008c007800d0c4a00ec15781ab03920c0c0f381df06364efc16582748637143c31d853f0c7909d61998057263e172c18d8343069a09d44ce89270a620d221a6c307112e2744402893713a6050c163825300d20a649da42758b9609d449d89390ace14c47824275869214c4403827513ad0d267758ecd040e3c221a1c901122a24643f4827512110c6e2e5831b02f74c7c0978cc302f50cce43687e3114a234445c88cb1152011413ac2990ace53da125c50f19de15fa03cc00d093a006c24d8497017a092a031c06305da003403c833317664e5c13a433380f2018c0d6857d05da003c006850f06660fdc075837f0c761904169867d259a015c15e4079a43e01e2199c00f00b2) (q (ReplayFast.packedGroup 6 0x4d240e0858303470be4332823482a300340098cc30a16154407a808d00720c74010800f0a1e0bf4180812525aa514c05a81c32692160c0c9866506364d940908329034602c40a886510bda27fc4b9802911c5054645a88a111821f8c45c88d10052161a090c30508e60f5a046c3fd060a022424b849d0602023207ac039001a004c661800f05f60c0c17f814d03820494a29936d016b015c1ed83fb025d00e600680131986003c1fb8cd3060a125c24d849d007202d468e83b906fe042cab08281261602f4181825f218a07042d08ce5011204ba05ac039001e003400983f7060a127424d84971986142c019801b016a4c2c1f180610c1615440f28d1510f224744548821018613ca05ac00f05f60c0c0a881d68073003c006801307ee0c1424e849b092e12046618cd30042189405c821b04ba06d401c80ed020a03ec083863506fe0f6c07583b7262e4bbc2b28ccf030a14ac09080f4807300340098cc307ee0c1424e81b502ce125c05c821b04ba126c66983c10042113c285803907720efc25d94ed0aca02b414381d30006006c0f680a526d2158c23f8f670bee19d40f582830c660bfc05a8183033214ac3c380f483d7086c0a082b519fe23740c4893e83a70fdc0068cc319a60ee41bf821b060a127424d850f0dbe01840f582fb06060bfc96382830c8100e600683f7060a126c24b8cc30042143c285803903da074c17d82ff0506075c03781850a96167c96383ad0c820f5c28390ac83af00349ae82bd06fe0eb433e843083a707b41fb850b00c2060c037854b26ba3b7c2cf92c70ac106d624b849d0172086c12e849b089e142c672855103ca083c45681f90a59004e010800f001a143c28580130386150402c82f9059e0b7411a86430cca0454182814f097e024a09ec20f29d2064c8b788a8822b1024abb40138042003c02f809301da004c08a81b511ae21d448589030fd2050c16184eb07d2075409986d1251e1a5c0348025109e074c09e8901052a090c8da8cc11976081c65c41d3920621d440e8ed10186066475841b58026003c0fb415f924224ac43c81b511b504f615594b4822b004c049943501da003c02f8021001a142c3128115020a045c19a81df027a057c768413d822e240c48281f51202086c8ee82ab0432097c86280af029a339445294e30279057e78781bd0b4e074c76c940b02be057495141d390fa23744a3893f036b13ac147818904610456007805f0126004c076827f022a09040a681d7036a52d40f881d283ef017c0f8d41901b5074e007805f1da2008446b88751216240c0e98917103a13ac34180c325ba065c75841d7801e017c0098ed1022a05340098093001e017c01081bd11ae21d4485890303a6245caa4829509d61a0c13292dd103906f6a0180da836b003c02f8021120224ac43c891d11b624e47688143058613ac0e5868321461b4494786fb236a065c0de41158026024c076800f00be00843c08ccf03da07c400a81151e1e3b44103891d061a22a208ac8d710ea242c4818901114a24540a182c309d6090c14a9511251e04ca00acecb01b655244804013812650d4007805f001a142c07b8013022a077a009c00f00c603dc049805f002609b40fa8105006a086c8ee82ab296a086408c825f1a060202009c00f00c603dc049805f0042004c43a890b120a0b0c13f81d3036a005412082430f0200d20dac8d7052a06d4095803483a7008446b81c903a6075c66788a5122a0dc40bf94e2836b235c07b805f0a1e0a7414d82951232213c01a838f04364774a5a95790232340a00ac00f10ea13ac0a1800d0c4a178c48d946b0c6618dc2f481171232244c48b89070d02132c1f284910dad004e007806301ee024ca1a8021001a142c16081b50026222c43881cb002a21b40ae90f3078a43ac08ac11706690056010800f10e203dc31281ed199e09040a6826504be226440880350d06051c24a8295236a4a849138695022a227ca3586330ba64ccc44d4013801e018c07b809300be0084285804b11d6004c4d481f7199e05341258015010e0614203854a802b05344d68015002205fc4bb88330a5e030c80f424b8a1622f42a6815d0aba43fa0fbc0f703da477445e803502ba054c83440138a1610241b881f10b42333c0a6817f0aa222f4009815d2a3620ca0dac87f0096257a0d3c1f72269053e24d85f729cd00d6480892b009621e2010c00d004200d408bc4992a4903be115822d1fa1018e43e89470096240a01ac063004200c401a81e9001a0c740da807d01de045c0a7948d003e0bfc12f81ab034e02dc3d89416834f053c0da80ef291a00840f482ff0356018c01a850f2ab2142c0da814f003e03bca46825900c600840188035063a01f408b800d089e02e412f825d0322000c12083050902069c2e7852d03f217dc239847103d20bfc0d5806f248a18c431983dd2792077c15a856f1e9507e681b8f751eda3cdc78e85171e8d069e0119519128a209448e84d7052e4a320a7c063004206d403e8a690019045e352800c81df018c01081b500fa003428580ef0d4a152a077c52b00c600840da806f00fa00c40f4800d0a1645cc182849709361274a7581390b9e09742a8817f0386167c2b281a701ea03bc1ee846f029d03be0068063004206d403e8305093a125c24d8031027203d412e94eb090201bc00180350046) (ReplayFast.packedGroup 6 0xe4a7885b31271034616794948133125c609408184360a1c7ab40798832539a03ac6810d06275a038c42f2922030c1b9883f105a08b411483ca80df141427b831704f642e48458d1f040e0e348c640398b7253c2015c8d7052a240200ac3fd07ee0fec1bc401380420034285801306fa00ac9bb803905f60c0c12c825b00de005418d8ce5060a02dc67a8481093209742a8820f0b421f0a00ac06f00720c0c17d801304b6096417f800d00560df4332801503820084007800d0a1e01c402f8ce52af101c6661801f060a33d405e81e50475005601c82ff0cca01bc18182fb0382004c12d8259001a00ac1be8021001e00640388577263e005466180790609005602b80f702e200547688f0f040e22a2038c0390606004c12c806f001a0df4010850f0a16160c2d088950aa101be01c830305f60704009825b04b20bfc015800d06fa0084007850f1e7e0884208806f0cca04540388583080a0fec30580f702e234f445481bd114901c62bb83ff025d01be007803906060bec0e08411001a004c1be82590442096c79f84ff05fe4ddc01580210a1e0c6c31e80b7256a0a0c04092fb08920974896820f0a4500e6006801326ee4fb40098021001a143c285803905120b3431e86430cca01bc03880750f42026419a83f707f6160a04cccdf080a160a03ac4ff005600840068413097e4c2c05f8125282a0c9a038c30519ea1274985406f8072143c0098289059a18f4332864305aa00ac006837d0042003c285862500e2048c96a80ed098212fc03a8583007a102408b94e319ea15440c0806f07b606c40ef80990656243c4d1888d01a2012c75340d1841220da04cc901006a057a03ac50b19be15dc019854b030604ba038c71506fa142c082807504ba01c466f8577063e152c0c1948d027901d6235816b19e901c638a825d00e20c1411d847101a101c6287803f022a026201ccb49002500ae006850f23ba095ca418b5b043217cc156863c802700840068013198600e4015803d007e0ff41828497093a01c41ed945300ea02f498591dd04be4eb203ac00d0246346417c8ce9063501c60068013004200e4015803d07fa0c1424e849b007e330c977807105f20bfc15582b3264e018418d81e50cf901c6015800d0026330c0108039007a0ff4182849d25de01c4046800f093600fc2878075051203ec10d846d04be027c08c939d01c2160c0c980670e7219f42e98471034e10bc0ba8883018625020d3c8ad10da233c061869a82eb002c48640fb8026008401c802b007a0234007800d07fa0c1424e849b092e00fc661831d017a09ac091818528a603ec29581210cfa029c0a8908702ea068e105870c82eb0c742ba415191da243c446894b106a26ec4df829503960b0c2eb868324b1029e43c891d125a208406188a280eb00ac00680131986008401c803d07fa0c1424e92ef00e20234007849b092e00fc287850b05f608649858061024607942a88ccf01f64e7417080670b0601d41d5842f0e5a168c2ce892c811b014c0e1402b801a004c661802b011a47740e981c1218a51da046c00d0042004c01c808d0056029c661831d001e143c05b80bf093a1114182841325f60fec2c181510c82190c33282dd0e6d054616787370505029e9b4821519860c74287821b0132505c12e849d060a029c1fd839f125a160ca0089271c8e50da053c7871ca2082c7224099842a38a2015c08d001a004c66180390042003c04c80a7060a125c24d849d29d6086c12e8e29063a3df40a8920b02ea0c4401588e282eb086c493894502ea26720a8d04d10ad029e28783fd07f6104410a80a68133023401c800d0026330c010800f013205440da830507fa0fec0f941519986142c0a883fb04724e720a8ccc30a1e160c2c5815107fa04ba0a8c305011212742594099811a00e4006801319860084007850b0dbe061410a805702a241640c0814d04be152c05b83fb07b633cca29825d1c4a026470e4151801e004c36f80570072023401082150a1e07bc053c58308b1023601c800d0026330c010800f0a1e023405386df030a03d402b815100c20604724871305fa0c0418d85830cc905460068cc30a160bfc0a681250a96514c1fd83da81eb0784a8f8180814f023401c801300420034287850b01ea0fec2c1815102fa029c0d181c0814f003404680131986142c2878021007203d41fe801b04ca0fec0a8854b1c9213fc001831d001e015c35881f90646069c05341f9801a0f7c25d8478834f0ff402b850f07f6160c22c81a703d607c40fbd073037641a20f8c1a1033244e20f5c871008a1f9a0d3c4591da23b941c4819911cd0546046800d0026330c285850f004200e407a83fd003609941fd858309fe0f84001800f0c46060c17e830103c2049496a8665041a514c058831b07be03ec33e83230ba605440d38907122e14bc48a41d791ae1fa40148908834f1a6406d41519e0e069c4818907121e245c245824924f103d66618305092e126c24e801b03da03d40c182ff04be4b8496a40f58a9605fc2cf930b255a1612046c00d0026330c04680b5803a33941fe8a68811b00340098cc30a1603d4046849b0c460c141fd854e811b003400980f5011a00e46618021001e143c285855102a2074c05a82b30b0a4c4409740b5807200340098cc3001e0494a2980b483a700e400980210a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x52340f69312832b0384408882d106a2af442188bf106105ae01983be8277091c12a8952801f003c0068069093a038424c849b0902004c2d880210a161544672813b08e6052c11d81cb02d60c1c0c9817110da233c40a88ad058e095430280c30f6a3f7c7dd81972605061e3b48d9c80e308ec4088071104905d6038888282d701a40068021093612642858551002613ec27f859a82770034034849b0932142c2a8849d0026008427d848109fe16c42cd81930276228445a88cf102a232c0e5825507e21caa09dc06909fe003424d84990a161544009802109f6166c24e8ce519a608fa051c013001a01a424d802109f6126427f8cd3093a003c2858335027605ac051855119ca07f4285855111ae245c40e89070ec22292051c00d001e0084034801309f6126c24b85cf0b92191432c80a3093213fc285825f03da060ca4d854a82d704ec02181c282770034007802100d2004c27d849b092e173c2e486450cb2028c24c850b09fe127409d815fa93a152a09dc1ff19a6113c09d8ce504be523209dc50b066a061409d805f03664d8c183819302be46646fe90fd0dee42ba0afc1850a160cd40af88a111c623b440c82f3047a0c4400594b31b81057e285833502be424c6ce906520e242240ce8195067e220c4bb882d0dd613ac96e415f83363f1489286f71b8d04ee0c283710246064c7708f0503363b32051c4990a160cd427f8cd3093a126c02c801b08da061430580a301ee048c6a68d41033634f2051c499093611b40c281ff09fe334c9b192450326085c6e98453013101a6007813b008601a405183050812070c07b41439322221c02387f4822f21c447580470fcd028e08b80698276010c0518069002600840068cc3060a13ec1fe83fb07ee00f400e81c3114a235c48489150fd215ac014856c8277028c0348013004200340a18cc3060a13ec28583fb0a9e0ff400e815f0386229448a89070a6604ea0afc3f7063a142c1fd854f07fa00741e88ceb02be22844ff88e282bf142c2a7801d007a33540b5815f119622d43f188b904f20d0401491cc82bf0c742b6909f02bd05ae18e850b0a9e007401e875b02be11842b5880482bf0c74287850b13fe25d20a1c143022f028c03480130042003c006850b060a13ec08b83ff080600742a7805902e2070c45241178a16045c02c9583065201dc039854f02be05c4450415f8a1e0e04285854f063a057c0b888b882bf142c2a7811f0f7e15ac723898507320bca08fd09f1d2d045e28783810a16070c46b890b121224542b5817525fa0cd41ab8117023d050e051806900260084007850f060a13ec2048179080a100402c831d0702070c08f413d916e06640cd8e1482472284471813b036e0b9a08fc03d114a235c48484610fd1028e182800f036604f402f81231da201a40098021001a113c28584fb014610041ff84030a9e00740b881431141028e768850f0a160e0408f803d00fa101c19a831d1e1a3b940cd80a2827b048c0d980130042003c18284fb08220ff41fb803d01b6047c25d85728247048c0dd81f700260084007830509f6440c0cd887103d6012c1fe88ea824707dc02181b300d2004c010800f060a13ec09183fd07ee00f40f581f108b1048e7e281f70366142c07b81fb080e10240b7854f226901a609181b3001e0c1420880db00d212ec2b984bb01b604f404e912e827b027487b4069801e048c0d983050822004c01084fb00d20ff41fb803d023e07ac3b581f1216a067c839411f8366047a092c19903423b8a034c00f024606cc18284110026008427d800d00d2045c1ff80f7007a047e7688f0d1dfa12d422c4069824a003c09181b3060a1044009802109f6142c19a813d00d205d42b5815f036603dc0258403110d01a600780210026048c18284fb024a04f40d9806901ee100c4c8856b227206ec8814069801e00840098123060a13ec092813d036610440348403132215ac7864069801e048c0d983050822142c19a800d0026008427d812502d607442c480db07c2102c3fc8393077a008c03486af0f3211e40d381850e9e061c00d818318ca02bc08f82fd05064fb472a41a783a214ac2c74187830a2ccc00d416b8a160cd41a88478827b142c19a81b3082221c447188eb00963bf47868ef7027a100c3f3816b1dea0d440c38f010122149a0b5c33f067a0bc209ec31d11ce0e2c77a4125801e048c0d983050822004c01084fb027a05ac092854707f6102418e80f7007a3b440a1838911cd04960d98411112e23e44cd81a707fa00f40928804834f26a4025815e82d706cc208935d0802100c0b588f8827b004c01084fb060a048c007800d0a1612ec09e9565034d04f60d984110a1e0e0466183fd07f60c7401e8897100a266c02283888247004c010800d0a1e048c09e84bb060a13ec0da850d122906d618288d7036a242cab283fd12121fa401e856b108906d6182850f0a160f041c081a787fe0e9a09ec0210246235c009800f0a160c1427d8411027a101c201840907fa242448a890b066a15ac0bac175233e0f148d5417582863b3a09ec41111ae04f49ae816b81ee057e76881439e1a066c772413d8fd2235c01e8909024b00a43b541238026003c006850f0386078407a81c105f608d40c18657060a560c194807700b251ec23e40fb91b6206405588ec81c3050c0a388108073) (ReplayFast.packedGroup 6 0x4bbc1b6890310ea03ac48b881d1236030c2eb82e3200900b61198003005a010c04980ed001a0d64482890706fe2074143849306aa21d424d8497122e243c12a8389291a14aca2a891b271e1b3c34a86b70e62181406c8429068d0e26006958486ff010c04980ed001a1274182835507f60fdc1fe8137020603f448a801d0fd20a14489884f0b4a099466b828b101d0d66049800d0a1e0154029801b003a12741328b3303c2060c182829b08f211f40e083fb07ee0be416793c512ba0414a5b82190cc221dc798806f124108ce016800d0a16005411984ff07f60fdc1e983fd08fa0c741ac93ff01ea17dc1a2837f0c160d7a1acc00d0a16241448389030fd256241af8345000e2072119c015001a143c182849d06b208cc1ea846f06ba130c1b68907103a240c197800b000e22943f481ed2b0a06021b6c00d00aa0872119c305092e127424d8015005a08cc482893f00a60db2119c305092e0d6423f8419093a126c66980150126040404c8389030a08cc02982cf072108ce483881d120654cc1198282871311b417485cf025224021acc30509360054016800d0a1617dc9ff958912090056006823b0a3617c400a826706b20b34142837d85fe08da00ac50b07a20fec1e98014805b142c136835d005a08ec9f685f101360dec1ac83d107f600561fe80150a96032c305837c86b30dec9f6823b0be2026c006932f060a120424b847107120e3c1ac82d505d20e46305875d06f90e3e11d85d30126241c48b881d00ae1fa412a813707e6001c11b927904b203e21c4c043012603b4006805300a20224483891b10ea243c0858105004600cc9c784c312120b8c366837507d6133c3a1839c86f74fb411d85f10136174c006932f0086024c0768287003e006c3e0825903060ff467a8917103a246c43a852b2abe09549c793fd0c05026e285849d0a36096c182807707f64a2c00e402d84da0d74049800d0a1600b424e830508f211f41fd83f707fa0dec481894112a225143f693ff00aa1a142fb8957021621f41a284ed0826000c04d894a86f70de41149156805b09b41ae837906f60c1414d83fb07ee0ff418e801b06fe08a41af910f20f6450c8a8860b005a032c01e8e7286ff006c2858903128220943f680f5000e22b42a782e71bd10dee136835d06f2126c24b837b12062504412805305d2006c3f69349030a001c1bec1931bd10dee1b6805300a22074061887486f300347f58fdb04ee403a1b6c01b06be182c0c2846d05d2240405e85cf02510d7e6e782291af50d76049800d0a1e0f5467583d308de099c261849d0476042c02a8051050e241c40e89030fd2001c19743598a161f042fb42ab855a0aac09c429987f60a621aac41106090d46287958107a2100c02d40c5818a204a1a7c14d094218244b0930b11450d3628594a10bf2053430d860d0c120c7ca46930b04360d2601780a6868754d42168838818b258c06288808667204c4ac80070fdd0cc698a9245042d0cae006902d04ee3f8a194c64d12210c9e9f693e28637083c6b28d632b16358218bd4fd128d0c4e07d81b30312207c186c96101562482185c50b0a96006c0c281930c16374a183c50f2b02036a179cee906090bbe2eb90d485d3142c2a8808d01e90826285854b0aee0822172c5d71ff10b8e484890f0622241a163c95f136218a44d742bd8252248214ec1990a750a6e1e883048533102402d4297835650240d642939a9236b40dd8dc2850f014400d42839be2034c7c342818642337c18f41138d92044a0b0c525274a058419b427fa02e02548b1427b812a3d920c5c20b115504f66de8d430376369a092c13d1c260494764416186b20c120abc3a902c20c847468448805b06641c6818b0dea1bbc350872523ce00b4189800902ad09e600f808884eb06641d04177892a044c95286c302ee50ca139d0e3095e4362125ce31250e38ca11fc55b045609dc0b2423d894610da11cc2cf1139000645388a5000104ce2758132846b124c2448bc08463100c041420da7ea130c085402184520082104c551293e152a0fecef50f4e447a0fdc1d5005253da0fcc48f0d5907ce0a4887a83e30a4c3e541df8882533a040c44b010100561fc8014837b06f476841d387be077a086c3fb021903c611980f083a313746d741b7891e293a0dac34f2ab9069eaa995148343100481e419f87e612e201cc41d0071067601184b48337122438c4197883a1c2205dc2c514e1028e17182e880d306b40f3837a804308b48704013840a3b42007c403063e0eda006c00d002601a424b849b0b9e003c444800f0146004c00680690936125c2e486450b9e008427d849909fe334c24e86170132023437680610c1602ea046c08d003502ee0ff846d00c24d8c0c984531ba5003e0518013001a01a424d84970b9219642e7802109f6126427f8cd3093a1204287800f11ae245c40e890704aa02ec48483b7077e0dfc0118197042e027c68487e907e6075492f4197920e207412f90c519ca229407c800b030d02ee00680690932003c483849d103a125c487849b0026173c27f8cd30622065c1f1825f218a339405d88a4832f00340348497001e243c2678499120e0c4424e881d0936245c12a80130b62027c30b93d90006002c03088a4801f028c009800d00d2126c24b849d0b9e008427d84990a16003c12f80610036)) (q (ReplayFast.packedGroup 6 0x141473a824b1cbe08a46cc412d80e200b400a81b300861564049800d0a1e06d4096849b0bd20c1414d8ceb08f20d541fd83f707fa04dc0ae818503022c0c30383010b0600f410c8661050a374403787eb105e24ec2828921127a236c31481fa82bb142c2a7860b04260ab41ae850b0a9e084c0ae835f116a0cf46f242ad928222b42998950825b01c401680150366142c2fb80610aa204b40ba81930427374c0cfc0951b0105d600682990b420bf433d412d8a1600b40308551036a01c400a81b30ab2182c13983fd00a2099c06a80eb116a21b406184772a6503ae005842f0186220a06ac50b0aa220b441f90c7102a14d486d833f21d101c601680150086142c1b683050902126c24e849701d601842a8819f0426091413982c101aa01c440a40d580c209cc2858551012603b409d8175118221b4061812d0d9e1adc06a809f015623bc4544175801605d2139d52b10490916285855104d64d0c456419f805a0db4182849b01d6018424e801500861564028860b048a0c8c13588ad039a067a135c32f2771067e4a08953115a067c3f642458936142c0308551092e1274049847f083203fc04c831b04ba085c156813884270db413541a1823a0a22075c36d060a1274016801503660034143827301d619dc17040eb85f2142c182849b093a52342a5801f02fa14ac9778003092e1204021809301da0b4c075812b042e16c42e4809f0342065409d80d90d661aec94787b30c0a27649c7889881d70c1424b849d09361204021809301da003405e85cf25aa1984083825d0426103425e80eb06f604ec06c82450d660764947938f12ad09ce1b68305093a007c016948d02fa14ac97782870006125c24d84810086024c006867905120a2c13982a1054e0a94083825d0426103425e80eb05ea0b941bdc83500720652172c09301da04ec12292a503b2214a139c36d060a1274143826b8126042c1098273097a0f5a122c89910f2223c44d80ab0f49084e006850f08fe0f54261402d81260bec17f814d071200b40c3836d060a127424b8287003e4bbc082825f017a4b520c3c00d0a1630ea016c2e5029a06d4016883f104a0e2441482fb002a06cc006867906da210c18285d7092e20d40c3825f1042173c0fa85b722f1061e2858551218e20542238db8805b06d41c4814d05fe0c0c00a81b301260034287850b048a09ac2a882e5005a0db4182849706e60264a11821304f206a402b860b01fe106423f93730296064c9a6818686e7083c45888ad0586035a1b6c4ff07a611f2016c24500590b960a6850b05f6003461d402d811e027c0a6850b0aa20bec016836d0bee0dec1b9952b05ca233a1bdc32f22d622b21b6c2fb05df003433d42e5813e00b40068679065e235406982e4848b06d41c4814d05fe0bec00a81b3001a142c0c2825f0a56152c14c867b060a17dc2408497017a173c330824504820cbc161827101a63fd2161d52f28c6116a120c2ff001a05342e78661071209044a9893f123a255c4a58955051a16dc31484d10f5509c6006830d04e2247449e893b045208ac314903284e307d4055894a848b00b406b893f12422584055903681af00b47e2800d1b7609dc7eb80d31ea900b67e38da701a63d1a00ac00d0a1600b4483801501ae06d440e82711206091416182fb029a097c1c489171202241433d81f5123617dc1774245920e142c00082450016126c18283fb122a153c2998db0858700340c082fd060207b414287e9120a001c6dd8da684e308ec9f685f1297e0916483850b0002154407c800b1b6108be1c484f881af00b44838043012603b400180d7050e207443a849303b20dec48141d98586030c537906e81af000c0168043012603b424e837f060a24141bd83fb07ee0ff4481891512121fa400e868503ba361c0a48b330d521a5c04f91ff0e364cc448080af109d005600a844f078233fc0b380b5089e0f0400a8cff02ce4bb401689070a1606d440e80d707fa014418288750936030c2a8842e81af002c2498147048a010c049800d00ae1fa409b83f303b201ac35586af0d6e035c114822f1bba36f465282f7051609c41428904805b005422783c1001a142c9ff8053005a4bb467f821f02ce00740da8619065e17dc24d830507f6153c8b58229085d00b60298015064600b40da82e90c160d766d38359812a35ca174c18503c20ba41a3c14d030106d628d8346805b014c02a800d27fe024c287835900360074136849d04ca2ccc0f08105060a0a6c23e95650306506ca5b811b10e61ac41fd887726ea3cc43308dd10a0a396c88e838d1d390056006850f005a3f140da823306ba0f5486490ef04ee0d6401681b504660d7428783d500a600541a38dab01ea182a1aec4ad1f8a0f0400684c304e64324877948721c909ce2378cea84670154049836d021506d60168093001a142c4838273002a240c1a3881d06ba33ac1e98267036a4de424d86770466245c48d94230bae3d4c7ea80d31b710d767e48dab0186001c43a80510fd10d1e006850b093a0d143738ceb08fa0bec61d4273805a3f140068273093a0dfc675890529624322139c02d050e4bbc208835519a608cc86480951f9108ce24b800d0a1e0f5423780eb09860b8c489827321ad00b6006850f0a1608cc01683d519d60f4c2378267036a0d749bc849b093a5154261823b050e) (q (ReplayFast.packedGroup 6 0x1adc17b80d90516027c142893f1b4a09bc33980d6814b00b400f8015001a142c9ff8055269217ec1a1826b055a3602016c1c30059026e18285fb0c261284135930b0436020668a891c80df182c00f85ef1aea35cc3e78d38805b00b41fd806e805b007c016860b0a16005419b800d0a9e0204109814d00de13fc1fb8621063a026c052822f046e0b5c19480c5027a07f46dd83191b81029628585fb27e60d0a04dc60b003e17bc6bd958b1af101be2858015066e0f72016c50b002a0cdc1fe83dc802b024c006850f0a160054016806f060a126c24e84970aa2007c04d86ed014a021c1b8942305fa0c040f493ed27c2064c09f828500ce173c109810b0cc209cc0a5857f01d60eaa04dc015005a01bc182849d003e142c24d85510c1602049a4821301f204f404d80951ae9026e09e831906b10206305801f0a1615441858193033d01be01680150ab2024c006850b09fe0fec1fb83fd0242153c00e806f0c16026c01d8081035a11a415881a905fa4d3a04dc02d07fa156400a84ff07f60fdc090806f0c160074285854f07c2024c006809b00460464a04803d0322043406584690de206ac09f93e7050a0c0c9f0810b2a52174417186231a2a0a4c0c98927071637f2065c00d01961982086cd451bc236a46df8b531b29032e305801d0a16153c9a185b10c16003445a8815119622e43f1849303ba0c4403688c10d561a242e086951152064ca9e88ce813700b41fe8559002a13fc1fd83f7024201bc305801d0a16153c049800d010206b443b82af0aca11a417e93ed25aa04fc142810b0986104c05e89f509ea05ec1854081a6860432037c01d0a16153c049800d0a1e1b9c1a28eff01ca0bec18182ff0712064c09f8105296e08f40d485cf0b06198407d873d1bfa3c148d39133215e49848c3402d802a1564049800d0a1e142c0168081093a09943e4830507f60fdc04d81210196152c0c182fd0602079c09f8285007a160c0858105214a130c43985cd01f61cf40378975124e264c4cf899d1336122c26883a280df427c03788da81970994373800307ee0fec0738093019621cc08d81190a0609943e4800d0a1e160c85285d1264614ac0be8289056e03ec39e8111213e42e484588f911b61f9c10182012551048618280930a1e0f3c6858b4e82232514493939b13361fd41218295255103ee28785830a0a5342065c3f707f60f8404f82650f924d4c05f89f5243e11a4221409b893a0c14049800d0d62477c2098479079e130a040c0150ab2024c006850f0a16020418283fb07ee0ff400d9243030a032c2a5803d0b0605340c082fd060204fc14286630216041496a809b082655fc902409b812604fc085850b0a9605342878583007a0034985860708f619e425e8dd10a0a1ddc0b18e9d223a427c0f582e28103005404984ff0936125c0409423017a029412f801b00c1020604d84970936120427f802d002a156404980ed001a142c09080610006523400d808d0a56152c05280230cee05449aa813f056e0be410b85cf0cc202048ef825d029600fc17a8f9d022215940d086c0810301d42e7809301fe3414019841908fe0504191808101f6057479e890f137e26ec41a894b1056072c2eb925882bb0c4c40f890f01562402040c0810586207c4a0894502760fac9294151801a026c24d812100c2523433b801509fe006c052802302fa14ac0468003092e00b42ac812b02ba0be410b85cf0cc206d461e8d050832029c0a888a3210e068c04a8cfa836b125c24d8481012603b4006810704ba052c17a837b0222068609d80d882bb024c006828919ae0a94083803f02971b2c23791a28257024c08282e10341048604d8497090213fc01680150ab2003417d8303248a0e2412f813f0cf2048404381850a560904135812d092e126c2e784ff07ba04ac23780a6825b241c40e80070fd104ae0de80db03ea058a090c2ff001a125c24d825f0b9e19840498389020a4b54922830309fe1564287801b02fe34140198585247a0f74237814b014e13dca5e85051ce2036c0fa8944813713fc00a847307b900b600a850b04764fb42f882590306152c1fd82a8802b024c0068015036600b411d93ed265e17c411785d30136048412c8181046e000c03d828725de0be41aa810b020a120424b847123464b5404f930b0b6206543e689d9113226244dd88c713390486016823b0be24fb404d80150366024c0388305092e02d412b823705f204dc10b8057284609e205ac497003e02f40f240718a16154400f83fb07fa064c3058212805b04b405a812d000601c42e9802d002a06cc0218093001a142c09582990e26512432e83050bee14ac240849d092e11c433d828725de0484ac4859f05f20dd408581050aca468c96a809f261616c40ae882d104a20fc41a82490c061ecc418874904f9057604980ed0f9a22640ec895282b7207c3e685a911f504ae096802d0a1604ac182849b093a152ca46412b825a000c038802d002a06cc021855901260034287850b07c213fc1e883f707a60ff43d08411003604dc073867b013e17dc095862303064af418081e701fe4c1c2c182150cc60ed2095c50b0bee027c1fe83f707c2000c049850f0a5605f430382892812046c0ae8cd702560a9c2c1821504c601bc282815a82bb0ff41fb8093001a0424209870f017e11a43908dd1042a) (ReplayFast.packedGroup 6 0x265c4b181490cfe0b1403889b3094602cc36a83051262027c05883fb04860a3443089c309ae01ee0ee924c80e320044bf83f3132e0c7404980ed032e133c188807111e2079c034921f035221dc1588565126221841cd89c680e319fc0a4800d005207541478e811cb23a0c334822480ab001c02082650f9200b42858015066e024c006823b27da1f0411782370ba617d40c08183056e0be416b84a926521c4c001807b0a564f141828105038e52dc33083e107ee02c443b83df08d203ec1ba8dd10e7a02040cb807100aa25fa040c7fd005223b2038c483099e0154184898e80ab09f41888744808300b40038015009a015412d804080ab01c40168015000e013402a834480e300b400a850b0bf6001c02683370aa2076c03880e5060a506c1fd824503260d9404a902080e30054003802d009a015600e83fd0609013628584a91412128c2a885f5063e08ec0ed83bb0c72037446289c512fe26cca6985350b9e24c485981a31f3100b6003801505de0b6401684a9001a142c017402d800e00b417782fb00830c141e486e6805b001c00a800d005a32dc254867b001a142c16c802f8bf219da016c02d000e09940b3800d002a024c28784ff07f60fdc07382ef05fa0b7c08294b7016221dc20b8583214a03ec13f873d012e409c7f08ff31f7a156c1964007809a001c016c2d305dd001e00a850b00820ff419b830507ba013411780150a1617ec003802d008207b40c18181005e0a1c1a1806b03b61a4a026c007005a01040f6818303020ff4017801501260034287850b060a0134038823b00aa0a240408287021604148d18705056601ac2c2815e80d701c411d83430942184c18f930b043601aa040c1ed027e4fc40df812a80e3142c9f74055809a01041fe8007005a07b40c0850b002a0cdc049823b011a0152035c0a7114608444d9894b0bbe26fa02ac2e1026e0f72026c04107fa0c14017850b002a0cdc006900105de0b641a686768083001c016850b002a003400d818105fa4fb4a328007005a006c0c082fd001a0c0414293ed03de07240c2852b00c22c0c174802f0a16005419b80930a1e19e4020805327c247744fa941b044616c43098581060a0fdc07d8dd1009a09ac7038d831bd6119c4a6404d8a160cdc006812d06663a7488e8397009a263c4bf898b12820b042ef81f0809b1fec19f8cd48083006c020826b025a0ccc00d826b009a07d414680550ff606247e29111222e278c7ec4055931e48b44bf4041809a240c4a08825127e1fb44a883f3049a0aec14691fc800f00b400a800d0a160bec0a682590712097c2fc867903b601543ae804100361d3c2958053000e09ac6ed8e0f127e09dc6e54007825a01ac4a08825000e1fb2035c04d00d620e43ec883f1052073c038406b8a1617e40358007039e25fc4c4895900e30a3492d406b900212dc0638ff880a7006c48e892310421fac003826a808300b40298015029a096400682fb0712142c2fc867903b6097c181809300d605fc36f80872b0e01446d083431e563fe48198fc3040a0102035c055005a014ca024055802a0534016805304b2003417d850b0bf219e40ed83370a9606141ee8287068640aa029c14d0a1601aa017c02d0a16014c02a802f00d70fec1fe83b0805f014c2858015005a015412c85f904be00bc20d8093097a105c19b83d9060a1b8c219806b04d60202035c38905fe024c97782872451015602980150836024c25e802d0a160cdc03092eb0035014e017802d002a0034287814d0e260bcc1fb83fd0036060458183010b0600f433180fb1baa02546c1402f802a105c016850b001a000c017814d0e260bcc0c08b0307ee0ff417e830127da5194006850f0b06198c01e80fb0942053430f843b25aa085474b402f805a000c0c280150836024c25e850b066e4e0c2a5402d8a16005419b8093005e106c25e802d25d6182a016c02f00a600b400a805500d60534179823705aa1042035c01500a608ec006850b289d015600a802f082e106c029822f047600b400f8093001a142c09b805500a203fc11b814d04ae154403885f5016e0c140ba843303260c2c68a8e051b8e010613b8920805f014c11793ed047600b400f850b002a024c0178041021608cc09b8237029a15442fa817503262432020c015005a014c11d93ed045e00bc00f850b066e003426191a305360c74a27814d0c1a128430482132616086c68a88a905ce248a017c01f0a160cdc049800d0c160ff40288089060a0414a5b811d289e053430684a10c12085c017892300822082029c02d0086007c2858015066e024c076806b07fa01441a18053085e2054456886d046a076404d85f90bf60bcc1a68cb68137005446288b50a160cdc04d85d9119e0bcc3b6409ba0420d048064053802a00b403580510686014c1fe8043003e142c19b8551014a026c13982f3019617fc32a85bb29fd032e4628839001625fa04dc3431af635cc04d90c6814b142c2fd860d196d026e6b98d75012603b41358d89115a240c4a6887d08c609440dc94bb033501ae016801f002a142c305806b0aa2153c04d83431b09026e1fd814d0126003428581370cf6026a035c60b005a010c00f8015012600342858729014a015c09b94650c16013400f800d04d64fd445689031282255c412916b039a094424983f30cfe0b2403586ab0d5e)))) (q (q (ReplayFast.packedGroup 6 0x52340c2820f06e62052056c9f5000e024c00686610cbe0be418082b3054e0ac40848305094a126c25484a1165e105c18f825d0986406405681c1010213f47cf40a99a66378c1c68df4814b142c2a781711169028e959806c81370b341424039807200b4496408d84b20182040c92d1242240446d81891e7901ee0b88dff23121a2c8cd405785fa0c041424051801a0a84142402d807253c42da89ba804f3d8488a820520e900660069179239609dc8a040159262248449689010abe24f449d8039057613440f84007801a142c0038cc3002a08ec30d944e802b001c661850b002a186c2fc4015800e330c0068015005a129433b81da802b001c30d8027002a001c6618019005a14dc022804102c20d6c078844704d501167ea8fc3005e05bc1b59020805b05cc0034019800e0fe40168305004e059c00384a70a6e0dac1ad8019205600542ff8027000e330c216922f00a205bca038710805b009c4a982530d06005400383f91986024c076800d005a20940a38305093e14dc4a5802f085a4fd44ab8045127e0afc02a894f234603fc379885301520a440bb924c80ab18b420791be808b024c006810301fa452405c8816805f3f547e1816d1b1100b600383f909e1009e00383f9060a001c6618027115a00b401781db2056005425380c1104900be1fc800d196e005c33c4027802a001c1fc8cc3001a009c9fa8305005e40ac29b84a7018e2054020816106b60612020c7ff0bfd00be0ed85df005a2352013c015000e0fe4661800d0c360c14253842d2056076c2ec8679119e005e17d82fd002d00560038cc3001a142c00a89c90c3600ba00bc18106d6060a00ac0071986199c00a861b03b500560038cc3002e231400a850b0cce17ec1fc802709e200a2013c9c1012600340849149298224c415182a711e2271c0a986272185005e00a80071986142c33385fb004e00b40ed8029094e005ca44402d829a51e2014c9c10a16199c2fd894d001a00a44b1862d22fa443411490328053270426f894d058a024c07680fd06862244a828130804f0fe4049800d021253041c483010302060c1b58304802b001c661850b0cce17ec4a683f90c360c140ed84a7093e20e44d98015017221840548f752a5e3d4a00ac50b0cce17ec049810101fe258c1a188911fce544c7fc4007812603b400a8007005a010413287c900aa009c02b938700f60c74040897f100227244cb88f107de00a4046810302022244430950f09ae028c02180450191023613287c91002265c014867f07de052428783831382391c26f84c90e8e26cc90486d50162000c04f86c510c102069c3850b0bf609943e483370102255c4d0898f101623fc1f584850052023420d81ae811b024c07681030202227c43584e7019e32bc8f54081a70e142c2fd82650f920cdc049808d0bbe0204080821510c6398a040c41b01010236272867f063a024c076850f12821fb44a288dd090a0fac0a4802923d6214c04d81010e8e0e0c72340818bfe177c3ff902a80af015c03dc3f7060a0154003804104ca1f240168015001a12042548a090946532406e81db2346534c31c897f100227244e289b3126227041f981490cfe123426384df2539015e0138007008209943e4850b002a0cdc049850f26a600f407e81010232559c02b83832aea039a013c055000e010413287c9005a0054049800d00f6009c9a99409007a0464a8481e700d2039c36a93290b9e060c2b2848103b619842958639138e271449881350ecd01ee02a8007008209943e4802d002a00341fb8305090212a450484a3299203740ed91a3063e534c31c89c10b9e25fc40089c912c626cc66283f32475009e01680150a1601542fd8007008209943e48337063a0204013841d082e01ec05d80a50fe21fb418885df011902ee2ff8957131e16ec188914f04524012052c197017602944ac40bb8292065c1f784cf0cfe13943b887d50a1617ec19b841d082e17fc05289410bbe02ec3438277294d0296272867f266e1cc41f7850b0bf60c4405281db011b02348a740a5868a09a4001852b0695023604a900480f700b400a850b00aa17ec19b841d082e17fc0cb8007008209943e4800d0a1e25d44a287f512ba26841f985df029248ec31c8999060a130c14d839f12121c0c1148306804f020401680150a1601542fd8007004e25144ae89931342177c059892703ea0332013c081000e010413287c9005a024c07680270fe2202c3f787fd090a0fac33f84e501661b5405887eb013e1f74146814509ae10f2013c055000e0104132802d012603b40a4808d12ae26fc4b884a301661b5405882b9060a24f404f886b07f607d4121828d004e135c4ea8cb300f50236040802d002a142c02a85fb000e0104132800d011a135c04d85df0c72039c0528855034a2174343868903ea2142052c0af0162258449681f50d0d026e4a5885301621b52046c08109ca19fc02a80070082099404980ed011a25044a588270daa02c48ff809f2662214a046c08109ca052401680150a1601542fd80070082177c1628639060a0fec046895912d612141f6408d84ca039c34381f5011a02bc058892c811b0994073809f0dce000c1f7808d0166487c47686c510b90236272867f07de248c42884850522549a040c02d002a142c02a85fb000e010413287c9012603b4400894d1392) (q (ReplayFast.packedGroup 6 0x8ac1b240d58172142c00383350bee024c076800d0b9e097433082c305160ac44a3882512a6255c4a58941123a214c46e83e502761a0c27485b70252134c0fc87db0f6e054c96c8f7e818702e406180c904ba3c6404a8f4681930aac12f82168187142c00383350bee007c12282730c16030c02780d701a901c632280eb0a16001c19a8071001a421483b90c301be09dc49f40718172015403880951ee901c605c825d0556085c12f801f048a034c0b6881480ab49ec7fc4011808e00c40ed8091082e001c28583390bee002c00b80cd012600342878305027e120400884ab00e216c42e780c901fe0e1421c8029008224fc4ab894b00aa253a014c0291391032600682ab0cc6001c049850f0a16042405c84c3042e0e040ab825f0afa15dc2a6836f1112000c064902b237a46448d28315238901c6006866126960acc05e87328023076c28585f7001a033c2538661009a0eec31c830105fe0acc1588183002250ac4b1894d1366272410480708123011c0188cf503b6142c00686890bee005c06680d920663f9c7fc82771242024410840d9808e00c467a81db000e142c19c800d0d1217dc00b80cd060a024424f84a30cc20acc05b804b00c61b7406c90d520da081c88440d9858608a48bc820b21090306003850b067200347e285ff21aa443413b89628123001c2858339060a077c24f84330096018c36e80c122d202447ba40c1800e142c19c903703ea08149d9896280c74034876822922b5012e003850b0672247418b8f8722b6081484d4047802e00c42858237008e33d41b14047801a0bfc12b85cf0cc1002e00b80cd0062024c00681050566198418280d919ea173c093800d0126033408282b30cc2173c06c849d093212042d880070182011c0618063001626b42eb89b08017002c021804b03860222031c8990bae227a005c2b900c6024c076813327fa002a061c96d0bae25c2031c9890bae263a005c50b000e0cd404980ed00c620fc0ec8003001611b40c288ce80c7024c07685d70492181442180c303b20d041bc404781c2003404980cd020a0acc33085b1214a001c0768947104a254c49f895710fa252c4a084e902761a0c1f2804727161b3c94786950e3a1814267852f01e1011e43e8007128e010c0238063038a1fb2060c50b0bee003404980cd020a0acc33080070b620304256864501d603944a3882512a624fc4ab937b057e1ea4913920281e325142bb895081d73f5404a90d481cb142c003833522ee037e006822920663f9c806855b0b5a09dc31785210f7503662d88007012603b4006850b0bea08ec0ed80cf068640cc7f38ff91faa09dc4b6882912c624fc440895f26f6138c11393fd0261033e25380b107750336006945a8183024c006810702160acc1424017802e0c1205fc24f045a3af2057c8dd1c2e06647724013800e017c48e80630025022648d89170bae240a022c22d005f081448e4017817e02bc00682f90cc2198c17e82fb0062001c049850b002e4de424f849708821a24219802f2032130c0858239059a0b4c02f81d329420d0c0ed8fc3201a1174795402f815e02fc0498017092e003417c866108820bf417d8031000e142c96a810504720b34169805f29420d0c0ed808501ee3afa00bc481017e02bc00682f90cc216c417e82fb0062001c04985cf042e027ca118017095600bc042801b030211b4305804505ba4cbc07b88f30c1d011617d82fd00360604305804505aa168409740458a1617dc122402f815e024c17c82fb0062003433085cf042e508c04f80bf0b620bf415b800701da010c02c805f01120b5416e8003291a14ac10481950276036435986bb251e1ecc30289ad0266226200bc0070a1614dc24c8017005e017c16a82dd0bf60d0c0ed804501bd00be00382fd010a340c01782dd05b203dc1a18f031d7100be28585f504760d0c0ed802f01bd02fe057800d05f2198417e82fb0062024c09b8305017e030424f80170b9e458468140c185ae00c416f80c103b6001c2858339017e003417c866305b6024c18285f705a204dc057866105fa0bec255801b291a11043448433010a152c104901922e6130c01f93c7227e001c40f85c300520f9c4a3894506ee46ca064c15b1ec5030605f8093060a04dc057800d05f2198417e82fb0062126467a801b0b9e458404240bf801a0be416f850b05b6024c18282d7006217dc1688137015e198417e82fb0302021c05f8499017502fe0c084810a1617dc2d880070126143c19c81db0176127c29b85cf042e027c05c942310ee03fc03383850872550c05f8005217a20040b685fe817f056c6e540bb8c160912057c00d05f2198417d8031015e0b7c182849d094e02c4030804c815f003417c8661006202bc18280b189461802057c2fd05f6024c0c08305093a128c25385cf29a602bc02682d3020900c68eb891f006102b6049800d05a60832009c0131d4d00c60569395006102ae2858007066a09ac18b8d7a806303044fa80ad0b8202f405880bf25aa0034331814d0c4252340c280f3017600c411d80530c1609ac4a580ab104903065a880ac8063143c01980310b0502fe0568b5113ea02b42e0825d060a02ee05e814d000e126c3098417291a0614107823b118a20541f388ac816302b42e089f5029a024c15982a7017e041418284a509521824309825d298e) (ReplayFast.packedGroup 6 0x76c01482cb0082097c86289531282007c13988ad0a6a380a00ac013002a0b6c005850f000e0e1400b8093001a142c182818727ea01e401883390836076c07e8029005a10e424f804100ca48bc0178052802b002c2e58013002e142c00a8305006201d6a508039008b097402240318902172c003800d0a164fd403c83390836076c3999241021e00b409d89c5138e27244308931138216d43c740158026024c07e800b0b96005c003850b060a120400a85d30bee17e4a50826708e24fcc22780390502016c5a5802702823e147b0852d1e8a3dfc937815a802b024c07e850f000e0e14006850b27ea01e419c841b03b600a40168439093e01949178015040a014a016c0070a160ce42e5810f07ce012a009c0170016001c049800d0a1e142c0168385020e042c10e8389054a0b2c14285cb05a60b342fb8013060a01e41a18439006d004e003805f0112036c00980bf045600d488281f6804f086c040815d004d00b600b800b005a33d42e4821b050222541828039006201d412e8007001a143c11d93ed016a11c43e0808d0986017c00d83810066021203ac21f0a16001c19a844f001a3e147b08f511f4a3d147b98f7f294614842ad82771f2e05942a88ea90f82017a018c02d19ea002c00b85c9043600e401880459e5202547b940318016005c0168cf5112a0c1401885c90502086c01c800701260034287825d0202026402284710986029c1c0802727564ffc0ae404584360064022808b00ea086c1158277004e247203ac0af1f8900c62e4821b007212041408075000e024c006850f0a1617dc0a792f10062014c04c80971f8a442c057c27721a502661868828812f006404b808b81163fda04bc22b04e22092022c00d22f640c402290c080a7142c2fb85c90436003402982c312a6255449f8957123a16d43148fa480a717240068fc51ea23d1c7aa8277245500c610d84ad012609b4080825d0062008c02982c3206e3d1a029c007128e25544ab894110a60a7c26c84e907ca48fa018c031012e014c04a8f3680a7014c04a8f56812f086c7108e250f0e0b0c48e405384f61de404a8f6880633c8c78b8f1b1c361de478f402d802e142c0168031068617e402981db00a9014e28585f9012600349b381050cf60be496a40318126142c029402d8016005c0168093000e142c19c800d006208bc11d93ed020a17d4a61811d05b216bc10d810f051209642a8801f00c210bc10780c50b3a034c06b8da50dba37a48f1916a80c3086c003850b067222a46c581288063002c00b802d0126001c2858339068617e4018810507124d9c0ed8305201a3cac7fc8fc3093e081447786dc8063142c2fc83430016005c0168093000e0ce40068101023a00c42d7867b05f6085c2e5804706f20af2023c007062e1b7442f87b912ca40da01bc0070a160ce431f40318a1617e41a180070672002c00681db060a40347f390331ff2127c13b82c712b20c944b1402d801a142c2e484170436011c01683430bf200c401b81db09864074108902f23de212c49640378126040410d8007001a143c1069035070247bc02f8033014e03dc751885e805b172410d8417000e024c006850f0a1608bc11d93ed020a17d408e82d909860a241c091ef006e00cc02c924501ee02040168ea31da5011e049850b008e014e117823b020a17d496a82d906f9011e049800d0a160d0c2fc803125aa040417c82af012d00c628585f90436024c082873326ce076a00bc00b01260034285801702360464018804701fe014c03085c9017a4c2c8ee825705f606a444a83430bf2025e038867903b501862d780538126005c02380ff0232002c003850b00a6007c2a8806100b2182c04b80f7248a0b2c05e85cb19ea0c9c2fc84ee812f00346a08d251a8634f46a98d3f1a9606640b7855b012309dc0c64061800e020c670805e80a7024c00b804701fe00c408c811b0016001c02981ed05d6021402f806119ea172405e825f26150186006850b0f820d0c2fc8071206a076a029c093002e011c07f80310232046c04f80070a16016400d808d248601840c280f70606097c29581a9017a33d41a185f91d663ab475887e1040e014a023c00d008e024c01892750215011e04980310216142c02380910bea17dc11b830504b2095c24c80b48123024c018810b008e005c08c811b0016001c285823b060a04fc03c83390dc6076c014809102b201c40e4830300820b2c4128953127e255c4a7891d028e48e2048c1a900e202540324079800e142c24b807880e300348198fe71ff23f0c71d827703322382023c093002e0464005850b05f60bf409b82d705960c1404285f7017a127c00d8061017500c604980170232046c003800d0a1603f40808285043a0bf416982cd00be06a42fb808501ee3b4405780bf1de23b6c1148ebe802f0c1405c8093016e07fc003800d0a1e142c04c9379093e110421a843f002e520c02382fb0712431412f867b0212007c0ed84c301820e0401883871249011ea41800d04321e0417c867b03b6030434980318062025c8b44031800e08a404b8317232d005e28585f529565282008c50b093a4d842fc400b801a002c00b867a8017005c018800b008e02440088305093212742858007066a0a042fb80cd0126539c09f8419095a03fc05c80710186035415582170192431400f824504e6))) (q (ReplayFast.packedGroup 6 0xd142e480130dce03a407183bb29920c7c0ed82ef0aa24fd481a82f905fa0b4ca5b8219010e06a401c878d01ee048c70c82751da5004e005800f068a172411d802105f60e241308265002600e40ed8e0d217e006489d9108804329a40074011801e29a400784f1001e247c007850b0022007e2fc85f5002f096ca374011800e024c00b8011026e017a008c01705aa0b740084017802608ec008c1db0021004e00686788023002c0098011001e005c4b189c5003e02cc2e489b30b66006200fc9c50b9600b200bc00f0c720c12009c0070a160ce44d789c71316255400989d6802300540084013864a1764031401180260e240078007001a017c02d82d10f920c14026801127e900560138007059e10842a04013923e003e00580070a1e004c0a680170042007c38980270302060c2a481b1001e4bbc9ab83050b02126c25086132a821834018878126160efc4ef80fb09ee1e348e4400f80261a9400f8013029a008401381830a92003c009801f004205340138183002e0b441668343060a184c814400f8042009c009814d003e060400d8085000e1c4c287800b012600341428cd7054a160401f802f02060e1400a800e805f001c285833901260034083822f27be0d0c2fd902b205a3f8c7e88ff51d7a055411f4027801a015a00fc021002e004c0a6800b000e142c0138335003e0c1424d84a100620c7c01a804100be08bc01786090c1a1e049858348808300d400f8093001a0b3c10e80510202010201ac01f0126003407e810322920102017c013060a126c010814d13be12840188027003e142c003833501264d541a180ab0c16032c1398083010e17fca1181e3218e4f841f340298092353a013d1d70025008600b8013005200841828093021604240a684a50936128400d948d003e106c18f8b4b0c264c2c0b480271f3d0086014800700260534010818103c207b402d82fd012604fc0854021860a024c014810b0212143c0038385002e004c0a6800b001a142c252849b09420cd420d831f00424c2ca11811b0c12184c1dc93f5047646b42c2859b0e5e374407d80a901960d9413985ff018e08ac0384021829a1e7425284a1063e142c0038335093600342e88061005e4fd411d841f006a04a468a8317008e0cfc010914c806b08ec18f850b000e0cd449688210f1a1b7414188a2805f126c306802f041d00a6049802901fe004c18284a10172129400b800b008a501c027888902d2006c3058034808b004c00b8029012603fc18284a1017212940a68053291a184c10d804480a7002c00980170d4a00a404980ff060a001c287800d094200c42618381094a0c7c0a680530e26060458181ed0b025182029c4a10172129418f80070a160ce40a6804104364f849d186090c264d1c11d80a500ce01ec0b881a72a860cac45840418172174412e803500c23d440b68f44806b02e42e8825d1ad500a600986a501260534014823706860414003800d0a1e150402f83050cf612942508031098601ac1c0948d030a01bc01982308053024c082800705fa00a402f82dd000e01645a580130d4a0534005800d0a1e0c1425284a100620c7c261806b07024d7c0b5402980261a9400b800d00520b641828343094200c433b84a509420c7c0068609069e40c47f282771fed00a600986a5000e142c19c81c305fa0be40498105002e004c0a6800b000e00a407b80850232085c01a8847002a1742014ceed012600a425e857280530b8400382b70016024c076800d1dca3c4c77b8efd04ee0b1c1e1888112e204cc36987d50a7a480200bc013002a00a42d88013029a002c04980ed001a4c2c018821b00a624ec410892d091e01547c98f4b1eb63dac323864904ee3e2c490804100ca21441178017048e08a40db40658436024c00680fd054a026c0534041843624ec49684d1012603b418780410856044c42840558b62086c4968423013a3d948eb831e80a7004c0a685b1261600a49678f42805316c4009809f043600540148835014224b2020c14d0a1e0c7c19084a52756188c2a185808053004c2d8809f002a00c410d8429084e062c009802900631a9420b402980260c14003850b094a126c19a831f0dba460200bc91d12aa16e44a5401589420c12009c00b000e142c00b8013002a0b5c117823b046e174c17f825904ae172c9538305090200c401c8497093e4de42a8801f00c2043c107842f01a6167449c89230a6a00a2018c4810b96174c003850b008200c424b849f26f2154400f8061021e10bc069859d0dba37ba020c00d1ee63d847a88fa51e8a09dc4b68829116205b43e640318126097407f92d5083250b4017849903c900be04780070a160ce47fb915922ce376422f80d3107100a600386dd125624e4491825507ca49e200ac013002e002c049850b002a03fc18280290b9601d40148013002a0c1404980ff2682005c005800d27ea00bc67a825d00a500be2e580070a160ce40ed8733093e043c01b804b018e258c4e289c7005b24c42da80188053004c00a83050902024c07f9341002e002c006850b043604e42d8843319ea4de4a5093f503b60304014880901820034020822912c6271c4e4862922f900a6412895312aa255c49f88530276316200ac013002e002c049800d0a16005410d85c9060a10cc24b849f26f252849fa81db00aa00a48a481088053) (q (ReplayFast.packedGroup 6 0xc1ff8403003613fc00e826501ce0014049873d0446079c0d5400d8002002c00183ff080600742008011001a1594004800f0cc6004c0f081e72979004e2b2800d0012003c331800b0006100400881ab038652f2007c0010016000c1ff84030036007413282f906024c540c1852b00250026000800b00060ffc201801d000e016c0b480588007003c00280010016001c006850f0006070c03b805905b610849668301007a160c33180fb0e79000e00b800f000a00040018011001613fc1f080070126245400c87e900b6119403686af0f320024010803b0232007c2c680e70aca0c0c14b40218032002400280110fd2002c1f080010006003c48a846500da1abc3cc81ad0aca4f32004c00b0002003c003840b06c20044484850f0702001401e858300110066007850f000a0004005807d00ee008408a8458802f003c003850f07020014000801100160da438f840b00fa01dc01081150e7a070c46b8e471211003e003850f0702001400080110016101420481790066164c00b831d00d2242401e80098dfa235a002c0110016008c004800f000a10242c98017035a075a007c0010016002400780070806006402d842100b100660e18001001600241b4840300361004007852b0046004427f89150fd2004c15b82f90352235c012884f10e60056480802b00221fa40a484650002000c00583e1000e0bc48fe80f704864a9c4814013800e002c200840300221fa448a8001000604fc07b82f080130004008800b000e0034019800507fe100c00d801d04ca060c17e802703c2241402d813f01ee3bb478982771dc90016004802300020044005850f000a2424798801300ee070a009c023273606b40038093001a0854852899f0026016407e80ff12ba2664315878880274e6c0088909000e501c0a181248013008c00080110016001c28783870702002401081ad081615fc79883570562016c0e981a905fa009c9f6813f120a240c07b832b04523b62004c387000a001c287838100460004001800b012603b400685830012102c10a8361214a427c47e88eb0fce23e4009804300b2361c07e80ff0d4e238447a875f03a1004e00888d7000e143c1c383810eee501c08b40098a1e0e1c2c18005000e0e0400080110016101c03b831d213e070c46b4005804600040058093001a15940d680fb0cc6429415382f9042a041403b813e8003002c0038093001a143c2858001006a004c00c854f2072101c1ff83810012070c00a93ff00b204dc21092cd060200f42c1866301f63744054811f00090026003850f00160004009850b0032153c1ff8381080e00d401b8011114a016c83380088033004c00080350a56002c07a8019080e00e200cc011122a001c04980ed001a00643f4805b027e19ec43a80f71e5e246a009c001006a00dc008800b000e143c20284090802005c1c0805b025a002601781d28003004400580070a1e142c0c28001080a10242008335063a0e0400b890b0fd22294483805b00120b9c009401780161024003809303861d7409b805880030614008800b09fe001c049800d002e05c400087e3117a232c0e1801527fe010c02c81371162235421092cd057e0c0c9f688a10dce22b43aa828f102a22e412383ff03e6182c0778dd6802f002c28781850022101c00384030702005c0398021022a0c7401640118016001c28781b300620a6402d807306a2101c201807700420c7408a803f0022061401440118062002c0d9800700b601dc14c8035002100fe018800b0366001c02d8077080e0a6428587ae8073002c285840903da0d1c2a540378016001c2858352806b002c27f86e7068a099411040338016101420481790036099432e403181b6506401881bb180900c604a8fe2805f02546c2402d82e200a645c88a10eb6047a008c0070a1e002c20183810a16101c19a854f0a96059c0f6814d030201dc03e81c30042045422c80111e1a3b440ce8efc80230034003850f0702154c0e18459005203ec4fa90a50cbe02dc30385c1002209740c781551ebe0a747a14029a16a440c8cf91390a420a72010c00b0806143c02e401f8386001c00f801b030a05c430587e3117a00a4000401f8322070c0058007001a143c1ff8381003e06140b887e3117a000402480db1da23c4c77287830121007e003850f00160ffc1c0833b07c2000c79f8abf00321c840f380690306159417f838904b206a420a82ed00460774051858c8033002c17d82fd03024e840c1400590321f9c00288a0802f070c285854f000e0cd44858915120e229429980139e0e46a41e2919a80233e840479176801f002c03f817d27b5002e00b8013000e142c01083390022003c049800d0a1e006499485f9003e00b49f983050cf2282425184a70162002c17c82d3015a534c18f878d020a0e0409492d5275600cc18b814101ee0d9a016c021002e003c00c932903b60c14005c0210a16005c0078019265217e400584a3094e033ca698039006e012c884822922f1007e010850b002e003c00c93290bf20044005800d248a0cc407386d514d6172c2538039206a013418f81db01a2030402582b522f10066009800f01ba0c1200bc021001e142c00b823b123e17d200bc017001d004e010800f0a16004c1a2801e8027003c00984a30609004e003850b00420ce4008800f0016024c00684170476) (ReplayFast.packedGroup 2 0x21a6454080018e82002400680010016000c1ff8403003a10040028011000e003c17e81e1027e24543f480f72671003e005800309fe004c677800f00020ffc201801b003a099420080110a1e060c14481a90a5653bc15b8581038627d400a89148027003c00680010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40594 : (runProg 6 (evenMask 217) (s40594,get4 s40594 0) p40594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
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
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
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
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h55 h66 h67 h69 h75 h82 h83 h85 h89 h110 h111 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40594 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4026,(R (R (R Z7358 u55 55) u75 75) u119 119),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z1309,Z4768,Z1309,Z1309⟩,⟨(R u112 Z2070 112),Z5437,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3075,Z6871,Z3075,Z3075⟩⟩,⟨⟨Z400,Z4212,(R (R Z7517 u82 82) u89 89),Z400⟩,⟨Z1508,Z4954,Z1508,Z1508⟩,⟨Z2242,Z5801,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6999,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z654,Z4370,(R Z7621 u83 83),Z654⟩,⟨(R u96 Z1649 96),Z5136,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z6477 u55 55) u85 85) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3564,(R (R Z7154 u55 55) u119 119),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4568,Z7734,(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z1920 u69 69),Z5301,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2782 u114 114),(R Z6773 u75 75),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3793,Z7258,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4070,(R Z7386 u75 75),(R Z193 u66 66)⟩,⟨Z1362,Z4798,Z1362,Z1362⟩,⟨Z2141,Z5543,Z2141,Z2141⟩,⟨Z3103,(R Z6904 u83 83),Z3103,Z3103⟩⟩,⟨⟨(R u9 Z462 9),Z4254,(R (R (R Z7542 u55 55) u82 82) u119 119),(R u9 Z462 9)⟩,⟨(R u96 Z1546 96),Z5015,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R Z5977 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3378,(R (R Z7032 u55 55) u119 119),Z3378,Z3378⟩⟩,⟨⟨(R Z719 u110 110),Z4426,(R Z7649 u85 85),(R Z719 u110 110)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5177,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u49 Z2591 49),Z6641,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,(R Z7179 u75 75),Z3620,Z3620⟩⟩,⟨⟨Z1114,Z4618,Z7789,Z1114⟩,⟨Z1950,Z5338,Z1950,Z1950⟩,⟨(R Z2891 u119 119),(R Z6803 u82 82),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3849,(R (R Z7288 u55 55) u119 119),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4114,(R Z7409 u82 82),(R Z299 u66 66)⟩,⟨Z1413,Z4852,Z1413,Z1413⟩,⟨Z2178,Z5608,Z2178,Z2178⟩,⟨(R Z3156 u121 121),Z6941,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u9 Z516 9),Z4286,(R Z7565 u82 82),(R u9 Z516 9)⟩,⟨(R u32 Z1577 32),Z5061,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,Z6159,Z2341,Z2341⟩,⟨Z3452,(R Z7068 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z777,Z4474,(R Z7685 u85 85),Z777⟩,⟨Z1828,Z5213,Z1828,Z1828⟩,⟨Z2662,(R Z6736 u85 85),Z2662,Z2662⟩,⟨Z3670,(R Z7210 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4674,Z7835,(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1977,Z5376,Z1977,Z1977⟩,⟨Z2984,(R Z6820 u85 85),Z2984,Z2984⟩,⟨Z3875,(R (R Z7317 u75 75) u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z353,Z4166,(R (R (R Z7490 u82 82) u83 83) u89 89),Z353⟩,⟨(R u96 Z1451 96),Z4914,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2205,Z5703,Z2205,Z2205⟩,⟨(R Z3207 u110 110),(R (R (R Z6967 u55 55) u83 83) u119 119),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z611,Z4326,(R Z7595 u83 83),Z611⟩,⟨Z1624,Z5091,Z1624,Z1624⟩,⟨(R u48 Z2405 48),(R (R Z6336 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3496,(R Z7112 u85 85),Z3496,Z3496⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4526,(R Z7712 u89 89),(R (R Z959 u3 3) u17 17)⟩,⟨Z1857,Z5256,Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z6754,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3735,(R Z7235 u85 85),Z3735,Z3735⟩⟩,⟨⟨(R u96 Z1232 96),Z4735,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,Z5401,Z2030,Z2030⟩,⟨Z3020,Z6842,Z3020,Z3020⟩,⟨Z3984,(R (R Z7338 u75 75) u85 85),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4042,(R Z7364 u75 75),Z160⟩,⟨Z1317,Z4778,Z1317,Z1317⟩,⟨(R u112 Z2076 112),Z5457,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3081,(R (R Z6878 u55 55) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z405,Z4220,(R Z7525 u82 82),Z405⟩,⟨(R (R Z1518 u85 85) u89 89),Z4960,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z5819,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7011,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4386,(R Z7630 u83 83),(R (R Z669 u69 69) u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5151,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,Z7160,Z3575,Z3575⟩⟩,⟨⟨Z1044,Z4578,(R (R Z7755 u55 55) u119 119),Z1044⟩,⟨Z1929,Z5314,Z1929,Z1929⟩,⟨Z2840,(R Z6777 u75 75),Z2840,Z2840⟩,⟨Z3810,(R (R Z7268 u55 55) u119 119),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z263,Z4078,(R (R (R Z7392 u55 55) u75 75) u119 119),Z263⟩,⟨Z1374,Z4806,Z1374,Z1374⟩,⟨Z2156,Z5552,Z2156,Z2156⟩,⟨Z3109,(R (R Z6913 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z472,Z4262,(R Z7549 u82 82),Z472⟩,⟨(R u96 Z1556 96),Z5022,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z5995,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3393,Z7050,Z3393,Z3393⟩⟩,⟨⟨Z724,Z4436,(R Z7662 u85 85),Z724⟩,⟨(R (R Z1789 u3 3) u33 33),Z5188,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R (R Z2626 u83 83) u119 119),(R Z6717 u82 82),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3642,(R Z7185 u75 75),Z3642,Z3642⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4634,(R (R Z7804 u55 55) u119 119),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1956,Z5345,Z1956,Z1956⟩,⟨(R u49 Z2907 49),(R Z6808 u83 83),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3858,(R (R Z7296 u75 75) u89 89),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z310,Z4126,(R (R Z7423 u85 85) u89 89),Z310⟩,⟨(R u32 Z1420 32),Z4864,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2185 u110 110),Z5618,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3165,(R Z6950 u82 82),Z3165,Z3165⟩⟩,⟨⟨(R u9 Z524 9),Z4294,(R (R Z7579 u83 83) u89 89),(R u9 Z524 9)⟩,⟨(R u32 Z1581 32),Z5071,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),Z6209,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3458,(R (R Z7083 u82 82) u85 85),Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4484,(R Z7692 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,Z5226,Z1843,Z1843⟩,⟨Z2674,Z6740,Z2674,Z2674⟩,⟨Z3677,(R Z7217 u83 83),Z3677,Z3677⟩⟩,⟨⟨Z1201,Z4690,Z7846,Z1201⟩,⟨(R Z1998 u55 55),Z5383,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R (R Z6825 u55 55) u85 85) u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z3879,(R (R Z7323 u75 75) u83 83),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z377,Z4182,(R (R (R (R Z7497 u55 55) u82 82) u83 83) u119 119),Z377⟩,⟨(R u96 Z1458 96),Z4924,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2211,Z5759,Z2211,Z2211⟩,⟨Z3223,(R Z6973 u85 85),Z3223,Z3223⟩⟩,⟨⟨(R Z616 u75 75),Z4336,(R Z7599 u83 83),(R Z616 u75 75)⟩,⟨(R u32 Z1633 32),Z5098,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),(R Z6361 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3503,(R Z7117 u85 85),Z3503,Z3503⟩⟩,⟨⟨Z990,Z4536,(R Z7716 u89 89),Z990⟩,⟨Z1863,Z5269,Z1863,Z1863⟩,⟨Z2749,(R (R Z6760 u55 55) u119 119),Z2749,Z2749⟩,⟨Z3758,(R Z7240 u89 89),Z3758,Z3758⟩⟩,⟨⟨(R u96 Z1241 96),Z4741,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z5407,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3031,Z6850,Z3031,Z3031⟩,⟨Z3994,(R (R Z7343 u75 75) u89 89),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z4054,(R Z7370 u75 75),Z184⟩,⟨Z1333,Z4786,Z1333,Z1333⟩,⟨(R u9 Z2096 9),Z5474,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3088,(R Z6887 u82 82),Z3088,Z3088⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4230,(R Z7532 u82 82),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1522 32),Z4979,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z5848,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3322,Z7022,Z3322,Z3322⟩⟩,⟨⟨Z693,Z4398,(R (R Z7636 u85 85) u89 89),Z693⟩,⟨Z1723,Z5159,Z1723,Z1723⟩,⟨(R u113 Z2520 113),Z6541,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3595,(R (R Z7168 u55 55) u119 119),Z3595,Z3595⟩⟩,⟨⟨Z1095,Z4590,(R (R Z7764 u55 55) u119 119),Z1095⟩,⟨Z1934,Z5320,Z1934,Z1934⟩,⟨Z2866,(R (R Z6794 u82 82) u85 85),Z2866,Z2866⟩,⟨Z3827,Z7276,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z287,Z4086,(R Z7396 u75 75),Z287⟩,⟨Z1378,Z4819,Z1378,Z1378⟩,⟨Z2164,Z5570,Z2164,Z2164⟩,⟨Z3134,(R Z6922 u75 75),Z3134,Z3134⟩⟩,⟨⟨Z498,Z4270,(R (R (R Z7553 u55 55) u82 82) u119 119),Z498⟩,⟨(R u96 Z1560 96),Z5032,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2313,(R Z6045 u82 82),Z2313,Z2313⟩,⟨Z3399,(R (R Z7056 u75 75) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z747,Z4446,(R Z7670 u85 85),Z747⟩,⟨Z1812,Z5196,Z1812,Z1812⟩,⟨Z2646,Z6725,Z2646,Z2646⟩,⟨Z3654,Z7199,Z3654,Z3654⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4646,(R (R Z7812 u55 55) u119 119),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1963,Z5356,Z1963,Z1963⟩,⟨Z2946,(R Z6812 u83 83),Z2946,Z2946⟩,⟨Z3862,(R Z7305 u75 75),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z335,Z4138,(R Z7435 u89 89),Z335⟩,⟨(R u32 Z1430 32),Z4881,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2191,Z5632,Z2191,Z2191⟩,⟨Z3181,(R Z6956 u82 82),Z3181,Z3181⟩⟩,⟨⟨Z565,Z4306,(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),Z565⟩,⟨(R u96 Z1601 96),Z5078,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R (R Z6245 u75 75) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3464,(R (R (R Z7091 u55 55) u82 82) u119 119),Z3464,Z3464⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4498,(R Z7697 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1847,Z5236,Z1847,Z1847⟩,⟨(R Z2678 u114 114),Z6745,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3708,(R Z7224 u83 83),Z3708,Z3708⟩⟩,⟨⟨(R u32 Z1210 32),Z4710,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,Z5390,Z2007,Z2007⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6832 u89 89),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z3883,(R (R (R (R Z7328 u55 55) u75 75) u83 83) u119 119),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z382,Z4194,(R (R Z7506 u82 82) u85 85),Z382⟩,⟨Z1475,Z4940,Z1475,Z1475⟩,⟨Z2218,Z5768,Z2218,Z2218⟩,⟨(R Z3235 u55 55),(R Z6981 u85 85),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z622,Z4346,(R Z7607 u83 83),Z622⟩,⟨(R u32 Z1638 32),Z5113,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2457 48),(R (R (R Z6386 u55 55) u82 82) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3519,(R Z7126 u89 89),Z3519,Z3519⟩⟩,⟨⟨Z999,Z4550,(R Z7721 u89 89),Z999⟩,⟨Z1868,Z5275,Z1868,Z1868⟩,⟨(R Z2757 u50 50),(R (R Z6765 u75 75) u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3762,(R (R (R Z7244 u55 55) u89 89) u119 119),Z3762,Z3762⟩⟩,⟨⟨(R u96 Z1247 96),Z4745,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z5417,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3035,Z6854,Z3035,Z3035⟩,⟨Z4010,(R (R Z7347 u75 75) u89 89),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4062,(R (R (R Z7379 u55 55) u75 75) u119 119),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4791,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5492,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3098,Z6898,Z3098,Z3098⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4242,(R Z7536 u82 82),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1532 32),Z4985,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),Z5955,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3337,Z7028,Z3337,Z3337⟩⟩,⟨⟨Z702,Z4414,(R Z7644 u85 85),Z702⟩,⟨Z1749,Z5170,Z1749,Z1749⟩,⟨(R u49 Z2578 49),Z6561,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3616,(R (R Z7175 u75 75) u83 83),Z3616,Z3616⟩⟩,⟨⟨Z1101,Z4602,Z7782,Z1101⟩,⟨Z1943,Z5328,Z1943,Z1943⟩,⟨Z2885,(R Z6798 u82 82),Z2885,Z2885⟩,⟨Z3831,Z7281,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4098,(R Z7403 u82 82),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1408 u83 83) u89 89),Z4831,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2171,Z5591,Z2171,Z2171⟩,⟨Z3151,(R (R (R Z6928 u55 55) u75 75) u119 119),Z3151,Z3151⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4278,(R Z7560 u82 82),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1573 32),Z5043,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2319,(R Z6115 u82 82),Z2319,Z2319⟩,⟨Z3436,(R Z7061 u75 75),Z3436,Z3436⟩⟩,⟨⟨(R Z771 u75 75),Z4458,(R (R (R Z7678 u55 55) u85 85) u119 119),(R Z771 u75 75)⟩,⟨(R Z1817 u67 67),Z5200,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2650 u50 50),(R Z6732 u75 75),(R Z2650 u50 50),(R Z2650 u50 50)⟩,⟨Z3661,(R Z7205 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z1159,Z4658,Z7820,Z1159⟩,⟨(R Z1972 u110 110),Z5363,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2965,(R Z6816 u83 83),Z2965,Z2965⟩,⟨Z3868,(R (R Z7313 u75 75) u82 82),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4154,Z7446,(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1444 96),Z4892,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2199,Z5666,Z2199,Z2199⟩,⟨Z3191,(R Z6961 u83 83),Z3191,Z3191⟩⟩,⟨⟨Z591,Z4316,(R Z7590 u83 83),Z591⟩,⟨(R u96 Z1605 96),Z5082,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3489,(R (R (R Z7103 u55 55) u83 83) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4514,(R Z7702 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1852,Z5241,Z1852,Z1852⟩,⟨(R u49 Z2698 49),(R Z6750 u82 82),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3715,(R Z7228 u85 85),Z3715,Z3715⟩⟩,⟨⟨(R u32 Z1218 32),Z4726,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2025 u111 111),Z5396,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3009,(R Z6836 u89 89),Z3009,Z3009⟩,⟨Z3974,(R (R (R Z7332 u75 75) u85 85) u89 89),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z389,Z4202,(R (R Z7511 u82 82) u85 85),Z389⟩,⟨Z1486,Z4945,Z1486,Z1486⟩,⟨(R (R Z2237 u75 75) u111 111),Z5775,(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨(R Z3260 u111 111),(R Z6989 u89 89),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z634,Z4354,(R Z7615 u83 83),Z634⟩,⟨(R u96 Z1643 96),Z5122,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2464 48),(R Z6397 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3528,Z7143,Z3528,Z3528⟩⟩,⟨⟨Z1014,Z4560,(R Z7730 u89 89),Z1014⟩,⟨(R (R Z1894 u5 5) u33 33),Z5290,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2775,(R Z6769 u75 75),Z2775,Z2775⟩,⟨Z3767,Z7250,Z3767,Z3767⟩⟩,⟨⟨(R u9 Z1260 9),Z4755,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2061 112),Z5432,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3049 u121 121),(R (R Z6865 u55 55) u119 119),(R Z3049 u121 121),(R Z3049 u121 121)⟩,⟨Z4018,(R (R Z7351 u75 75) u89 89),Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4030,(R Z7359 u75 75),Z141⟩,⟨Z1312,Z4774,Z1312,Z1312⟩,⟨(R u112 Z2071 112),Z5441,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3077,Z6872,Z3077,Z3077⟩⟩,⟨⟨Z401,Z4214,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),Z401⟩,⟨(R (R Z1513 u85 85) u89 89),Z4956,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z5802,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7000,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z660,Z4374,(R (R (R Z7623 u55 55) u83 83) u119 119),Z660⟩,⟨(R u96 Z1652 96),Z5146,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z6509 u89 89),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3566,Z7155,Z3566,Z3566⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4570,(R (R Z7737 u55 55) u119 119),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1922 u69 69),Z5302,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2783 u114 114),(R Z6774 u75 75),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3794,(R (R Z7261 u55 55) u119 119),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z247,Z4072,(R (R (R Z7388 u55 55) u75 75) u119 119),Z247⟩,⟨Z1368,Z4800,Z1368,Z1368⟩,⟨Z2144,Z5544,Z2144,Z2144⟩,⟨Z3104,(R Z6905 u85 85),Z3104,Z3104⟩⟩,⟨⟨(R u9 Z463 9),Z4256,(R Z7545 u82 82),(R u9 Z463 9)⟩,⟨(R u96 Z1547 96),Z5017,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R Z5979 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3380,(R Z7042 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R Z720 u110 110),Z4430,(R Z7653 u85 85),(R Z720 u110 110)⟩,⟨Z1765,Z5179,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R Z6693 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,(R Z7180 u75 75),Z3632,Z3632⟩⟩,⟨⟨Z1121,Z4622,(R (R Z7791 u55 55) u119 119),Z1121⟩,⟨Z1951,Z5339,Z1951,Z1951⟩,⟨Z2892,(R Z6804 u82 82),Z2892,Z2892⟩,⟨Z3852,Z7290,Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z300,Z4118,(R Z7410 u82 82),Z300⟩,⟨(R u32 Z1414 32),Z4860,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2182,Z5610,Z2182,Z2182⟩,⟨(R Z3157 u121 121),(R (R Z6942 u55 55) u119 119),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z518,Z4288,(R Z7566 u82 82),Z518⟩,⟨(R u32 Z1578 32),Z5065,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6177 u82 82),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3454,(R Z7069 u83 83),Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4476,(R Z7688 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1834,Z5215,Z1834,Z1834⟩,⟨Z2671,(R Z6737 u89 89),Z2671,Z2671⟩,⟨Z3672,(R (R (R Z7211 u55 55) u82 82) u119 119),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4678,(R (R Z7837 u55 55) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1988,Z5378,Z1988,Z1988⟩,⟨Z2985,(R Z6821 u85 85),Z2985,Z2985⟩,⟨Z3876,(R (R Z7318 u75 75) u82 82),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z354,Z4172,(R (R Z7491 u82 82) u83 83),Z354⟩,⟨(R u96 Z1452 96),Z4921,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2206,Z5707,Z2206,Z2206⟩,⟨(R Z3208 u110 110),(R Z6969 u83 83),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z612 u75 75),Z4330,(R Z7596 u83 83),(R Z612 u75 75)⟩,⟨(R u32 Z1627 32),Z5092,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2406 48),(R (R Z6349 u82 82) u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3498,(R Z7113 u85 85),Z3498,Z3498⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4530,(R Z7713 u89 89),(R (R Z960 u3 3) u17 17)⟩,⟨Z1858,Z5258,Z1858,Z1858⟩,⟨(R u113 Z2724 113),Z6755,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3739,(R Z7236 u85 85),Z3739,Z3739⟩⟩,⟨⟨(R u96 Z1235 96),Z4736,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z5402,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3023,Z6843,Z3023,Z3023⟩,⟨Z3986,(R (R (R (R Z7339 u55 55) u75 75) u85 85) u119 119),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4046,(R Z7367 u75 75),Z161⟩,⟨Z1327,Z4782,Z1327,Z1327⟩,⟨Z2079,Z5464,Z2079,Z2079⟩,⟨Z3082,(R (R Z6879 u55 55) u119 119),Z3082,Z3082⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4222,(R Z7526 u82 82),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1519,Z4965,Z1519,Z1519⟩,⟨(R u48 Z2253 48),Z5833,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7017,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4390,(R Z7631 u83 83),(R (R Z670 u69 69) u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5153,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,Z7161,Z3589,Z3589⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4582,(R (R Z7759 u55 55) u119 119),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1930,Z5315,Z1930,Z1930⟩,⟨(R Z2862 u55 55),(R Z6778 u75 75),(R Z2862 u55 55),(R Z2862 u55 55)⟩,⟨Z3813,Z7273,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z267,Z4080,(R (R (R Z7393 u55 55) u75 75) u119 119),Z267⟩,⟨Z1375,Z4807,Z1375,Z1375⟩,⟨Z2158,Z5553,Z2158,Z2158⟩,⟨Z3115,Z6914,Z3115,Z3115⟩⟩,⟨⟨Z475,Z4264,(R Z7550 u82 82),Z475⟩,⟨(R u96 Z1557 96),Z5023,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2292,Z6005,Z2292,Z2292⟩,⟨Z3394,(R Z7053 u75 75),Z3394,Z3394⟩⟩,⟨⟨Z735,Z4438,(R (R (R Z7663 u55 55) u85 85) u119 119),Z735⟩,⟨(R (R Z1791 u3 3) u33 33),Z5189,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨Z2628,(R Z6718 u83 83),Z2628,Z2628⟩,⟨Z3644,(R Z7186 u75 75),Z3644,Z3644⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4636,(R (R Z7808 u55 55) u119 119),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1957,Z5346,Z1957,Z1957⟩,⟨(R u49 Z2908 49),(R Z6809 u83 83),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3859,(R Z7300 u75 75),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z320,Z4128,(R Z7425 u85 85),Z320⟩,⟨(R u32 Z1424 32),Z4866,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2187 u110 110),Z5619,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3168,(R Z6951 u82 82),Z3168,Z3168⟩⟩,⟨⟨(R u9 Z525 9),Z4298,(R (R Z7580 u83 83) u89 89),(R u9 Z525 9)⟩,⟨(R u32 Z1582 32),Z5072,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),Z6221,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3460,(R (R Z7084 u82 82) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4486,(R (R (R Z7693 u55 55) u89 89) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1844,Z5228,Z1844,Z1844⟩,⟨(R Z2675 u114 114),Z6742,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3680,(R Z7220 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R u32 Z1203 32),Z4694,Z7852,(R u32 Z1203 32)⟩,⟨(R Z2001 u55 55),Z5384,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6827 u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z3880,(R (R Z7324 u75 75) u83 83),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z378,Z4186,(R (R Z7498 u82 82) u83 83),Z378⟩,⟨Z1463,Z4926,Z1463,Z1463⟩,⟨Z2212,Z5761,Z2212,Z2212⟩,⟨(R Z3232 u55 55),(R Z6974 u85 85),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z617,Z4338,(R (R (R Z7601 u55 55) u83 83) u119 119),Z617⟩,⟨(R u32 Z1634 32),Z5100,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2410 48),(R Z6365 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3506,(R Z7122 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z991,Z4538,(R Z7718 u89 89),Z991⟩,⟨Z1864,Z5270,Z1864,Z1864⟩,⟨Z2750,Z6761,Z2750,Z2750⟩,⟨Z3759,(R Z7241 u89 89),Z3759,Z3759⟩⟩,⟨⟨(R u96 Z1242 96),Z4742,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z5413,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3032,Z6851,Z3032,Z3032⟩,⟨Z3998,(R (R Z7344 u75 75) u89 89),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z4056,(R Z7375 u75 75),Z185⟩,⟨Z1349,Z4788,Z1349,Z1349⟩,⟨Z2110,Z5475,Z2110,Z2110⟩,⟨Z3092,(R Z6889 u85 85),Z3092,Z3092⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4234,(R Z7533 u82 82),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1523 32),Z4981,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z5858,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3328,(R (R Z7023 u55 55) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z694,Z4402,(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119),Z694⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5163,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u121 121),Z6543,(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R u113 Z2521 113) u114 114) u121 121)⟩,⟨Z3613,(R (R Z7169 u55 55) u119 119),Z3613,Z3613⟩⟩,⟨⟨Z1096,Z4594,Z7776,Z1096⟩,⟨Z1937,Z5321,Z1937,Z1937⟩,⟨Z2878,(R (R Z6795 u82 82) u89 89),Z2878,Z2878⟩,⟨Z3828,Z7277,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z288,Z4090,(R Z7397 u75 75),Z288⟩,⟨Z1380,Z4824,Z1380,Z1380⟩,⟨Z2165,Z5571,Z2165,Z2165⟩,⟨Z3135,(R Z6924 u75 75),Z3135,Z3135⟩⟩,⟨⟨Z501,Z4272,(R Z7555 u82 82),Z501⟩,⟨(R u96 Z1561 96),Z5036,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2314,(R Z6059 u89 89),Z2314,Z2314⟩,⟨Z3432,(R (R Z7057 u75 75) u89 89),Z3432,Z3432⟩⟩,⟨⟨Z748,Z4448,(R Z7673 u85 85),Z748⟩,⟨(R Z1813 u67 67),Z5197,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2647,Z6726,Z2647,Z2647⟩,⟨Z3656,(R (R Z7202 u82 82) u83 83),Z3656,Z3656⟩⟩,⟨⟨Z1148,Z4650,(R (R Z7813 u55 55) u119 119),Z1148⟩,⟨Z1966,Z5357,Z1966,Z1966⟩,⟨Z2958,(R Z6813 u83 83),Z2958,Z2958⟩,⟨Z3863,(R (R (R Z7307 u75 75) u82 82) u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z336,Z4142,(R (R (R Z7440 u55 55) u89 89) u119 119),Z336⟩,⟨(R u32 Z1431 32),Z4883,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2193,Z5636,Z2193,Z2193⟩,⟨Z3182,(R Z6957 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z567,Z4308,(R (R Z7585 u83 83) u89 89),Z567⟩,⟨(R u96 Z1602 96),Z5079,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R Z6253 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,(R Z7092 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z894,Z4502,(R Z7698 u89 89),Z894⟩,⟨Z1848,Z5237,Z1848,Z1848⟩,⟨(R u49 Z2686 49),Z6747,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3710,(R Z7225 u83 83),Z3710,Z3710⟩⟩,⟨⟨(R u32 Z1212 32),Z4714,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,Z5391,Z2010,Z2010⟩,⟨Z2999,(R Z6833 u89 89),Z2999,Z2999⟩,⟨Z3884,(R (R Z7329 u75 75) u83 83),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z383,Z4196,(R (R (R (R Z7508 u55 55) u82 82) u85 85) u119 119),Z383⟩,⟨Z1477,Z4941,Z1477,Z1477⟩,⟨Z2223,Z5770,Z2223,Z2223⟩,⟨(R Z3236 u55 55),(R Z6983 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z628,Z4348,(R (R (R Z7608 u55 55) u83 83) u119 119),Z628⟩,⟨(R u32 Z1639 32),Z5116,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2458 48),(R (R (R Z6388 u55 55) u82 82) u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3521,Z7132,Z3521,Z3521⟩⟩,⟨⟨Z1001,Z4554,(R Z7724 u89 89),Z1001⟩,⟨Z1870,Z5279,Z1870,Z1870⟩,⟨(R Z2759 u50 50),(R (R Z6766 u75 75) u83 83),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3763,(R Z7245 u89 89),Z3763,Z3763⟩⟩,⟨⟨Z1250,Z4749,Z1250,Z1250⟩,⟨(R u48 Z2048 48),Z5421,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,Z6857,Z3044,Z3044⟩,⟨Z4012,(R (R Z7348 u75 75) u89 89),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4064,(R Z7380 u75 75),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1357 u82 82) u89 89),Z4792,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5493,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3099,(R Z6901 u75 75),Z3099,Z3099⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4246,(R Z7537 u82 82),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1533 32),Z5012,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z5963,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3339,Z7029,Z3339,Z3339⟩⟩,⟨⟨Z703,Z4418,(R Z7645 u85 85),Z703⟩,⟨(R Z1759 u114 114),Z5172,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u49 Z2579 49),Z6577,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3617,(R (R Z7176 u75 75) u85 85),Z3617,Z3617⟩⟩,⟨⟨Z1102,Z4606,(R (R Z7783 u55 55) u119 119),Z1102⟩,⟨Z1945,Z5330,Z1945,Z1945⟩,⟨(R Z2887 u119 119),(R Z6799 u82 82),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3832,(R (R Z7283 u55 55) u119 119),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4102,(R Z7404 u82 82),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z4832,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2172,Z5592,Z2172,Z2172⟩,⟨(R Z3152 u121 121),(R Z6930 u75 75),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z508 u73 73),Z4280,(R (R (R Z7561 u55 55) u82 82) u119 119),(R Z508 u73 73)⟩,⟨(R u32 Z1574 32),Z5052,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2338,(R Z6127 u89 89),Z2338,Z2338⟩,⟨Z3437,(R Z7062 u75 75),Z3437,Z3437⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z4462,(R Z7681 u85 85),(R (R Z772 u75 75) u111 111)⟩,⟨Z1818,Z5201,Z1818,Z1818⟩,⟨(R Z2651 u50 50),Z6733,(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3663,(R Z7206 u82 82),Z3663,Z3663⟩⟩,⟨⟨Z1160,Z4662,(R (R Z7827 u55 55) u119 119),Z1160⟩,⟨(R Z1974 u110 110),Z5373,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2967 u50 50),(R Z6817 u83 83),(R Z2967 u50 50),(R Z2967 u50 50)⟩,⟨Z3869,(R (R Z7314 u75 75) u82 82),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4158,Z7450,(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1445 96),Z4899,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2201,Z5670,Z2201,Z2201⟩,⟨Z3193,(R Z6963 u83 83),Z3193,Z3193⟩⟩,⟨⟨Z605,Z4318,(R Z7591 u83 83),Z605⟩,⟨(R u96 Z1606 96),Z5086,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R Z6285 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3491,(R Z7105 u83 83),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4516,(R Z7703 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1853,Z5242,Z1853,Z1853⟩,⟨(R u49 Z2699 49),(R Z6751 u83 83),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3716,(R Z7231 u85 85),Z3716,Z3716⟩⟩,⟨⟨(R u32 Z1219 32),Z4730,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2027 u111 111) u119 119),Z5397,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z3012,(R Z6837 u89 89),Z3012,Z3012⟩,⟨Z3976,(R (R Z7334 u75 75) u85 85),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z391,Z4204,(R (R Z7513 u82 82) u89 89),Z391⟩,⟨Z1489,Z4946,Z1489,Z1489⟩,⟨(R (R Z2238 u75 75) u111 111),Z5777,(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z6990 u89 89),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨(R u9 Z637 9),Z4358,(R Z7616 u83 83),(R u9 Z637 9)⟩,⟨(R u96 Z1644 96),Z5131,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2469 48),(R Z6425 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3540,Z7147,Z3540,Z3540⟩⟩,⟨⟨Z1015,Z4562,(R Z7731 u89 89),Z1015⟩,⟨(R (R Z1896 u5 5) u33 33),Z5292,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2776,(R Z6770 u75 75),Z2776,Z2776⟩,⟨Z3769,Z7252,Z3769,Z3769⟩⟩,⟨⟨(R u9 Z1266 9),Z4758,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2064 112),Z5433,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3051 u121 121),Z6867,(R Z3051 u121 121),(R Z3051 u121 121)⟩,⟨Z4020,(R Z7353 u75 75),Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4034,(R Z7360 u75 75),Z158⟩,⟨Z1315,Z4775,Z1315,Z1315⟩,⟨(R u112 Z2073 112),Z5448,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3078,Z6873,Z3078,Z3078⟩⟩,⟨⟨Z403,Z4216,(R (R Z7520 u82 82) u89 89),Z403⟩,⟨(R (R Z1514 u85 85) u89 89),Z4957,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2247 48),Z5806,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7004,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4378,(R (R (R Z7627 u55 55) u83 83) u119 119),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),Z5149,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z6511 u89 89),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3568,Z7158,Z3568,Z3568⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4574,(R (R Z7750 u55 55) u119 119),(R (R Z1038 u82 82) u83 83)⟩,⟨(R Z1923 u69 69),Z5308,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2785 u114 114),(R (R (R Z6775 u55 55) u75 75) u119 119),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3799,Z7262,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z261,Z4074,(R Z7390 u75 75),Z261⟩,⟨Z1369,Z4803,Z1369,Z1369⟩,⟨Z2145,Z5547,Z2145,Z2145⟩,⟨Z3105,(R Z6906 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u9 Z469 9),Z4258,(R Z7546 u82 82),(R u9 Z469 9)⟩,⟨(R u96 Z1548 96),Z5019,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R Z5987 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3385,Z7046,Z3385,Z3385⟩⟩,⟨⟨(R Z721 u110 110),Z4432,(R Z7654 u85 85),(R Z721 u110 110)⟩,⟨Z1770,Z5181,Z1770,Z1770⟩,⟨(R u113 Z2604 113),Z6713,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,(R Z7181 u75 75),Z3639,Z3639⟩⟩,⟨⟨Z1137,Z4626,(R (R Z7792 u55 55) u119 119),Z1137⟩,⟨Z1953,Z5342,Z1953,Z1953⟩,⟨(R u49 Z2895 49),(R Z6805 u82 82),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3854,Z7291,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z308,Z4122,(R (R Z7412 u83 83) u89 89),Z308⟩,⟨(R u32 Z1418 32),Z4861,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2183 u110 110),Z5611,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3158,(R (R Z6948 u82 82) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z519,Z4290,(R (R (R Z7567 u83 83) u85 85) u89 89),Z519⟩,⟨(R u32 Z1579 32),Z5066,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6193,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3455,(R (R Z7078 u55 55) u119 119),Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4478,(R Z7689 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1840,Z5222,Z1840,Z1840⟩,⟨Z2672,Z6738,Z2672,Z2672⟩,⟨Z3674,(R Z7212 u82 82),Z3674,Z3674⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4682,(R (R Z7838 u55 55) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1990,Z5380,Z1990,Z1990⟩,⟨Z2988,(R Z6822 u85 85),Z2988,Z2988⟩,⟨Z3877,(R (R (R Z7320 u75 75) u83 83) u85 85),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z374,Z4174,(R (R Z7495 u82 82) u83 83),Z374⟩,⟨(R u96 Z1456 96),Z4922,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2208,Z5719,Z2208,Z2208⟩,⟨(R Z3210 u110 110),(R (R Z6971 u85 85) u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z613 u75 75),Z4332,(R Z7597 u83 83),(R Z613 u75 75)⟩,⟨(R u32 Z1629 32),Z5093,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R (R Z6357 u82 82) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3500,(R (R (R Z7114 u55 55) u85 85) u119 119),Z3500,Z3500⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4532,(R (R (R Z7714 u55 55) u89 89) u119 119),(R (R Z962 u3 3) u17 17)⟩,⟨Z1859,Z5259,Z1859,Z1859⟩,⟨Z2734,Z6758,Z2734,Z2734⟩,⟨Z3741,(R Z7238 u89 89),Z3741,Z3741⟩⟩,⟨⟨(R u96 Z1236 96),Z4737,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z5404,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3025,(R (R Z6844 u55 55) u119 119),Z3025,Z3025⟩,⟨Z3988,(R (R Z7340 u75 75) u85 85),Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4050,(R Z7368 u75 75),(R (R Z164 u2 2) u3 3)⟩,⟨Z1330,Z4784,Z1330,Z1330⟩,⟨Z2083,Z5467,Z2083,Z2083⟩,⟨Z3086,Z6881,Z3086,Z3086⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4226,(R (R (R Z7527 u55 55) u82 82) u119 119),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1520 32),Z4969,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z5839,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7018 u55 55) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z676,Z4392,(R Z7632 u83 83),Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5155,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6525 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,(R (R Z7163 u55 55) u119 119),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4584,Z7760,(R (R Z1067 u5 5) u17 17)⟩,⟨Z1931,Z5317,Z1931,Z1931⟩,⟨(R Z2864 u55 55),Z6787,(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3823,(R (R Z7274 u55 55) u119 119),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4082,(R (R (R Z7394 u55 55) u75 75) u119 119),(R (R Z270 u2 2) u5 5)⟩,⟨Z1376,Z4812,Z1376,Z1376⟩,⟨Z2159,Z5558,Z2159,Z2159⟩,⟨Z3121,Z6915,Z3121,Z3121⟩⟩,⟨⟨Z478,Z4266,(R Z7551 u82 82),Z478⟩,⟨(R u96 Z1558 96),Z5028,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,Z6035,Z2295,Z2295⟩,⟨Z3395,(R (R Z7054 u75 75) u82 82),Z3395,Z3395⟩⟩,⟨⟨Z745,Z4442,(R Z7666 u85 85),Z745⟩,⟨Z1796,Z5192,Z1796,Z1796⟩,⟨Z2637,(R Z6720 u89 89),Z2637,Z2637⟩,⟨Z3649,(R Z7191 u89 89),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4638,Z7809,(R (R Z1144 u82 82) u85 85)⟩,⟨Z1960,Z5351,Z1960,Z1960⟩,⟨(R u49 Z2911 49),(R Z6810 u83 83),(R u49 Z2911 49),(R u49 Z2911 49)⟩,⟨Z3860,(R Z7302 u75 75),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4130,(R Z7429 u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z4867,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2188 u110 110),Z5620,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3179,(R Z6954 u82 82),Z3179,Z3179⟩⟩,⟨⟨(R u9 Z528 9),Z4300,(R (R Z7581 u83 83) u89 89),(R u9 Z528 9)⟩,⟨(R u96 Z1599 96),Z5073,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),Z6225,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3462,(R Z7089 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4490,(R Z7694 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1845,Z5233,Z1845,Z1845⟩,⟨(R Z2676 u114 114),Z6743,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3684,(R Z7221 u83 83),Z3684,Z3684⟩⟩,⟨⟨(R u32 Z1206 32),Z4698,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2002 u55 55),Z5385,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2995 u121 121),(R Z6829 u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩,⟨Z3881,(R (R Z7325 u75 75) u83 83),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z379,Z4190,(R (R Z7499 u82 82) u83 83),Z379⟩,⟨Z1466,Z4937,Z1466,Z1466⟩,⟨Z2214,Z5764,Z2214,Z2214⟩,⟨(R Z3233 u55 55),(R Z6977 u85 85),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z618,Z4342,(R Z7603 u83 83),Z618⟩,⟨(R u32 Z1635 32),Z5107,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2411 48),(R Z6377 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3515,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3515,Z3515⟩⟩,⟨⟨Z992,Z4542,(R (R (R Z7719 u55 55) u89 89) u119 119),Z992⟩,⟨Z1865,Z5271,Z1865,Z1865⟩,⟨Z2754,Z6762,Z2754,Z2754⟩,⟨Z3760,(R Z7242 u89 89),Z3760,Z3760⟩⟩,⟨⟨(R u96 Z1244 96),Z4743,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z5414,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3033,(R (R Z6852 u55 55) u119 119),Z3033,Z3033⟩,⟨Z4002,(R (R Z7345 u75 75) u89 89),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z4058,(R Z7377 u75 75),Z186⟩,⟨Z1352,Z4789,Z1352,Z1352⟩,⟨(R Z2130 u121 121),Z5476,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3093,Z6896,Z3093,Z3093⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4236,(R Z7534 u82 82),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1530 32),Z4982,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),Z5862,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3333,Z7025,Z3333,Z3333⟩⟩,⟨⟨Z695,Z4406,(R (R Z7640 u85 85) u89 89),Z695⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5166,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2575,(R (R Z6553 u55 55) u119 119),Z2575,Z2575⟩,⟨Z3614,(R Z7173 u75 75),Z3614,Z3614⟩⟩,⟨⟨Z1099,Z4596,(R (R Z7778 u55 55) u119 119),Z1099⟩,⟨Z1941,Z5325,Z1941,Z1941⟩,⟨Z2879,(R Z6796 u82 82),Z2879,Z2879⟩,⟨Z3829,(R (R Z7279 u55 55) u119 119),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z289,Z4094,(R (R Z7399 u82 82) u85 85),Z289⟩,⟨Z1385,Z4828,Z1385,Z1385⟩,⟨Z2166,Z5575,Z2166,Z2166⟩,⟨Z3141,(R Z6925 u75 75),Z3141,Z3141⟩⟩,⟨⟨Z504,Z4274,(R (R (R Z7557 u55 55) u82 82) u119 119),Z504⟩,⟨Z1570,Z5038,Z1570,Z1570⟩,⟨Z2315,Z6061,Z2315,Z2315⟩,⟨Z3433,(R Z7058 u75 75),Z3433,Z3433⟩⟩,⟨⟨Z749,Z4450,(R (R (R Z7674 u55 55) u85 85) u119 119),Z749⟩,⟨(R Z1814 u67 67),Z5198,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2648,(R (R Z6727 u55 55) u119 119),Z2648,Z2648⟩,⟨Z3658,(R (R Z7203 u82 82) u85 85),Z3658,Z3658⟩⟩,⟨⟨Z1149,Z4652,Z7818,Z1149⟩,⟨Z1969,Z5361,Z1969,Z1969⟩,⟨Z2959,(R (R (R Z6814 u55 55) u83 83) u119 119),Z2959,Z2959⟩,⟨Z3864,(R (R (R Z7309 u75 75) u82 82) u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z346,Z4146,(R Z7441 u89 89),Z346⟩,⟨(R u32 Z1432 32),Z4885,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2197,Z5637,Z2197,Z2197⟩,⟨Z3184,(R Z6958 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z588,Z4310,(R (R Z7586 u83 83) u89 89),Z588⟩,⟨(R u96 Z1603 96),Z5080,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R Z6269 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,(R (R Z7096 u83 83) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4506,(R Z7699 u89 89),(R (R Z905 u17 17) u50 50)⟩,⟨Z1850,Z5238,Z1850,Z1850⟩,⟨(R u49 Z2687 49),(R Z6748 u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3712,(R Z7226 u83 83),Z3712,Z3712⟩⟩,⟨⟨(R u32 Z1215 32),Z4718,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,Z5393,Z2016,Z2016⟩,⟨Z3005,(R Z6834 u89 89),Z3005,Z3005⟩,⟨Z3885,(R (R Z7330 u75 75) u83 83),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z385,Z4198,(R (R Z7509 u82 82) u85 85),Z385⟩,⟨Z1483,Z4942,Z1483,Z1483⟩,⟨Z2229,Z5772,Z2229,Z2229⟩,⟨Z3250,(R Z6987 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R u9 Z630 9),Z4350,(R Z7610 u83 83),(R u9 Z630 9)⟩,⟨(R u32 Z1640 32),Z5117,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2459 48),(R Z6389 u82 82),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3524,(R (R Z7133 u55 55) u119 119),Z3524,Z3524⟩⟩,⟨⟨Z1005,Z4556,(R (R (R Z7727 u55 55) u89 89) u119 119),Z1005⟩,⟨Z1871,Z5284,Z1871,Z1871⟩,⟨Z2762,(R (R Z6767 u75 75) u85 85),Z2762,Z2762⟩,⟨Z3764,(R Z7246 u89 89),Z3764,Z3764⟩⟩,⟨⟨Z1255,Z4750,Z1255,Z1255⟩,⟨(R u48 Z2050 48),Z5422,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u121 121),Z6858,(R Z3046 u121 121),(R Z3046 u121 121)⟩,⟨Z4014,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4066,(R Z7381 u75 75),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1358 u82 82) u89 89),Z4793,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2136,Z5514,Z2136,Z2136⟩,⟨Z3100,Z6902,Z3100,Z3100⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4248,(R Z7539 u82 82),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1534 32),Z5013,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),(R Z5973 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3351,Z7030,Z3351,Z3351⟩⟩,⟨⟨Z705,Z4422,(R Z7647 u85 85),Z705⟩,⟨(R (R Z1761 u66 66) u114 114),Z5174,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u49 Z2589 49),(R (R Z6586 u55 55) u119 119),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3618,(R (R Z7177 u75 75) u89 89),Z3618,Z3618⟩⟩,⟨⟨Z1104,Z4610,Z7784,Z1104⟩,⟨Z1946,Z5331,Z1946,Z1946⟩,⟨(R Z2888 u119 119),(R Z6800 u82 82),(R Z2888 u119 119),(R Z2888 u119 119)⟩,⟨Z3842,Z7284,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4106,(R Z7406 u82 82),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1411 u75 75) u83 83),Z4837,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2176,Z5603,Z2176,Z2176⟩,⟨(R Z3153 u121 121),(R Z6932 u82 82),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4282,(R (R (R Z7562 u55 55) u82 82) u119 119),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1575 32),Z5055,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2339,(R (R Z6153 u55 55) u119 119),Z2339,Z2339⟩,⟨Z3439,(R (R (R Z7064 u55 55) u75 75) u119 119),Z3439,Z3439⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z4466,(R (R (R Z7682 u55 55) u85 85) u119 119),(R (R Z773 u75 75) u111 111)⟩,⟨Z1821,Z5202,Z1821,Z1821⟩,⟨(R Z2652 u50 50),(R Z6734 u82 82),(R Z2652 u50 50),(R Z2652 u50 50)⟩,⟨Z3665,(R Z7208 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R Z1172 u55 55),Z4666,(R (R Z7828 u55 55) u119 119),(R Z1172 u55 55)⟩,⟨(R Z1975 u110 110),Z5374,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2968 u50 50),(R (R Z6818 u85 85) u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩,⟨Z3873,(R (R Z7315 u75 75) u82 82),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4162,Z7453,(R Z350 u69 69)⟩,⟨(R u96 Z1446 96),Z4906,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2203,Z5685,Z2203,Z2203⟩,⟨Z3202,(R Z6965 u83 83),Z3202,Z3202⟩⟩,⟨⟨Z606,Z4322,(R (R (R Z7593 u55 55) u83 83) u119 119),Z606⟩,⟨(R u96 Z1607 96),Z5087,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R Z6287 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3493,(R (R Z7107 u85 85) u89 89),Z3493,Z3493⟩⟩,⟨⟨Z941,Z4518,(R Z7707 u89 89),Z941⟩,⟨Z1854,Z5248,Z1854,Z1854⟩,⟨(R u49 Z2700 49),(R Z6752 u85 85),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3719,(R Z7233 u85 85),Z3719,Z3719⟩⟩,⟨⟨(R u32 Z1221 32),Z4733,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2028 u111 111) u119 119),Z5398,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3016,(R Z6838 u89 89),Z3016,Z3016⟩,⟨Z3978,(R (R Z7336 u75 75) u85 85),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z392,Z4206,(R (R Z7515 u82 82) u89 89),Z392⟩,⟨Z1490,Z4951,Z1490,Z1490⟩,⟨(R (R Z2240 u75 75) u111 111),Z5784,(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨(R (R Z3262 u111 111) u119 119),Z6996,(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z647,Z4362,(R Z7618 u83 83),Z647⟩,⟨(R u96 Z1645 96),Z5132,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z6433 u55 55) u83 83) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3557,(R (R Z7148 u55 55) u119 119),Z3557,Z3557⟩⟩,⟨⟨Z1034,Z4564,(R Z7732 u89 89),Z1034⟩,⟨(R (R Z1897 u5 5) u33 33),Z5296,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2780,(R Z6771 u75 75),Z2780,Z2780⟩,⟨Z3773,(R (R Z7253 u55 55) u119 119),Z3773,Z3773⟩⟩,⟨⟨(R Z1276 u17 17),Z4760,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2065 112),Z5434,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3052,Z6869,Z3052,Z3052⟩,⟨Z4022,(R Z7355 u75 75),Z4022,Z4022⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4038,(R Z7363 u75 75),Z159⟩,⟨Z1316,Z4777,Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z5455,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3080,Z6876,Z3080,Z3080⟩⟩,⟨⟨Z404,Z4218,(R Z7524 u82 82),Z404⟩,⟨(R (R Z1517 u85 85) u89 89),Z4959,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z5810,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7005 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4382,(R (R (R Z7628 u55 55) u83 83) u119 119),(R (R Z666 u69 69) u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5150,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),(R (R (R Z6517 u55 55) u89 89) u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,(R (R Z7159 u55 55) u119 119),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4576,Z7754,(R (R Z1039 u82 82) u83 83)⟩,⟨Z1924,Z5312,Z1924,Z1924⟩,⟨(R Z2786 u114 114),(R Z6776 u75 75),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3800,Z7263,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z262,Z4076,(R Z7391 u75 75),Z262⟩,⟨Z1371,Z4804,Z1371,Z1371⟩,⟨Z2146,Z5549,Z2146,Z2146⟩,⟨Z3108,Z6912,Z3108,Z3108⟩⟩,⟨⟨Z471,Z4260,(R (R (R Z7548 u55 55) u82 82) u119 119),Z471⟩,⟨(R u96 Z1549 96),Z5020,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z5991,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3392,(R (R Z7049 u55 55) u119 119),Z3392,Z3392⟩⟩,⟨⟨(R Z723 u110 110),Z4434,(R Z7655 u85 85),(R Z723 u110 110)⟩,⟨(R (R Z1788 u3 3) u33 33),Z5182,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u113 Z2615 113),Z6714,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3641,(R (R (R Z7184 u55 55) u75 75) u119 119),Z3641,Z3641⟩⟩,⟨⟨Z1141,Z4630,Z7803,Z1141⟩,⟨Z1954,Z5343,Z1954,Z1954⟩,⟨(R u49 Z2902 49),(R (R Z6807 u83 83) u89 89),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3855,(R (R Z7294 u75 75) u83 83),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z309,Z4124,(R Z7421 u83 83),Z309⟩,⟨(R u32 Z1419 32),Z4862,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2184 u110 110),Z5616,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3163,(R Z6949 u82 82),Z3163,Z3163⟩⟩,⟨⟨Z522,Z4292,(R (R Z7578 u83 83) u89 89),Z522⟩,⟨(R u32 Z1580 32),Z5067,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),Z6205,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3456,(R (R Z7082 u82 82) u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4482,(R Z7691 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1842,Z5225,Z1842,Z1842⟩,⟨Z2673,Z6739,Z2673,Z2673⟩,⟨Z3675,(R (R Z7216 u83 83) u89 89),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4686,(R (R Z7845 u55 55) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1992,Z5381,Z1992,Z1992⟩,⟨Z2991,(R Z6823 u85 85),Z2991,Z2991⟩,⟨Z3878,(R (R (R Z7321 u75 75) u83 83) u89 89),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z375,Z4178,(R (R Z7496 u82 82) u83 83),Z375⟩,⟨(R u96 Z1457 96),Z4923,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2209,Z5757,Z2209,Z2209⟩,⟨Z3211,(R Z6972 u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z614 u75 75),Z4334,(R Z7598 u83 83),(R Z614 u75 75)⟩,⟨(R u32 Z1630 32),Z5095,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2408 48),(R (R Z6359 u82 82) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3501,(R Z7115 u85 85),Z3501,Z3501⟩⟩,⟨⟨Z989,Z4534,(R Z7715 u89 89),Z989⟩,⟨Z1860,Z5261,Z1860,Z1860⟩,⟨Z2748,Z6759,Z2748,Z2748⟩,⟨Z3756,(R Z7239 u89 89),Z3756,Z3756⟩⟩,⟨⟨(R u96 Z1238 96),Z4738,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z5406,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3030,Z6846,Z3030,Z3030⟩,⟨Z3990,(R (R Z7341 u75 75) u85 85),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4052,(R Z7369 u75 75),(R (R Z165 u2 2) u3 3)⟩,⟨Z1331,Z4785,Z1331,Z1331⟩,⟨Z2084,Z5472,Z2084,Z2084⟩,⟨Z3087,Z6883,Z3087,Z3087⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4228,(R Z7528 u82 82),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1521 32),Z4970,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z5841,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3320,Z7020,Z3320,Z3320⟩⟩,⟨⟨Z692,Z4394,(R (R Z7634 u85 85) u89 89),Z692⟩,⟨Z1712,Z5158,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6533,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3593,(R (R Z7167 u55 55) u119 119),Z3593,Z3593⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4586,Z7762,(R (R Z1068 u5 5) u17 17)⟩,⟨Z1932,Z5318,Z1932,Z1932⟩,⟨(R Z2865 u55 55),(R (R Z6793 u82 82) u83 83),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3826,Z7275,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4084,(R Z7395 u75 75),(R (R Z272 u2 2) u5 5)⟩,⟨Z1377,Z4816,Z1377,Z1377⟩,⟨Z2162,Z5564,Z2162,Z2162⟩,⟨Z3130,(R (R Z6921 u75 75) u89 89),Z3130,Z3130⟩⟩,⟨⟨Z497,Z4268,(R Z7552 u82 82),Z497⟩,⟨(R u96 Z1559 96),Z5029,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2312,(R Z6039 u75 75),Z2312,Z2312⟩,⟨Z3397,(R (R Z7055 u75 75) u83 83),Z3397,Z3397⟩⟩,⟨⟨Z746,Z4444,(R (R (R Z7669 u55 55) u85 85) u119 119),Z746⟩,⟨Z1799,Z5194,Z1799,Z1799⟩,⟨Z2645,Z6721,Z2645,Z2645⟩,⟨Z3651,Z7192,Z3651,Z3651⟩⟩,⟨⟨(R Z1145 u85 85),Z4642,Z7811,(R Z1145 u85 85)⟩,⟨Z1962,Z5353,Z1962,Z1962⟩,⟨(R u49 Z2913 49),(R Z6811 u83 83),(R u49 Z2913 49),(R u49 Z2913 49)⟩,⟨Z3861,(R (R (R Z7303 u55 55) u75 75) u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z334,Z4134,(R Z7434 u89 89),Z334⟩,⟨(R u32 Z1426 32),Z4870,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z5624,Z2189,Z2189⟩,⟨Z3180,(R (R (R Z6955 u55 55) u82 82) u119 119),Z3180,Z3180⟩⟩,⟨⟨Z531,Z4302,(R (R Z7582 u83 83) u89 89),Z531⟩,⟨(R u96 Z1600 96),Z5076,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R (R Z6237 u75 75) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3463,(R Z7090 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4494,(R Z7695 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1846,Z5235,Z1846,Z1846⟩,⟨(R Z2677 u114 114),(R (R Z6744 u55 55) u119 119),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3707,(R (R (R Z7223 u55 55) u83 83) u119 119),Z3707,Z3707⟩⟩,⟨⟨(R u32 Z1209 32),Z4702,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z5389,Z2004,Z2004⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6830 u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z3882,(R (R Z7326 u75 75) u83 83),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z380,Z4192,(R (R Z7503 u82 82) u85 85),Z380⟩,⟨Z1471,Z4938,Z1471,Z1471⟩,⟨Z2217,Z5766,Z2217,Z2217⟩,⟨Z3234,(R (R (R Z6978 u55 55) u85 85) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z621,Z4344,(R Z7604 u83 83),Z621⟩,⟨(R u32 Z1636 32),Z5109,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),(R Z6381 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3517,(R Z7125 u89 89),Z3517,Z3517⟩⟩,⟨⟨Z993,Z4546,(R Z7720 u89 89),Z993⟩,⟨Z1867,Z5273,Z1867,Z1867⟩,⟨(R Z2756 u50 50),(R Z6764 u75 75),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3761,(R Z7243 u89 89),Z3761,Z3761⟩⟩,⟨⟨(R u96 Z1245 96),Z4744,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z5416,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3034,Z6853,Z3034,Z3034⟩,⟨Z4006,(R (R Z7346 u75 75) u89 89),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z4060,(R Z7378 u75 75),Z187⟩,⟨(R (R Z1354 u82 82) u89 89),Z4790,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5480,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3094,(R (R Z6897 u55 55) u119 119),Z3094,Z3094⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4238,(R (R (R Z7535 u55 55) u82 82) u119 119),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1531 32),Z4984,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),Z5871,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3335,(R (R Z7027 u55 55) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z697,Z4410,(R (R Z7641 u85 85) u89 89),Z697⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5168,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2577 49),Z6557,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3615,(R (R Z7174 u75 75) u82 82),Z3615,Z3615⟩⟩,⟨⟨Z1100,Z4598,Z7780,Z1100⟩,⟨Z1942,Z5326,Z1942,Z1942⟩,⟨Z2882,(R Z6797 u82 82),Z2882,Z2882⟩,⟨Z3830,Z7280,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z293,Z4096,(R (R Z7400 u82 82) u89 89),Z293⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z4829,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2170,Z5582,Z2170,Z2170⟩,⟨Z3147,(R Z6927 u75 75),Z3147,Z3147⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4276,(R Z7558 u82 82),(R (R Z506 u66 66) u73 73)⟩,⟨Z1572,Z5040,Z1572,Z1572⟩,⟨Z2318,Z6065,Z2318,Z2318⟩,⟨Z3434,(R Z7059 u75 75),Z3434,Z3434⟩⟩,⟨⟨Z764,Z4454,(R Z7676 u85 85),Z764⟩,⟨(R Z1815 u67 67),Z5199,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2649 u50 50),Z6729,(R Z2649 u50 50),(R Z2649 u50 50)⟩,⟨Z3660,(R (R Z7204 u82 82) u89 89),Z3660,Z3660⟩⟩,⟨⟨Z1151,Z4654,(R (R Z7819 u55 55) u119 119),Z1151⟩,⟨(R Z1971 u110 110),Z5362,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2962,(R Z6815 u83 83),Z2962,Z2962⟩,⟨Z3866,(R (R Z7311 u75 75) u82 82),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4150,(R Z7442 u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1440 96),Z4888,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2198,Z5665,Z2198,Z2198⟩,⟨Z3189,(R (R Z6960 u83 83) u89 89),Z3189,Z3189⟩⟩,⟨⟨Z590,Z4314,(R Z7589 u83 83),Z590⟩,⟨(R u96 Z1604 96),Z5081,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3488,(R Z7101 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4510,(R (R (R Z7701 u55 55) u89 89) u119 119),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1851,Z5239,Z1851,Z1851⟩,⟨(R u49 Z2688 49),Z6749,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3713,(R (R Z7227 u85 85) u89 89),Z3713,Z3713⟩⟩,⟨⟨(R u32 Z1216 32),Z4722,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2024 u111 111) u119 119),Z5395,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3006,(R (R (R Z6835 u55 55) u89 89) u119 119),Z3006,Z3006⟩,⟨Z3886,(R (R Z7331 u75 75) u83 83),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z386,Z4200,(R (R Z7510 u82 82) u85 85),Z386⟩,⟨Z1484,Z4943,Z1484,Z1484⟩,⟨(R Z2236 u111 111),Z5773,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3258 u111 111) u119 119),(R (R (R Z6988 u55 55) u89 89) u119 119),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨(R u9 Z631 9),Z4352,(R (R (R Z7614 u55 55) u83 83) u119 119),(R u9 Z631 9)⟩,⟨(R u32 Z1642 32),Z5118,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2460 48),(R Z6393 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3525,(R (R Z7141 u55 55) u119 119),Z3525,Z3525⟩⟩,⟨⟨Z1008,Z4558,(R (R (R Z7728 u55 55) u89 89) u119 119),Z1008⟩,⟨Z1873,Z5286,Z1873,Z1873⟩,⟨Z2774,(R (R Z6768 u75 75) u89 89),Z2774,Z2774⟩,⟨Z3765,(R Z7247 u89 89),Z3765,Z3765⟩⟩,⟨⟨(R u9 Z1257 9),Z4752,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2058 112),Z5424,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3047 u121 121),Z6863,(R Z3047 u121 121),(R Z3047 u121 121)⟩,⟨Z4016,(R (R Z7350 u75 75) u89 89),Z4016,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4068,(R (R (R Z7384 u55 55) u75 75) u119 119),(R (R Z191 u66 66) u67 67)⟩,⟨Z1360,Z4797,Z1360,Z1360⟩,⟨Z2138,Z5530,Z2138,Z2138⟩,⟨Z3101,(R Z6903 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z459,Z4250,(R Z7541 u82 82),Z459⟩,⟨(R u32 Z1535 32),Z5014,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R Z5975 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3375,(R (R Z7031 u55 55) u119 119),Z3375,Z3375⟩⟩,⟨⟨Z714,Z4424,(R (R (R Z7648 u55 55) u85 85) u119 119),Z714⟩,⟨(R (R Z1762 u66 66) u114 114),Z5176,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u49 Z2590 49),Z6629,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3619,(R Z7178 u75 75),Z3619,Z3619⟩⟩,⟨⟨Z1105,Z4614,(R (R Z7787 u55 55) u119 119),Z1105⟩,⟨Z1948,Z5333,Z1948,Z1948⟩,⟨(R Z2890 u119 119),(R (R (R Z6802 u55 55) u82 82) u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3847,(R (R Z7287 u55 55) u119 119),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4110,(R Z7408 u82 82),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z4847,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2177,Z5606,Z2177,Z2177⟩,⟨(R Z3154 u121 121),(R Z6934 u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4284,(R Z7564 u82 82),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1576 32),Z5060,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,(R (R Z6155 u55 55) u119 119),Z2340,Z2340⟩,⟨Z3451,(R Z7066 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z4470,(R (R (R Z7683 u55 55) u85 85) u119 119),(R (R Z775 u75 75) u111 111)⟩,⟨Z1822,Z5206,Z1822,Z1822⟩,⟨Z2659,(R Z6735 u83 83),Z2659,Z2659⟩,⟨Z3668,(R Z7209 u82 82),Z3668,Z3668⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4670,Z7832,(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z1976 u110 110),Z5375,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2970 u50 50),(R Z6819 u85 85),(R Z2970 u50 50),(R Z2970 u50 50)⟩,⟨Z3874,(R (R (R (R Z7316 u55 55) u75 75) u82 82) u119 119),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4164,Z7471,(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),Z4911,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2204,Z5691,Z2204,Z2204⟩,⟨(R Z3205 u110 110),(R Z6966 u83 83),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z607,Z4324,(R Z7594 u83 83),Z607⟩,⟨(R u96 Z1608 96),Z5089,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),(R Z6293 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R Z7110 u85 85),Z3495,Z3495⟩⟩,⟨⟨Z954,Z4522,(R (R (R Z7708 u55 55) u89 89) u119 119),Z954⟩,⟨Z1856,Z5250,Z1856,Z1856⟩,⟨(R u113 Z2712 113),(R Z6753 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3733,(R (R (R Z7234 u55 55) u85 85) u119 119),Z3733,Z3733⟩⟩,⟨⟨(R u96 Z1229 96),Z4734,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2029 u111 111) u119 119),Z5399,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3018,Z6841,Z3018,Z3018⟩,⟨Z3982,(R (R Z7337 u75 75) u85 85),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z398,Z4210,(R (R Z7516 u82 82) u89 89),Z398⟩,⟨Z1502,Z4953,Z1502,Z1502⟩,⟨(R (R Z2241 u75 75) u111 111),Z5800,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6997 u55 55) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z648,Z4366,(R (R (R Z7619 u55 55) u83 83) u119 119),Z648⟩,⟨(R u96 Z1648 96),Z5134,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),(R (R Z6449 u85 85) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3563,Z7151,Z3563,Z3563⟩⟩,⟨⟨Z1035,Z4566,Z7733,Z1035⟩,⟨Z1899,Z5299,Z1899,Z1899⟩,⟨(R Z2781 u114 114),(R Z6772 u75 75),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3774,Z7254,Z3774,Z3774⟩⟩,⟨⟨Z1307,Z4761,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z5436,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3054,(R (R Z6870 u55 55) u119 119),Z3054,Z3054⟩,⟨Z4024,(R Z7356 u75 75),Z4024,Z4024⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40594 ok40594)
