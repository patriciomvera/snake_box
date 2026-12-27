import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s35529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 9224263840848648126502) (lf 57349)) (node (lf 98967590576290) (lf 7600761203478323494936) (lf 98967590576290) (lf 98967590576290)) (node (lf 9445588753034933305504) (lf 9372026955618059157562) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 860197) (lf 6051198663690790535176) (lf 860197) (lf 860197))) (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686315) (lf 7822257242551085383708) (lf 11879686315) (lf 11879686315)) (node (lf 100949364644900102929432590) (lf 74773770280968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204444672215) (lf 7305577262904345001996) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 79724190736521) (lf 819747502097350696) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661834789) (lf 7895990182247599030312) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232641470535) (lf 88520618999828) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061708849987774) (lf 7748380186566983991310) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12416393365) (lf 1144027565989544014) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 9150512897748741242926) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 1157562554597195818) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 9076689878363098628116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 891806191687614506) (lf 1006706695)) (node (lf 1384489) (lf 8855148807692109463576) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 9372062994310682837068) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925291) (lf 738665113061720072) (lf 1925291) (lf 1925291))) (node (node (lf 95118293082253) (lf 1134996725959720976) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060971) (lf 9371927859933582409756) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436448785) (lf 88520081686540) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070710259286072) (lf 747674507313201164) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 46732801155093) (lf 1144008874291871788) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258023) (lf 9297996775047603634216) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577650887) (lf 1157533966891794468) (lf 16577650887) (lf 16577650887)) (node (lf 3293443) (lf 1125977980355887118) (lf 3293443) (lf 3293443))) (node (node (lf 1946329101) (lf 6420151563962208682000) (lf 1946329101) (lf 1946329101)) (node (lf 12684992669) (lf 9372080992216517935150) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 108859033698337) (lf 8523604055) (lf 8523604055)) (node (lf 3162411) (lf 747687705479266340) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3457393) (lf 108859033698354) (lf 1122313)) (node (lf 101716168319113) (lf 6862900449926877265948) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270279) (lf 9372026969911710318676) (lf 14564270279) (lf 14564270279)) (node (lf 1648386740367253582) (lf 9076563770976462258184) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 9961448981879765196806) (lf 1080953530968047640) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 792729753094504590) (lf 9297942726354516951070) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 185823237144659) (lf 765690004797399054) (lf 185823237144659) (lf 185823237144659)) (node (lf 139105067229371) (lf 76972793675788) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 117110136316053) (lf 1135006073083625524) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 8855419032465845207080) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 1157533967026012198) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 6125057704176870785044) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613844549646) (lf 6420178585559972954128) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325179) (lf 9298086854736732602422) (lf 17114325179) (lf 17114325179)) (node (lf 778333) (lf 135247849914401) (lf 778333) (lf 778333)) (node (lf 3391797) (lf 7748524313849688014884) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110511187370119) (lf 3277179) (lf 108859033976902) (lf 110511187370119)) (node (lf 129204227498123) (lf 7600842270470639566876) (lf 129204227498123) (lf 129204227498123)) (node (lf 14027432077) (lf 90170759061540) (lf 14027432077) (lf 14027432077)) (node (lf 16846315731) (lf 74774173515784) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 774708756708950046) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702697) (lf 9371873817837565493278) (lf 11879702697) (lf 11879702697)) (node (lf 12544200349672429731860) (lf 1157562552718147598) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980598973) (lf 7305577264003856629774) (lf 16980598973) (lf 16980598973))) (node (node (lf 12282224787) (lf 1135009371618508858) (lf 12282224787) (lf 12282224787)) (node (lf 8254890043) (lf 8855256906177794457646) (lf 8254890043) (lf 8254890043)) (node (lf 138003542139091) (lf 891806195512819754) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227925) (lf 765693303869227028) (lf 3227925) (lf 3227925))) (node (node (lf 1400995) (lf 8043564121643404345360) (lf 1400995) (lf 1400995)) (node (lf 96718788214909369626001440) (lf 9371846811632964010042) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810641) (lf 7748263089678137262088) (lf 1810641) (lf 1810641)) (node (lf 3211591) (lf 7305676356389798494246) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 9224317884044176670758) (lf 1335431)) (node (lf 1324087980348211239) (lf 9371648634557661675544) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1736904) (lf 9150512912042392404040) (lf 1736904) (lf 1736904)) (node (lf 15503777959) (lf 7305577260705321746440) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 774708755769425936) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992683) (lf 9297996768450533867548) (lf 12684992683) (lf 12684992683)) (node (lf 999913480378695822) (lf 141296371875848) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905775308983) (lf 9076464693983683182604) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 97316510998665) (lf 927833893154439208) (lf 97316510998665) (lf 97316510998665)) (node (lf 11363464596172608667668) (lf 9297942731852075089960) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12618104422856315822150) (lf 1107974028952256532) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1056889) (lf 765690005334343694) (lf 1056889) (lf 1056889))) (node (node (lf 14564139161) (lf 1080981569252753494) (lf 14564139161) (lf 14564139161)) (node (lf 4094074909) (lf 9371900848231422787630) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 141301337702450) (lf 14832853149) (lf 14832853149)) (node (lf 3178789) (lf 9076743921558627172372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 945849387216158762) (lf 4764852231)) (node (lf 26940786647049) (lf 7600842268271616311320) (lf 26940786647049) (lf 26940786647049)) (node (lf 963883583378350214) (lf 9150548944137946316878) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16980517037) (lf 747672308289945608) (lf 16980517037) (lf 16980517037))) (node (node (lf 774704907479523466) (lf 756694357796782104) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 61027123585067) (lf 6420223629252828135454) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027448525) (lf 141296640262156) (lf 14027448525) (lf 14027448525)) (node (lf 16712130745) (lf 747674511339733004) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801122309) (lf 927837191689322542) (lf 46732801122309) (lf 46732801122309)) (node (lf 16577405111) (lf 9150485872852442087464) (lf 16577405111) (lf 16577405111)) (node (lf 5973401673) (lf 141298250874916) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 9076689875064563744782) (lf 3416479) (lf 3416479))) (node (node (lf 6241624093) (lf 7526956208386795044880) (lf 6241624093) (lf 6241624093)) (node (lf 4228341815) (lf 9372026952319524274228) (lf 4228341815) (lf 4228341815)) (node (lf 8523603999) (lf 1157562556476244038) (lf 8523603999) (lf 8523603999)) (node (lf 3309867) (lf 7305676355290286866468) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 3211639) (lf 115456103563314) (lf 22541666230281)) (node (lf 828755251310133384) (lf 7822131141761518780444) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564270217) (lf 9150666042126304673878) (lf 14564270217) (lf 14564270217)) (node (lf 1974385) (lf 74773770420232) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365067) (lf 756694358065217564) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 7822239229252087496734) (lf 1450033) (lf 1450033)) (node (lf 133605092925651) (lf 891790796242821134) (lf 133605092925651) (lf 133605092925651)) (node (lf 9372081034555501134042) (lf 7748524300655548481548) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 954862087250813074) (lf 927841589735833654) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416639157) (lf 9372062974519473537064) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 91270270484518) (lf 14564270233) (lf 14564270233)) (node (lf 3211535) (lf 7748371182666264117268) (lf 3211535) (lf 3211535))) (node (node (lf 999903581619609742) (lf 7526983229984559317008) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819226783) (lf 9150548930943806783542) (lf 12819226783) (lf 12819226783)) (node (lf 778273) (lf 137449758998632) (lf 778273) (lf 778273)) (node (lf 3424567) (lf 9224263839749136498724) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 115456103743570) (lf 110512261177481)) (node (lf 8633913991695816810658) (lf 9371729701549977747484) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14832738445) (lf 725157614459142152) (lf 14832738445) (lf 14832738445)) (node (lf 16980287669) (lf 1125974681821495304) (lf 16980287669) (lf 16980287669))) (node (node (lf 1187857) (lf 900809546275553310) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 9371909846634584522782) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 1157515274120101908) (lf 1745107) (lf 1745107)) (node (lf 69827243663455) (lf 6125057700878335901710) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 14429905031) (lf 981894680869027912) (lf 14429905031) (lf 14429905031)) (node (lf 8254873651) (lf 8043618181331607306286) (lf 8254873651) (lf 8254873651)) (node (lf 1126021967399051474) (lf 93465468026913) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3424537) (lf 765693307895758868) (lf 3424537) (lf 3424537))) (node (node (lf 3020234789) (lf 7600959357463881646096) (lf 3020234789) (lf 3020234789)) (node (lf 1564833) (lf 8855364999165921312826) (lf 1564833) (lf 1564833)) (node (lf 2105561) (lf 9224002615577585745928) (lf 2105561) (lf 2105561)) (node (lf 3342663) (lf 9076563787469136674854) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 89070240874630) (lf 3342675) (lf 1125991174495911974) (lf 89070240874630)) (node (lf 100617059377319) (lf 6641539518842936737816) (lf 100617059377319) (lf 100617059377319)) (node (lf 47833655336967) (lf 8855419050058031251528) (lf 47833655336967) (lf 47833655336967)) (node (lf 7584161833) (lf 9076464691784659927048) (lf 7584161833) (lf 7584161833))) (node (node (lf 9887797121271134789636) (lf 837759150552727568) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879686285) (lf 8043708243428550230044) (lf 11879686285) (lf 11879686285)) (node (lf 122059683840142) (lf 639588115115261964) (lf 122059683840142) (lf 122059683840142)) (node (lf 135805189939383) (lf 738667308058443788) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7674638256168252850312) (lf 1080956280485314600) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915996881045) (lf 8855256902879259574312) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 765702099425329185) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105593) (lf 765690009360875534) (lf 2105593) (lf 2105593))) (node (node (lf 6107389981) (lf 1080983768276009050) (lf 6107389981) (lf 6107389981)) (node (lf 8389107741) (lf 9371909855430677545006) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 17247879218) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 1125981278891212820) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3244399) (lf 93465871188010) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 8043708241229526974488) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1646665) (lf 9150566958536455831630) (lf 1646665) (lf 1646665)) (node (lf 138554573144236) (lf 747672312316477448) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 918828892453732493) (lf 819744752580083736) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318524510351) (lf 6862963501421172195358) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 141296640311308) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 7305676342096147333132) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10182981059645284720644) (lf 1116988376039227438) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16577388711) (lf 7896134297435675148328) (lf 16577388711) (lf 16577388711)) (node (lf 8120901717) (lf 1125990077601628196) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 9076743918260092289038) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413179532) (lf 8043465042451602014224) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4228309023) (lf 9371783759039157452854) (lf 4228309023) (lf 4228309023)) (node (lf 14967070879) (lf 115459526344786) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 9076563786369625047076) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79790579942186610048679940) (lf 3424633) (lf 135247849914418) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 9150296715071022415900) (lf 32438747504683) (lf 32438747504683)) (node (lf 181425459019852) (lf 9298239996915272777818) (lf 181425459019852) (lf 181425459019852)) (node (lf 13577380161131920359472) (lf 7748524298456525225992) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 113810124972175) (lf 918823944650850332) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703087) (lf 8043618172535514284062) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970954121427) (lf 78072305164302) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9372076526007534436538) (lf 945832894541742092) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 12282175635) (lf 1144014371850010678) (lf 12282175635) (lf 12282175635)) (node (lf 12416622761) (lf 8855364991469339918380) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978131) (lf 141298385141798) (lf 67626206978131) (lf 67626206978131)) (node (lf 3375377) (lf 9224110708565712601108) (lf 3375377) (lf 3375377))) (node (node (lf 270361) (lf 8043492064049366286352) (lf 270361) (lf 270361)) (node (lf 516153) (lf 9371927874227233570870) (lf 516153) (lf 516153)) (node (lf 663585) (lf 1157562559697469558) (lf 663585) (lf 663585)) (node (lf 3375425) (lf 9224317882944665042980) (lf 3375425) (lf 3375425)))) (node (node (node (lf 900812294115631238) (lf 3506557) (lf 1126015363751723090) (lf 900812294115631238)) (node (lf 1417261) (lf 7379517370382741323804) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 747672307484598280) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554707181748) (lf 639588116256112652) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 26939175854089) (lf 981874339568369694) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686353) (lf 9371927861033094037534) (lf 16174686353) (lf 16174686353)) (node (lf 14564368533) (lf 765693309170827284) (lf 14564368533) (lf 14564368533)) (node (lf 115457138711701987074490430) (lf 7748371179367729233934) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 963870386017157254) (lf 1144024267454660680) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 104466222637226) (lf 7600959373956556062766) (lf 104466222637226) (lf 104466222637226)) (node (lf 6241869909) (lf 93465870680097) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 945837291111596052) (lf 3195163) (lf 3195163))) (node (node (lf 3557138469) (lf 9372026932528314974224) (lf 3557138469) (lf 3557138469)) (node (lf 1548449) (lf 8043744288718243676218) (lf 1548449) (lf 1548449)) (node (lf 9445732885817342951584) (lf 6272532570977943535624) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490121) (lf 91266444836902) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1409392645) (lf 3408215) (lf 93465870745642) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 7600770210677578252312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1468216364308684806) (lf 9372062992111659581512) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 66528037642281) (lf 738665109035188232) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112709673787531) (lf 954852740864573456) (lf 112709673787531) (lf 112709673787531)) (node (lf 12684992653) (lf 9371900838335818137628) (lf 12684992653) (lf 12684992653)) (node (lf 7583965263) (lf 1157515273583230988) (lf 7583965263) (lf 7583965263)) (node (lf 9150697582724241866934) (lf 738667312084975628) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1728659) (lf 783720904101576748) (lf 1728659) (lf 1728659)) (node (lf 846777897163456660) (lf 7379535391378320605224) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16577650899) (lf 90168610930724) (lf 16577650899) (lf 16577650899)) (node (lf 3219847) (lf 945833992576712718) (lf 3219847) (lf 3219847))) (node (node (lf 1270064576834289692) (lf 1144052854756982908) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 16980091067) (lf 9371927869829187059758) (lf 16980091067) (lf 16980091067)) (node (lf 6376087631) (lf 1157540566243360838) (lf 6376087631) (lf 6376087631)) (node (lf 3424553) (lf 6272640672762163413028) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3342703) (lf 1125993373519167530) (lf 13355835527)) (node (lf 92919941079177) (lf 6198817663272125448220) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101460473106039095304) (lf 9298239990318203011150) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826572574799) (lf 7305676339897124077576) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789811215) (lf 927831143637172248) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015105904783) (lf 7527055295275178770462) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027399313) (lf 738668406630522894) (lf 14027399313) (lf 14027399313)) (node (lf 1702428837122097210) (lf 9076563773175485513740) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 99516339626131) (lf 927840490224205876) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655849) (lf 9371873823335123632168) (lf 3825655849) (lf 3825655849)) (node (lf 14564384981) (lf 1157518573862993958) (lf 14564384981) (lf 14564384981)) (node (lf 3227913) (lf 1125977980356329486) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615890572) (lf 7600761199080276983824) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341855) (lf 9371864823832450269238) (lf 8523341855) (lf 8523341855)) (node (lf 17114587343) (lf 1126015366369067090) (lf 17114587343) (lf 17114587343)) (node (lf 3227955) (lf 90166933209124) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79791760605869320014209030) (lf 3539321) (lf 1126035154961088562) (lf 79791760605869320014209030)) (node (lf 163831125229611) (lf 9371702679952213475356) (lf 163831125229611) (lf 163831125229611)) (node (lf 1679437) (lf 9372081016405773746266) (lf 1679437) (lf 1679437)) (node (lf 2056435) (lf 945830695518486536) (lf 2056435) (lf 2056435))) (node (node (lf 113811198697611) (lf 1116982328255512604) (lf 113811198697611) (lf 113811198697611)) (node (lf 3288670225) (lf 9371783745845017919518) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954113170) (lf 88520216395790) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 14020102025499227422780) (lf 1125976880844701708) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429708441) (lf 963872585778118714) (lf 14429708441) (lf 14429708441)) (node (lf 16711622825) (lf 7379517380278345973806) (lf 16711622825) (lf 16711622825)) (node (lf 8255135827) (lf 93461844148257) (lf 8255135827) (lf 8255135827)) (node (lf 3490065) (lf 7748380189865518874644) (lf 3490065) (lf 3490065))) (node (node (lf 1319065) (lf 7895963147455695224848) (lf 1319065) (lf 1319065)) (node (lf 466993) (lf 9372080996614564446262) (lf 466993) (lf 466993)) (node (lf 1827025) (lf 6124949611188743929864) (lf 1827025) (lf 1827025)) (node (lf 3506497) (lf 1107975676206366756) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476770955) (lf 3408255) (lf 1126035154961088616) (lf 11476770955)) (node (lf 11068316686594672508964) (lf 9371765730346996776988) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7449862223) (lf 88519813251080) (lf 7449862223) (lf 7449862223)) (node (lf 69827109511223) (lf 6051198665889813790732) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907356971112272592904) (lf 1144003926154002462) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 168229171806259) (lf 6715398561528040243240) (lf 168229171806259) (lf 168229171806259)) (node (lf 14832803989) (lf 1157533965818052628) (lf 14832803989) (lf 14832803989)) (node (lf 1153061709118619870) (lf 9224110705267177717774) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10330573028833030774804) (lf 981897979403911246) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 137451571470506) (lf 9371846805035894243374) (lf 137451571470506) (lf 137451571470506)) (node (lf 6241820749) (lf 1157560355573907498) (lf 6241820749) (lf 6241820749)) (node (lf 3326235) (lf 1125981278890770452) (lf 3326235) (lf 3326235))) (node (node (lf 99517413531813) (lf 6420169582758764707864) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105529) (lf 9150566947541339553850) (lf 2105529) (lf 2105529)) (node (lf 1990891) (lf 639585920856735752) (lf 1990891) (lf 1990891)) (node (lf 3244363) (lf 7748524314949199642662) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 17314136068) (lf 3490125) (lf 945847188192903206) (lf 17314136068)) (node (lf 1368103) (lf 7895909108658213191704) (lf 1368103) (lf 1368103)) (node (lf 14295867593) (lf 9298276008120105762874) (lf 14295867593) (lf 14295867593)) (node (lf 23891607588) (lf 6124985639985762959368) (lf 23891607588) (lf 23891607588))) (node (node (lf 42333143965709) (lf 734170311808974864) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460059301) (lf 8043618171436002656284) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 88519813693448) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672183) (lf 7748299120674179547148) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 97316511015049) (lf 837761900606865448) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538661834773) (lf 8043564134837543878696) (lf 33538661834773) (lf 33538661834773)) (node (lf 65427317907539) (lf 141297177133076) (lf 65427317907539) (lf 65427317907539)) (node (lf 2105473) (lf 747675610448707598) (lf 2105473) (lf 2105473))) (node (node (lf 14563877013) (lf 981901277938794580) (lf 14563877013) (lf 14563877013)) (node (lf 4094124061) (lf 9298086850338686091310) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 108862456250418) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 9224263830953043476500) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 891806192090267690) (lf 2617319431)) (node (lf 22542605918217) (lf 9150296712871999160344) (lf 22542605918217) (lf 22542605918217)) (node (lf 113812943986823) (lf 9372081008709192351820) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 9076536749378697986056) (lf 16846250155) (lf 16846250155))) (node (node (lf 112710479126669) (lf 1144003925214478352) (lf 112710479126669) (lf 112710479126669)) (node (lf 34637770743847) (lf 9372026939125384740892) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965257) (lf 891789696731193356) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445145505848) (lf 7305658327697637818380) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29139004465157) (lf 810743601377476654) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512784544570728486) (lf 9371783751342576058408) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 9076798002144061571270) (lf 945846087204503585) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3318163) (lf 7748524301755060109326) (lf 3318163) (lf 3318163))) (node (node (lf 4093878293) (lf 6641512492847125954576) (lf 4093878293) (lf 4093878293)) (node (lf 16980091053) (lf 9371765743541136310324) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 108862456578118) (lf 6376054815) (lf 6376054815)) (node (lf 3195179) (lf 9076545771971115532324) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 1107994367903711282) (lf 13745036271623)) (node (lf 6789194545579406164104) (lf 7379409283991684235292) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 9372081013107238862932) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740367253550) (lf 9224137723566407106568) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 9961593097067841052678) (lf 1134996726496591896) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 855780697969082510) (lf 6862999530218191224862) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 185823505580115) (lf 765700456868823054) (lf 185823505580115) (lf 185823505580115)) (node (lf 139105067032763) (lf 76973196328972) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 117110136348821) (lf 1144013272338382900) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 9298140890235679752232) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 945847192018108454) (lf 16711885013) (lf 16711885013)) (node (lf 3293453) (lf 6272631656766815633428) (lf 3293453) (lf 3293453))) (node (node (lf 12819095695) (lf 6641539514444890226704) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 9371873831031705026614) (lf 12819292335) (lf 12819292335)) (node (lf 778329) (lf 135250735710312) (lf 778329) (lf 778329)) (node (lf 3424565) (lf 891802893152731172) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110512261111943) (lf 3309947) (lf 1107994367903989830) (lf 110512261111943)) (node (lf 102816082649227) (lf 7822203199355556839452) (lf 102816082649227) (lf 102816082649227)) (node (lf 1810637) (lf 17247830049) (lf 1810637) (lf 1810637)) (node (lf 16980582613) (lf 1107960283043528712) (lf 16980582613) (lf 16980582613))) (node (node (lf 7600842271574581174410) (lf 783715955963707422) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879702673) (lf 8043735266125826129950) (lf 11879702673) (lf 11879702673)) (node (lf 1531274456747122708) (lf 738671705165406228) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2072765) (lf 666610817155891214) (lf 2072765) (lf 2072765))) (node (node (lf 14429708435) (lf 1144016570873266234) (lf 14429708435) (lf 14429708435)) (node (lf 4228341803) (lf 9150404811357684154414) (lf 4228341803) (lf 4228341803)) (node (lf 138003676356819) (lf 1157533967294447658) (lf 138003676356819) (lf 138003676356819)) (node (lf 3277077) (lf 7305676346494193844244) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 9371765723749927010320) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 8043699252721969889338) (lf 1564861) (lf 1564861)) (node (lf 2105565) (lf 630578721601978376) (lf 2105565) (lf 2105565)) (node (lf 3227975) (lf 7748398214159633039398) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3227987) (lf 91266847932454) (lf 1204363)) (node (lf 1324083581899038726) (lf 6198817661073102192664) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1736908) (lf 9371873840927309676616) (lf 1736908) (lf 1736908)) (node (lf 135255433986214) (lf 7748299118475156291592) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 9887652997286160605188) (lf 783715955024183312) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11611234445) (lf 9371783744745506291740) (lf 11611234445) (lf 11611234445)) (node (lf 114363102445710) (lf 1107974028146950152) (lf 114363102445710) (lf 114363102445710)) (node (lf 140204310323415) (lf 9224038646573628030988) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 114908697043081) (lf 954855490918711336) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973625493) (lf 9371729708147047514152) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1125988427461771284) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056881) (lf 7305676343195658960910) (lf 1056881) (lf 1056881))) (node (node (lf 7969822190145161560200) (lf 1117010366271782998) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389107765) (lf 8855401021365870575662) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 8657895474) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 9224317874148572020756) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 945849387618811946) (lf 4765048839)) (node (lf 57727112224777) (lf 9371765728147973521432) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035941177416278150) (lf 9298122896727891165262) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16174915757) (lf 7305658325498614562824) (lf 16174915757) (lf 16174915757))) (node (node (lf 918820095555379338) (lf 774708756306296856) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 61026049810447) (lf 7822176178857304195102) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448521) (lf 76973196189708) (lf 14027448521) (lf 14027448521)) (node (lf 16711884985) (lf 9076545758776975998988) (lf 16711884985) (lf 16711884985))) (node (node (lf 10182836931263069331460) (lf 963865988708352046) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12819292327) (lf 9371846801737359360040) (lf 12819292327) (lf 12819292327)) (node (lf 8120901719) (lf 141298250924068) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 9224263827654508593166) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736230924) (lf 7600743184681767469072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341791) (lf 9372080995515052818484) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 115455700910113) (lf 14967070935) (lf 14967070935)) (node (lf 3326251) (lf 7748398213060121411620) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 1108000964973576242) (lf 40133852274697)) (node (lf 828759099802173576) (lf 7895918118056491204636) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 972891882211819656) (lf 9372026971011221946454) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13577380161132323209296) (lf 74774173073416) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 96216999387275) (lf 783715955829489692) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719405) (lf 8043600158137004769310) (lf 3288719405) (lf 3288719405)) (node (lf 118211795902611) (lf 891801246435426318) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372081034555501134010) (lf 891789699013197836) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 954862087519248530) (lf 954863187500105782) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416639145) (lf 9372080988917983051816) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 91268123000870) (lf 16711884953) (lf 16711884953)) (node (lf 3244303) (lf 738671709728833556) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 7600770206279531741200) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 8855419040162426601526) (lf 17114325167) (lf 17114325167)) (node (lf 761945) (lf 141304022384744) (lf 761945) (lf 761945)) (node (lf 3506487) (lf 945846088681275428) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 1108000964973756498) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 6862999529118679597084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 725160912994074632) (lf 1695823) (lf 1695823)) (node (lf 138555110080724) (lf 5460875833932270125068) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 9346855575561) (lf 918823944785068062) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686381) (lf 8855419026968287068190) (lf 16174686381) (lf 16174686381)) (node (lf 14295916693) (lf 747686058761961492) (lf 14295916693) (lf 14295916693)) (node (lf 69827243663423) (lf 6272631653468280750094) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 819742003801768070) (lf 1080973872671359048) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 8254873643) (lf 8855274920576303972398) (lf 8254873643) (lf 8254873643)) (node (lf 137453853442267) (lf 93469293740074) (lf 137453853442267) (lf 137453853442267)) (node (lf 3473689) (lf 9076563777573532024852) (lf 3473689) (lf 3473689))) (node (node (lf 29139809902597) (lf 8043708236831480463376) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105535) (lf 9298086856935755857978) (lf 2105535) (lf 2105535)) (node (lf 1777825) (lf 5460875831733246869512) (lf 1777825) (lf 1777825)) (node (lf 3408201) (lf 9224137740059081523238) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 872488965) (lf 3391829) (lf 891806189405749290) (lf 872488965)) (node (lf 96218610196615) (lf 6862900447727854010392) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834057990151) (lf 9298140907827865796680) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121032777) (lf 9224038644374604775432) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000834017453136398098436) (lf 900809545336029200) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 9298086840443081441308) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 725157614727577612) (lf 1712209) (lf 1712209)) (node (lf 9372063017957968363734) (lf 7305649320498383061004) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7674638256168252833928) (lf 1116985077504344104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058213) (lf 9150404808059149271080) (lf 12685058213) (lf 12685058213)) (node (lf 14967038163) (lf 1157518573728776228) (lf 14967038163) (lf 14967038163)) (node (lf 2105585) (lf 9076563774274997141518) (lf 2105585) (lf 2105585))) (node (node (lf 6107389983) (lf 1117012565295038554) (lf 6107389983) (lf 6107389983)) (node (lf 12685107381) (lf 8855419035764380090414) (lf 12685107381) (lf 12685107381)) (node (lf 16980353181) (lf 141303753916466) (lf 16980353181) (lf 16980353181)) (node (lf 3260711) (lf 1107966880113344532) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3260783) (lf 1107978974741200938) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 9371873814539030609944) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729796874311) (lf 9298140911126400680014) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957100478636) (lf 9076545756577952743432) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 1171471) (lf 837759151089598488) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 8043555122140730982430) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948557) (lf 1125988426924900364) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979451) (lf 7748398199865981878284) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10182981059645553156100) (lf 1144009973803499566) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1107989974287311014) (lf 8855364989270316662824) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973385241) (lf 1157562554194542628) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 9224317870850037137422) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489035404) (lf 5829873768000938803216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8523341879) (lf 8855337975369133785142) (lf 8523341879) (lf 8523341879)) (node (lf 14967038159) (lf 141301337931858) (lf 14967038159) (lf 14967038159)) (node (lf 3506477) (lf 9224137738959569895460) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 137447141605426) (lf 79791760533807327459983364)) (node (lf 1342104577880981547) (lf 9297870667660967264284) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 22146564172) (lf 9372026973210245202010) (lf 22146564172) (lf 22146564172)) (node (lf 16174948529) (lf 891787499989942280) (lf 16174948529) (lf 16174948529))) (node (node (lf 113811198713999) (lf 927831143905607708) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288703017) (lf 8855274911780210950174) (lf 3288703017) (lf 3288703017)) (node (lf 981902380739747986) (lf 88520216346638) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2072701) (lf 945832894944395276) (lf 2072701) (lf 2072701))) (node (node (lf 14429659283) (lf 900822190994817082) (lf 14429659283) (lf 14429659283)) (node (lf 12416622745) (lf 9371873825534146887724) (lf 12416622745) (lf 12416622745)) (node (lf 761947) (lf 1157560355305472038) (lf 761947) (lf 761947)) (node (lf 3408145) (lf 6272640663966070390804) (lf 3408145) (lf 3408145))) (node (node (lf 270353) (lf 8855148803294062952464) (lf 270353) (lf 270353)) (node (lf 516145) (lf 9150666024534118629430) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 5239505895649074839560) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408193) (lf 90167336304676) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900812294652502150) (lf 3539325) (lf 9224480037820018114642) (lf 900812294652502150)) (node (lf 33538124898341) (lf 8043600157037493141532) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 747686057956655112) (lf 6375989319) (lf 6375989319)) (node (lf 138555109834932) (lf 7305550241306580729868) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 44531361898505) (lf 1080953531370700830) (lf 44531361898505) (lf 44531361898505)) (node (lf 32439284441139) (lf 9298239963929923944478) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368533) (lf 88520618557460) (lf 14564368533) (lf 14564368533)) (node (lf 140204578889951) (lf 738668411193950222) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 963870386419859590) (lf 981896879892283468) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 1126004373065261226) (lf 7896107279136445759534) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6241869901) (lf 93469293789226) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 81370840186900) (lf 3244315) (lf 3244315))) (node (node (lf 3020201989) (lf 9372080975723843518480) (lf 3020201989) (lf 3020201989)) (node (lf 2105533) (lf 9298122885732774887482) (lf 2105533) (lf 2105533)) (node (lf 1925351) (lf 639585917232857096) (lf 1925351) (lf 1925351)) (node (lf 3539273) (lf 91266847490086) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 2483134469) (lf 3424599) (lf 1107978974740758570) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 7822131139562495524888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468220762355195910) (lf 9372081006510169096264) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 62129453998121) (lf 7305649318299359805448) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95118293049483) (lf 963859940119330832) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 8855419025868775440412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465169) (lf 747686058225090572) (lf 5436465169) (lf 5436465169)) (node (lf 9372063017957162926262) (lf 9076536751577721241612) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1220629) (lf 837764099630121004) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 8043618178033072422952) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 891802890870751265) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 78072305303566) (lf 3227907) (lf 3227907))) (node (node (lf 155037179789340) (lf 5756068777307456864272) (lf 155037179789340) (lf 155037179789340)) (node (lf 12685058221) (lf 9150666020136072118318) (lf 12685058221) (lf 12685058221)) (node (lf 8523604059) (lf 108858631045153) (lf 8523604059) (lf 8523604059)) (node (lf 3457321) (lf 747687701452734500) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1368199) (lf 3375473) (lf 9224480015829785559082) (lf 1368199)) (node (lf 97318121824393) (lf 6346391615862070296604) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877768) (lf 9372026966613175435342) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826572574767) (lf 7748398197666958622728) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863553039) (lf 954852741401444376) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 7600842271570151194654) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948497) (lf 738678859104550926) (lf 16174948497) (lf 16174948497)) (node (lf 1702429936633724986) (lf 9224137725765430362124) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 117108525670547) (lf 954862087988478004) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655833) (lf 9371900844932887904296) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 91270270042150) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 1107963581578461198) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 8043483056850111528976) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 7822347328837284118582) (lf 12819325111) (lf 12819325111)) (node (lf 14966972575) (lf 1157562557281550418) (lf 14966972575) (lf 14966972575)) (node (lf 3277107) (lf 90167335862308) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79791760605869320014209028) (lf 3187075) (lf 945864780378947654) (lf 79791760605869320014209028)) (node (lf 102816082665643) (lf 6641602571436743295004) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495245659191222284) (lf 9372063014101892137072) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1990867) (lf 945830695921139720) (lf 1990867) (lf 1990867))) (node (node (lf 113811198828687) (lf 1134996726765027356) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703081) (lf 7600959365160463040542) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 141296774529038) (lf 1744981) (lf 1744981)) (node (lf 14020102025499227422780) (lf 1125976880844750860) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282175623) (lf 981886984287633466) (lf 12282175623) (lf 12282175623)) (node (lf 16711622809) (lf 7600878309163263246382) (lf 16711622809) (lf 16711622809)) (node (lf 745555) (lf 93469293297706) (lf 745555) (lf 745555)) (node (lf 3522833) (lf 747678908983590932) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 7379481334988652527632) (lf 1319057) (lf 1319057)) (node (lf 466977) (lf 8043681238323460374586) (lf 466977) (lf 466977)) (node (lf 2105567) (lf 6272523563778688778248) (lf 2105567) (lf 2105567)) (node (lf 3522881) (lf 1125990074984284196) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11476787339) (lf 3441023) (lf 1126035154961088622) (lf 11476787339)) (node (lf 11068316686594672508940) (lf 7379535384781250838556) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6375989263) (lf 74775448141832) (lf 6375989263) (lf 6375989263)) (node (lf 66528440148023) (lf 6124985642184786214924) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849072140) (lf 774711505823563816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 7379481348182792060968) (lf 1482805) (lf 1482805)) (node (lf 1745045) (lf 945844442366623764) (lf 1745045) (lf 1745045)) (node (lf 1153061709118619838) (lf 6272640660667535507470) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10330573028833030774792) (lf 1080977171206242382) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 137451705688234) (lf 7896134300734210031662) (lf 137451705688234) (lf 137451705688234)) (node (lf 8389369941) (lf 1125993373518610465) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 7748524305053594992660) (lf 3391773) (lf 3391773))) (node (node (lf 810742502202319010) (lf 6862891440528599253016) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1450145) (lf 9298140900131284402234) (lf 1450145) (lf 1450145)) (node (lf 1925283) (lf 639585921259388936) (lf 1925283) (lf 1925283)) (node (lf 3260747) (lf 891803992664358950) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 1138823) (lf 3457359) (lf 945847188595556390) (lf 1138823)) (node (lf 30239724216359) (lf 8043483061248158040088) (lf 30239724216359) (lf 30239724216359)) (node (lf 14228750536) (lf 9372062984415078187066) (lf 14228750536) (lf 14228750536)) (node (lf 16577781959) (lf 6272559592575707807752) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217707533) (lf 734173610343907344) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 8855274910680699322396) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439662223) (lf 141296371826696) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905775440087) (lf 666609717644263436) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 114908697059465) (lf 900812295390167080) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 8855220874082240544808) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003847) (lf 88520619048980) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056895) (lf 747675610851360782) (lf 1056895) (lf 1056895))) (node (node (lf 12416393353) (lf 1117009266760155220) (lf 12416393353) (lf 12416393353)) (node (lf 8389107771) (lf 9371873826633658515502) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 141300532297778) (lf 14832853205) (lf 14832853205)) (node (lf 3490079) (lf 945837292588253204) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 9076689890457726533674) (lf 4764803079)) (node (lf 57727112241189) (lf 9297870665461944008728) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 8043744299713359953998) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772262573) (lf 9224110701968642834440) (lf 15772262573) (lf 15772262573))) (node (node (lf 112711552868493) (lf 734172511369134104) (lf 112711552868493) (lf 112711552868493)) (node (lf 25841409253391) (lf 9372062967922403770396) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 891801246301208588) (lf 5436416017) (lf 5436416017)) (node (lf 13872528070709319761976) (lf 7748380185467472363532) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 46731190509573) (lf 837765199141748782) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416639143) (lf 7600959370658021179432) (lf 12416639143) (lf 12416639143)) (node (lf 1777753) (lf 945846092506480676) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 891790798524825614) (lf 3326211) (lf 3326211))) (node (node (lf 6241361941) (lf 6715299469142098378768) (lf 6241361941) (lf 6241361941)) (node (lf 16980091037) (lf 8043618184630142189620) (lf 16980091037) (lf 16980091037)) (node (lf 8523604047) (lf 141300532625478) (lf 8523604047) (lf 8523604047)) (node (lf 3244331) (lf 9224119724561060380708) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541129293831) (lf 3506545) (lf 1126008766681628722) (lf 22541129293831)) (node (lf 828759099802173604) (lf 7526983236581629083676) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912455614601) (lf 9298140915524447191126) (lf 114912455614601) (lf 114912455614601)) (node (lf 1648379043718479918) (lf 891787497708077064) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 9961593105863934074886) (lf 1144003925751349272) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 855780697969049742) (lf 8043591150937750011934) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823505596499) (lf 88520215904270) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204578791643) (lf 1107962482066341900) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 810733705035423890) (lf 837769597188259894) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8120639529) (lf 9371927866530652176424) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 1157540564095877158) (lf 14564368537) (lf 14564368537)) (node (lf 3326221) (lf 738671706104954900) (lf 3326221) (lf 3326221))) (node (node (lf 14966579343) (lf 6862900443329807499280) (lf 14966579343) (lf 14966579343)) (node (lf 12819292319) (lf 9371900852629469298742) (lf 12819292319) (lf 12819292319)) (node (lf 778321) (lf 135248588226664) (lf 778321) (lf 778321)) (node (lf 3359031) (lf 891802893555384356) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92919001391241) (lf 3342715) (lf 1126008766681907270) (lf 92919001391241)) (node (lf 129204361715851) (lf 8855220867485170778140) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832738445) (lf 725156514947497992) (lf 14832738445) (lf 14832738445)) (node (lf 16980582581) (lf 1125974681821446152) (lf 16980582581) (lf 16980582581))) (node (node (lf 7600842271574581174406) (lf 810737553727979550) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686383) (lf 8043744273325080887326) (lf 16174686383) (lf 16174686383)) (node (lf 14564368595) (lf 738678859507204116) (lf 14564368595) (lf 14564368595)) (node (lf 2089087) (lf 666610817558544398) (lf 2089087) (lf 2089087))) (node (node (lf 14429905043) (lf 927851485340483656) (lf 14429905043) (lf 14429905043)) (node (lf 3959840811) (lf 9297978763947629002798) (lf 3959840811) (lf 3959840811)) (node (lf 1126021967399051474) (lf 945849385739436065) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293461) (lf 7748398204264028389396) (lf 3293461) (lf 3293461))) (node (node (lf 29140078370853) (lf 7600896307069098344464) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564857) (lf 9371864826031473524794) (lf 1564857) (lf 1564857)) (node (lf 1810593) (lf 630578722004631560) (lf 1810593) (lf 1810593)) (node (lf 3260743) (lf 765703203097755686) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335435) (lf 3277139) (lf 1107976775717945382) (lf 1335435)) (node (lf 1324087979945549830) (lf 6346391613663047041048) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1630279) (lf 8855401035659521736776) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 666607518621007880) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887797112474236461060) (lf 810737552788455440) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 97318390243469) (lf 8043699236229295472668) (lf 97318390243469) (lf 97318390243469)) (node (lf 122059751022734) (lf 1157560353292206088) (lf 122059751022734) (lf 122059751022734)) (node (lf 140204310323383) (lf 6125057699778824273932) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7674566190327676371080) (lf 963862690173468712) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416622757) (lf 7379517376979811090472) (lf 12416622757) (lf 12416622757)) (node (lf 135804250415303) (lf 1157562553120800788) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105599) (lf 7748398200965493506062) (lf 2105599) (lf 2105599))) (node (node (lf 3959676957) (lf 1135024764781297750) (lf 3959676957) (lf 3959676957)) (node (lf 4094009373) (lf 9150548926545760272430) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 17247830066) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 81371243282452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3424613) (lf 9076743933653255077930) (lf 9597689991)) (node (lf 57727649128457) (lf 8043618169236979400728) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035945575462789254) (lf 9371909873022863589454) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980222125) (lf 7748380183268449107976) (lf 16980222125) (lf 16980222125))) (node (node (lf 918828891648401546) (lf 783715955561054232) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61026049777679) (lf 7895963155152276619294) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948559) (lf 88520082178060) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410315055288) (lf 9224119711366920847372) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10182981046451145187332) (lf 981880387217866798) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135802505322663) (lf 9371864816135868874792) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401625) (lf 1157560355171254308) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 945833994053369870) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 7822104113566684741648) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341883) (lf 8043618185729653817398) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 115459526295634) (lf 14967070927) (lf 14967070927)) (node (lf 3391789) (lf 765702103586127908) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 1126015363751493682) (lf 40134926016521)) (node (lf 828759099802157192) (lf 8043492070646436053020) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6107553869) (lf 9372081014206750490710) (lf 6107553869) (lf 6107553869)) (node (lf 13577380161132323012656) (lf 1107960283043086344) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 113809185431691) (lf 810737553593761820) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288719401) (lf 7527109338470707314718) (lf 3288719401) (lf 3288719401)) (node (lf 120410819158163) (lf 1157533965415399438) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372081034554964132026) (lf 891789699415851020) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 954862087519273109) (lf 963870386754863158) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639129) (lf 8043618180232095678508) (lf 12416639129) (lf 12416639129)) (node (lf 9150562459341049888920) (lf 141298385092646) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3260687) (lf 738671710131486740) (lf 3260687) (lf 3260687))) (node (node (lf 270367) (lf 7822131135164449013776) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 9150566945342316298294) (lf 17114325151) (lf 17114325151)) (node (lf 761889) (lf 141303753916526) (lf 761889) (lf 761889)) (node (lf 3522871) (lf 945846089083928612) (lf 3522871) (lf 3522871)))) (node (node (node (lf 756688309946753158) (lf 3441021) (lf 1126015363751673938) (lf 756688309946753158)) (node (lf 8633913990596238000266) (lf 8043591149838238384156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 738665108095639560) (lf 5436465223) (lf 5436465223)) (node (lf 138555110080692) (lf 6051171644292049518604) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 26939175854093) (lf 927831144039825438) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879653521) (lf 9150566932148176764958) (lf 11879653521) (lf 11879653521)) (node (lf 14295916693) (lf 1157516373631746068) (lf 14295916693) (lf 14295916693)) (node (lf 115457138711704186634616894) (lf 738668407570071566) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 963857191877623942) (lf 1117002669690388552) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 138001394393259) (lf 9150422825756193669166) (lf 138001394393259) (lf 138001394393259)) (node (lf 137453719216338) (lf 93467146256426) (lf 137453719216338) (lf 137453719216338)) (node (lf 3490073) (lf 9224137730163476873236) (lf 3490073) (lf 3490073))) (node (node (lf 3557105701) (lf 9371873810140984098832) (lf 3557105701) (lf 3557105701)) (node (lf 1548473) (lf 9371873833230728282170) (lf 1548473) (lf 1548473)) (node (lf 2105553) (lf 6051171642093026263048) (lf 2105553) (lf 2105553)) (node (lf 3424585) (lf 891803990382493734) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1409359877) (lf 3424597) (lf 945849385739501610) (lf 1409359877)) (node (lf 127005875314855) (lf 7379409281792660979736) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468220762757857351) (lf 9371927884122838220872) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7047028777) (lf 6125057697579801018376) (lf 7047028777) (lf 7047028777))) (node (node (lf 86321394720907) (lf 918823943845543952) (lf 86321394720907) (lf 86321394720907)) (node (lf 12684992677) (lf 9371873816738053865500) (lf 12684992677) (lf 12684992677)) (node (lf 5436465229) (lf 666609719321985036) (lf 5436465229) (lf 5436465229)) (node (lf 9372063017957968363702) (lf 7748371178268217606156) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1220755) (lf 1134999476013858856) (lf 1220755) (lf 1220755)) (node (lf 12685058197) (lf 9297978760649094119464) (lf 12685058197) (lf 12685058197)) (node (lf 135804116164807) (lf 90163309215777) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 9224137726864941989902) (lf 3162371) (lf 3162371))) (node (node (lf 155035032076316) (lf 1117024659922944112) (lf 155035032076316) (lf 155035032076316)) (node (lf 12685107373) (lf 9150566940944269787182) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 141304022384690) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1125981278891261972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3285391) (lf 1125993373519118378) (lf 1171591)) (node (lf 97318121824421) (lf 9372026936926361485336) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259986953) (lf 9371927887421373104206) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554170245292) (lf 9224119709167897591816) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 17043571204103) (lf 900809545872900120) (lf 17043571204103) (lf 17043571204103)) (node (lf 105015105904807) (lf 6641611579735509680158) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432081) (lf 1157562552583929868) (lf 14027432081) (lf 14027432081)) (node (lf 68727731871803) (lf 765688909446594572) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86321931657363) (lf 819754099167117364) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 9150512894450206359592) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 765703198936973345) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 78072708399118) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853224596) (lf 6862891436130552741904) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 4228243487) (lf 9150485880549023481910) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 1108000967859552338) (lf 17114587351) (lf 17114587351)) (node (lf 3162419) (lf 891802890870865956) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 135247849963570) (lf 79791760605864921497911300)) (node (lf 163830319906859) (lf 9371657643955939688476) (lf 163830319906859) (lf 163830319906859)) (node (lf 22146662476) (lf 9298276025712291807322) (lf 22146662476) (lf 22146662476)) (node (lf 140753663295664) (lf 891787500392595464) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 96217938911371) (lf 963859940924637212) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288702993) (lf 9150422816960100646942) (lf 3288702993) (lf 3288702993)) (node (lf 1089988771796639890) (lf 141296774479886) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1711438235534573660) (lf 9224317869750525509644) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 10671562887) (lf 918836589504331834) (lf 10671562887) (lf 10671562887)) (node (lf 16711622837) (lf 9372026947921477763116) (lf 16711622837) (lf 16711622837)) (node (lf 6376087635) (lf 1125991174495322145) (lf 6376087635) (lf 6376087635)) (node (lf 3440913) (lf 747678905359712276) (lf 3440913) (lf 3440913))) (node (node (lf 1319071) (lf 9297870661063897497616) (lf 1319071) (lf 1319071)) (node (lf 516129) (lf 9372026953419035902006) (lf 516129) (lf 516129)) (node (lf 1827037) (lf 5460866824533992112136) (lf 1827037) (lf 1827037)) (node (lf 3440961) (lf 1107975676206317604) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900812294652559497) (lf 3359103) (lf 135247849963624) (lf 900812294652559497)) (node (lf 24741897609229) (lf 8855256896282189807644) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 765686706262515720) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 7748272099076415275020) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398537) (lf 1116982328389730334) (lf 44533509398537) (lf 44533509398537)) (node (lf 168228903354419) (lf 9372026940224896368670) (lf 168228903354419) (lf 168228903354419)) (node (lf 1810645) (lf 891794094777704468) (lf 1810645) (lf 1810645)) (node (lf 140204578889919) (lf 738668411596603406) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 963870386419810438) (lf 1117004868713644108) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 137451705696443) (lf 8855337970971087274030) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 141298653577258) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 81371242840084) (lf 3277083) (lf 3277083))) (node (node (lf 3557072901) (lf 5829873772398985314328) (lf 3557072901) (lf 3557072901)) (node (lf 1515697) (lf 9371909862027747311674) (lf 1515697) (lf 1515697)) (node (lf 1990887) (lf 7305550239107557474312) (lf 1990887) (lf 1990887)) (node (lf 3162443) (lf 1107976775717503014) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 2483200005) (lf 3318163) (lf 1125993373518676010) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 7895918115857467949080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1468220762757849094) (lf 9371927886321861476428) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 66527500509225) (lf 7748371176069194350600) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479093899) (lf 981874338628845584) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433647) (lf 9150566931048665137180) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 765688905285771276) (lf 5436448841) (lf 5436448841)) (node (lf 9372058511608756486326) (lf 9224110704167666089996) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29139004497941) (lf 927836092177694764) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 8855274917277769089064) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967038151) (lf 891802896977936420) (lf 14967038151) (lf 14967038151)) (node (lf 3260675) (lf 78072707956750) (lf 3260675) (lf 3260675))) (node (node (lf 155037179789342) (lf 5829855753602429288464) (lf 155037179789342) (lf 155037179789342)) (node (lf 12685058205) (lf 9372026949020989390894) (lf 12685058205) (lf 12685058205)) (node (lf 6376087583) (lf 108862456528966) (lf 6376087583) (lf 6376087583)) (node (lf 3506473) (lf 7305658340891777351716) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1630343) (lf 3408241) (lf 945864778902454322) (lf 1630343)) (node (lf 101716168335497) (lf 6420178592157042720796) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532535098593320968) (lf 9372062995410194464846) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 62129856700463) (lf 765686710423339016) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43432789794823) (lf 963859940656201752) (lf 43432789794823) (lf 43432789794823)) (node (lf 7010555477762724118670) (lf 7895990176750040891422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 1157515273717448718) (lf 1728595) (lf 1728595)) (node (lf 140204713140443) (lf 891789696731332620) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 99516339658901) (lf 963869287243235380) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639543) (lf 8855401018067335692328) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 141298384650278) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 1125977980356378638) (lf 3293449) (lf 3293449))) (node (node (lf 6375596047) (lf 6198817656675055681552) (lf 6375596047) (lf 6375596047)) (node (lf 12819325103) (lf 7896134305132256542774) (lf 12819325103) (lf 12819325103)) (node (lf 17114587295) (lf 10805428328) (lf 17114587295) (lf 17114587295)) (node (lf 3309875) (lf 1107975676205875236) (lf 3309875) (lf 3309875)))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 945864780781600838) (lf 84122371432583)) (node (lf 96218878664843) (lf 7822194192156302082076) (lf 96218878664843) (lf 96218878664843)) (node (lf 1712333) (lf 9372081028500401651824) (lf 1712333) (lf 1712333)) (node (lf 16846348531) (lf 9076743914961557405704) (lf 16846348531) (lf 16846348531))) (node (node (lf 6420178585566483398790) (lf 1144003926019784732) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703057) (lf 8043708244528061857822) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369429) (lf 1107974028549603342) (lf 48933972369429) (lf 48933972369429)) (node (lf 1711438235534327868) (lf 9224479999337111142412) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 14429659271) (lf 1080966176089964602) (lf 14429659271) (lf 14429659271)) (node (lf 1531963) (lf 7822239238048180518958) (lf 1531963) (lf 1531963)) (node (lf 8255135827) (lf 141298653085738) (lf 8255135827) (lf 8255135827)) (node (lf 3178773) (lf 747678909386244116) (lf 3178773) (lf 3178773))) (node (node (lf 1351843) (lf 7600842263873569800208) (lf 1351843) (lf 1351843)) (node (lf 1056825) (lf 9150485882748046737466) (lf 1056825) (lf 1056825)) (node (lf 1826977) (lf 630578717978099720) (lf 1826977) (lf 1826977)) (node (lf 3547567) (lf 9224480012531250675748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 93468018966667) (lf 3473791) (lf 93468018966667) (lf 93468018966667)) (node (lf 11068316686594672459788) (lf 7527109337371195686940) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449731087) (lf 891801246032773128) (lf 7449731087) (lf 7449731087)) (node (lf 69826975031351) (lf 6272559594774731063308) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849072136) (lf 783718705078321192) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339638579237) (lf 7600842277067709333544) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1157540562887917588) (lf 1761367) (lf 1761367)) (node (lf 9445881521099733975230) (lf 747675606824828942) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84628054252200188107194376) (lf 1117005968225271886) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548349) (lf 8043708253324154880046) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 1125993376136511530) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 891794097059708948) (lf 3440925) (lf 3440925))) (node (node (lf 94569275629730) (lf 7379400274593406222360) (lf 94569275629730) (lf 94569275629730)) (node (lf 2105521) (lf 9371927876426256826426) (lf 2105521) (lf 2105521)) (node (lf 1990819) (lf 9076437670186895654920) (lf 1990819) (lf 1990819)) (node (lf 3293515) (lf 891803993067012134) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 1204359) (lf 3162451) (lf 9076743931454231822374) (lf 1204359)) (node (lf 30239321546759) (lf 8855139800492854706200) (lf 30239321546759) (lf 30239321546759)) (node (lf 1671368) (lf 8855365006862502707272) (lf 1671368) (lf 1671368)) (node (lf 16577781927) (lf 666607514997129224) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932933) (lf 756694357259911184) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611234469) (lf 9150422815860589019164) (lf 11611234469) (lf 11611234469)) (node (lf 122059751022790) (lf 88519813742600) (lf 122059751022790) (lf 122059751022790)) (node (lf 136905775440055) (lf 666609718046916620) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 114910844559503) (lf 918826693899681832) (lf 114910844559503) (lf 114910844559503)) (node (lf 11363464596172608782356) (lf 9150368779262130241576) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12618104422856315822162) (lf 141297177182228) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1056893) (lf 9224119712466432475150) (lf 1056893) (lf 1056893))) (node (node (lf 14563877001) (lf 1144030864524427348) (lf 14563877001) (lf 14563877001)) (node (lf 4094074925) (lf 9298113871936450363438) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 115459526115378) (lf 14832853197) (lf 14832853197)) (node (lf 3522847) (lf 945837292990906388) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 9224263843047671382058) (lf 2617368583)) (node (lf 57727112241161) (lf 9371657641756916432920) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023109831) (lf 8855401038958056620110) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980517069) (lf 6272640657369000624136) (lf 16980517069) (lf 16980517069))) (node (node (lf 112711552966797) (lf 734173610880778264) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049810471) (lf 9372080982320913285148) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 76972793536524) (lf 7583965201) (lf 7583965201)) (node (lf 16712130777) (lf 747674510937079820) (lf 16712130777) (lf 16712130777))) (node (node (lf 46732801187861) (lf 918829992434565166) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 8855337967672552390696) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 90170758856740) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 891790798927478798) (lf 3350935) (lf 3350935))) (node (node (lf 6241361933) (lf 6862873421732043227152) (lf 6241361933) (lf 6241361933)) (node (lf 1564735) (lf 9371873829932193398836) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 1157560357452955718) (lf 6375989279) (lf 6375989279)) (node (lf 3260715) (lf 765702099962249252) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541129293829) (lf 3539313) (lf 115455700910130) (lf 22541129293829)) (node (lf 792726454291169416) (lf 7600770212876601507868) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027399305) (lf 9371927891819419615318) (lf 14027399305) (lf 14027399305)) (node (lf 1648386740299874350) (lf 945830694041829384) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 9961593105864873598982) (lf 734173611149213724) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 855780147877691534) (lf 6863008537417445982238) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953392339) (lf 141296774037518) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204578660539) (lf 1125976880844259340) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 954848893111279762) (lf 900819991971561526) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8120639513) (lf 9372026945722454507560) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 91266444738593) (lf 16711885001) (lf 16711885001)) (node (lf 3162383) (lf 7305649324896429572116) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 7379409277394614468624) (lf 14966841503) (lf 14966841503)) (node (lf 17114325175) (lf 8855401025763917086774) (lf 17114325175) (lf 17114325175)) (node (lf 1056863) (lf 141303753916520) (lf 1056863) (lf 1056863)) (node (lf 3408183) (lf 9076689887159191650340) (lf 3408183) (lf 3408183)))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 1107994367904038982) (lf 110511187435657)) (node (lf 6862972516324592599178) (lf 9297942725255005323292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679501) (lf 1157502079175065608) (lf 1679501) (lf 1679501)) (node (lf 16711852213) (lf 1107960283043577864) (lf 16711852213) (lf 16711852213))) (node (node (lf 7600842271574514024582) (lf 837759151492251678) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879686313) (lf 9298122870339612098590) (lf 11879686313) (lf 11879686313)) (node (lf 14832804051) (lf 738671711406555156) (lf 14832804051) (lf 14832804051)) (node (lf 69827243729007) (lf 9076464695083194810382) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 14429905055) (lf 963880282359513160) (lf 14429905055) (lf 14429905055)) (node (lf 67623924949035) (lf 7600896323561772761134) (lf 67623924949035) (lf 67623924949035)) (node (lf 122060556427474) (lf 1157540564364312618) (lf 122060556427474) (lf 122060556427474)) (node (lf 3408153) (lf 765693307493105684) (lf 3408153) (lf 3408153))) (node (node (lf 24741763391493) (lf 8043618164838932889616) (lf 24741763391493) (lf 24741763391493)) (node (lf 1564849) (lf 8043708259921224646714) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 9076428662987640897544) (lf 1777873) (lf 1777873)) (node (lf 3293511) (lf 765703203500408870) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335443) (lf 3293523) (lf 1125991174495862822) (lf 1335443)) (node (lf 1324087980348203014) (lf 6420178589958019465240) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 47834058006599) (lf 9371909869724328706120) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161865) (lf 666607519023661064) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887797121270329483268) (lf 819744752043212816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686309) (lf 9371864809538799108124) (lf 11879686309) (lf 11879686309)) (node (lf 999913480378695822) (lf 1157562552315494408) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204310192311) (lf 6272631652368769122316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850316) (lf 981877088682983464) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622741) (lf 7896026211044618059816) (lf 12416622741) (lf 12416622741)) (node (lf 14564384967) (lf 747687700647411745) (lf 14564384967) (lf 14564384967)) (node (lf 2105597) (lf 765690008958222350) (lf 2105597) (lf 2105597))) (node (node (lf 6107160605) (lf 1144031964036055126) (lf 6107160605) (lf 6107160605)) (node (lf 8389107757) (lf 9298122879135705120814) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 10805428274) (lf 16980353229) (lf 16980353229)) (node (lf 3211559) (lf 1107966880113295380) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122439) (lf 3211631) (lf 9224317886243199926314) (lf 1122439)) (node (lf 89462576903014139050622984) (lf 7896134288639582126104) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1035945575865442438) (lf 8855419053356566134862) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 138554573144268) (lf 747672311913824264) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 918828892453707914) (lf 810737553325326360) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318524510375) (lf 9297915704756752678942) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448465) (lf 76974471888908) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 765688905822715916) (lf 2056315) (lf 2056315))) (node (node (lf 10182981059645553180693) (lf 1080959579020197934) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 16577454263) (lf 7822347321140702724136) (lf 16577454263) (lf 16577454263)) (node (lf 5973385289) (lf 1125990074983677985) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 945833994456023054) (lf 3514795) (lf 3514795))) (node (node (lf 121506572181645) (lf 7895891089861657165840) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 9297996782744185028662) (lf 4228309039) (lf 4228309039)) (node (lf 17114587355) (lf 141301337882706) (lf 17114587355) (lf 17114587355)) (node (lf 3440941) (lf 765702103988781092) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 7382827058) (lf 40134926082057)) (node (lf 1400875) (lf 8855148809891132719132) (lf 1400875) (lf 1400875)) (node (lf 181425459019852) (lf 9150666044325327929434) (lf 181425459019852) (lf 181425459019852)) (node (lf 111225898279995991730552880) (lf 1125974681821003784) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 96217938927759) (lf 900809546141335580) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719377) (lf 7822257243650597011486) (lf 3288719377) (lf 3288719377)) (node (lf 133605361377491) (lf 945844441963970574) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298289549712696230074) (lf 9224263826554996965388) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10671562899) (lf 981884785264377910) (lf 10671562899) (lf 10671562899)) (node (lf 16711622839) (lf 8043708252224643252268) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 91270270533670) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 9076536755975767752724) (lf 3293455) (lf 3293455))) (node (node (lf 270365) (lf 7895918111459421437968) (lf 270365) (lf 270365)) (node (lf 9371806279240076607646) (lf 9298140897932261146678) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 729121) (lf 141304022384750) (lf 729121) (lf 729121)) (node (lf 3350935) (lf 9076743930354720194596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900803498022609030) (lf 3473789) (lf 1108000964973805650) (lf 900803498022609030)) (node (lf 8633913991695749628042) (lf 6863008536317934354460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 738678858701897736) (lf 7449747535) (lf 7449747535)) (node (lf 136355683926196) (lf 6272532573176966791180) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 44531361898509) (lf 963859941058854942) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686377) (lf 9298140884738121613342) (lf 16174686377) (lf 16174686377)) (node (lf 1777877) (lf 765693303332282388) (lf 1777877) (lf 1777877)) (node (lf 115457138711704186097745982) (lf 7305649321597894688782) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 963870386419859602) (lf 1135017068199903304) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 138001528610987) (lf 9371783754641110941742) (lf 138001528610987) (lf 138001528610987)) (node (lf 137453853434066) (lf 141298653528106) (lf 137453853434066) (lf 137453853434066)) (node (lf 3162395) (lf 891794094777843732) (lf 3162395) (lf 3162395))) (node (node (lf 2751766533) (lf 9371927853336512643088) (lf 2751766533) (lf 2751766533)) (node (lf 1548465) (lf 8043735281518988918842) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 6124958618387998687240) (lf 1712289) (lf 1712289)) (node (lf 3457353) (lf 945847186716246054) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 2483101701) (lf 3359063) (lf 93465468092458) (lf 2483101701)) (node (lf 127005875364007) (lf 7526983234382605828120) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664488512367419398) (lf 9372026963314640552008) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 66528037642313) (lf 6272631650169745866760) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743115) (lf 927831143100301328) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611185293) (lf 8043735265026314502172) (lf 11611185293) (lf 11611185293)) (node (lf 5436465225) (lf 1157506477490077708) (lf 5436465225) (lf 5436465225)) (node (lf 9372063017957968232630) (lf 738667311682322444) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14161191059) (lf 1144006675268616232) (lf 14161191059) (lf 14161191059)) (node (lf 12148056213) (lf 9371765736944066543656) (lf 12148056213) (lf 12148056213)) (node (lf 14430134471) (lf 90170758414372) (lf 14430134471) (lf 14430134471)) (node (lf 3195139) (lf 891790796242960398) (lf 3195139) (lf 3195139))) (node (node (lf 155037179559964) (lf 1144046257687216240) (lf 155037179559964) (lf 155037179559964)) (node (lf 12685107357) (lf 9298140893534214635566) (lf 12685107357) (lf 12685107357)) (node (lf 6376087639) (lf 945864784204152902) (lf 6376087639) (lf 6376087639)) (node (lf 3326247) (lf 9224480003735157653524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3309935) (lf 1107978974741250090) (lf 11208351879)) (node (lf 101716168335525) (lf 9372080980121890029592) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101532535098593321030) (lf 9150666037728258162766) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 138554572898476) (lf 765686706799460360) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 25840603766799) (lf 918823944382414872) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 7379481342685233922078) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948553) (lf 725160913396727822) (lf 16174948553) (lf 16174948553)) (node (lf 69827243499579) (lf 765688909849247756) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99516071190675) (lf 837768497676632116) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 9298086847040151207976) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 765703206922960934) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 1107963581578412046) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853224588) (lf 7379400270195359711248) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341871) (lf 9371846809433940754486) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1157560358258262098) (lf 14967038111) (lf 14967038111)) (node (lf 3195187) (lf 945846087204618276) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79791760605869319544422404) (lf 3506553) (lf 137447141654578) (lf 79791760605869319544422404)) (node (lf 163831125213227) (lf 8043537106642709839900) (lf 163831125213227) (lf 163831125213227)) (node (lf 22146662478) (lf 9372063002007264231514) (lf 22146662478) (lf 22146662478)) (node (lf 2023667) (lf 9224263824355973709832) (lf 2023667) (lf 2023667))) (node (node (lf 113810124955787) (lf 981874339434151964) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583703085) (lf 9297996769550045495326) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970819895442) (lf 78072707817486) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1711438235534573628) (lf 76973196771340) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 12282224793) (lf 927843788759089210) (lf 12282224793) (lf 12282224793)) (node (lf 12416524441) (lf 6863008546213539004462) (lf 12416524441) (lf 12416524441)) (node (lf 778331) (lf 1157562554328760358) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 7305658332095684329492) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 6420223621556246741008) (lf 1319069) (lf 1319069)) (node (lf 499745) (lf 9372062982216054931510) (lf 499745) (lf 499745)) (node (lf 1827033) (lf 6051162634893771505672) (lf 1827033) (lf 1827033)) (node (lf 3473729) (lf 1125990074984235044) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597722763) (lf 3383707) (lf 137447141654632) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 9297978754052024352796) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302181903) (lf 765700456466169864) (lf 5302181903) (lf 5302181903)) (node (lf 69827109511255) (lf 639588119879991308) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82208726765350394861289480) (lf 1134996726899245086) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 168229171789875) (lf 9372080983420424912926) (lf 168229171789875) (lf 168229171789875)) (node (lf 14832803989) (lf 891801246838079508) (lf 14832803989) (lf 14832803989)) (node (lf 140204310257855) (lf 9076536752677232869390) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1253401) (lf 963883580894396494) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261226) (lf 9150485876150976970798) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6241869853) (lf 1107978974740693025) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 1107966880112853012) (lf 3293467) (lf 3293467))) (node (node (lf 10773132750418941878276) (lf 6346382606463792283672) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1515681) (lf 8855419042361449857082) (lf 1515681) (lf 1515681)) (node (lf 1892515) (lf 7748272096877392019464) (lf 1892515) (lf 1892515)) (node (lf 3195211) (lf 1125991174495420454) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1105927) (lf 3375457) (lf 7748524317148222898218) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8043492068447412797464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393167559) (lf 9372026965513663807564) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056427) (lf 738665112659066888) (lf 2056427) (lf 2056427))) (node (node (lf 112711552835723) (lf 1080953530431176720) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189349415) (lf 9298140883638609985564) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965261) (lf 765700456734605324) (lf 7583965261) (lf 7583965261)) (node (lf 13872528070710259417144) (lf 6272640659568023879692) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46731190542357) (lf 981879287706239020) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680295) (lf 9150422822457658785832) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577716439) (lf 891802894830452772) (lf 16577716439) (lf 16577716439)) (node (lf 3285391) (lf 1107963581577969678) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 6346364587667236257808) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 9372062977818008420398) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 141300532576326) (lf 6376054863) (lf 6376054863)) (node (lf 3522857) (lf 7748380198661611896868) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 108858631045170) (lf 13356032135)) (node (lf 97318121808009) (lf 6641539521041959993372) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399367) (lf 9372081009808703979598) (lf 14027399367) (lf 14027399367)) (node (lf 69826438094895) (lf 765686710825992200) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 981874339165716504) (lf 43433863667727) (lf 43433863667727)) (node (lf 855780697969082534) (lf 8043564129339985739806) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 50033618231379) (lf 747686058359308302) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140411) (lf 945832893065084940) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 117108525703317) (lf 981883685752750132) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639465) (lf 9371909852132142661672) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 891803996489564198) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 9224480000436622770190) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 6346391609265000529936) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 9150512902146787754038) (lf 12819325087) (lf 12819325087)) (node (lf 9371950412022486253726) (lf 17247879272) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326259) (lf 1125990074983792676) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110510650499207) (lf 3244411) (lf 9224317901636362715206) (lf 110510650499207)) (node (lf 102815948431499) (lf 8043555121041219354652) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027432077) (lf 9372081032898448162936) (lf 14027432077) (lf 14027432077)) (node (lf 16577880275) (lf 9224317867551502254088) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600770206283894702214) (lf 756694358199435294) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702701) (lf 8855364983772758523934) (lf 11879702701) (lf 11879702701)) (node (lf 51132995624981) (lf 1157560353694859278) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072827) (lf 6051198666989325418510) (lf 2072827) (lf 2072827))) (node (node (lf 14429905049) (lf 1116994973108994106) (lf 14429905049) (lf 14429905049)) (node (lf 4094124075) (lf 7896026214343152943150) (lf 4094124075) (lf 4094124075)) (node (lf 1007707) (lf 891806189405683745) (lf 1007707) (lf 1007707)) (node (lf 3195157) (lf 9224119715764967358484) (lf 3195157) (lf 3195157))) (node (node (lf 1368227) (lf 7895990169053459496976) (lf 1368227) (lf 1368227)) (node (lf 401441) (lf 9298059835337991585850) (lf 401441) (lf 401441)) (node (lf 1810649) (lf 7305541231908302716936) (lf 1810649) (lf 1810649)) (node (lf 3162439) (lf 765703199473877030) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 7600896313666168111132) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197523471) (lf 945844441561317384) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684412239320891446) (lf 666609714020384780) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907429036952849055752) (lf 810740302842593320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339638579221) (lf 7822203205952626606120) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 81370840047636) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153061709118423230) (lf 7305658328797149446158) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10268876937) (lf 1135020366734786638) (lf 10268876937) (lf 10268876937)) (node (lf 4094124085) (lf 8855364992568851546158) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 1125993373989027882) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 891794097462362132) (lf 3490077) (lf 3490077))) (node (node (lf 98967322140834) (lf 7526974227183351070744) (lf 98967322140834) (lf 98967322140834)) (node (lf 2105505) (lf 9298239979323086733370) (lf 2105505) (lf 2105505)) (node (lf 133056612319394) (lf 9224011622776840503304) (lf 133056612319394) (lf 133056612319394)) (node (lf 3342667) (lf 9076689888258703278118) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p35529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100c5db51e58bda0ffc1fe80a50225428e38787110cb6428a8a9c85310d943fe0fc824497a31c343888bd70e2643fa5d8c70d0e222f5c3898bd512a2178c1ff83fd07f20fcc1f585f30c42479c5d891e517a2186430b8b17176e0934122806900c6087c1618077036a454a5e8c61f0e2217e4387866b09d2372c38685e30bb615946d7855917a1479638885f90e1e188430f8bb10cd61c345eb871317aa178c2ed83fd07e60a6c31b840309d22edc2b2861717a22ee66e585591b5d2ec65d887130e1e47925d8d1eb23ce187c31085f90e1a1c445eb871317aa1c3c5ec87030bc60ffc1f981b914f2160c1c886dd10d21ca441e866b1762100c31b8bb903f2127c58b82db0c3219428f5c5f90e221c3c3364bb18e1a0fac1f9837317621c445eb871317aa2edc30b91e99b1a35bc1b38dcaa3cf17e4388870f0cda17e4388870f0cd6187c310870d0bc6176c1f983eb028629e41bb856b176206445e851e5852e478e2338636a3c317a41ff83f9005e062a8efc07b002147761f983eb21de0dd28edcda908ea373a8ecc36721cd475e262880d8006203441a871ca3ab159c36451d38f4a202a8e8c00300ae1cd438a51cf80aa1e363c6873590b61cd2894c7972252106a8e6c03d085d472e2ac84c2a3931c4c38786210c5d471e38685b90be147162c481b6a3870efc0e45199a33206aa8e0c5db091146fe1f585db039146f62c691b0a37714e420447b387021eca8c9c5d32326138a8dcc5d30dda21d440f51b7873a075c2c691b5828606d28d9c3972363075c0da51af83ae0e5c1dd840095b72b6c2b3508187ea0f9484051ad8cb217fa8d5c7e1083533a62d6869b0b0a161c2054ce599d2339420051a98fa60f8234dc4ab0d3617c256dc4d309aa19842b54ab795b602ec05c8ab695b72b6c05b8b70a34f1514204518fa31e0f828d2c1dd03be090a8d1c6570d291a6e22084888847108c00846978d2e17d434d51a18cba1a4a8cfc36705f14676398882aa3371cac42851998ba61dec4358820a32f1644205519583ae164405381b6a3272084409c86b1025209e39788270ba546461c788028f6715e43d948038afe1ece13e845b0f6620a4401518f8fa221d643b8874a31b156c7e847c190d61f028c5c24b007e112a8c4c3691425461e2619185833a460e405877390961dca8c0c61f0c6945fe30f8632a2fb0b9c1cd81f9053534c66988d33080145ee0fc824c8efb06ac184877d0f87214c3e151798cba17fa8bbc6230bfd33b62a28ceca2eb18242ff517389f6051a8b8c39b05ce10028b7c61f0bfd33b62a4840899d733ac6768400a2db16c42b3516b9aba356c2004d379a6e34e4200516987760dc2185c1dd061608dc0ff5167906a1e9a8b2c45908a9458e22990b304ad1d263a4885d0fed4586261915f88aa4576886880aa2b71ddc8acc81d10c5455e063874b0fc545461c89150a2ab1e443a5c84b0e951c663f087190fee114a8a9c46701551bc638286f0a2a31c1c2c183e103561f4c435877aa29f0f8442088430fad1c7e0ce87750e3e1fec22b514d9016217e425885e902f21dc40b514ba18a1e8a8a4c3170401451e1f087d30e521eb413e4b1f8e261c3c3868c3f0c7630e258ec5ed07fe0ff4052810e96331c4c3888b1f1632185c58e50df8cbe437a891d1230831451640e87e6a2870a9412c4d138c02344a8a0c44b081144fe00c913da202000c864d0c90ee544ee008802d049544e60dd819c98931c4c3888c488e4f1c9c3d551378f521c8e00187218e461c8289ac457226742cc12c5131a1521062897c7270f2d44b63cb912b883a44a639387e8a24f1f8420e512590ba1d2286ed0dd041d448e3f3881d0f294486261911f89b6102a88ec4190862101a88dc7e10e321fdc22b5119837605d25e9c7130e22186c30e8bd2a22f443c20e4c498c361874624511582320042889c50522231074262910f8fc22174404510d90961fe2877c70f0e1a187c877910b8cb21b22884c32105f1441e14d8630a20b202c26150f18e261c3c87851038ede1d7642d875ca20306840cd50ff8c1a2f5287ec50521cd43ee0178010a1f30bdc87284c2a1ef207440750f584b618c2879c835101943c61438630a1df42e4876c5e30bb6159a875c02b041943a61538254a1cf131417c90e5901e20743de50e3804e0ab410750e19b9a11d46d350df8e221c3428c8692899b133400841338342006409950b98cc242e286ec78f0e321edc17c50db83c2004412f8200a1a3045c86850d98f6a1e2642d8788a1af04e400850d5863219b2869c85b0e7d4346275814a89db1c4438784ed0cd5433e41a87baa19b1154865c0030ff24326425871aa18f0404016807701c14316845820aa18709c431850c18f5242fe39187fd08a942f633e8b9ea17719ec61e50b98e221c3c85150b780ee42ba85ad0b108ad42ce3d490b1903a1ff2857c039002142b623a90ab88ae1074854d0950fed429e388870d0a2a1a4a852c517085d428e274866aa1431c4c3868b93173218e422b509f806a004284ec5fb213701dc0168010a13301dc00850978f52096284ac85d0fc11e9642587a4a127156c6d95091986a18ec617508f8a2e1362846c7a3211721743c7508988ea1072843c2a704b1421623a8456a10700ac107508183be078415e507f89460b6c30d864ea0fb0ff41fc82110489) (ReplayFast.packedGroup 6 0xfac08a817900221da403c872b06e21f54600838507560f8416c82d313e2025c5aa427784ee462c07b870d0e2603d44cb8115002202748b942778e1a1c4c1168af502aa03dc07a89970bda178c1ff83fd07f20fcc18c81e3047207e45aa82770596087c0b5800b036a2a8c0548111056e48923d6c7110e1a468a165c22d01ea055407b87110e1e17a42ed85f50c12181c33584e90a4605ca13bc70f0e1a1c4c62e838f045a2bd40aa871118b603d451a834703a201fc38183f307d608445ce83b505960f843e987290f5a09dc1278251244128ae1f0817b0faa1f164298768884717b41ff83fd01a60442116c42301ee1c4c3868997045a1dee0b08010845b14c421180f70e1a1c4c4cb822d00211cce5518583023a06ac3bd81788db31f541f0422d8e1a1c443898c5b045a19ec0b18c4a88470ffc905422d82aa080c38687110e26316c07a8a35068e14dc3878c5d0e06178c1ff83f307d604540da8aa30d42160c1c8884d109e1ccc39487c510d20c8c36c83a90d5e0dd4600415581ee1c4c38689970e22316c0aa8011045a2bd40b081630a62312c34b867b1b2643bc8ee8dd106d23002116c70f0e1a1c4c62e83f301ee265c0aa80110bc60ffc08a81b515460e4407a8a350e22316c1a3853703a21c0c1fe83f907d6108c39487670fa6213c0bd86a50d42010433a824b06662d1c298822d2425108e387870d0e2631741f980f7132e055400885e307fe04540da8aa30722160c08c87030bb621a436c818f0d5e15a462941558e261c3c38683ff07fa0fac03c807702aa0af48df8b9d15ea02dc4f88099012e18da0aac70f0e1a1c4c62e85e30bb60fcc1f5807900ee43bc1bb856b19c2300435a8c5281ef03dc07a91510bda0ffc1fe802f022103de01780f70bda055451591c1084528ae00380050e261c344cb80371455108e07b870d0e2627c461d8423173a02ec66d84751999108e1fe83eb04260b120aac3fd07f22f6207bc70d0e2627c4003800501ea28d40e8807f132e2d1c02482d9005e04ec8f4872b0eaa03fc07b849b016630ec2118154a3d3012438687110e26316c1a3853703a21da40bd5151807200b401b85ed0bd20ff41fc824b089604ea0aac70d0e2617b41fe83ff022227c42ed849b091230ea07ac07f0e1e1c343898c5d0e22316c38185ed07fe0ff490f91e102aa00bc0ad815d006a47a408d8af50a621a5c62581111546073419e83b10a56168c33d89f10b060e448a8919901ea323290fd2230e261c340a7921f15ea2a8c0c691dd18011f3639887cca4471c4c386899707fe0fcc1f5801100f201dc90e91bf1546488c57a522785563542912c70d0e260fcc1f5922290ef21dc3e25223831a48861b88c00a3d347a48f0521f8bc60ffc1f98135036948763878713013a026c31b521b90ae4866414876ca42f0b4432851e58c36479290acd9f08ea36fa909c3b107c1172e1a191f30b961a920d5c391035545062f685e909f645028f8c7130e221c3c33585f90c6147be389870d23de185c8f851ef8e261c348f78c16a2f70ff41fc917a983f186460f52118e261c3c318520f8ba603ec3968824a41b1e0440f520b80ee46fa396c72d0ead20ee41d878190ee1e028a9d1531029212642e8848a41308e40ff52078e221c3c38686570d261a5433684fd06360bec26090e505e94806388870d24014816388870d0c0a1a52901c7110e1a0fe41f583330cae1814900c5210d2547fe10691fd8f26433c17a51fb82fe04540b851f98e221c3c2fe866ca3ef15648ec51f18c3a2d1a0ffc1dd03fd47be30c8b2aa3d31c44387813f027a19ca8f2c04d190946d60a1866a82771c4c388870d18b628d45a38c170c3a013c64241398e221c3c09d81390ce5462e27d840aa2770dd41374c2187f20fcc27d8318983f01246424c1d806a04425f2c5ed07fe0ff405880af00ee04423bec1cf0ef9018e2f685e907fa0fe4031918a97b300fc1254bd78bda0ffc1fe806902252f4619090ef1ba12ede1998bb1864214c2596c6cb1b9521ae388870d18421c4c60f870f07e60fac31b886b151e18bc8e4861f22fa2cb41b9861923d22f92435c86b151f1c4c388870f0cda17e4317486b8e1e1c4c31b828b0e1a1c442f183ff07e618bc2fc861f0cd62ec48da8a8e8ef71dec435876697631c342f185db07e60fac1bb856b17ca064460e48418e5a21025d1c6a5087a21543f7c8430fdd1fb63f68853107d2c5e01b801094570ff41fc913a8f3f1cc43cf49e38236138a298cbb10e1a1c445eb87130e1e18bc29891ef02362f44386871117ae1c4c5ea870f17b21c0c2f683ff07fa2e8c53c81cf0b060e448f686dd07b20d141a3886910e22c5c51587290e5e20f43bf86510356128c253807f176e278c0358112974747bc08d87130e1e2ec4317863117a21c343888bd717aa1c0c8f886a5109e214442b87290e561cbc434883f0eda2e8c51581d102fa01048f289e323eb0b74253865097471c3c3868bd90e0604fc09e8bc5174615ec8f9c38b0db947c61a38343145604f45d151ef8e261c3c5d8862f0c621c342f183ff07e647bc53c80a7037147be5e8870d0e222f5c3898bd50e1e2f6438185e907fe0fe42c183910dba47b443483d9068a0d1c3948b17145620f40c5865100d6128c5db51ed8722160c35286dd23d7213c8f3c86b10d114c62988535178a)) (q (ReplayFast.packedGroup 6 0x1c3c38685db02ba0f4c2b481550cb6258c266c4cd0cd50f4e0ae85e301ea1c44387870d0bb6196436585fb0cd613342b3415d89da05543868bfd02ba157c2ad8dba82bb046432d908e82ab05541b4836b1ab905566c083651b2903d638685e307fe0fcc1f581b702aa01ec07a8371084613b4366815d02b603541e9415d87e60fac1b885e307fe06dc076870d02ba1cac3948bec8e57178c1f983ff036e0fac1b8815d0e1a03b40c88c350e5318f465881a11a0d057638680ed0e1e2a9c54a8aa1151618f40ae46cd87e601ec1f5837108461c3406b83d387a6140e52a8aa103262a2a276c70f0e1a04da211c70f0e1a178c2ed856b0ace187c33086ca87a70fcc1f5837108460f4a21cc7310f0d108e38682ca87a71c341e8cbfd031e2b620aac15500fa09de389870f0c4218c2130d14f0ca105561ff85ed07fa043c2f183f3036e03b4388870f0e1a176c1fc807d04c2097c13b8287214609142b386cd07a605541e88aa50c3229621e9c44300e10f462f185db0ace0ffc8df870d02aa0b2c19ec0ed0e221c34602861916450b2e0c8818d15e109de03e85db0bda0974246800d07fa0fe4304842b0436110c143824c82b71c340ad8a68845b0dac12b415d8d6a373a0adc70d173206445b741558bb6178c2b285ed07fa0ffc087870d1952321466a8daf1b9603ac2ac89ee827335346e383211b1903d6388870f07fa0fcc27d867323e20c5c14d40ed8e261c342f183ff07e603d407681b7154504de30f86cc81f31dfc39788710db903de43680f38e56205427140ef805a477a076c7130e1a03b439488690e1e31741c885830e061b72076c70f0e1a1c4c62e8391039e03d43888c5b0bda0ffc1fe876701da2ea40778a350a6e0d1c0bd81790082047c0898c4113e201240258b47182e03cc0f181f916aa020416a840310d6128440140f387fa0fe412640f18cb613b2077c0f50e1a1c443898c5b0bda0ffc1fe80ef13e2044c13b817f01ed03be38687110e26316c0788c4b0a5603b45d488210f061c3c62e8583039e03d438180f9026e0f441a2833d168e14c409c815702fe2bd42d185d3038203cc0778c66826f213c386871301da2ea43888c5b01e2312c29580f90fa61c3c62e8391039e265c38183f307d60f840aa81370d4219ec298815702b62bd400883b507562e74600826306e105563e981cf0e1e1c343898c5d07221c0c42780f907c2208409c91e107fe0fe42f4818b01d21c34388871318b614ac4cb870300e2057400881550d41057638687110e26316c295870f18ba160c0e787030bda176c0ae8af50b460ed42e98b9d093630ec06c844309110576389870d0bb60ffc0ab853107520ebc6008b9d01aa470a09cc3ff07f217a40c580410e1a1c443898c5b0a5620843a9870f18ba160c0e7870300d6305c25285d301fa168c05991bf15e903e6389870d07f20fcc16c82d5168e2d540fc831902fe45ea078c70d0e2603b45d487d30e1e31741c881cf01ea1c4462d87030bda0ffc1fe815902a6057c0ae8af50a620cf41d883e101e205fc08989f105b20b545a3917b16a903c6386871301da2ea407a871118b617a41ff83f9031603c44f8827701ef340c0d08ca881e303d4389870d132e0b6416a82cf168e2d545ce917d04ba0042076c7d30f061d9c387870d0e2631741c881cf01ea1c4462d87030bda0ffc1fe834301ee28d407c85c30a56312c0ac815f15ea14c41d883e1038202cc08789f101e21c4c38683d301da07040ac8af481e31c34389871118b603e429a8c170a56312c2e1876701ee28d41a187d30f061c3c62e8391039e03d4381815902be2bd429883b107c2070416c80f1168e01ac63340f98e1a1c4c3888c5b0ece03dc51a834305f6213c3a981cf132e1c0c2f483ff07f21a8435281390236049c0c591e1188201040aa8011045a09dc4f882cb01f203fa165c7130e1a1284252886b0806305a07cc04101ea1c4c38683fd07e60fac16c82d5059e2d1c5aa8b9d00d6097460b829b094a482407c80b3057909de032806723dd08b60d0813882ab1c34388871304ee316a09cc70d0e221c4c62d83430e06213c35086a50ece03dc51a82fb02720554116427782a60544625867b0a6108b638787110ce60ffc1fc85e90316010433a88210fd61c343898c5d0b06073c62d87030bb613a467e822d0806305c8f7806513e212942e984390a0610342918c4a845b1c34389886b080e020c03389f082ab1c3c38882fb027713ec33941398e1a1c443898c5b06861c3c62e83910b0603d41fe83f9192e1df40bf81e318ce09341158b4681ef0d0c0e78537023a05e207ac70f0e1a1c4c62e871118b601fc07a8a3503a214dc1a3813b17521ccc386871301ee265c2f183ff07e606d490e8139002104ee07b81550e261c344cb82770bda04ec2f4822d0896182410d821d168e0b2c0f181550c12080c07b870d0e221c4c62d80f5146a0d1c29b81d1132e108c4f8804905b205ec117876b10861e6a211c5ed07fe0ff408884232132059421742cb8e1a1c4c13b8b4707f20fcc165422d84ee1c343898b4701ee03d41fc83f300da08b4165c2cb063108b685182770e1a1c4c1168af5132e178c2ed81fd01422a8c2b3818f18a504ee07b80f500e604ea165c11b0e1a1c4c1168af501ee1c4462d80f5146a0d1c29b81d1132e1c3c62e870307e6) (ReplayFast.packedGroup 6 0xddc55f8d810abe35d45328ba3173a2f9a5d1cd750e221c342f685db090e18142108d790dce305462b86131add2e76532870d163e1acc61a4abf853a0fcc1f583770be61c4c387862f0c6211648ca8271157d2a86550829a96ab1c3c3868be717da1ac45f54b4f90ba10c43f0841896471c3409d8b990d6a2dba56fc5e30bb615aa55dc3fd01660fac16185e30bb60fcc1bb856b15762b7c5b38be705562b6256fc5e30bb615ac1ff80b3237e11f456c8ad1017e2da255dc5e30bb615ac1ff80b3237e098c155847d1576064c5be4aa586e21b2a0b1c5f30e261c3c31885f30e261c3c0b1809f0c5d058e1388163154a17d42f987130e1e1c34317845915be1b2c364835d0a9e2bc6860825695bf1c4c38785f307fa058c317845904e22a941f58adf053a0afc12a86090f5220743fe845508a6157c8ed4adf8bc60fcc0b183eb06ee0ffc0db87130e1e17cc317845904e22a9455fc15b0ffa20743d48abe82b7178c2ed856b08aa114c56c815b14cb18fc31e80ec82b71c4c0ad863916d606445324ad98abe373a55fc15504ad098e1b58dce84bf428c6dd416384c61c342fa85f30e1e1b2c12f816293cb112c20349e19aa208e464442638bc6176c2b583ff00f646fc03c83fd0bda043c1f5826313ca11f423b8dcf1b4a157c30482c5157e274405f89e0957f02e405d8abe93cb1c341fe83eb19b6338423a855f199a182430282c519be1b9c076863d1731098e2ed807b0bda12342f1856b07fe46fc1f98079036e0ff4087870f0e1a098c6588cdb1b9e157c6198a91186a27ac56e86b3010202dc5f38b4f04b62df2131c5e30bb615ac1ff807b237e0fcc03c81b707fa17b4087826319c2058c12e825f15762b644f2818d13712b6655d80b714c2063c5be4abb8e261c345708adf0c762aea131c55f0e261c3c3868c2f186630d431d86b316fa098c5f34aa58e261c3c2f9862f08b217d438890ef1b02157c22a87f91096202c851866b1ace2a8e26d84c2954317cc389870f1517119c3174a6996e2302c31d8c06946f182415f4a35956e27a24f9c2e9021d27c63228453216220da4f7c5af0e0121a65b190bd171921468468252900712c42c385f08c9f1c2c32747f38972043a0dcc1d703711fae0ba816f005e0d4c0c547d587221b6a3e9c53b0b6612ac2f8479b893a116a3c3c03501b91dfe2e9920d03811df6316840a8edb1c1c2bd86dc8ed3000c86481948ecf00b4081823f00e11d6e32e86ca8eb336fc1538d4c8eaf44a41064733a1de372a398c2b704dd13b621184ec8d9b1814366472f80f20042395c62121e11ca61a282328d9b197c853469f8eb61f743f9458187fe46fa2aac845036b20a43ac41ab85ba129c07d413b82760ffc2f183f3036a04ec387870d0e22317c07683ff0bda0ff40d591e1146e1a7c2aa85811836044c03189f3183e2d2a34fc02f03551606386870f027606ac8f08a37000a2a9c1ff85ed0bd20ff42aa8c1b08961ca401c811101551556386870f0276478451b871118be0d1c076870307fe17b41fe86cd009630744f941ab8e1a1c3c85181ab183603b4387870d0e22317c30b8daf0bc6176c2b3855b18b106ae851870d0e1e06ac5d58aa7039e04ec3888c5f01da1c0c1ff85ed0bd2178c2ed83f90d3e062c2258a3701ea0d1c29b872918462f9424f858122f62d2c30c8daf0d4a214442988230ba615542b38c588e53428c09d87110e1e1c342f185db0806310c335811f0cb233f468685650ab2316234fc70f0e1a1c4462f869f068a0d1c5a5806b146d1a7e2218041214604ec387870d0e22317c07687030d3e28dc29b872b0c322d2c03489f305ba129c39786a10e62308c2018c43023e33f43948cf88e63073c04180ff0eae210c3b5817a8e5f03b425382dd0e1e1c343888c5f0a6e073c428885710a620a43aa876d01fe05f4041811f1846100c621472b8e1e1c343888c5f0d3e28dc29b8041039e1c0c352885710521db40bd469f8886010485181cf0e1e1c343888c5f01da1c0c033806b13e62d2c16e84a70c3236bc6cf87291b8e1a7c32b88510cd6214c20187551846020c07f47298e1e1c342f485db0cea14142918c4c83571c3c3868aa702761c4462f80ed0e060ffc2f483f905f60d0c33981ab146e062c02086cd1836100c54746cd8946185c29a8ba283571c44387813b0e1a317c076811d0c1a340a09dc13b09f647c209dc7110e1e04ec36684fb0ce60c5c01e870f0e1a0ffc2f683fd006a00bc08781ab13e51b3627d813b0e221c3c38683ff0bc6176c1fe83f307d619cc33583170cb60a6c366807b04be159c0db81c905951b36387870d13321ca209dc70d0e1e462c05289f3013e1b34388870f062e04ea366c70f0e1a26643668729822a0042366c03d005e06ae076870f0e1a17b42f483fd07f209342258b4b23ca306a07cc1cf0722160c07c81aa8a07145c0b644cd87f20fcc0ee831923f10f4e221840687a3195c2ff41638e261c3c2f9863081eb43bc07a415d83be18248b740f587d60fcc1ba85e307e60ffc0db80f50e1a05740f084cd07a61b342fa85f904de058c165c2cb0a05058e1ff91bf01b610bc0b1801085970b2c1e846cd82ba18840ae81e101ea1c44387826d0cda19ac1438c20899b1c3c38686590c461b2a1e9c15d0bc6176c07a81e10ad2196c388870f099905762f180f50e22))) (q (q (ReplayFast.packedGroup 6 0x58c2f9815b01660fac1fe82c50bee331c1374b058e222c123f3c63b0fcd2cce389871116652f7662d8d78961f1c4c3888b0e96331c445ee8b188ff336a43fc8dd098bf317c6a94cc787e60dd25e8cbd11b2932f61f983eb06e92dee145826c957b367c6e385051b5d277e05987130e221c341ff85ed07fa2dec5c58b91171a2af431c80b91b7e277c5808617022201a45b94b0788fa11dc6d24b05960a2ddc583861715f52fc62f185db0ad22fc264bcc97054a0ab46ba4c97a44e34e262fcd410a0a351262dcd670a0a358a628c3eb07e60dda619c41d183342543d147f98a0a36ea30acda50a0a36ca0adc5f50be61c44387870d0c2a18240ad86cb0d920d742a78c33199a331c66d847508ae1fe442587b9183130ce30a81630bee00dc6198010988b37346d28d9121fa36ca619c1190e1a17d42f9870f02b6308e87686c882b7308c30a815b02c617dc2f983f307d60adc89d46158bea17cc387870d0c2a1b2485190ec983330cc17b4bcd8dce35446c88db306422f325e7cbf90c322c6a30acbcf0c2a058c2fb8c4518323142622c615179e18140b185f7215e337a60ccc4502b618545e785f307fa0fe43738c1919aa43c41228a3698a342bc6704c4f8c0234b2622cbcf0c2a058c2fb90af19b530963008d2a968b1c4438680ed18ae18645a24bcf984a056a55fcabf02762f3a612c5f307f217d4388870f07e6045487890d4982f0da4608c1a115052f3e3878531157e1acc5e74bf587d60fe419983f31b9e35446e68d9106420dd41b48abe979b14c4388870f0ab22f3c5e686b30cee439a59ec7130e1e03b462886b317ed1856877861490631c444188b3c97e71c4c3868a6897e31c3c3868c2b185a1ac46124bb58056448c841473f8e1e1c3439f813b17ea1ac45f947df8e261c346e68db708ea15643ef4b29a3b62ca25d4d0cb08ad2ca66ab8dd11b7600ac2ad911296231b9c35d48318c1a1844588480f8abe115a3f3c61d186d1f7e8488b7c8e7f1c3c3868ba917e118560ad8c230c162ca430a8d9f1b3236a46c287130e22178c2ed83f307d60dd42b48c588c2b2ca40b185f70be61c4c388870d0bc6176c1f983eb06ea15a4137829d101e0c6c34b84fd0e7e18546a68d511a7a35142ae8369098a2fdc5fc8bfd1012185c31c885d0fc2105230ac02b0fbe36446c686151b111f7e01587df10b611d43f346158aba18523f3c02b083a1f8c3f3884b103a20c43ca86450c22082a42dc7130e2236cc1b4855d098a2fdc5fc88090c3243123efc7130e1a36fc6d783690aba2ff42628bf7101218e442e91268e7f13f40b185f30bee0fcc1f5837504da09c42ed85e30ad200d46ab8dbb1b9e305c08a81531a1a1cfc2f983fd07f2311a39fc02b1b9617b42f48bb50862112c20d806d0fbe03a4080885b196a1cfc00c81a101152ed60398bb5169231142ad87130e223044627861d16813116015863916dd203e0b185f30bee0fcc1f5837504de0a742ed85e30ad21c4c3888c45101e353469e8d4518b315741b48bf7189718345fc480f8bea1c44387802b041e1e5440e880f189636242ae84c309b619aa625c20f0f1e21743db85f50e221c3c61d4c4582c617cc2fb83f307d60dd4137829d0bea1c443878d571b2a00ac622820e960b1c4c3888b04989344ac3df4b2982c617dc594472180061c843ca4bdd8c322f72623d0f104892f960158be4988b1e3c42e87b718770bd4619c2fb0cd92ec61f583f9066636946d48da71a822ec46c24c2382b617cc66a860121e232f230ac4c5101221743f0878f083a106c532861504152d7e389870d16be2dea60fc29d21b9307613a825697a72ef433c8c28967b1c4c59e415b8e1a17d42f9870f17a6056a60cc039182d2f4e3658bc987e60fac1b84b3d967a31246064b498e221c3407691ef1692186c60c4bc78d7645342624b018e261c445804b778c32186c5bb4b038e1e1c345858b090d622c0a582cb9b160a18745ba4bb18dce2ec2580cb8d160218645c54bb5802a323a3d5c7ab0d761f3c4324b6f883a2db600187e110ba1c5a5abc7130e221c345b38b6f16da2dac5ab86790c7237325d9c85d23552c363898711161a2f4c5d9861917692ca601a9114827335346cf81391b1a2c4e01590dc9623183c5944b0d8e261c445888b130c2e2c325dbcd7907fa0fac1fc83f31a6e2edc8b54b0f978e2c3c30c8bc8966b1c3c3868b8517061acc358913496672ccc59a861716492d26388870d23de2d2260dc6e70c8d305e0b185f7002121a6388870d10d12dc6389871117022dfc30b8b7096bf30b431d8c2690d321a460b86790cee2d7a60bc70d0e2221a4298867b17212fb63fb8647105f21744174beb87f20fac19981390a612f96896820e97b318046984baf864236225d5d0a31b6d2ea662286b3188d2e8e3c7885d0f46430c12a4abf8e1e14c45d686b1175d04ee35b86b5027528de388870d01da18443068b4882b7178c2ed83fd07e60fac1bb856b157e056c6c0855f1aea2e8c3048605057e28dc6bc4ba39aea1c3c38685ed0bb6358c243847516472d5461a86b31865056e2f987130e1e2e8c0ad4a378dce2c8a0adc3f307d60ddc2f987130e1e0ff4317863108b2465413882550f5220743fe845302b628dc8ed4ba38c5e18c422c827104aa1ea440e87fd173b157c22a4abf8bc6176c2b583f307d6) (ReplayFast.packedGroup 6 0x5a4137831b21260d746224b578bda176c24381e102a617a41fc83eb1aa2354c6ab84750c460ccc2988523166719842ff45318a621c443868bd2961f1c4438680ed187a185c605485b96661abc2f685e30bb6121c58784750ad6216a5aac02921552c5e0a9807b056e00dc0b483ff02c22c5a3fec6bb22b21ff25a4c1e10c422dea599cdbf1b221abc38885e30bb60fcc1f5856b06ea2b641b48b2d98962cf23f0c7130e221fdc42e87e10832184c3078c36962f078458b4b29805211fc888471d8e3a000a2c0c03b02e905a60f082b7006e087a09cc13902a61c4438685ed0bb6121c2c08b290bf2188c34a86931b52373c18d84fd02d2059c8ed8be5053a0ab41ff8ce0965316042f685db090e04e40a990df0bc647743ad8dbb0aca372c2ad91db0e261c44618860d185d1d6e387870d0eb51606310858096470d7487345818b0204e40a9820321be36642ac8d9f1b4a178c2ed86af0aca17b424383fd07f22c3c42d8b3d0c7243c41228b448b031abc09c815321be0fcc1f5858106ea178c2ed86af0aca17b4243847510b72d5409d8b0c8b0304e46df862102a6437c6d985591b22178c2ed86af0aca17b424381e1161e2c345838cdb00f609bc14e802b0e221c3442d836909fa160486e4b0f8d5e32f2550c0ed0e261c3c5504b0d8e1e1c345914aa197d21acc61c41398c4204e40f081530cb617fa3efcd910642373239fc6210bfd0ffe03d80e6827318848ee82030bd2176c29190ef17620ffc14e81391652176c2f190ef0ad2080c1f583f906661c4c388873f157e2a846db8c591b250ffe2ed85e30ad217a429181e10e1a0ffc2f683f304de01ec03c848f237e2ca40db87df0e7e30d437382ca960b03ac0624b01a1e2348255ec15307a12a862828bae8e9f20743a749df8aba13124e7c033002114c6388870d139e42ec29849cf8cee19f45df48618076004238dc71b00051f9e01880108273372c6c6836902711e5e26384088f1f1c4c599878f0c3a1864603478f8e261c4461b861b1811160618d869682c7089c1064153a146054a0adc83510c1054e0ad80b30be61c4c38783fd07d62a843048605058a054c27e8163192e1604110878f10d2354c6bc80271746082a3c7caa10c0a18241fc83eb066516060ad8aa10c12058c64b80b307d60ff4162860507f216043c78d7921de37441998bc91b260d9c5ab478f95421824302815b01660fac1fe82c502a6058c64b84fd07f22af2399c7130e222bf45c0861916fd16062c0815b154218240b18c9702a613f405983eb07fa0b1430285f50be61c3c386846b08422c146a68dc71ade009c434831b041e1e5c3c787cf10ba20e43d1864722861b9c1ae8b2c8b03056c550860902c6325c0a984fd01660fac1fe82c50c0a0fe455e8dcc82c7058c2f9815b01662a8430483eb07fa0b142fb826f0bea1c3c38683f318460dd20a9c15b01662a8430483eb07fa0b1430281630bee17d42f9870f0e1a0fe41f98153192e1f9c125803300221604399842702ca0dc4365815516ad1cce0ad8609192e02cc1f583fd058a277c0ad80b30c120fac1fe82c50e1a325c5c88711171a1c4c5c5860508422dcc30b87328fcf056c550860902a6325c05983eb07fa0b143f38427084a2c146df847d0c0a371c6df860902b602cc1f583fd058a1c345a447e782b602cc30483eb07fa0b14302870d17222c04399cdbf0e66371a0a9c15b01662a8430483eb07fa0b140b185f70be60ffc2f683f904d609bc3f38b0d048a092c14281f90066043c86d858102a611ac4e74b0d8fce056c587847d15421094302860907f20fac6e68d511b7e0ccc6c8832116192c3e3f3815b01662a8430483eb07fa0b14389870d161e29945c5863917212c3e550860907d618141fc8dcd1aa236fc1998d9106422c3a3f3c5f3154218241fe83f9188e1f9a0a9c42502a601ba3f3c15b01662a8430483eb07fa0b14302870d16ce2ef42128bf10fce35346e382ad16932e14399c6e70e651f9e5f987130e221f9c5a44bf182b602cc30483eb07fa0b1430283f91aa236fc5998b71040a0ccc5864bbd8e261c445988c2718522d7c30c8dbe96cf056c059860907d60ff4162860507f2108421388311a9a36fc6e382ad157b0ccc4344aa182b62c1c0ad8b670c0e2ef461a8bf117ba0aac55e83fd07d602cc16185db0bda123c2f987130e221c3c2f483f316fe2e045b8861908962bf411c8aa10c612ef62ed85ed02b602cc5b3848f0bd2181c29183fd07d62fc41618b070c0e1c4c388870d184e30b46148b5f1b9a36fc33c8619177a08545984bf18be6176c38685f50e1e2fc42f191d48fcf2ccc3f38b7097e32d9c3038c5b0ff22fc42ed85ed02b602cc247870f0e1a178c2b48b070abe2c8a62dcb6702c617cc2fb8bf104de085c2f485db0c0e148c2f185690bb617b40ad80b3091e1c44386873f160e37445e9cbd3185930d630a8dcc939f277c05d80bf139d2fc62ed8b670c0e17b40ad80b3091e17cc389870f0bc615a45838c3521ea17a42ed85230e1e1c345f88b8517062df435887f8986b176c2f185690bd2148c38987110e1a0a745f887f90abe30c46178c350cee18ec6e64bf196be2fc46e74b678bea17cc387870d07e60fac62d8aa507e60fac62d837302b6325c05983fd058a176c2f6848f02aa2c1c5b34c5b8bea17cc387870d1846)) (q (ReplayFast.packedGroup 6 0x1c345cd8639173d490e38987110c1e184c5cd8a65186d2fce018821a96eb1c4c3868bf314ca2dd431c8b78a4830094914523f991236fc1138d50a47b0d3c35643d983a6208440f872d0f8a03f41ec817ca4770014087810d05da01ca91cc1b3036e0e740a452378b1a0e5c0db52358b0a15aa919c0db245d48c601f821ea45f0f240e4522d80d60d5c0c5522b88821022914cb6d0831489e1e19225869a0cca911c0e701be48861718112a43f008c7284c59853a316290ec47508a5485e0fe81ff04e20bec8be50c986ca43228f6c5b9090d1d1615391ec812302443a287fea42714fc0c5520d9d4a01dc780520ba26e095a900c7410e3547ee1df8370a3f307742ff4d3984e234e28fac39306e147ce1cd82df080147c689b825484130c8410451ef86420bd28f6c32104121e443c987a5219e09548f4cbf105e94796221824a8f7707fc0fe82fb04e20bd43dd8254a3c30bec0ff51dda3361a928ccc0292331457661c884b08b22024203909522b942ee28290ba99fb008c67e51d586a2092a8e9cd45238b1ea43de8c0aa3871ffc39387fb219e302a8e0c03f00723ba2876d0ed0ffd46fe18d82f8a3570d9458b5129804a44a28d1d0cf0e39467636786cb078e27ba8ccc47717d146563d28256a2fb095c8b8c7bb05ed459e22c840aa2bf134427e840922bb10c485d4be997d210628acc365221145462748408a29f153c27e912c8fdf1fbc410514d8ac2158c2f8513b89d2102a896c66109b144ae17d82f4a2530084777512788ae4574261511f804a106a86dd0db08a5445686782f6a223156c245510b8e9e1ea287ec80d098143c61bf87daa1db1c9c12a50e78886102286fc43f0855436e86d87faa1bb0aac12a50dba1e6130286ac4a9080d105623a8414a197474c12a50c986422c5a861c46b0376039a85ec2a5004e083a85dc02b083542be20484070a72162c2f850aba1ee212a853c17f00e542961999093869a05b2848c4c120ff10c46d3c4db0811366633f861d0419358e2a784549a9b0a9412a4d45a1ee42c46a0c55b157934e611081fc9a43101c205843109b6343620d910f0981341e01087229a071c8c3de82f499fb00543924cf9861a08dc0ff4cdf85ea04842604cc7896a044265ec3110401316e42791e70db51196232840a98b30c6c10f4c4b88ae311e27e846b085d31162ad842b085a11ac27e848a9873156c61ad15f109530a616886d8984f156c42583651016439c3d2831b04b20a7410f4c23804203ac009871b0e82023a605c365180d30260bf8146980f095c17b8bf184e20bec1004be988a62f762188bd388b2101a5d9cbb30e2d210e0148842977f07748d64bbd888600cc0374abb8ab60d9422b885d85f2214e3df87fe9097156c262484388ee107241ac841104120b622c918a8f67073c8cc42d785ae1eca415c24f157520a638391ec8b971c242e5482582722f723cdc5790f351f5638387d490471c248f9481d8e16485a3f8c35122e11a9638486a48d471c2435146ed8e0a1bb2377c7050ddd1a8638486a08daf1c1c36b40ff83a603fa07dc1d301f5192e385864a8ca31c2c328417d83a205f20bcc1d102f105ee0e8817a8dbb1c1c36e46d58e0e1b5236dc7070db51936385864c8f9f20a43f8478590521e12392c7cf0e491efe3e787be8ef31f3c3bc47458f9e1d123bbc81d0eed1d9640e87648e8720743a1473d903a1cf2402c8431009200642188008f63210c3d8460390a6180a40dc8531035205642988148f93214c3e44775906a1dd23b1c8350ec51d0642587408e6f217439b4603905a180a2e9c82b0ba5208641285d2903f208c2e947d99042174a3ebc81f0ba50f863ec83e08e2b1f5c1f040038e2a000a392c72500051c5e38b800281fb074c07e41c1839a07024f7c70d13dd27ce0ed89f28fe7076c3f9476d87161db20d5c1d303552ec638591f4975f00f48524ba382a648025c6c1d723892e2e0ea91c2963f299458f411383b6044a086c1db021904460ed8110821f076c08741b383ae06ca0d8c1d7036106de0eb81b684d30784134426783c2099a32ac7130ca92dee385907e831707640c5421983be086210dc1df043508760ef821c843f077c10f47018e1a1c02356c7110d5907f60ee81fc83f707740fd420183ba08020e4c1d5039109b60f0826c84df0784137426b83c209aa37fc70d0dfd1bf638686fc8df71c3437d46f98e1a1be25a4c07916911eb60a987ac96e70e848ca4b678272358a5abc02f23f51e66429879896670be43dd82568fb70f842e9919d0fb51f463e883e08fbb0f843ee87da962f0be412c87bba2ce1eea580c077020202b255ec4550986116488f485b89b6153c26147e18a0a12462ac848b88ae457426242c78922176424542c185820f9c16340ef83c203ba3abc02b0ead04e631081391b3e180458041398c4204e2398c07b056e00dc073461583c201ec3984139827214c60f08abc8273216c09c81e102a617b42ed848716ae18542988b1708ea2ccc6e58ce100521f84229845923912cce3118b328a63216c2f685db090e04e45ab861508ea14c438686230e1e178c3fcc567221514c62f485db0a461c4c3888dd11b961fe42988c2916be309c30c82111661185609c885b16ae07840a98dcf0c462ccc6e686230c2a36cc5b38cdb00522c1c849911096cf07840a9807b056e) (q (ReplayFast.packedGroup 6 0xc6c27e91f68993018c6e58dbf0542054c38987110e1e19d4373803d17d6086c1ec866b0cda116461081f90c6d0f666e586e710d6119c07a42a180c60f6490186570cb619642e582a10e261c3c2fc86310c5e119c264803d01e913262f185db0aca1324399863b0e260ff41fc87030dce354c15382050ab2108c5a0828704891cce31d87130ab62f2a1ecc15300c600fc10d92310cae196c32c82a10e261c3c2fc863104e218bc2fe871108ce03d426483d901ea054c2f685db081210ac21684db091a13f40b2801100f613042118155232a202a2e5c7130e1e17e431780630b9600fc23380f50e1e1c4c2fc862f00c6054c2e5803f043648c4150863104e217f438891ad0cae0f6485184c902a617b42ed842b085a102424684fd02ca136c008807b0846432c26045cb80c6172c32c87330d9a018c38685e30bb615945cc8bb90bd31c443868b9f01da0ff41fc85e88e671c4438685cb173e03b403183fd07f22fac2f4c6190c2e2c2c8f28b788b97196403192030542018c38987110e1e1f7c29085170e662d8c5b08b650c7217a45ad841f0b962d623efc063007a054c388870d0bc6176c1fe83f910d21a5c2168dd11aa6110c646824b1b8e089c2b58b028e670a8438780630bc6176c290851709921c0c2f485650ab22e5a381cbd11aad17a615087130e22178c2ed86e70d6215946e38b950c1a2e4a2e5c6171b9513266db86e71b75108e6c086e71af10a86031815305420c6c918838f9aa20c6c388870d0fbe148434b42a18cae1c4c38785f90c6218bc03181530e2217b42ed82a1091a0e3c01f821b08560f662018673088645ea1c7c2a100c600f466d870f0e2617e43178631163a17b42ed848d00c6054c1fe83f908560e3c65883d908861cac644824b247e325c07589d6871f1c4c38785f915150a866e6870f0e2617e4317806300720a841c784670bf2018c0a985e30bb60f6407a90a3177e373c2b2920317990e3e0a9838f05520f666128dbe871f054c031803904360e3c0318153085a1c4c38785f90c6218bc388840322f619ca1c7c0630072054c20f8409099231146d942a180c600e40a9842f08561c3c38985f90c5e17b41fe84670886044c07080e500f62f2487784231b9e059c55f40638272018c131c7130e1e17ec545881c80c70a846df81390bda176c243815300c6336c58385cb04c62fcc64b873284c72c1c09c8d750bda176c24392491b9e2cd44128c9680c7018c0058005054236fc6d281391aea17b42ed84870e221c3c38185e307e602cc84c8cb1036e0e3c02085e9107a01a403590ef1792373c56c82630ad62c345418bf917f628b44f3847308da160c0d0853707b120f66ba87130e22178c2ed90ef17922b64131856b179e2fda415c4590c6d17a609c85e8904b08e461245e99aea1c4c38885e30bb643bc5e48ad904c615ac5fb8bf90c2e2f6a1c7c2a1000a04e46ba8dbf1b4a17b42f483fd07f20fcc1f5844b1912101c21a8459071e09346c88371238613b456c8454871f36fc6ba81530e26086c91f90ef17922c9c1318b1880c70a841c7803500c51d66420887c80c736fc2f685db090e04e466d8b070b9600c464b8b7100c61cca2e5ccdb1b7e36942f685e907fa112c6448111080e10d423389e901d632c21c7c2a1071e336c09c8d750bda176c243924910550e3e15085ed0bb6121c2f4838f218e119c4f2438f8bda176c24380e701c204e46ba80111b2249246e78367071e17e40b08adf02a61c44386821f0d2a2fd21c7cd9107fa17b40898041027235d40a987130e1e0fcc31885ff04e20a6c599921713c2195c3ef42a18bda176c24381390bd20e3c5ba844b054211f490a8a6508ea2e6c66690c7005a172c0708bd7103a49243ac91da903b1c4c38783fd07e607742fd91068eb32d9c09c871307e60fac56f8b0306e6361430c836716d5172e5b381390bc6176c1f983eb001a49248ed856b06ee157c1b58b68854317b42f485db090e0e3c5ba844b0272054c389870f07fa0fcc2e582a10c3e18bc3188467053607742ff86610cba148c5af8825054e317c154c23917e50a862e585ed0bb6121c09c82a11b0235bc388870d108e03b43068c3c854317b42ed84870b962c7c2f4838f16ea112c02081390e221c3415482a105561d64034806b103a211c0768c3d107a18348638cd4908f0fcc1f5863b15411d661538b1f02a61c4c2f185db17e61d646ab8a370c761ac48518565185d20f6388870d0e06178c1f980ed187a27b451981d3094e03f41a385370eaa06d43e283e102fa0e4408d81b91529207615382ab00821c341fe83f316a233846ab863b218e08e465a829b1a6609d45a945cb8bda176c24387130e222dfc5c0860d0bda176c24389290272054c2e5438f8bda176c243813902a610c49228475071e2dc449485cb9ade2cd49238dca871f491423a85ed0bb6121c09c8153248635bc3ac82ab19aa00dc10d838f249649321c7c1391ade0a841548c63163e1c4438687030bd20fe4251863b103a30f44228847107a20fc29a87cf23ce466c21e85cb00822e9c8a0917b03162d4c519838f068e1f72926cdcb07e60fac550c37315412d4638983fd07e6360464782ab054e33846ab90c7047232d414d8d3304ea2d42925c71312f649260a992478c3e46b2922cd9f248717b42ed848724852e6e53287130e22) (ReplayFast.packedGroup 6 0x1a5407a8155104a097e899845284270114218813b080e1164031808f108e054c39f842d09fa03c42f685db091a0364235829d0e261c3c2fc863104e220f4204801109b6132c86d8d668277023c0a980450862018c39f842d0bb61c4c38785e303c2188439582130bfe18c412d813b04be098c694833d099e1592131c08f00c61cfc0a9813b0c4207842ff91c908b218046df83d90cae371a12fc3fd07f20fcc1f58bd91b9504ee03187130e1e1884318825b09d904e6112820a81e30114218806302a61cfc21540ed848a01c2047c08f03be097c07692491b5103b612f8d9f0276369409c80450e261c44309860f01da30dc07886e721c1097e04780450862097c90a840f08ea10d4644840708ce098c3128c2504ef08e40fe426380c60ff41f58139058600dc02284310e261c3c1f98631053608e4415807302be20c212fc063053a1c4c387826304be18c4317827108b220f212fc0450862097c312840684bf187c2fc8263011e04ec0228063053a054c38987110e1e1c3431b8459107a114c3fb882f08ce108c13a827703fa08e41088695099a36fc12f8dca899b10c421a8b0f191e32243738c8c884701142188ca9084610d43c78c990472319a211c601195109de30f85f9008a10c4031829d02a61c443868d290fbe13343c74263827201142188063053a35bc20384591aea183c4f8413b8bda176c243408f827224ba022c13b0e221c3c8518daf008a35bc04785f90c3e19ac6df8dcb09b615642f49104811f04ec0228d6f04c6428c6d78063053a054c389870f242218bc8d6827108b2372c12a85592181011609d90a31b5e054c0f081390c421cac8e48277235a34a422c846704e2372c654881d0ab2006c221842308aa321417d87f50ffe434c3c48725011e01140fb425f9836371a109c72b0272018c0a985ed0bb60ff41fc8245049a0adc109844313ad04ee12f86210a6204ea266c2110d29097e09d80f180c6054c388870f0e1a0ff41f983eb0cae1eb4349866b09b603c430f82bf04220dcc266833d1b2a481c12f44cd8bc6176c263856481e31c4438786570cda1eb4031829d0e26178c2ed80f1242218bc22c84cd0ff227842a785650eb60d74899845493c31c4438786570cd6136c0a9870d07e60fac3648373067a36ec9038d948ff307e483e44cd8e221c3c32b866b09b6054c6b392071ab904ee387870d0bc6176c26684bd0276187c3fc49d7891a10aa09dc13b13ae360439586011a65275e09d84cd07fa0fe41f983eb0c0234c48e98d94899b04ec12f90b90c3e018c14e87130e1e1c3432c92110c5e1b2c364827104b611642a78d6721da1152078c15301e213342ff486b8cb219b2434c22123c120f6876845288471c443878a8f080619ca09dc423049e1abc56f8c51107a04ec59e860d10d104ee38987110e1e04ec3588bff0c1a300a41ec6af0846093c41e433d90d60cf2497c06307fa0fac15f484787fa0fac0ef82be8847018c21181e102721884423921104ba1cfc008433d867a04ec5a248478846188403187130e1e43d43578adf000e108c395813900c62d2407a884710d641f455f8dcd0cf22b64434486b8e261c44387886b02761ac45ff8c030c322c82435c70f167a21a430c8b430d662c6a434c7110e1e31543598bf8908f108c39586e7189d108e3578d75084620f60768adf18a21834388870d18ae04ec602482b82a60ff41f582c3057e00dc10e4825884635d240ec6af00c6054c387870d0bc6176c0f0862104ee17fc12d865b0aca209409d881c904b1c3c3868bdb182a1acc609481d97c21ac45ef47df9a5634b460d8d328f571eac12c474582b61e9a39fc3fd07d600e401f82c48e670ab4013820a854300cc21640638542054c03181e10e7d1c0e310828b00f209aa366c9330c7224ba2f4c7130e1e1e94886845708aa299412a82711055172e8f387d889932ec42aa81aa871f42d43d4406380c6054c1fc83eb0b9619d4366838f066600fc10d84c90dce0a8403187130e221c3c335866d01ea30840fc91e289930fac2e5838f06361b34150815304c617fc30f83f306e61c44387870d0bc6176c6ba8d9106ce13246028c030d6217a45fc44c986ce1c342f185db214615946d9855923b219dc5fe438f8d9a018c150815304c617fc30f83f307d60dcc2f185db246213241c78abf0bd3428c2b244c98b961b34264867500c60a840a982630bfe187c1f983eb06e61c4438686e701da2edc2f482a71a7a18341b38c048d9b172c33a84c900c60a840a982630bfe187c38987110e1e373c6ca8d810d9a48c43818d57054e19ac3368b6316c2308430c87448d9b0a840a982630bfe187c6ca8d811b9e0c6c0aa86cc8b97018c150815304c617fc30f85cb17463742366c7130e1e1cca2e5c5cb1af2364c1b384c90542054c13185ff0c3e0fcc1f583730d9a12f45d546cd8e22178c2ed85651b6e156459645cb80c60a840a982630bfe187c388870f0e1a178c2ed83fd07f20fcc1f586cd240a1a4c2b2831b09fa172c8b58d670ab2131440887bf1875172e1508063240a054c38687110d2613f418d86cd0e261c3c2e58db31b120d9c399cb1716660be453282710f7a18dc858845908a5172e2ac91d91b221314405910d08ae299485044c980c60a840a982630bfe187c388870d1b1a35bc6e584c91b8e1b3490286931b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x75c54183f707e20fec1f481d90cc619940a68bef174a049c6724a6f87ee17ac1fe86ad03ae2a0c2c183910dba219c43a887303aa2b442d48c6118e2076c4f381d9145a0fdc0e585ef07f619d43788d270caa2fdc16e86110c761f7458d8b69067609141088a6e953b2a745fc43fd83aa075c1fe4c5b8a0a2eb62ad91d696fb0a1c1fd83e904da09a403d82c4958f0a1c1344a9d83aa075c54e4a6f83aa075c5d68ac7031e29ba576c5051a410f4631081e107a12b7630383d08fb7076c0ea8add13d602dc5be464d85ba193234fc47d055620f21f0c11f09c506fe2d4869e837b316c35241b5836a129c16e87db07c2069490c8178836b0b740df81bd07c206d490c8aec98e3075456881d707720ec41658c71175932160ea81d707520eb45658c71059532062f583f70d5931c62f583f70d061ab2633c07f01fd2b5640f881b0a0d2a1e0ea81d715aa063c543471183aa075c3884c6583aa075c0ec89fb031e284a576c1ab034205e254eca9d031a2bb2577c18d0b062bba631c1d503ae076450f818d1409317e0ea81d70d6e1acc1fe4ad783aa075c35887118e222b5a62bc2a7219131561b4855f101e1b9c3fe4719982a00ac3f48418882b11d4204840b0862116438c841493c316244f04c51839e074c0e689b300ce290a627c773032d30f61a98141187715140c54c37986e32041128c70986f088c1158d46985f0adc10d4b4585561912053c0a7168930961748112984313bc27a8400982b00ac392474988fa0ab43a44c13885a12ac21743a387460b7c14d421384260962602c9df0aba4612601c61f0cb21b7c36742a188860a825ffc02108fa2ea25fac7ff08ad2fce3dc880b05ee130c17d84db02952fae2de86fc85730ae4158837a96b318845ac44cf88ea133c84449ef8cb2188c36f86cf0d960f2c4f74be186ba43e2211c3f703aa0fa40ec803d02d6108c0b64bdf83b607541fd83e901c6037c01b82be97b300d406f4bd798fe10d46d64bd183b607640364bcf886201ba5e6c1db03ae02a255fc1db08ce2afa281c1d503b204642814bcba3460be203ac1db03b20884024807518c92f261a6821c81a712bc0694bc786a20d2410e45e3852e0802072c5850b56178a071c0e3000a03925dfc06d00e612e44f94bb9805211dc5b74bb7869207fa5d5c07300da14ec25c8400974f0b74253864e974714ec2914b9f894215e440f46a1868e1a825cdc02f02e92e6614a828f06f50a36146829306f52e5e5998655097601c23bec77d0ce52e563039178972700ec195821e970312e4088408f8062023c1a981fe811f01b43f9808e96f311f423b904096eb0f342de81c896d70a145b54b71850e18ca5b5c26b04da207459a40d385c6034c0874b678b5e1b1c37e4b658a8e2d8e2a1840896c314ec8dd4adf8b562b7a5afc2870c692d462db922e966b0a140788b3516a208025adc559224d2d660028b5384da09ac0fe820116860e4c5a94b5187262d425a9c3bd16a30b841bd4b458b2206e25a1c20106a207f25a0c24103f92cf612081fe966b0a14078835104012a2601f8a88966712dc32a439f873e2992598c239165b07f41cd81fe964314840b84a37807e10ba141c62105060fbc100839f146d2c7e2dc86fe963b00c411e8218963318249184b0f8b5a16cc26c4b0d8a0a4442585c3a306f52c1e137839504d52c0e25d82f10e06043a56fc53b0fbd2b6623e8456955b182401f8aac85130a241b6826c955b086c556826e957f0a2c1f94aad84d60eec1a58aac956709bc556826a956311f43a4c4570e92031a556c2e7072a0dea550c55f0d752a5610d82190be60eec1374a1d806e2872547c1db03b200c411c806c945f076c0ea8a1d856e03720b9c60502e526be0ed81d503b228bc4d780b914392a2e313866908152a26304842a94cb17cc51bc635146718c44f6c4b30ca927a6390820c93cb01dc0808b01015627861d091b087b3044c08682e307b114f629e86ac93b3046428c865f09a9275e1a186a08d1f16d41e3868f0df924be0ee8010908f152c1ad818a906314ec2a48170905706b40a24173807a1484217416f82de001c0b9482588ce101a40ec07904d60ef413648038b0e162c26b4045808a47ca3fcc045215d1fc6022914c8fbf011440147d3808a1f4a3d6c04519d11e3e02287f08d3701148d745f1808a1a6a200c0450be10dee022840086f30de41f1837a8eb70e748d8473f8caa0b94397c28104d51cae022826b0436087c140834b08011c4e014841887fb0ff45774711831e2a22129cd3904a51c3e0f0872e8e1b16a41dc91b88d3f0ee437746258b520ee43ed45f98cc2018a2f6c65d00c517a651d8ab303222ac22f1c4c70acd176e080806e8acb0d7412c453190822152276c36b04b1133e2af911a899b2ab459880b913b1132e275840a8847148419943fd97f6063454f43f98abe0dac89a43f380f202b21f5c69f08750f6603d826a867b00fc10e42638dce2f1a109d10b018d0556218815388ee00a409dd13108a503d601f842c81e30a140fe408f806208e4039406383c245da022c0f5027601146898d6e808b018c047813b108e054c10985ff0c3e0114218840708b203c4235829d08a61ffc393815504b103d602284310276101c031808f108e054c10985ff0c4a187c2338459125e1cfc078846b053a1c4438681fd0422) (ReplayFast.packedGroup 6 0x420c521c35d053a09ba51fd10f083128de17c86bb06361b9434e4a2f8ad203ca515c3690aba43e250ec19f04e202ba4dac80d09851cae310872a8c4b1c1431245778e1615da0d1c1d1034509860e982608e1b073438642d7893e0b5a047c239011d21c61de8b3490ab2ab458c42d189520e32165c2d10595213e1a58bb6906b045487d48298be61cfa3eac2b515290f6661283d88f8318845634711806e30ba124c4fb0811091e12483f5048d1b661438b588d4314dc35046d78232423a144c62305111ade03d8a2e8d1301ec50e464d8056082a313c5830fa90d8601d8360814f0e840534503807a140a309c609146d17a61e68bea81eb182407a457587822d9a2b7c549245915b60ee9148883f0a1c10043fd895e043a1f0c1df22e90e362558406871310f43e7879c870715bc2ea856c86c3181c198821e868314d430b86a2860f0a5c0fe42cb8c7a193a13ecf2508ea3cd20dac2e10786084415e41a987ea0fbc18c41a38a6e0d1c51540f383b607540e581d703b2300c1838341153a1c241b0838315a228b44f38c610a6e0b2c2d481b5071a0e240d481a307222d345d28bfb0cd218b45f78be301e62e7a0dac34103aa0e0c56881d71806318416583b9060e2a740ec8a2d068e14dc0ed89e706c21c240e581b5169a0b5404086d90e2a466c3d886a50c0209f20dac3410706072c0ea8ad103b6279c1b081d9145a0c1c54e8709068e075c6018c6105960ee429b81b517ee16a4314862b07fa2f8c2c186dd0942172a1c1c361060e0d0454e8c0303b607540e581d70bde0fec631818d07060d1c4e88c6105960eb420f87090c1a098616e84a704c10d861838341153a1c2460181db03aa072c0eb81d9150626ec5028a4d0a6e0d1c63082cb0b520d841c0838506fe297c54f8a6d0c5a18a43348a8d0c9a2a5c5cf860d23b90d861b081d503ae0d045268c0318c20b2c2d48a8307560c1c54e81d9140a0d1c29b81db13761c240e5857505aa0b741f08a5f0c9a0ff431586d7151a479c250857f0fb115d638481cb0bde0fec2ba436183aa075c601834118c20b2c5418a4d07560c1c54e81d9140a0d1c29b8709039617bc1fd836118be0f842bac6d923361a94306841f8caa19321f0c1d703b626ec54182d505ba297c314864c8683300c2ee81d503ae0fa41a083e10d6e1bfc16543e1868206440ea81d903ae064c4fa830714a214dc0ed89b31806072c20f8a45094215d45298dc907ee07540eb83f107f60fa4300860d1a620f8452745758ae61c242ba88710aae209a20fc1d503b2075c4fa8a51068e14dc20f86a50c1a184c52785e91485107e0eb81db03aa26cc427885523ce21042ba8a530c4e293c3068bb086830c1c60181db03ae31945438537068e0d044da855f083e29f434486a5109e21548f3884117622a1431387110aeb15d436a468983ae2a1c20f8a7d0c1a184c5428a7b0bd3100c313866b0ab6196c6dc441f83aa075c520859d03b626d463283470a6e1c241fb81cb07e20fec1f484a10ae6209c42b88710d4a1b54300860d0e2234c41f08a84868331941838a87068e14dc0c783410e22157c20f4577894e20d45d8441f83aa076c4e28c0303ae107c352885510822ec456986270c5202c456685e9010a32ca20fc3f703aa0fc41fd83e90c0218346988ad307c318a45458200868307540c78c65060e2a1c1a385370bde0fec414860d0caa2b4a183cc0303aa075c183834118ca107c0c7857718c20b2c344871115ae1b5443688150f822b3c29983e08f8307543338ac3023a13ec685468983aa075c6018341083e063c63281d90cc619940a68acf023e1a2220fc34118ca300c0ea81d703b23184165841f0cc619940a68a8114d60484344c55f1a15107e0ea81d714820ee42ce85eb07ee1c4456b8575083e1b521a0cc030bd60fdc0ea81d70322064c63082cb0d6e166c1d6834114a60e1436b841f90ce21d437686750d590d060ea81d903ae27d43318665029a292451f81211a150c1e2f583f70d5a107c5fc864d0e16318c60181db03aa072c0eb87c1031a0e0c4e88c8505ba3184165868918be0da4331866515c62b1408f8341060d1a260ea81d71806063463082cb190a0e0c33a8c63039629bc1fe8aef0dba219c43988750fba1bb419d85a115961a245724a6f83aa075c0ec86630cca0534571811f1a151f0633a841f17f219343858c6318060fdc0ed81d503ae0fc41fd83e91376293463082dd07560b2c2d487c11b921bb43008879110234c48f38a6f07020d7c52f82871af929be0e581d70dae1f7454f83410cca29b23e0c1d503ae300c63082cb149a0eac63181cb06c2317c1b486630cca2a5c536834102420c1e8d487c1060d19360ea81d715360634575441f883e2fe45fb441f8bd60fdc35681db13ce129c53781d515a2075c6018c61059616a463886750cae2df4308860f16362f6c64085f30c42107c37887590c99107e0ea81d7059617742f783fb07d218ec31c8b6917ce0afc2438211083e1a72640c65714de07540ec8c8923f12df61fd83e91b7a18ec5b48c8f23f2181c5be82be94df07540eb8c0312b631841658a6f0c02320432b8c8d17f217fc5fb8c8f8c42323a5fcc5ef07f61952537c1d503ae300c63082cb17f229ba647cdc91b7a35ac31d863907f132360ec81d519131a14343816e98c317741f486fe97f3)) (q (ReplayFast.packedGroup 6 0x19b43358699073a0d240a18318a4b70d241a7866ca4b3077c0ee8f9924af18047f2525588162b7c26b525386d23faa928c5ad0801493e0b88b9b0a8a16ec200524d854a0aac80247e783be1f9a925c2230e652c163a58b04a4930c5c0ff4fd58c0a3f528cac0312329449e31191268aef074c2bb42618e160982386c7050e190a1603c828495bb077c56e42a980620aa2546c0331519023e1fa808e81f31c1c07c432780f60c9a325c6070c9534a601c8d288597126416545db805a176a528c60514a14916080802d00e1490e38587050c8548fe01b91de972b077c5ca52318eee471242ac2a5162d057632c815c8d6f00fc35b807b10a948b61ca837095671b7c36443278c0e00dc15b86b7064e2aca90ac2870ad948460ee916ea40f01ec1364ab38e220adc3258ab2a3031b7c8c052058ab614145aa5203851618d2142c623050947e636f8a64a3ef0a1c8f9c6df0c61478e1868b3c95af3bd456b8e98a3c305dc0b751dd88ea2c32686c02b1a19476e887841aa3b30c9458e51c9822a3d1a870c65921c1470e08a8f80a37704547b1519596622a3c11c827704fe46528d7c6070bd92146282885109822024408908b0f7e46bc8f751b980560a9c1294a9f839e2a7a8d7c2fb05e607fc11090ea953f074409648518a0a2a7c884425390a20bec17b87b70f72422c3d28253041521460ff8201044209c4428820aa35314e434c47ed83fe080411b828c8c970cb415d821e8947128c21d87ed0c9546563ea837aa30b141413147838f06479c36e518389b635f28bdc4db0cae35f6867815b05ee35f435c517986ba44028bbc7950e6545d636f862ea2d7156c22b516185da04428abc5b50df145360118df2a2931b9c3d55141822a33ca158c5f304d60ac45325133822a3e42898c34b06653e4e08a8f92a24f002c4f7826ea22f19640315107855613b287ac00f248d43be2ae8b10a1db009c39090e2a1cb460c8804d8d8dbe363460150e18dbe19c286dc32121c51b063608634a19b3154623826282c7008c0b150cb8ace03ca861c28703f943063da82f496a718845a950b98ab6458285ac2ab04b12f2e1b38bcaa15f18fc35d50a38ab20d9c89a50a1902e1422372c31b105e1b925a9c00b050e2d4a847c02706ce352a843c7271a2541f60108e34945f0fa42f283f106ea28ba6a3c605000e351a6e8c55917fd351e08a8d469b9f1e541064dcd8b6a1bfa6e5c32120dd372618d816e999b33343494dc7822a3d026dfc1151ea536ee3d2827116b136e608a8e0c9b6f04547714db3822a383a605c71d0e46302a154ca8f055136be14682009b53195c7d144398de2070421c88809b4b04547bc4d9f88d605ca6cac2a704aa34e41054d93822a3d425e3c62304dd05960b2821c85532cc4154823904ee08740ff82df07862f1c1bd4d91978e0112605d0cf0f52302a6c6c6c916d70f04380428596d60a145e64d898626080242ac2b710a914f6338866b06aa14f26b7c0210e49351e6a383611ade05cc2dd922e9b0b1efc6054d7d8da635f26c0c36506d23eca6bec2fb0ce135e630285ec9aeb045408c8f7a9adf05cc6a380db06c135ae1128d67804e34aa5edc02717b535761e58b1e984f0d942ad8c2709fa10bc2358abb18b244d26abc1151ed1354e08c8fe29aa304648154d4ba26e450a6a3c3310a42294410e856f02dd34f60138724983f1c0c60f8b489a6704241bd4d3186362c62234c46108d134b60d6837a9a571c843994485890a120c2004d298a3612142174d2788fa41725fccbf905f1344e2ad88110ffe312e625884a9a17159c3674bdb8e462f6a674c47d13e1339615591f0983f0d7460f4ce186ca421a66dc3c3057933561b490269487290c1074ccd8d320f1c58f450d8a1a10b2663c227041532d608c8fb699670bc41778070996304648234bf588ee2e7c5fa4c638232318a5aac47716a932a608c81151eb1325e08c8c9699330a748614c97822a3e12647c36704b132360e781d102553226209884a990b045408c8f488ba7351c1188d4b0f3e174a640c0290e4a11dc638c7ff08a531963ff921c98c704547b84c6182323afa62fc29d0f0d1b96372869c8f6b1d743da4c2f83620e5c1d0826c980b01b43f98072948b1e543de800b14892f8e2188be297f744940614bf9833a2fde3bb87bc97df00a48ab841897d70a741054be7805600947164be381d201c25edc7a91a992ede14e8360976300a439146e58dca191a5d2c36918092e7e014872496fb04547b34b69a22e13025b3c1151e892d661b28256864f0c9c10f413182ee04c25a6c1151ee52cd608a8f7495df141420d4aeb856e0d82572c21b043e0d2c1264ae39f72089c7cd4ad7856e1c0a569c1151f192b4608a8f4c959f0cc410e49b58ab626d2054c0a9015a16448d8446988d21002566c5ad24692b2e27e8612958f10c42358a88958b0bac17880ac958702a466380ae955b067c0cd4a97873a0e6c54b83ef073a0e6c08880a88c4b07343124a9fa1ca130254ec46b0c252a6e1cc8370952f02bc25a80a8952b0eec1bd4a8d888a01ba545c03b02fe06040af821d150f087c170824c950b11d462a429987961bfa148c29905220dea540c55b098529f62ad836521f129ee2ad845494df0dac8434a6d854e3c32535c29d0c99297e2ad90cc94a3148401e842c9493045c3874a4585f2) (q (ReplayFast.packedGroup 6 0x73c4fa85cf0b9a14c4512882310da466c4eb86750df514c61d09278826f074c03081cd03a226740e5809f039e27d44d18a130ba2173c1ef83db144e18845a4826d04ba0a1c1a7834b1446282c09b86b30c52288430c86510a621a92359c1cd03a20d2c505834f1446173c2e683db07ae289435981bd1a5e08941928d54826f07440e781cd13ea0e845018b8d026d280e0e881cf039a27d41d0927a935b0d2459e49a387860eec94044e389c6454c36d476f8ab6065a2e9c3a50c6d128e25a840688230ba4171826a84bb09bc13682e307420dea030c09f02fe055c0af81e1039e0734020806109b600bc0a889ad00ca019c4d18a4b18a228e4077801100f209742518a0306ba1da4527861b0ba610423b4c4bb24e1174e2e885cf0b9a0f7c1ed85c9039e073402080f5194e33fc66885d30032009c3b44411839a073c3b78411194e33fc00c87688edf073c0e68cf51946065400c876f0eba2a7a251c1cf039a28e452585f304ca10b458182c7149e291c30d840f1b35097603c81cf039a292c2e7825d05d227cc51e83fd0976291c527840f0c7a186c2514a03839e073452585cf04d20b8c069810f0852291c25d840f149e332430d847d0945268e0f089a2935b07840e781d3039a26cc4d1c0110b1a01e40d9476582a2004213fc27f062b08fc0fe430f873a49ca030c1e10812102c218806118a216440a88314813f074c0e6802f061e136c3b2809f02fe055c204840b0862019c62888850b220c56008809d0365027e18784db0eca07440e781d3039a0c6c4d1814905f60c5c6888d5905ea1ef43a1809f133a26b464e801b22ce023204fc09f1aca268c18784db0eca0f140a383150815268e04f8d65061e136c3b281d1039e072c204840b0892268c1e28167062a280c25f8a050b621f7a18ac1d103a6164491c80a311060c524d1c1d1039e074c0e689f5133a164405180a700d24a9c0fe8a0d141628440f28d108ecb07440e781d3039a04540b0815113ea26742058591014606ca187c1d1039e07341878765022a05840a88a1b13ea16340d94851804e4aac6e747658eca20ae68886011ad11d960e881cf063635643b282fb062e0bd44d18cee8ecb0c3c0ee8c9d005e073c0e9820104e200443b28cef00322a7c04587410ec11d96187817f25450c3e1878d58862b07440e981cd133a426c0e485b10ab626c2187c02f03a2073c0e581d306360c3c192832b0eca34448608cef022a05fc18a806d133608ec696476584720a340fe430f813e35943b28d77005e073c0e981cd063634d4187815102fe055c67790c11a2207744288d5f216e00446608027252e025c04d89b2861f1d9469a802f03a2073c0e6831b10560c3c0808cef198243040138d1103ba4a5c05080970ef627d2187c02f0eca20ac08a89ad078a0ccc18792a4935b07440e781cd114e27d404a8834905707440e981cd133a01b41e291308ecb07440e581d306360cc4194832f1ab21d94677811502fe36bc18a84fb13590c56084882b062a0dea6d7c1cb1a6a1d94677817f1b5e34440e881cf03a6327400d92a905f60c5417a837b0f7a4aac6608103135a050c4cd52ab804e1c8a954c11502fe4a9627d8148828b0e841bd82e7028936be5cc856c8ecb07440e781cb218234443b28a9f025e006417d8daf19391d960e587650f7a0bd417d8b990401430600e830521822a7a627cc4f101534ce22e8406905720ac6994a41872e45a24d1c7bd0eca04ba0a2c2e900d9027e04f8d59028a33bc1828d11023200bc0ee8011148208040ff81d1039e074c0e689a3231226cc03289f4a3130e8404d81b0934704640b39262828b0464520817f09d6052204fc31b1ab2027c6778117148207440e981cd02fe22bc0a28a11134620d4064809500f929066ac831b05f62904677809f83a2073c0e98119005e4304097812b09b6007400c8d11193a077420584090022027c04e809903fa01ac4cd4a41822e0bec6ac81cf039a0c6c8c48141027a29042a781970ee61ee417a4a419ab2073c0e684d709a619840b383791af60da452051899ab2045c17d81d1039e073418d918913ea059c17a87bd0eee06540cb83690a9e44b46bd51899ab2045c08d8143073a45a48c48589171a4a940b385b115b54a960e881d3039a0104453899d012a4a928c4c1d1039a135c269866102ce46246bd52a7873a06e2952ccef106a31d2951c00b028a0e8494a4a9586922a52950c36522f94a7e153820aa53b1b7c30f8c030d9616bc2c28566a5370d946ccc7a90f7a2d640f8c1f105ed306e424908b212a00ac28283211b3242ea419cc1b0dce20ca94cc3310076087294bc20103fa0bec11091fea52b05140a4858d036d4a4e2af8f32a31b157c8c652918abe3f6a947c03b02d54a3617781fca517157c80852898ab6157c8045103a202440c0994b5f8c422d7a419c6bb02b620ca943ca650bfd4a163fb882f18354a0e1a9816aa4df08d4937527586fe49d2940c62104dd49fe01b8218a4fb12ec32a527b8b2606da3e6c7cd110149e62c98b49036d49de2c881b6a4eb0cfc3e85273827a46c2938c2f1021d49be13f81fca4db196c003925509a949ae32d84d6a4d30f0c172837aa4cf1964338866b0a8e0d543565265807a143c0c5816aa4c7196c27484d4a48310d49205261895e10aa92ad2550811497e1e28332a4bb) (ReplayFast.packedGroup 6 0x28a0a8c20f072e0fbc09a802f0142018402e83c500be093c0e881d302a206d413c415181420184602409f814201840a8827b005e04d4050805d00be07440e983970146220c04f8144814700bc09a80a100ba028c02f427b826a0284030805d078a017c12781d103a6083c1f7839719b609e60a2822f821e17640e4420f814201840a8d2950361028e06780c903a2026c0518010828b26844cf8251134d04d6050806100ba0f1402f824f03960e8409a813d805e051209bc5f30c5d04d61fa89ad0535036611880cd8f3e2162050c15700b9027e06a801080c301740ab802f00ba07440e98061020201dc441877a80c300bc02e805f049e074403080a1012a04245208161013604dc3f388ab19b6027a051c8ab013f0944456409b91660042030c02f00ba0f1402f824f03a2072c0e9820f00da267c0da89a104a229044d3405d83a6073402e802d013e018404d80a3020203744df829d05be0e8415e40a380be093c02e802d013e018404d80a3039a06c41d082d68147073409a813d0ba603341d082e9014201940ff829a8137018402e805f049e07440e981cd133a28340508103074206c45c681b70536046c50f858d0b26213c50d8a250d360f5c5094061813e017401681d103a607341388061073a026c453899d0202435c0d8409b873a04f493981b10b222c02030c09f00ba00b40e881d3039a0184080899d02a20332030c09f00ba00b403080d9036604d409f80cd00ce026c05140cd83a6073406640d98b221634030809f00ba00b40e981cd02a2028c066c8850021028e033840480c3017c12781d103a607344ce8a111482284c1288a0f01a60184066858d0b22286c0518a16819b027c0e681d1114e20d40d940a3839a07441d28a250b9e17343b6886d102a028c4f181b2814707340e88a190b1209e2030c1cd03a228640e9899d00c22e3413d409f80ba017c0e881cb03a607340058077014603344ce81030196283c1288a13072e2a5404f40cd80ba01dc0668067013603640d9858d0809036602e80cd00ee019c04d813f0809033602e807703a6073406689c90b2205fc0d940cd839a074c02e80a300be01dc0668397138a09444e080d9139605fc0d98589089a274207bc86d0f860c22066c5cf0b9a074c0e681b1036e046c09e813f0b26270c4e689d501ee1db2051c05d00ee017c0e881d3039a028c4ce89bf0742138a051c05d00ee017c12781d1039a040c06680a307422dcc8c4829b171a08bc50c827b942e09e62268a1e845f019409e81fe8147017403b81d1039a28340338407013716440d9813f0811017613d817f04f608bc02e809b069a017c0e68279012a042434d80a302a2104412885d391c20042208c8e70021028e11782790212025413d805d0136073415e839d01460b5e4708764814708bc13c827b00ba025408480a3057b0d340e581cd06f60f0c4718764814709ec117806504f2028c084809500fe01742e883df039a0f8c1d282bd15722aa455a8ac103ca464215ec05f049e0af40ef876484f306c40d983ef0bc2043a117c09b00be093c0e981cd137e08bc13c81b107c60fbc1cb89c504a20b0c4e0427982fe09ea117c27b02fe074c0e6822f139202742c8809b137e09ec02f824f015246cc1f183ef138a09444e082bd02a21f9a117c1d3039a017c127822f14822712117c09b00fe074c0e689bf04f60d3402f824f039609444e081b5137a08bc09e813f035a270c4e6926903ca0b5c4e9422f839a074c12789bf04a227040da89bd069a08bc1ce89c303f61042117c459039649a413c91b0813709ec02f81d3039a0e84117888509c6026c017876489c7093c0e981cd03622e340db811b027e27442c989cd13aa0f5c8b489c487af173c2e683d70d6a138a13dc1d103a607344ce827b045f0e84050822f0bc206da13dc1d3039a07444ce805f049e283413d8a1304a2283c1e1853185c60b0a208c1e506ca345213dc05f049e290212ec39706e108be05089f2813f06c491b814880c3028c93b405f813e018402f807900f608bc12e81cd03a2074c4ce8769000a09ec91d85e1096a06dc1d085d284f707340e881d3133a1da403487f3177e0fbc0db859104f3164c31b425d845e027c02f807b00f2002c002806103a2074c1e281c90baa17642d885bb247206dc1f7810f00de26c44d58403089a26a2117c09f00be01ec03c806103a2073c0e981cd13ea266c1e28b7503921da450485d90b76281c91d8a010c72335c23b84431b41083e036834b028906f6017806c80bf027c02f81e1026f00bc3bd405f80c2027c0e881d3039a267402f8621082204dc0e88061039e07344fa839703961a6c54a834f069628445118a0b037a283410781d1039a288c50885cf0b9a0f6c1178a25104647ac352422f83a2073c0e6927b13e9083e30c8a210c5248dc33941bd83a2073c0e689f5072e17341ef83d703ca09e43d8886f104649ec512413783a201840e781cd13ea0e5c0e9899d013e0f7c1ed83d703960c6c020807f0202042405087030d362a54506829d069628442f1827b14161ebc0f28799197208bc013820f22aa030202fc13703a601840e681d1133a072c04f81cf13ea268c94082e30b9e17341ed83d70c422d24136825d069e0d241a58a23141614c43578a03144a06f430e8619142a288402f8b968a6307340e88a111446)))) (q (q (ReplayFast.packedGroup 6 0x159c243855b01be332c16285d10fb51fce2ee81db03aa17bc27e8da3090e037c2e891108f9f17ac2ee83f703aa0fa40ec852310451f0e3d787c319ee173c1fb81d507d2076440a831b0f9e1fcc27e8823866600ec0b647f38b9e1f0c3d78cf7102a0c6c19887f31a7d20560ea81d902de05ac04c84fd003e31f400a8bac8fe71f0c3d78cf70b9e07540ec87cf09fa05b400f8035005e332c63e80150e461e548718da28f9f17742f285670ab62c8c07947c38f32108a3d8c7570d691ebe08a81d703b245ca3cfc2f706ba432a3ced1a305ed173e6cb85cf0f33057435a4757a22e162235ac5dd145d173e0ed81d90846350c08a8cfb177a31fc00a85cf1b6a0c846a181d903b62ef463f80231b5a1c840b145cf83b2076c2118bbd18fe045467d8d4307ee07541fd8a510a4247940b78dad0636058c3c990cf05ea0bec18281ff1a4910760ed81d900da01bc11084310ead0dde88b86b4826f045467d8015000e002c0128137235e1ad209bcdb103b607546a18137199e120406e846b053a0dda09bc13708fe0dde20e8716826f0ab46d8407580ea173c303813706ee1c0632e92108b9f0ddc2c4866100ea04dc54785dd07e20fa41b8861f0e020f842e74797886a334a3bdc7370e2d01d603a800b000a0fdc0ea83e903b205ac0b683330a3216223b4c79701e51d961fb81db07f60764110824b179e1d5a3acd08d2179107601581d503b24254845841d210613f46e4464f96da1c4a2e6c40708621c621eac02f00dd01d632781370bba0fdc0ed81d707e217bc1fd83e903b2121c15f8bdf052e01d46b98d371ac2330c64f85d1055a29844ee80eb010631dc3ac8bcf02a501d609b82970bba17bc327848717be0fec1f482bf04e2076c0eb83d500ea368c6a78cd9195a11dc15285cc80eb0f541fd83e9057e076c0eb85d100ea32fc64982a70b9b298404189dc80eb0fec1f482bf03b6075c0ec85cd04aa298451489dd0f46020c84a908b19363294326807508621c4a1eac3d519961a7c6d1475987f60fa415f85dd0bde121c1fb81db07e207646b98d371ac2330c2e882ad02a600bc51489dd009631da35ac1190b111ace1ae8af08c9f140c2c445cf8d9618b420345898bba0fc42f283e90b1117361fb83f107f60fa4327413783b6075c1f885ef07f60a6c2e680ab001a0ddc2e7861f026e17fa34dc5eb0bde112a327c2ab055a34da2e9c1db03b228a44ee804915f90f862f585ef07c2112a09bc6550dbe04da2e8c47508fa332a2e7c3770bba1794330856707110e3e1c7825486ef17742f2856b06ed17361fd83f10b1b119c14d458986e2432a298c1df10c113c65aa8d8289c7116452f448183b607545ec443d99761804669443b8bba0fa45ca870087d7076c0ea83ea87fb0a94326437781e60fc41f4837687d72adc1f589db017e271a1f5c1db03aa28d21efc54f07b70d74079438987e20fa41c443d587aa336465f83d7854e11d441e43d588ee1a7c41e82a51a9d0e261b880f28613060c279814685d343dc858800718950b5e15e84652456100215ec4f109ee100213dc03d164109e61ac82e7049508c60ff8201046a2c2a117cb650d59083e0b0821f07920dea0e5c58d236506f610f80310499058610e82e1043d054630f919c828b14fc2a284d4827b14fc0ba410385da044a069cf0508ea3bfa065c3c502e1028e0e480a1806a05c204cc02f02d5025e29a804d0c3a0fac07e405f8ab6157c82f405d812e055c04c802d012e01740e781d3039a26cc463805f01961d9204fc40f0901017e0e681cf00ba010402f8097013231440e989b3020a019451c809f149e040c32a409f839e073451e85d10b9e0f7c1ed861b013e08c415380a0813f186c3ce87990f9e20fc21d82cb16f61034523863b23da295204cc09700ba017c2e883df039e074c0e68041014602644d98c5100ca1da451c8a4f0c36027c52383fd01a60ba451e8a3b027a1e6441f8650827b0f7c1ed823104660a9413a8c90813f186c0e981cd039e26cc12785d10b9e04f452a83c7013e0b2c2988a3c813f21143e7843b081e027a09ec61b0ba2173c1ef86390143193c0508844826b1e7c44041098ba20f7c1ea85c90c72193c3ac86ee8147025c0ab809700ba073c0e981cd13663144032810b021228e4051861b0caa293a051c1cf00ba073404b81d3136601940848c5100be093c02080a30406336c51e82a519a1028e0e781cd147217442e783df07b60e2411840a18f9e10f204fc15f149502660ab809780ba027c0e781d1039a27d41e288a503a6266c0178161002202644fb82e9012e08ba04cc1d1039e017402f809f03a6266c12780a10972026408783ef05c627e4128916913f502660e781d103a601744cd802f114a07344fa8161013e00441e28099039227fc2d885bb140a113450040a1805e07440e7805d114a07344fa816100be027c00881d31336093c03982ed036a27e412889fb171617642d885bb021e28145008099089a27fa04fc1cf03a2017445281d3133607344fa802d01921dea030c6df10d5017602e816100c201741e281cb013e0d241ce837b0142040c0e485d5036d0286050805d073a07440e9805f049e29041e281cb06920dec05182e10379028e09e8144813f028402e805f03a2074c09a802f013e077c107839702a2028c0a280d50ef5028e0a8820f072e) (ReplayFast.packedGroup 6 0x7540eb85e503b2085408c91411b0e159c00c81a10ab603cc4dd8a4d140a0d7489e8043016a31e46628bbd0711085603a813703b6075410a8cc50d12108c1c4421587aa153c09b85dd03aa17940ec85670a06360c23b8d8f042a115c0b7816d0fee0c6c01d908b21c634ea1eac13700ea076c0ea81d907aa34ec01d868902da331427e83f10a06361c425880b221a363c1fbc47d22d50fc60ec81d5026e0f5469d803b02da13f40ed80750d1233142ee85ef1b061224014847707e203ac63c8a8f1a2e006c5b743d5826e17740ea85ef03b2080c2118d8307123314244847707e203ac1ea8c7887e3076c0ea81d71372272c0c789ea871301d42ee85ef00f6109a03ac07507110fae5848b37017e2aba1f4c6df0cd90f863ba910087b7116485f43778eb2450a10ac4fd026e140c27840758b120fc41f481371ab6153c1fb81d503ae076408c85031b0608546508075091e33cc00c81a117ea331401a816d02d613f428c84c7066612042188bb3004a31e45478d17063209d452d89f70242297210ac1370a06360c08c854f042a345c247837719e6005463c8a8f07b634ea10ac1370a06360c10a8c79002e153c1bbc075179a2fd403b8cc4842b04dc2818d8302320fdc0ea81d707d20764017809902da0ddc27e8519098e10c4199814703be33cc84d801d198a00a45d9413787c200bc1f58a8f042a04dc2818d1d0c02367220bc30502650fae09b811907ee07541f481d907d605b21f0c1370a0617ac2f7844b22a10f7e15290c8842b04dc08c83f703b607541f481d907c200bc04c806d02da1464199821507be03cc1f883e906e217e41ba43df826e04641ef83e1005e07640ea809902da13f41fb83e90a320ccc547854f0862106c21e802908ee446c20b441b826e046428183e1005e07640ea809903b601b40b683f707d2146419982110bba17bc24380e287c304dc1ef85030d350f7e09b811907ee076c0ea83e903b20f84002816d02d601bc27e85190666123c21d8481196e31a41ef80150e4a1fa4266841a8903076c0ea83f107d21a241b88768887704dc08c83e103aa0764002816b02da0c6c27e802908ee12041ae80f30a9e039420284590875123e0eb81d909d6051a240c4fd18920be21f0c137023207541f883e903b20f840b7848101e60dd433084e909ad12060728408887711dc421841da15211421f0c3e1026e04641fb83e906660fee28c926287d705ac28c833287c304dc08c853087bf00940148c6887b7076c0ea81d9005e02640b6806d063613f43b243d5805e02640b6831b09fa10721bbc1db03b20f5210bc475027504de1ef86b5042e07640ea83fb02de13f41f5816b07c20ddc3428607001619640ed813700da01bc110843b08360f6c3f48d431b6244bc399864d18be333a21dc00b081a17742f7802b005232fc213c48709010f6e20d8d210fca100c86790f30cde131417d854f07b60bda09bc3770c0e10342f585ef026e112c20484db098234344048c73212a447a1f0c3770c0e002c0ed81d503b210c40378409026e136c213843518e600ac5b4846b01be0f82213c4c1101242546a48dbd005642221f5c1d903aa0fec0b784fd042e0f7c20685eb0bba17bc00f803b006a00bc3d8848f08961a2c124840907d6136c5eb84c116d220441f084351a92340466980151a790f861f08c6887f7085c1ef840d0bd617742f783fb07d20cc421d8035005e1ec4162848f08961a3432a83eb17ae109c26643eb8bde0fec32a83f704960fa416283eb197e33646348cd314d2089c5938639165510ee10b81d503b210ec005816d0d221ec221dc21706621ad41fb81db0bde0fec0ec843b00da09143d885f30d1a19548fb87b10be61ad432c83f107d2173a2e8c6df0d9510ee2f783fb0caa10ea2e7c6df154910ee1ef843b090210342ee85ef090d10ee1fb821706620fec12585eb07be10342f7844b0bba0fa4162848f0b9e0f7c21d84cd8f2e31a221dc3df17ae17bc20685dd091e0fec1f4821706620b1435a8757084f0fdc19883fb049617ac20685ef08961a1c348840909b6109c207843b086a174c6a482ad1b7910ee1fb83fb0496320c6398c87055a2bf45bb8b7e884f00a40ed81d5135e13345b4804f07c311fc64342178d6a19641ef840d0bd617740ed81d50bde0fec0ec8523084e05bc01d87cf0f62002c08a85f3042a10ec10b8bd10caa03741f0840909b617445eb8799191631a4643850508fe00a45b44799886a370c6808cd30a0a00545dc45d18bde10342ee848f0bd6148c1f58ccf19ba33642828a69181a18e460745cf87d632fc66c8c6919a6089c5938afb0c7a2c92213c5eb0bba0fdc0ea83e903b2148c199816e826f04dc63f43df8d6a0f7c21386050ead109e1ef85cf0f86001c00587af07ee076c0ea83f107f60fa40ec8799066605bc2e88d0919d62ef43d8832118d6109c68280df1a02092c1628cb7044e0ab457c45d18f3213f4003800b0bba0fdc0ed81d50bca0fec0ec8bbd0f621094213840901be092c26d84c110221efc3cf82fb060a07fc6378cbb002a35ba1efc7c30b9e001c00587af0bd60fdc0ed81d50bde0fa40ec8cf70f621fcc0b7831b0ba20ccc10a821700da037463e844b199600540108d6f08121c7440884db219e130c1ef82f88ba307640ea87f302de17740ed85ef0bca0fec1f483311b46)) (q (ReplayFast.packedGroup 6 0x44c0068355069e0cd41f683f507ca0124447888d112e222403f8467112a02b424a88990cc6228422dc38b0afe116a44cc88d03a217f40f0867111321b7c31485330af20dcc44f88910e160b6c4a5c3a921e1222644681df03ba078414d888903ca2b8c1798371112120f64498113001e0d541ad92a50ff3274435486ab06b20d541a7833507da1fe4331883d120223fc4858a090242381a41ec1dd128e20f450489f71296048470682251c0120f64a385d503be223449c8a0d1276126c16c8e030a66047c0bd88cd0ed606e43968c668ff317f433884e903ba1fe448088ff107a28243008e18941307744fb83211412388a4fbc1df03ba38541828e028ff3077c0ee894713ee112c3fc85d91c6638ac70a8e031c5a148c1828505127927de2ea80090bee10bc86f851d0801251e0ee89f69127044c4e886a9001207742fb835906aa0d3c215840909f645445088947120a224c505883d0ff2089470c4a119422013c0258886942317dc004842b14161fe44fd8a0f8c0239223fcc1dd141a1fe450483051202089470647f99c02386c7118e1f1c3a0c842828c1b0ff128360ee893511fe20f419082251c45282e0ef81dd1c2a18047174a09860a0c84708483d83be20f2503c2251c0527de4fb8e18940b0da41b28e42940707841b848938092013c44949ff8b6a1b224fbc1df13ed27ee0ee8e191f6a10d47dc49f99c460c8470a49f79c5227d61128e48923323f40f2891893b724040278946822727444ed84b507ea119c08949db93b6101a4f5c6011ca5278e46788d5081e234a4edc9d10d56175400481df001a07842fb83f507ca12e42008111089610bc2db82bf01cd275649f88e5032624da22dc6dd08b6200443749d38baa07740f0807f053606e4455808911492746355835b06b20d3c2ea800900e601b425c8401001e00240b885b7013127360ef9130938f1c2c16d87d0935b168c2d4898e90c3003c00488610b7616cc0ba88610b5a17642ea85d70d2216ec2d989c70bfa003c26c846b137e0c6c4d682a7157641ba4d6c00f0012077c0b689ad069a0ccc1dd83651249271e007800903be27340ba816d07764892430c9c7038a002443089c7001a26b407349cd8bfa17ec36889cc90c3002400689c70b6e039c2da85ab0bfa17ec0f088610da21b241de8a9a90c316ac4df886113a22734289836520e6156c4ad49d18b5626744df49c783be078416089c6939b26fc4ce9058938f27344e389d10a3a3ca24e8c9cd138e26fc152892908fa147483349cd938e26fc00485f7085e3ca415289c9125211f483349cb8326255a4e3c1e103be0b044e349c983c2077c16049c7937e271c15282a71e75271e494847708ea3cea4e2c30523fd270e1a689c1878e0cca4dfc1e103ba3ec44d8c601206526be233840a935b003c00481df02da489c0ba49ab8bfa003c26a85ab09ad26a62fe800f001217dc288842f0b5a13623a9c275003647c2250c4a10afe03ec36d91e70ea5269e09381211149063e0078009001a256c0c78410934707740ef82469227244448986171209032e06581c89343258c31f8924933f0dac0ee81e11b023efa4cec55f06d6256a453c7a90eee066a1cac1dd03c20e5414d48718abe256a16fc1df03c20b7c15f486d872a0dc41f3829a90d7156c817486183c20de2422c36b06ca3b1a2eac5d508c6102a2f0c06b234917562f085d50f3d20fe0ee81a8907b38bc73183211c91208e0ef81dd00ba30dc687822718d91a8e1a286190d45205616e80fc9007045c27580748d3716b42c284e5090a100434d90d48bbb05b40ba85450bb91fe63db880919bd1fce23e928508ad1eae08a817f02d9106e1b587aa847b14143db87bd212a43dc20d423b847608f41bd45938b260e948d847f18b66101c25487688fdb135456684d88fd7196c27cc4e900e906be29c8522812b16ec06884af039204541f383c50222043c5ab817f035e025415e8146888b009c1528212835f12bc088810f035e12bc24441af82fe045422281af09f2051a222c17f005e045428789cf080217dc2229261151901d603a84d482ab102c204845902a91f7e005800701c101d603a92548fb701d46c842bd80ea0af2118c07504611f4e03a926885af01d416b47cf80ea49b23e1c07515291ec603a924e841f01d410747af80ea1fb2234c07508d11eb603a8b52890b01d4242429180ea0a423cfc07518410a3603a828c8f3301d45cc46d980ea1b623cbc07517550ae603a82b88f1f01d456f477b80ea21c2395c0750e55011603a80448ed301d43fc476580ea1fc23acc0750fbd1d5e03a87d28d6b01d43f5469b80ea1eb2348c075238d1a3603a878e8be301d42f8440180ea10021bdc07506f51a2e1758b328c9f156461a45f9814a30922f7c28f251917ae23b80290c9d17960b685dd869a062a2e9c0750232110c28b8429085a17d42c484090dae200c25484e524a1173e30f8b948b1310842034503800a01ba278c475101d13363ba819a898b156422a448f881211642188216890302240cd443d8e46425a21dcb050e35109e3bb9100884743cc890441ba1222bba1f8c27504a90f56274926a87131c9463842158cba1a620edc60507a107663bd805483af088c8e7820c83ab07848ef413783c200d48ef40f380561c84326407580ea04dc0798abf194103ce09b85dd03b6) (q (ReplayFast.packedGroup 6 0x230418d877082bf00f42fb85d5085a47346098441080216ec354409583a607340bf815f119217dc0ee81df1a2230dc12388df110e056404a91cc919331d446088c589fa230a45cc8b91ad1230e0e781cd0ab6313c42548c1807a00440e781cd02ea230464e88c31982035c309855b1a6a065c01187750ff1230e00981d103a6073401088a10e2e11ac39b84290862014a460c1cf039a01dc660855b032e1dd43fd8ad91ae1057e0bf8c750636057c6b48771839e07342ad81970ee21dd484587fb02c6115c54e8d348eab23042908d7702be33bc63a926506a60d5c0ff833d1a221d5469a48c1807a05d402e834d0bba48ac0c548b9844e34d245bc5050981030e23b81d3039a030a1a1c02703a6073423583430f2a1d3c06147298bf2266a1a1c31b00ba31d40b18d68819b187429a8343019a1ca245ac609067a086c18d829d235522c61b291348c9700dc32548ad85762e4a455c5ab0ad522a61b3917c914b2fb456c48a3a28a42c48cc48a1804203ac5fd8716913f00ac89e4899837613f40ba439f86f61e641cf82008e5f188439747c387261f0a44bc25b245922562d684a9080103de3b6812701ed224e2d98768911f150c8d4488d89b6116485c4889a1ba11fc60c8712902b2054105433d8c120cf2136c621050e430c136826b04022d0c170852291070c840b1487386ae092a437c407081212a415e43a98f0e0ea4073483d97260cac1e4928e907700bc8534147a472051a40ac0bb00a91fe6009871c8fb70b8c5c045c78b42171a3e7c2ef06960dea3e2c39307760dd214dd21105351a8e19c82050645027e24b809e81b3186406c86a2887316a405f863f08710b2e08a909e82fb0b2c05f83b502f9169e03b81c887630ec42d381c08f670dd41bc83bd04d51e3e273840a874718bc1d186328eab008c1118321138916661908d028aab2e9c2aa859887bb1d5439687c510420f740bd476b86b20dea37ec37906ea0ef438145cb839e160c2e586268dbb0bbc59946a58a5e464a1a1c3430d491b6e2d881c88d5702dc16780fc8d53062c200834d0b6605d2312c5a70efd17e625a85f88b9301dc58083a10155171e33e86ec813f167c04f45c38e1630a22ccc4a71029163635686570ce115d6780924d1fc514ce15682a71e29148e1c983bd06f5131e01f860904360cf40ff81fd07861f6a23dc475054e44d222dc4e90f9d0ea62578102870f141459443738ab20d9c5ad84c310161e9442f90af04b10d6e2a384ab08010cd6168840085ab24a44bd863b130108a6007800902d616dc0b8417d90760702090d00b04563e82089c4b50972101a054c4b3096e101a040c5fb0c65013e02786ab069e0d6c04085d5001e002420085bb02d50206168804f8d521aac2ea85fd001217dc1ac835507ca02042ca8401009e24242d2859f0b32245c486890f0dfa1af433884c721be148a027c6ab0baa02042ca84010b92171c2e086a90bfa00242fb8355069e0cd41f2804f126a24e42d2859f0b32250c49e893f0dfa15d435e86af126e19c44a083a9070a131c36d852310e610ac3ee84b905b22232027c3e5066a0d6c1a7835506b21aa44e8808101521aac2ea859508020fb402781210b4a044a090c94703c22524179837112ad044e4e8834f06b21aa404086ab0baa165420083e5066a0d6c1aa80a9009e251c2e285c30b32044c25c81210ff20b6408d817d0ed61cb423d80fc822702042cc859f069e0d6435486ab0baa165420083e5066a0d6c1aa89d10152013c00780090bee10ac08992a505a9044e2fe894f12a2253437e85230d7a131c338404f83be0774027804901f6044c2d28599024212e44ed897112d20bcc2ba89528243223c451889d05e615d4448411392ca12e444b40fb95c6088c1158ff0815317242e385c10b2a003c00481df001a077445888af115222e42d28599118a22fc37e85750d7a1abc04d88c305e60ea41bf89470db62b8c43982290fb902060ee81e106b60fb41fa81130242220c45c849b01f622dc040858d115502061ad8121022622e4441849b01f622dc1ac88a906aa22bc1a788b113a21aa42fe800903be07742fb81e5010219c4201842b116a01344fc89fa81030d641ad812111520d5445781e504e2044c441800f001a0fb43318149117602a404042d59412251a0dccf41044e3d2a040c5d503ba06e445289a7010239e207dc35b11060d644548355115e0d3c45889d10baa003c00681dd066a0fb41fa83e508b203ec33181491176274c16a88ab015a07940dc89a71cf10b56007800903be00340ee81e10c521b7c460837301360bcc1d4837f128e09841158ae281f7220c16c81d303ba078419a83ed07ea230c383838b0afe0b54455829b00fe1b7443788730e5a1f7407d83af0166420445642d588b217ec13886348243044c4e886ab03ba07841ac835506b60cd41f683f5112620f447f8909110e126c444829b11f60e1c16a8625120e0214090866308b5048647f85d5001e052448581b90a6604842bc88c9192a1eca312c5d5001217dc25884010896100c217890b0f1e16dc2da8533121e237c48b85710c4922261ac883d1212044c443849b1112119c483488980fe0d64443835511fe0d3c48081d1001a078419a83ed07ca1164056845b0cc61b7c314890b06e62444299857912061c2c16e894a88b7116c48a483d907a) (ReplayFast.packedGroup 6 0x10e208fc6590dbe047c3354801a302199c87086df0c3e196436583930c6217fc00688b88ccf460430f86df0c6212cc32c866b0cce161c4374667a302187c36f8631096619643338d8d0d4e2002333c5d70ccd22e625987b690df16bc08f840090573f04410c60120b5201e7ac8f651f0e11ec7bd48018baa10023dbc65507ce1cfc1b84179a43605e22a2c4490812151403747b1807a304a3cdc55b17fd1e3632f84d88ef7157487291ca8ee308b41b588a68163209423385e3052e0c1c2058069236e02c23b7cb490ef61c0a3b0c36f06f51d7e31090c30dba2dc23adc2a51a9a009c8a5421185c20f0c10882be8eab00fc304821a8e9b00943a3c0130e451d06190820c8e7b422c399468b8dbe101c8c0868b0c5d1cee0aa873989b62d6a281c17f0a051cde00587ea8e53005c68346a9844608ac7ad46a590f6206c28441bd837a0912333c6f30d5a0fd432a464d928624e44728461124517e648c81e511c22484230891c823f151c204411d823a047c49d4589892e1c142d285888ba738345038e008b4f12742bc86a48b1315e4297882110021e6a230c3b708710e7e11182251c790ca613c81211c6109e611182251cc108c61dc86ec842b12cc20041f9890600e421f842883af116488e41a98032376a0ccc0271be1057e32c861f1565050e18b856d249209e4337412f89ce1002096c0ab13c202b2095c29708c24602088c1a90f85030e21f8400814f12ac25c80de813319742ff86050895025601985d281271984401405d82fe026202dc05b00b2359408c80591aca196c03a405b80b213a46b24059918620ac02d80951abe14146bb860700762b3c02c8cef00ba088419881d103a608e46b48c75086a009402885a70e721cec17d87730ec608040af8a9f0cae15bc26d812d081617e44d2405d802a007463a82391a21016604a8d5f0a0a35dc02d860700762b3c1108361053a0cc40ef84fd03a2074c0e6811516ae05d40088c7501aa009466080c10e8e1cd40cc805880b7016c11881d1012a357c69a802b00ba31d40498d110446074c00b80510e761d8c3268c8c80bb024c68880951abe34d401584fd03a2073c02e8b5719de0074326812b0ec61c72049c05b012a357c27e81d1039e074c204840709b6030c02e802f16ae33bc08880a7012607fc097840f136e01944fe412f80ba2d5c053802f0b1607440e781d3039a04bc4cd89b31372053c25487b0825f01745ab80a703a2073c03280a5096a05bc50080d113e5024e138845903a2073c0e982fb03f204bc0388761014a1d0464e80190125044627e805d012a357c5ab8cef09b614146bb81d1039e07f41008b410cce08fc17d8697025e1d7440391cb1af6085437a839e8187016c20484070b16116404a8d5f1a6a13f463a80c303ae07f41008c3d02de04440a1875a822307440e781d3133627f425a82ed081e04440688a0083af31d420380951abe073c0e985f916e626dc0ccc4351ad1030e04a8d5f005614146bb81cf03a60c6c19783291ab24a5c138828d193a004c900809280b702546af8d350056074c218805b0636017463a8d5903ae16240618d1104421d340ff90cf2255016e2188d3509fa016c223844916ae1ca40cc464d860a35620ccccef012a357c01587e30ec210643548791012a357c0158199193a006438d4199812a357c326829d08d6431c0cc46a999de35a40e881cf03a6073411082251a2207fc0fe82fb025604bc00c84db097e32742058465014a029c20089b30b6226ea02dc431012a357c69a802b03a2074c63a86a90e8e1cd402d80530442088c0098d11060e3272354cc75086202546af8d35005607440e981cd01861ca439c805b00a6088c1028013002a34440608c9d19de077466081150ce5030e04a8d5f005607440e981d71a2207742c4822103fe0bec2d38cef022a356417a87b70e6e014c00980c30d51162601581d103a6162487541d7802e075a394c77306851aa664e8cc10ce700d484c45a783a2074c00a8c8d00a61cdc3af4343839e07343b7419988ee3302096c4fd012a357c2828d771ab21cec3b1873718ea07440e781cd0d3a0d0c6778015025a323425f82f303310d0e27e8115125e05d41e685bd0e2e169c0098c9c8463092467740f581ea1fc45444095812a05962218409111a101a0afcda7153d025604a8d59022a33bc0e881cf03a631d400a815f0e761d8c6468a9f05f60c1426d8d1103fe102420582010ade029c394415f812a0454677801503a2074c0af823102ca0142118c0231a6a231407a4165812a088445c803d0c12059407a415f83a2074c218805b1ad20884113822b0ce634d204ac03d03a2074c04a88c502e205b46b4831b00ba0f1463a815f068610c422086a91a6a184c19283310b763564356840104621cec02d8221045619ce2638d1080b7016c00080588463433c17a82fb0ce608c4677467389ee0522118d0cf05ea0bec3b18015153e0c1426d8d11046219ca354c1d103a6008c11381630b131e3402c43439ad207440e9842901ea16ec69a886f0046089c0b18cef0f2a005439e805082bf10fc21480f5090634d41a18cc0812b02540af81590b121d546ac45898a3a073c0e981cd08860f4c87387690b16117c25a81b31365057e01e815f00ba110c0c382a1173610a42dd858905a2439c2c5840082bf025463a815f1ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226c4b3804d0d55041e49582c913462434083812183be077411582a505560482115c1df03ba0e4c113822b1dd1041e004800d020e03721c9c1df03ba3bcc1118f028593077c0ee82471256194c06cc90d1316077c4c486191cc20a9c717409789260c6c00481df001a078414e82c104220afc17182e50166029c06f890d0592226c4c4896708d60d1404b8535009a2f9406c411180ce003c0048175078e077c0b6834d06661eac34188ef0bfa07742fb811112b2063446a859324b904462fe81dd0d7e0444336437f8bfa07741ce91b506310dc60ef81e1059a0afc495433f83c247d2178c4db023d0b664b1867712bd0b56007800902e909762238d3284a3003c0048ced02d907962a790ac836b00ac0c8c7232535019e2fd85fd0ba2019c007800902ea424c0ef83b082130d6c204406783221b842fb85fd0d3a07848b485f72342019c2ea85fd0bf61b442d6835b0212225420341098baa16b41ad8b6280cf17dc0c885fd0d3a17ec0f080670da20e648b440678bee17f434e832f03221b0c2fb91a10cca013c2fe869d0cea077c0f086af00ce04240e689ad036a079438283b9046221fc43a8785038202cc16086ad0c9a0e941bd82c904a211844ab927512110946492927511f9079633a8009001a07740f089631302250c46e891707560dfc1d2833f03ca18a43e989211266039c2fc80bf04a23baa0f2c981039a077c0f08997138e1e040e080b3017e0b0449941b5821206442fb91a1009e17f434e8009001a078435781b512c6260446e83a506f61f3c17382e105aa248449980e7017e07920dac9ad0bee17f434e86750012077c0ee81e1077208c443f8785038202cc0da86ad0b261eac12341098bee46840c88665009e17f434e8675001e002400681e10d5e104447788f9118e23b447283ad0b420e94376837b10ea042446f87cf05ce0b8417688e101ce0b544718885017607961288f1082130b2438283ad24ea074c4118109110a0bc447940678012003c2fb91a102da064436186650cea0034357819f03ca0dc412e85a105b210441d686ed10fa1cb4033866302950b6633a81df03c21abc1dc8231031a21fc4ab878508c2070449280b30581019e476800903be00340f088470ade010403388df110a037c24d82d9058203f405d88e286e3064447c86c306e107960f288f906e306344b141e58b1209740f28953031a23a212ec8ef031a25620f2c00f0012003429481e5082223b41d6840f0d4a1bb20f2c5290462063443d89571036103c28441918bee46842fe869d0cea175400780090bf61abc36586c9077605b42a58191112a079412e83710b1216941c9896f131a23dc4bf8529081e1a9411845a5918e23542c489e3119e08c429486a484bb078412e45898b8216221c9c1e50bee00242ea85fb0bfa1b248d0800f0d3a1b2c1dd816d0a96064444a86750d5e160c1b883930b1317142d085a50b12259a1c9c5f7234217ec2fe86cb0d921a741dd8009001e05b42a581910baa22541b88583039e079438286750d5e0e4c118887923ce189a1c9c8ef11da125c47443718bfa07841b88393080619c20f2c5f7001217542fd85fd0d924684007869d009e1b2c1dd816d0a96064444a867503c2263c47c89991302168c0e6870706e248b41f7837d07260e5c490894311ba160c24b89710bc2245c19f81e501ee100c4c344978a52103c24b85c3a1421f5a16ac2d50d9a18fc31e89968b1325dc47689810a521c320c8c5f70bf617f4365869d077618d40f0922c831f063c0c8818d11e10a0638587091329047e08f82810c56102a0dfc6ef037e1684477429b8bfe0a6c48389091216241448b807f0b1115f61e583bd0d9515ee2da8b6a8a470b6c32844998d9e16bc365447189522254348815e887307340e989bc87d746741d8c3bb06650e6e1de804486ab0f3407342818dbe0a04933840885031b7c30f862f21c2047c1cd86590cd60d54353828106f61bd40af83b10eb210221d8d0e10cb21b7c3358355023e187c56e862f0d4e0a0487f839b06f61bd43658b7302be161c44a83bf0a461f0c1d386750d5e16542d583b107d6170c2bd85270872073c2be85cb08e22bdc5d08c5d017e1c2c24c862488e31c14376887b10fe206c3c288270a1211c424c81c115e5172e5e08c3f17061bb43e686a28af7149c2bd886710ea1e0443b88170dda1aa42e581cd03821a1c28486a308e22e122e5c70714aa2bd42e58ae08d531c1c5e18a790b962f522e1c39b06aa0dec1d385c30af6219c43a87810dda30b45748b91017e07022e1cb8f15ce31342308c2a87d70e6c1aa837b074e0fac19c86a90dda2a645c48c4318820e4435187c9039e170a354c87910f6479c3e486a314c6189c5c343eb978a2b245ae846117750ec635487b70dda21e443f91e70f0a15ec58a8aaf07d60ec459b47b7967e2d2c59c8b4714b2149c38385cb8932172a354cb3b15562bfc2308b2e8503047c14083e70cb21b7c33586a70c3e18bc231845d08021bcc91686ca8ba7180473b41b98ba61aa40dc46d5816e3cd2356c8dd11961184469457b8af61b52343c7070af61f648f386d48d0b19542f386ac8ccf161c2d58400823f4604333815f0b0e047c30f86df0c6212cc20085b11002196433590e106aa1ab434286870d960e4c3db8005001605d221cca93154e294c5338a770766) (ReplayFast.packedGroup 6 0x2e5c0418a0301b9020e0ef81e1001a002406f82c103ba02b4041822b022237b41128dee81bb237c44388fd122a241c48182cf016e0e1425040d98176047400685d5025a100425980ab01b2077c0f08081001212b406f81dd158a0b0425b807f0d5e0a441bf8245172e037437a812111be221c47e8915120e23fc16780b707161282090c1df03c2003400480df0582048206ec009023a003456281df03ba09145cb81e10522020406f82c10bf601342fe85f70d921b2c1dd80e50d2a0374090c0ad010608ac6f98dfd1be2315c6f740dd83c2047400680ab074202042fe85fb0bee10e414d40d98baa04b4200811d001a12cc56285fb009a17f402786850d02047c07286c8817704b408e85fb08d218ba038c0d9001201c400680dd010602ec47e89110c7a242208ec11d0c5a04b409040bb81760442096c04d0bfa17ec2d589fe8243048408e85d508ba1002090c04d0a72047a08ec10b0c520bac1ca85fb0bfa1b3c02680e5023d020e041812d125102b60ef81dd015904461158df881b3002403881df03ba036405d83291fa50366004800d01ba237c44388fd12261b52054c5e70a761da2040c11f010201342db85d50a7234cc20040a3809a17542fd86df023e460431885390429020602685b70baa14ec20084b1096e042a026c0810baa02a420085fd001e013427284d4809b02a404085d5080205f406c811d09e6046c02685fd022202a404085d50802048400780a30cea149433586bd02f2264c4c285711316165c25f818882f30d1c0bc86a0823b046c02685f70bfa044405480810baa1004090800f01461a640ab86750a4a22f408e8541117619ac35e88bf0b2e12fc2b881898a0e13844098818823b055c2ea8401057a153206cc04d02fa17dc2fe8111015202042ea84010242003c051869902ae047406c879f0a99036617d85fd01b1050690c88570d410476026817d022202a404085d50802048400780a3023a050404080a90f3d05060a0893a823b01340be85f70bfa044405480810baa1004090800f01461a640ab81df03ba136c2a6811d0892091a08ec111001e013405480810baa1004090817d014605042fb85fd0d32055c457854d11fe112405485d50bfa077c2fd81dd0372047446691b10b260e5c68540a3879a152c34180a282fb013408880a90102175420081210bee2d948d04121801e00240898120828317f40ee83190dc219aa096c1e1055a0aac92c412182e220c48d3411383be497a054c04d0bfa17ec0f085b10b7a02a436483bf1535044608983ed010201342ea8111015206242004113809e0fb41f2804d001e044405480a3069217f41f440a98bfa17ec2d885bd0da10206054808102260132056c329015a3e841138fd2822717ec08591f30bfa17ec0f0862d0d960efc916411183c247ea085c5fb22e903b60ef81e101b60b02042c1df03c20f2404240bb8176265430d896c8177186430e896a815b077c0ee8e2104f238c2040c113009a0f34004800d01020b7c22e8407095602b2040c0bb08ba020205dc04d079a002400684ad097602b405cc1df03c20b9415f406f8012077c0ee835700de091a056c0e116e9025e300900c810b0b8415f40838106238c05d8884810702fc05c888a80cf002400680dd095e039a026c1110bee002404b8c13009a019c00781df02ea05b41e3834d06661a0c04180ed078e1afc090838d024200342498009020e039c0be84bb096e18a4056810b11e225e44b4889d12e6247c20780b9010a39ca085c10b025a23d447588e911da2214384857303a6125a096c141025a1c240c9895e82fb042c249817d0a56264c4be844d12e905f614081cf04a223c44bc8991125a18340be4251825a23ac22688ec825b272c096844d124d073e4c988f5126204b44be4121892612a425884b3096a041c09081418a5614a44b641218502042c090899311ea05044be4121801a0024073810b0242073c47488ed11e622144718617081e02ec79241cf939605060968193124904b60e683b5017e154c3bf412191e225e44b48991024224b2076c5fd0bf61b3c19f866c8107025c04180ec8243185c0be410b8b46167c47640ed8bb217542b3408380ce1b1c35e800f001205d40ef83c702da0d3419986830222025c02684bd13b2020c090810b118e236c0e685a311b21c242f385d9092600240ef81dd0a0e205c42689d70fae23342bf8c3d028220fc4688759096a03b2085c009001e05b42ea800d027e17740d9810b08be04b2090c5d5001a14ac29488d912da04fc25c84b1025a06ca041c5f70012304c2498121031a073c24988f511ee1c24295858315aa167c47684a9095a12ac25782c711d623cc47488850166185c04184c88243073c473895f12c2168c384852b0b062b52088c067001e00240ef867502ea270c0b641078012077c00681e1057e0b0417180de812f0b5400780092126025a06cc5410cdd025e03383c70baa003c00481df066605b43798ced0801013603385d5001e00240ef817502da0f1c1a683330de601341288400809b019c007800902ea05b41a68111009a078492c81df03ba091c486839f1c2e089c7d6404d91de0f1c0ef83330cea1a0c4c5809712560ed42498709039a002400681dd020e0dec121837d121a0d141b887150fba1cb442c804d131203641a08121014e259a026d27d1666)) (q (ReplayFast.packedGroup 6 0x12b44ae40718baa17f42fb888f02121a6202cc05900e217540078009031e064c1a0816c832716cc2708488831f0b44038413f80fe0e8a02cc07100b20b4419a405980b201c40c685c9001e01340f083790b4a0d9400485bb0b5a256c2d98175063621542ad929280b316940bb807108d601340f083790baa49640de80590b52064c2e8895b06d235fc78a82d1066a16542d985bb031e235c18789d5060a3db409f82511306281411180171ade11a43ff85a708a10cd62ea80090bee1004244853f0a9210b205fc5ad017d06f603885d50bfa003c0a2818d0669064e2d2804d03c20de40ee8d8110e23eca0c6c5fd001e2c3a038c5a5009a17540ee81e10a6601c40de844d1b020d941b481930706179c4d588ed031a234c187813f12720c147b6444d83c201c4026844d0a56169402681e106ca0da423b8f14889b06f400485f70a3a10ba0dec0710b4a01340f081bd06ca0da478a847d0bc106f62ea804d0ad6064e4bc80710a6616941b281930ba2172c47640bf809a17542fe800f0ad2051420040718b8a01340f083790bca255c29985d503ba17dc4ad85f90a7e02fc2da868f0802272437c86ff0d020f941f3844d12aa12cc25a84b1037a01c205fc04d03c20de4007800d0012179420881df058202fa26bc04d03c20de44ad85a50bfa003c0ef86ef0de21ac4190867912c24a244af866309ad17e60f081df058201340f08379001e17f426c895b0ba2172449282a70bf1179602681e106f2179c4ad85330b9617445ba89630bfa17dc0ac815712b21a744a2867d133a156c83945cb8bfa003c0ac84d88a6701340f08379001e00240ef800d0bca172c4e4853312ae104449289a10bce256c94585f90abe40e22fcc04d03c20de4152899d1e79179e02685d50b6215aa299c5330bc1172e026800f00122dd40b6868f02d514ce2d2804d03c2172c92c83691e2a14cc2f345e58b4a01340078009037605b40b585e50d1e272405f85e10b960da40f09259009a14cc0c9892c8bcf11f449445e18b4a0d942f040bf809a07841bc8957124a268405f8f3d133a3c422f2c04d0baa22aa2f0c5a5009a07841b490388ba3157c02681e110d5172e1b285a48b9301341c185a503c20de40ef928924b20d944ad45a9809a17542d6856a89f317f400784f88b4b16a42e285a5009a07841bc899d03c2171e30090168b8b01342ea800f070617142b545a98b4a01340f085d503be07747d38f9b133e16a42af83830ad626a47da847b1f7517162d592628b83119c4f245a98b4a01340f0837903ba26747d340cb819605b22d2c04d03ba3efc2c7c60120a516260158435224604422c3c2ab087916167b2801d1f55128e043819a81cb03942c2916d02e904be01e81190a2e2ebc21484a30bea10fc2d8812f09a9160e28b8119007a150a2bace2d1cb2089470e45718a4205d22b3c36905ed15362ba82ad14d9144e08c8513006a07142ee45438bca05d2269c4d309d6045c2c385ad15b5033e067922e8a7b00cc21445359e5e3ccc3738f308a5714ac66a90128a5714341b590448a4b06843b844d389d6045c26944d189d2196c268450d86d20d948134073805e01ca273c65b0a7a163c89d445f88be101a232c4e708c9142621f840882972ab40a54447888e1002279c43f088200f420084850a3a0714090816c89c3143c20044c989d2047a25bc4630f1d12ae33084010eca144c26c44a38dae145c2fa91cc8943110c124449b835a1eca24bc0190036004c70044698042474221cc60120d910de005837b152e1eba11ac235046e0dea215c235046e1ebc189837a868f04042e4417b868e05ea122c2e70ed507260fe81ff04e20bec45440c982fe00bc281807305da032412283e503910fb6014847f186642d21f4c4770fc10f760dd805c877b0c6c88c43b58ab644021d8c03501cd043625a810c875b0a948628716875711f41559134875300940158e14873f1104285842c873300547104397a21603121cac017003637721c9c4410a190e361ab8bc88717156c2af904c870b006438e437fa10e08b21b8cd31233d0d3615a837a829b2dcc0a6434b844e1cca1a2c66d0ce2150c91e43418b76032a19fc2ad19d10ca6002800b02e10c664228eaf06d23aea184c3310b010bae01f860905430a8422182e5112610aa172c2d121bd0b8e01a83a885bf07441ee42c9a53a047a162c609184d0afe00c889e81ef0e4407b42bd80262282158c47d11490abe30f91f682f305e4100429b877a225a148c11506110a060138748814b0ee405242318b5208c213cc3b30b8d094601787aa8487161c44a422b8c0a34a202cc0591ac9085603d82b0839f1a642da86948313119c14b81790bc505f6157872e82f307f420584070cd21b7431b412d8ebe101a090c0070016039c06f80a70946488208ec4311049029e003800b014e488a088c023198d042e16082e3103a0b1206ec5790fde10da051c365114e0962037c63901590136026806f0b5616d40af406f80de028a06cc365087902ee1a58244814b16a40e0408383be07740f082e104860f9415f406f809a175408e806f014a020c29d84b9080204b4314810a8107047403780a5080d01be0268b6100dd02061538ee880df1b7c08e807f0102175400481df001a0784357812d080202ec2598ac5095a12dc05580df07420b0406c83e500de) (q (ReplayFast.packedGroup 6 0x79627e81e4835b11d45b484db0829060e1b083310076351c0b985710b7648ca025c24909f6045400880d1081612c422585df03060a440a381ad00950b3e08c8148859700dc0ab42a18ab22ea214cc41313bd09f65d480df23ad09ce06f89de848b0d9c5e58c590879090e5b7914f1751026e28c809a845300ec31082b700f62e4c583872a84231ff422b41e188ea10620e5c46705162d2405781cb0815077e08a801083bb2d6c22b84db0fee2d3c20441d380f606da0e8c0790325073e40691ca837f0c1417a41bd982a3192004c0090ce506de00482ca8133002404c41ab80124a1a0d1c009216d064e00489ce831f002491f418d8012426a0b6c0091069059e00490fa82b300248d6415780124262008c0090021027e218805d813e0172064c4cb0a2e134c5d7405d80ba2d5c2db80c8829b11d43f0414989d2498c1ea84e71155042601982a08107119c084407180e2020a09fc00922dd044e0f68d028213187c14586c11691041e0b58b5102e1041618b856d09f61df207ec6070d2a073c14c836081db002492340df88d62b2a035c3170ada092403580be81b7004c39240d1801205fc41a811509f6102c6048149073a012a067c605088600cc21682e50a361da204ec443013902fe27d814d081502ee83f90ba817343f483f8bb281530c84681872305f61e540ff82210e81027e281809f10750276281883b013a027e17680ba813b00244e78b5700ba1474064409b8012181c32f811913b20cc43c6869d0b5e48d436285fe810b08e4018827707360862041c45b09a244ec1cf8243085d01c628a85110a1613a42738509080101be143929680db1124223406789d2123c89d405988624542027c475054e1622026cc4723ad012e2c8809d036d012613e847d08ee4182007c3050f3900363008df880130024300800c801300242d2804d03ba07846c0400d801216941b280090b4a01340f083692069002602c800f001201bc025800d010605d2006c04d03c20de400680490df2258c037895900ce0b6433e804f02262512033c1bb001a013402486f9009607841bc895700b216940ee81c300ce41ec7ec903725361ddc27c819d0aba41ba033c963134218e405c895c809301640e2806f0096019c16a400d809601bc02c85fd001200342fb804900ce1a742de86f7020e039a033c059038a020a024c675009a07841bc804b12ae01bc02c80b30bfa003c00481df001a07742fb806712c61a743498083078a055c04d8071019e084405c8891120601b44ae80490c7238c471082250aa901c602681e106f20164025806712c601bc4ac89570b3e02cc2ea8009001a249407089a1076e1bc443e8805013e254c25c85470801019e0268009001a1bfc14c8354809701bc02c804d0baa17f42fb804b010a1a746ae85b9163e0f3403380710801021602681e106f2012c4a2806f12b202b44b1867d010a063443085c8810b01340f0837900de25640258945015a258c33e85a10e0a02a402c80b30baa0d6c4a98529017e10042d48085092612bc25684a912b62494448895d12aa04fc0e982dd0ae6483a05fc06f001e00242a58170815b16e437c40a9809a07841bc804b12be01bc4ac89450cf60164007800902ea036c492808580de01340f083790bfa003c2d487ed0b92063c4ad404b809a07841bc806f12b201642d2800f0012077c00681dd010a036c06883c5124a224458f8157059e258c04d8705076e012c19989cd009e0d24481806d12be0b6449b804903460c04711404b809a07841bc806f12b20024006800f010a055c04d852d00b2036c49283c5163e258c1db85a101a2224416785bb016617542fe85f70cea33341ad8953094a012c07e875105be21d440b86ed0a0e12f42a8856912b5021618d804d03c20de4037895900b202cc2d285d50bfa003c004800d0bee10442d18085163e258c1dc80a50f0a21fc0548675199a1bc40b6854b090a16a43f685c912b6174402f82a7162502a6007800903be4292042c04d03c20de40378959001e003400484110b46016405985fd074e0f1c1e181c112c62494033878510fe05b405f84d912b617242e882a70abe06fa041c009001a039c1e1810680df01340f083790212249403785d90b6616dc2da8957020e258c1f380830c7219544ae4083809a07841bc8109124a01bc2d985b7020e0f0c4a285b512c6003c006800908220ee42d5859500b202cc26b887f0f0a0292037c04d03c20de4084892500b2175414c896301521004076895700de12ec082895d010618e4056890280df01340f0837901da255c08489250532258c02c85d50012003406f81c3010a056405c8797120601bc4ae40ed8baa02a4200804d03c20de408489250532258c02c80b3001e002400684af095a12a4076889112ba104409f81ab0ea21e04052413f8bf607740f0813e8213042402c8009053a00340b380e7032614e42ea87570811042614e8059009a07841bc8109116614fc0ac81938baa002400680e700ce16cc2004109809a07841bc8945075e01642d285d50bfa003c00481dd0bee05dc0e8833b02d608a40e18dcd12c61c140548401021215ac190820512b6240c2cd818f0a321a542e8918d054e0a7c37888810fba0df413982451235063e02689bf054e157c83d4109809a07841bc8963053a17540ef856b12b64a2c4d0863b12ae) (ReplayFast.packedGroup 6 0x315c72e41b780ee06da2bdc6c90af61b3a2f0c659059221b48f945df8ab612f42b882be8bb3006c00e8e828ba7006c00e8e7e8ba3006c2e945cb8c0240c22e4cd7920d515de30f918123e6116432489f0893f300c2bd815e83cf19245a2410b8c3e196436f857c818f11646b1915e813313240858099018e079c00e86011b6d079e063801d093e079c2e843d783261cca0f3c017003a006c2ad857703ce0f5c6ab800b1f2636cc2f6825d022a20a474385a388ce0a2c8bf40c7982a1ffc06386011e5a171479a40c7893e105c063449f893e14e400e8c63003a172224fc49f0b460f0a24fc4110bd610c423b8c150ffe156c1d740998b960f0c2e58099002e180424f8f248b97026400e810b0b9617463008c968b9718042bb801d15a517262bb8b34813302641e186011e4a166c011849f82ca37e204cc10b093e0264063c6010d5e031c83440998c02009c4da84db0e4a1ffc1fb83410e461ef43ca800b20c240c487384092456188c2a8843f013241d2291c6011961127e08585ad004e1c943ff83f71ad632c2063c0270e361d2c39287ff0e4620dc3ca82ad08fa34ac86d85b7018e19143238231093e21f442085228b8b11d48b5423d805608f48f745bd8e4a1ffc8b545b989fa44422dbc47d08a512de330825d096e01d41aac4e506a916d623a82428217132408544d58bba13522d7c6011ee516b6300904e8ae744bc3df855082271c5c845832102261d020f5c02f03d50d060138572844b181403841eb8e6e004209cc6011ef9042e0858225002e04e400641e78a0a07ac42541d183e607d495041398216089400e80d10b29042e1128017021612b409c810b044a007400d800103a2079c23b829083cf0d0474141d1803a006c0e884a1104107467bd81d11d05064e45187948273042c11280170002079c0c98e3b054a0d9412c87a3211604e472c419383ce042c112801d0002064c2d682a506ca09643d187a9211616dc09c8f848b5b042c2554193844a042c0c941e78216089400b8e47044a042c2d680010b6a0a942d785b70f2a1ea40f383fc8b6f11dc8a2874f1086031c27e81bb04a116d6085901483cf079c12a45af803a3dc20c9c0d1032516b6112810b002e391c101819302ce027481e4193803a16b47bd410b844a080c2bb81930c46005c00d85af1bca01e41458467021516be00e801b02ce01e40688e86832708940c9855b07ae15dc00b801d1ed2034471f43d788ee0a941eb45a783e607bc3ad409f82ce027c1ee45a1854a22c21ebc38f08ae079c3fb908b07f90f3617884c283d720443df8809211600043a081eb23dd064e11283d7002e15dc1e685a100f2064c2d745a1803616821ebc225002e0f5c2bb85a707990f5e11280170aee0f5c2d685af8c0239822d6c03308860044412807c8b4f181430085a71cc116a63008e628b4f00cc2218c448aef0fdc3fb908b03de1cca2abc443104908962d382250785042e08583f2844b08942d385eb177214a40158717224a305441c87ff08ee180483482ad15b2191406285570aa615da02ec05d02d9169e11285a38056155220bc55b17e9089611284170785089620b82251042168c03c81930aea009c695860120d1168e01384ab054a03642084417882e08942d1807907aa064c3008df90b4b008c2aa45a3844a105c2ad83d508ce16441e9840b09b6130c4da8811004606643df8df322b237f22cdc9b509b6138c205457386ca352a2a8c3211486442220bc225004e119c2a8840a844b15cc1e18573082e164401387230b361e5411284108aeb080c1118574844b41a4112906e8b3735ac8769047064241aa20bc0271d9240f4001875d023e136c27d84171ef515ce2cd85730ba516863008ed68b3715cc32c811f0592136c27d835d0ab6130c4058773220216563008ee28b231974302813e844b08943a04573804e15522b8c35d0ad319641644555823e154626d89b48a97004c920453f804e004c0758435044e076229ec5051a1914e63008f1a8a67180481042b985120dec15c872e8a5b008c71043dd88fe0ab45da8bef06360f7228dc44309fa14f228acfd51f85038601a80e08a133a6400c8f4c8a0f125c6eb80151cf1140e0098e9a8177305405d44f99d1e00647a144e19d2600647a344bf804e37b20a5c4db097e052a26bc01d1d11134e0dd816e899718047c244bb8c023d9a25ac6011da112ce3008ec0817720443f480bb116d12b63008e5889571804814426b8a0a475a085c10b04d512a63918795253d129613a90e88333008c0cc4469803611a2249c0231be912260168e5288d309d45ed445b85ee1ed409944518c023b2a227c275060a4a82226c7230f2a1ea494f81e921d10eb60138bdb03d20eb2224c601207d111e01383ac885b3c3462b8f30882b41a48358c57205110463009046805b00b400843d7a082419c79383df20450f563008f24879b180483043c784461ca48bb43c38c023cb21dcc01b17510ede15687f2875f2f4c22743a7803606f21d1c39d0f3d0e7e27d811e873b1474214439b8c2219121bec03500210d6e233868a86ab0464255434180f2059a0f2d26303ca0f5219dc27507ad0cd607e835904990c3e23e82a086030e3412642ed807e1c4415b807b02120b7e57283e707de0b9c1ba826685b3153c26842d588ce2c02148c4fb0492102c21884590275)))) (q (q (ReplayFast.packedGroup 6 0x2765e98a5e80bb04c404c820300ba3f347db82c906aa3bc423e803d0022027401e8011013201e47d58c5706ca3f3c1bb84450a420ef21aac099040617e40d1809d9d2a00640098f49013a3872164c0991f6e3f341648fcf0642119402e803901320d547d5807b026200421aac09905923f3c04c8fb718ae3f32164c59100bb02647e0813104063edc7e6805d1f56188c16483550cea182c0ac42c988ea146c70e80ef1de2228c0778ef1055a1e5441b87330c8a186c0b383dd00f20b2228dc4750026162428d8e9486ab0264691852880bb11d404c804f1c3a0d5402e8ef1114614f6153847500561e5441b839b253d017601581310132080c0c68e95003233847a487a3169e01721aac2a700560362164cf4900323a5209fc467104a102c21884db0a7904c61cf8131027e0b2404c81650ac10b2609f813101320d547a4413f813204c4164813e890711d488942c98002156c16484830b8a11d4270c7f70ff64254879841920fe130a241c35b0a110b261ad84e0827f04fc098800101323d247e080150032387474a8fcd08ea154c3d4883719c2161416a8ef1055a191432485a2827f0264164813e836b120c86f413f827e06d40b28099026215861ad850689c7005470c4355802a006470e85571d290b2608d8b66827f04c40008099036a04fc5b380191f76171423a87f7212a106421888251d2107e6282915c827f02647da40ab881646f40554131826207e41648165059204fc1aa802b013230543f487ff03ae26d426d8409086217ac77a435581323bbc10ac0270b3504fe00386590c3e0974345813f042a119c2f0811f080632cc32a42c981320b247e080cf1f9e0c847e68c571f560d54232d0ed1de10d5608485f5000e0852164c099005630543f487ff03ae3f320fcc131013206d40fc802b02ca3ed20fcc2c903f23ed2164c7250ffe17147dd41f989c60f4a0dac0991f6d04c60da8099026238746f680270e4a1ffc1fb8e2083bf008c2cd41b5800e002c04c81311c3a38643068e1b0b22388c19085970592385a098c1310046166c11380230132348c391879511063f3c7e68529253e3f046bc8faa8263008c04c859b196902663008131002e007400d81df013206d40fc809306a907e60da8017003a006c08b8e851c1a11942e041b5803a0e7c7c241318262008c015801f036a18040ef809903f2158403d81190021158681080951c7907e681480231cb200ac82d801f021217d410a4131826207e4206809907f700d4025413187f607e4300861d0132000c3ae85610b6a17242cc80351a060c6c7c690750a3227640b884db026117261828f8c8ac304641fdc1f90c0218740ef8f85060a36ac2cc852920d107e60fc8093036a180430e81df013240a403d862320b61c8c3ca87bd0aa2076c83541f98ac219840da86010c3a026439187950f7a172408c81f9060a04642cc83fb20c517267b38f7d0c4601ec2a88d791f1d158e03d8bc68ac306d4300861d03be416c7c29029060a16642e441b58c3a06d4300861d03be132431241f98dae145c2b0856303f22b6a312c24f20b603b430284148c3b077c30084c9208d185e22c86b286ab3a140c68e0c83f3198436b85610a2e07e41aa45fba16243dc55e45978ab60d948d58abb19322fe2260c0170b35077e16481de87ff136c5f042c98c46047c446868a842b188c12e811f05921b7c345879f09de13d410a81c508e2096c1ff448989b6165c88041df8c0212240ef84c1005617b45be801d182a1fa43ff81d7206117b60e881b48983130424445e7893e10a2260c55b09820c142fd80230bce0d9453e82f707b7136c3de83db0815179e81081651c79130608f84fb0c2d12260ef84890c0200ac5a6801d182a1fa43ff81d7209d039e89c80e68913077c3008b4d0bf6008c81f81651c910b5614582d486b7187c1ad41df8c020264244807b005a0e7c0ef859b003a005c70641df8132077c244839f00f600b425e801f0046055c7068de3060a196408f84db0592156c1ae91028913180424480170036077c04c81d10981122630686010132122404c800903be18742f380231c7a378c13a811f1cc213ec87485ed0c49179e0ef861d073e18941828627089a179c76b4627a042164408989b08c4b3a147b3820d1c19187604c81df031a059430e80d1060a185a30ed0211d96186613a92a08c2f3e347be8f6718ae16447c745ed860a17b22efc03903a9146e14e87028913005c28d80770346122228dc017003a006c7658de309423a12260ceb5031a38f20efc6010132146c03d84c1006a00240ef8ec10bbe3dca28dc6010982026480b80091d8200ac3a982a7209d1306260809900f617e422444c18982146c04c80390022068c00b801d0036080c3008e85013a378a28dc4c10036026400484508983171c22480990072055c259860104ea026408f904f09b613d427790e9089a12143d4802321ee392428d84c08b2f1dcc8824553a28a42c40eb4529982a20e43f4802b08ea06f48448ba9245212742cb85530a522b5438587050c811836015859a8bff11d414841d788ea075c90e45fd823240f22fdc01d0b35083601187230f521e5411182750bce083412b45f980720042106c2f3041917de2a7815e8bdb1e843d38789219e17b40fb45e784ea179a2f6c20705e9179e3918d030f161d4c10281f68bcb) (ReplayFast.packedGroup 6 0x14a6294808300c61804162860900c604242a8855906ee40c40818f348aa340d40818f388a53018c256801700421c943048d128107020c182806300e214462ad83fe8107020c300839f1eb5020e35786010a2e144404145178c12445a288c2c500c512b608486011c5e18042568511021239940818df90a5e3982288c06302120b1471e44ad8c0204240ae8e2e86ef0da486642df804201360268ba881bf1564373826301be0842041c15d2069018e038824500c63f3c30283d10085018e0388109048a387403180430642008c7e588830f2a307c3a38e9480c701c41228f9f008618241e88071048a18240848e1d0086040c7788063222e3f348c68bfe80c7091403881090086040c3048e1d00263a547e685e30106018a089c1ef02250916021810900e2091429484ad002e008c30087230f2a076c3a0906a848b010c0ed80710b720424021810300e21804834815d0c39040e01f86090d6e1c4415b807b0c460b7a021c10900e2010c0818fab06ca3e7c70e8fcb048e0174113918d07060912081c0710212010c08184ad002e4a6c39180230b710d56858929a848b0de458d41039fc638ec04c8223070640bc1bc855f06d2091c58d40438c1201c42a88fab008643d47e883791f9a351c28b8fce8087042403885511f560ddc3048e1d007e162c2888ef1036a055c081836501da46341c18fd106f20d5412289e708d6010c3098a89145a2a2c2b7458b80e2004c00a8e951e9215ee233918a8aa31544300860900e2060c076906920d60de428b906c895b042403884ac8aa301c4255451186ca0084391851081f31ae407c819a812b0a9c19080948a6b40a43008faa885b181438044298e461e543de855084fb156413e441585f6107a202c58b09de11c436f879f085216ac2bd43df8f5213b21d1c02710a221a4681439d86d21dea140d1f9222d04260b2844300e204241408409073a405420f866901910e7622182810812101c2c5845900e2042407a8fef209200cc1d18f1904ba13bc3cf848507390e8e2db802721620d12140c0710212097e82386011f6d0426221803300e218ec2048407019e11641ef8281080a04248e2825f216211542298b9d0a9e11ac2f39070821300cc221863b00e2033c1ef8281080a101c3b389ed0812162c07a8109104a12841c18379205e3acc7b281b30abe305a12fc44300660d94153825f04ba11ac1d1410980e2033c20a81090bea17cc221902d0642209428d86df09423acc5b9812f1eca0684538860f14e910160388409080e162c22c80f51fc6471485884ef08aa12142a785e725110f7e038863b019e110c20380f5085a3cbc802906f080a009c1ef9297050e40aa216c459085a09fc4f682af0c8218fc9498f330a6a11541b487fc8c833c04804852f200d18fe2db833f0fee422c86d87330c2241aa216c63f082a10b42db833f0fee184439e463f8a9a3c047f1847d06ca097a31dc07105d616e406783d300ba116431f8601231a3f447e7845506d218ea31fd06d20d60da45ce863b90a6442230ec5e30c023cb4836852f20d5178e7788fd10a5e3f3a02ec05d01323f2a2dccf9f094f180480142b18e4e3612140c7ad01dd03fe013855b07ee11f4156828105621fdc1189125105e21f406286450e5a129c16e80fe8ac30d748458beb0f810ffe08f83ff0ad110962dc85608843178c100828700f910166e59004844b195c2b04071844a01c2104ce97044e375a056c55f06d64402053d157015a10ba04ac7bb044208243c887930f4a433c8f490e880eb1fec30e407180ea025403884c9080a454421084252276134423184670ad616c405346398dce2a8224fc54f093e44b20dac0390369145e1bb83650dce0d542af846b2292184c544863d22ae1b7460040e7853a11ac073444f9dba113c7cb451181b21ef414e91bf1631142e013851689cf1cdc136440580e213a493184e70a1614442128405080118de18283690f39161e1b285868c5f0d9c2c346298c52005400c8de488bf10fc22f462b8c56005400c8ddc8c57381c0098e7e89c7138c70380171e89138e00e84e28c533a1c0098e0e8a0f39ec0098e02892f141c24b8017003a375228bc2a504a501d604a803d0232145c03a46278c4e37b400e8dea8c4f005c00a8ede8c4b189400b801b1ba518966f680131cd9187622c8b9c8c3738a40098ea08b93196c40145c19c6a004c75645a38b32379c00c8e108b33004c00a8e8883df000419081ef03ea47f43a0458d9c4600547a74585822e004226cc6011cc90fae1909296868b1e543d48d94825f0fac1a240c98c420a1c09690c30c620bbc4f64075819217d426c812f00e9111e5ed8d39088d160e29c8eec89cb008c246c7211105032628b87b1175e12342eb85bb019202542c140bd817a203a202c45d080904be401869b09ca04bc2a145758c023e6a2b0c55f101e0da43fd90cf02b628da24ec7bd0f52127229bc6011fe114be23e8c54893b0d9c60340dd893a0372294c1e30ae9139e27484e6858b00fc16242b980f60ae225bc119096d02fe05f856c80d701ac924417b8a6e05ea1c9c6050725146e30f91f28903181c94c409983c60262232c027102911161ac858c87d70d241f540dd8a5e03721eec1cd0efd0ef630f868a86ef00fc45a437186d221744074355901e0fe43fd829d219e0dc2164c48104ad)) (q (ReplayFast.packedGroup 6 0x43cc00484c309223bda28cc04f0a3200ec23a801100f601e47788e950a7a004c00c8e1d01a23d2229ec02924522f7464045198a6201ec03c85030a3214141128e9b003203447a745198a0600040d64503a3ba14f21c3c4750b790b6e027855105b6007c01a851885b715448c6801100f6140c1c382da8aa33f445428fce8a7b105c77b45298aba0da48c2451983d6140e7ee8ef708ea1cea248c4db02a9123e23a82a088f72e547cf42118dce157c10840818c5e020421e43ed805211fc5b742799c3a197c712404f809e04643f5804e84871c943ff8243101e3f6a027c04f1f9a3eec7d7827907fa3884003811515a20d942ad843b00523bd403b8e9901560fb221dc55b0b36142403b835b1dea3f6c23b81dc87fb00945688363802a166a164c55b004a004c3fc874d14be1dd43d482c884f3013c7e68fbb1f5e0d8c2ad8365005e09e474c80d101563d341f6cfdb07060de40d0839d07132a0c26d919703650d8e0278fcd1f5e388401281e51d3209e62ad836500123bd423b85a11576122c38f8fa1063613f40dd858083cb004c2cd404f809e3e9c0278279097a32d413c8363009e0e247cd802b03c90e2639b87e6870314643c6436384f2013c1afce1908ea009411984e3175216d42af8fbe867311d45b38e19002a00942de4279809e09e47db42d38fd21ffc8cc4279870217142ad87f70ff61ffc845882f0eea1c9c1a184751a323e6c01582a708f6184c94f8a6f21d242b4323835f06c60ce4169918f04f10e0623a8b0d1f7a0d8414e83f90b9e3efa16dc14d1df108461b58210844b140c71142139dd23e942ac83aa83d714140d64117a1e62a8c0aa404f809e07ac109804f1c2e009411281171e8600540ebc7250fd21ffc0eb42258426013c70b802503c9084e0278213044a07ae08c81ea844b0d9408c83a9046608940048475071219e43134261805200ac7744213823200ec13081eb05820d9408c847504660e2431382ab07da084c27e81bb0bba0552160c029004a37b2130c11903d604640048475013608940128e2318aa13247124225844a08ce275848f0815089623a849700b248a209ac31b11310436009843a809f013c7d58475044a3e7c153805d0ce1013e112804f1f3211d4015810d026a3bac15688a30f2a20dc39986450c223eb209ac4750b7a01dc14884f8821b385c015810d08ea16f400a80131e8606dc747410d8aa23eb2027c225009e11d402091dd021a178401582a7035a0e248518501026a3be41ad8260826b0a9c23a866f11461e5441b853d07fa42f4323833905b60c7c37681350465098601584751cda00641488ede821b11d403b85c506ca44442ad8abb0ff613f423d831b0eea3a345ab91011e81013e11283a908ea103424882c70582178415390a30a52013c33788a30c921e543d4853d217a43a485a831f063a09c41c0826122fe2774233810c809f37b40278ef28a5314a47eb45e188ea3ba4155866f1146428c32487a90bc23e92248c03508ea06b427e838906ca156c55d871f08f60c6c0dd8e1502ea00546e34347802a10f2112c3471f5611d41128fb30b9e2c347d8422588ea05347d88607092213f411246738ab2194623a81dc868f194434086730d060d1c7784683914619bc3d486490bc34374138851a868f00c403b80ab8c3e178408f407788ce06dc03b8101068e02aa340c6511c3a1a0477888a30f520d9485a4681804a11d41c4867b802a004c7a481b71d290e261c48bdd245119de1cf8f49002a49047e546738cee3f3c23a86728cf3228c3d490b48cef2a147e846518ca219ae08f888d0779194620684750ca200c48ee866b0ce70d8414e8671a31a22c2335cfdd06ce15641b984570ff61dd4867804b05ee066c0938f4e8ca3194433880250cd519c623a8e25176e428a335c4750522195c30383350cd60d9c2ac86710c4e2ea2335cf51002a49047eb465188ea19440a6865f004a0a4433545e1877a17842018cb313d919c623f82ab216a0fb458b87a309fa1b9219ac65706c20cc424082b3066919be23a88a3106e2d12335ce231e9e198e00a85bc8cbf05347114653829a3a6a328cfd11fba389423a8505004a0a445b7864d802a3d4216cc019004a09ec89f84fd05b11906009827a8c7f136c8e545a986d216a231dc3690aba440230ed1832395184e15390828bcf3d3c89f8e9a8bc711fc5a245aba21e22da2d4c55d227d162e2ae826a82db388c0b68f4e8b1311fc91445519dd6136470b45299df2389426cc47f055a1622217cef90dce3bda13dc025086a2eca089c0830212181401f81131a8e0cc413d4113871a0cc454384808207472c04bc55909b61542041c0970106018c04c840d085e005c011872510221ffc3008dc11b8a41e42ac89df23962ea422a85270b3e12542bc85c2812f020c04b80230225025e0418109012e0da488486010f72398442f8638812f026426c40838106025c03180830a52162c08486011e6e040c16290328b1700fc304801705be1564300815d20f114a6041842f821216a2041c03d0a52020c21783050c02403c1b485670f72217c31c900a895b09d48be442f8a52020c03184ad0c02403c7ad8f03049213ec2ac840b08821164231848506d230e453d84fd0ff610bc2fa8d7c895b14a404184ad002e018c01087250ffe18048078f5b09f615642a8d1650815) (q (ReplayFast.packedGroup 6 0x164c68983ef0742299213cc609058a344c74787792201049e093819a81ef01d471280cd01ee3f44712824303be3e92121c60905d903de7df8fd100ea3ecc6c08265058a3e9203ac0931f6a3f247e0824300ea3bbc2ae83690a5e2b6423e80f71f8d09862ae910705561ea43d380a321ee433c2618127824e159a03ac2611e8e3f042ae836905aa3a4c1ce910109b61dd403a840a84c33ea47a38fc10aba0da41b984db0816116422a84670ff60f84749424381263f0470d80e104861e6c77742438126038470d8fc10486077c7ce424381263ed47a38261056e090c3818e9284c3024c0708e1b1f6a3ea41308eef2252161a130c0931f923ed41b48e1b01c23ea413282611f3909961538023087909860498fb51e8e3f247e08fa906e6136c12189af1d25090e0498fc91f8215741b491010eee218c19a86391f8d027e198809e821b0084086423d8756189a10dcf43002a385a109cfb71f7e38646e88eec810315641b383ab0102084c0118dec8327008c031855900721c5c0268fad211618144418fb081c33d1c00a8e1a819b19347124093805e046404940c789d2031c89d409381c200bc0a780cd009e064c0708167019a00bc0a78e21002a024c7a6419380f2024c28440e1819a038477a8029005e11dc12140e1809e01ec066802d1c42009438b908b03263e847e984352482089c088846b03b20a7407480e083270334027807b005a3884017814f0c4600dc16586150b0a3a641ae8fd305b23d320a7c02f0232053c0668fbb1fb600bc948836906023bd423b880f0ff61dd4867819b0ace067c17d812321a23d320a7c02f0232053a0b0d1390e61053e066814f1dea4a445fa414f819a3eec7ed802f009e01ec0168e21004a4a441b4871d09d2196c6be40cd819a019c01740ff8a7a125a033c00100cd033606684c9005d033607f802f009e03340eb809b04c1033603d80cc820300d415b87310d120b8c257821b0be60f6207fc47501fe040401481d682033bb477b8c551df103fe017804f00f6188407f84750232059c1af83a91752157c7ee84291f4903fe03d8037056e1854583837507ca0f9c3ea83bf049a1a240349150819b04644ec838102ce13ac2899234813f181c01d830902e20e34107405d8bae16cc2dd8542805f00bc7dd802f1f9a017404f8ef50052033204fc02f1f9a0174027809f1fb22bac7d0802b019b04541fe843b1c41027e568804f0a0a212c4048811212a422c424809f1f4200ac85d8321047a33f43a090830cfe0b34066409f9096202c3b980b30ab60adc04f856306ba440456b409f9096202c886855b1fb6115c5d2846b03761cc202ec02f1f9a013c1808ef5005211dc02e80791d32156c8898fd904ca3e847e9853f1c42027c0688508813f1c6483f89b480bb3bd402781671c4201747d08fd30a7e14f474c405d9dea00a423b855b222605847ec402f80ba00bc0278fb708ea2d9c19c8b0d0b8a01047de87f70ffe4254845809f1dda105c38980190862102426d8b5b1f7e03fc3118b951f35027e0058aeb1f3600ac60a8419003210c474885db248a04040a7822114d61e1a017c05d1f6e0174027819306023bb413c8f9b1f72136470c802f013e1c3c7a28e910032105a13cc62323ba2e547de419383263eda12dc40b080e136c2188a3f2395064e02781931f7e3e6c23a825b00f61cec776425b82ce38641be8eed09b23ee20c9c04f03263efc57583610ab23bb414e802916aa2ac427e81bb0611064e7df814d1f7903de3fd917b16b501760c9804f01ee188c13c805d1f9e0cdc027862300ba11d412d855311460094778811d1c39096e005804f02fa0a243de91270cee0a041ae836f04b6387417c837b06362c7219bcf9f00560c842a98a4484f303dc112c5c50ab605b63fd90f3079904763118615056e0dbc8ec82b881ef013c31080f71fa232148c6836909e21fec3ba815b22021ae474a86d308ce480a07bc04f02da0474014802b073646341b484750b8a2d6c3fd8775219e056c0cd856705f21ae419b80f6823b46343288d9308ea17142de87f70032425474e811d083105b60058115231a089400080250b8a4774281827902da1fec7ee82d50eea0da4880865287373e945758ef885b711d421242c188ea198a112c22506d246147a784750b8a16f45ad87fb024a1332112c4831fb907763108adc8327064c02781dd0c460c04112805d80ba11ea128c39b0e65089623a804f235e09842ad84e122d5045e2ad916b022e1fea0eec30108ea013c0ee8fd11de200a41128079231a3a541b484cf09221c7c89f84fd1c3a06ec1288f48844b3bc40b38e1d0a620b6a0eec475009e089403c918d058209942b9826103b915ce13084751d3a3e9477c85bd013e154600c8f5084cb0d841328adc858301e423a82c103ba38942488e9c844b013c0b382250a7b119c412828b0e061f6c1f9451984123a320b0c16702c108960b382c108ea14c411282c10ce512460098ba8860304dc02741618c0e0cc41b0848100760584180810685b73e7c26c8fca844b389477c8e9d1f4a0ab40864193809e0b6c3118519044a3f3c7cf849100f63bc40c990da892300ac0b38573085238743f487ff0cf646647784225892201ec03c85030a7a3e8c77b8e9b044a006404f8f4e8a7b09840f5449182ce0ea48ee84750ab617142de87fb044a) (ReplayFast.packedGroup 6 0xdcc1c1918d031e00dc1bc84131f4e3ecc1448fae882700dc0c183fd87de182405382c51f7a037c7dd43ef858a3efa1b9c043031e0fbc017852b1f6a3f147d4855d06e6136c2058459173a1fec886877507f32ab45f943f7805e3ea2131c6e704c62ff427e85e90df60cac0ba43ef81263f221e7c0631f6d0d660178fc0869f0d641a7927e8087063c021423b805e084a06fc55f06d61b9c108914908d618f414e8a8918a61b743aa40438476037c1e780431ee10f3e11d80df07b20f3c1f0c04320290f660219048879f013411d80df0596018c8268ebf04cb157c13243cd860a12b206fc23b030608ec1e683cf01063d847ba8f771ef20dac06f43cf8106171c2ad82cb0c02414c1328ec0879b08ec3048037009a3ebc7ed8f4d0ab20dac68987792202068c74c43a984c22fdc88043a1860a0d9c8b88c8e847708ec1d083a58a663ea21d0c23b04260e8402f813904ca18041658eca874308ec10982d98c02419211dc23b05b23eac7b2902f202a0d5613087bd216213c481542d984760b64017867508720e847c38f7106aa13c21d0c01d0abe09941d090491d7e11d40c68ba9004a391a1d0c55f06d6098494d87b90eee42c43d2885f033a203c27684610d7508ee16c823b005e0e6e303825507363da47b082db8cae0b6a1cdc01d07021ef413085c6870342c487b87231912203a12ac601206908ee16c802f04760c841c082551ee90e062ae801d04ca0e040c6838d9d86095623a825487030dac12a84751c9600941b0829d087909565db83f884770c847bc832120ae17143ff87270fee20bc23a855b0c9600741808361090208ec14e8255226a19141f882710c922114371909d0c610c0682b83091c9d0b6616c853505b200bc1808439031a132c2af826509690c061c084cb0596157c132801d1bc20c0475f43819f16397c00e80250e464a6c826437d9f0e0994769435f88ea084216cc2d9005e0d464d88339961a11d42e542d985b200ba19bc60120f10b6616c855b06420cd482c8f7704ca06347624335961a11d42d64321a53642c487b916b10960744209872285b30b64271826b1c9a4154184c025070d0b662ad803705b2055c24b844f032200946f382651c210b6628290ab253509ae2ad8b0d04d611d416c4301804a064216cc0251c95099613a852484c30c142b3423d8aba0dac8a44213809a3f12104c32b05760f3a0d2c351049a1a34177851a832711f401385bc82db098425f412f8ab20a9c1b58a6f08360fe41d587a90dd61ba4237877721ee066c0ce91cb034a13741ee40fb8aba09e203ac1190701013602684c900e90136026810901263f040268075032603ec77781018ab605b41fb40fb81de04747ce81311f85013602680fb09c63bb470c879b1f6d03ee080823d009a01d407d812f041238542c880ff21da0c847114209825e03fc3cd8062825f189c6f68ee91de609840978d791ded04be2468dec81f7040403a85170479013608080fb009a386427180750c461adc7cd80231e8a3edc03d80391f7204c40ab8e910e461e54088829d178e03961ae855b227d01360498075020203ec31186b700c601ec01c855b0b2208240268e011c3e388c098832102ae196408f86df185e375c09781a101ca29ca026c62300c6156c03d8039004601340988157092e1552104c571042501360118f4b002a10a428a804c81f7082411e8e1909c63e9c7cd802301f612a211ec209020201d4031823d1c2e086c2d28f98847b0824080807500c60d942ad85910426315c2c682651c45084e7a0835b023e122474642098202057403a410181263f0408080931c363bbc070879a8203024c7da8fc101c2386c7a38d1f1a3601d40c9807b0c4604047ce80230b7a2eb44da846f08f210a426e84df0b85040615b8fc10e06156c03d86230c2a0d7408081bb05e2461a0c9c0931f6a3f0403a835b1f523a4c1b28f470ab644043b9880b079901d603a80f782321faa040c55f06ce068488080a30eea1ddc3fd8863215e203a03ac07502120202066c1831d35020607b808109c6084a040c0f700ea46340318081019a064c10480ff0f36385469e87ff15b108263138ded04c2166a0c9c609007e064c104837705a9082607f879a832700fc304837703063bda066ce25019a1e6c77c408180ea018c8c680f70326360410482d9047a02043cd8eea847b08f410d42d986f201d4031918d070600fc144412786d215740108d6f0e461c7440887bd0eea049c8e542d58306388a130c02100463ba2104ce171c0209846f641939c4a033477c8fb30042161a07bc07501ee064c7db8e1909c608247d384e31c32090c0ef8f9a859b068452b420986d609947cd80df03063ef20c9c07500c6064c03d82090c422d24233828b0dfa02bc1d28634841301d407b8193231a0e0c03d8497048608247008ce719c63d0401189b523ae16f452f85270af211bc23c91928413091c24b83690c4230bc166820914ae06846eb802303b610a42f342cd9d1a44040ed87771f46218c31c420986d208242d49101040e1dcc3dc82f884f344048ad8b10832701d4021837901ee01d401c8383231a09e414484670816136c1b98e170436064c7cc428986d218240c180a717fa1b9c1628fb084f30da424b82791e86380413282c51e8109e61b4803904f2091c58d85190342440454187790362))))) (q (q (q (ReplayFast.packedGroup 6 0x43dc139845684d7018c01f8609058a344c7758d6f1c2d044e5bc82ab071d02f608980bd0891099e1b08331020d06fe3ba90cf037d02f608980bd07a904762ae8369075102f605e81130202099c30082d9204241842e4811d1ef9099e30082d90c422b74830852f20c502f608980bd04ce1804810905b06ce15641d5906083e30c1418041358e46482c3de81f0823b0aac1d040bd822602f408e860101a23df208ec0bd0226040416c853d023a04d401087250ffe09ac0d28f7b105a114a135c0210e4a1ffc2ac8dd108aa20b47bf41359ca2382472a855908fa2b645d487fb003e1dd486790f3022a04d20bec0790c4205f41458b4909362b0a05ec1130202099c00e805f06d209843de877721621c8c05e819c84cf044c08082d884c715242254113822614e408980710822098c1338017004209f2133c1130212283a131c10105b509563008f38837f43cc09a416190221ef43ba813586d215744ef813505f105760108160826b04d40ce4101820205740df8eef1f8a079e30f847d055615dc13890dd0d3e1e8c22c882f03ce45d20dfc15d07aa0d6c0ae81010c023b2c13a860120c20ef422c869e82c303ac0ec4101820205740b04101820206fc0ae8351042509360268399048506fe2648113073e06fa11dcd411ae9040611d810102ba3ea2080c51702023f0433088030425040628b8eef02023f12121c04d1e9908ee089839f0fd606fa0fbc11f0ad2136c1ae845a837f04e418286010a22416a0d2cd271e45067e01281d6829300bc264802f023205220b0c4491f69054600b8e12829f00bc08c87eb005d05260a4802e8087053c7e2402f805e0574021411d8036005c6ef402f808600bc08e82b70c4618541b782b9069e08a42fa86df24b619b40d2927e8243007400b8e0a8157006c26b402f805e010c01b811f06b60ef427784f5015611742008471038a0482032c61f0cb2047c36f84990f3d00be0178359082200bc415802f00ca12ac1ac40df82a20862032c02f06b20b2c0218037073e02ac24b836525361c8c0128de1079a382a017c06501be112401740df80ca00bc021861f006e0b2c56e80ab0ad20e54135835d20363b141648e4c805f00bc7da40658086019406f80a70a65037e7d4855b023e136c85c84c308b2202c6dd9180814f156c2fd929a80cb00bc02183210ab60ffc182839f0975010e05382b70086002c01b82290be61854583837507ca0f9c3ea83bf07760934398868900d201943f8816e814f05840538534815f01347e640a782c202bc02183390c1200dc1c183d91a8e029c03180de815f058402180af0475039e2af8b9d08b20e32057c00b01ce4054826903d06460e2c1b587fb0ffe1dd4393819b045a30740cf82711d7e119c05740e7822a039c7b2902f06aa407a073c00b006e0d9421c929b0eee42c40df8f7b00be203c07383a0837f4a6c858855f09e207441be819100ee009472d416182c2182417681bf008605840fb8d470226156430482e90c02218c80b904f20a20dac31c41f7808605846a381bf02c2182401b855907060ff47d38fb106ee3eba0dfc16105b60a220b4c04d1fb5058611d81bf089206fc11d825500860b642ac816902c204547bf41618476010c12a81bf05b215640b4811506d2156457582431f02218c62a877708d605820dfc23b04aa06fc3008aeb066a41420dfc23b04aa010c0df860106d2098c08a8aeb1f1a05347c741bf84760954021855b0c0244cc0b4c00b060a05a41ae830082d30c1400e82b704de099c2f9827102d21c4418d8221037e43640fb43518236472214cd0b121ee0fe4261425584760a64299829904aa08ec209844886030bdc1ed90f8853308ec0218299022a0e6c1a8429984aa08ec0218321022a106c14c801d09c601dc73f42998702166c3d4802509da0a741b08425066a01dc72642638ab2007418282f70f7a42c487b87230532115a12ac23b05b208ec12a823b0086098c19085c508ea1ffc586872720b236941b0801d053a0c041f880771d8d08ee021811504750e36005836b045a28740cd437f803600747434373803600747454243822a470c8778f7e83ab006c00e8e7c808700dc121804303aa0e0c1f081830c12029c19c80632092037e06f904a8673018c8264043808600dc025432389e2412217ed13716b10a261f78fb284c70c8482b42438512098c17e82430c12068c01b81130b8e0dfc13a84b285fb098c14482db8226163a131c18f00860a24165837906e60e342ae82632032404c7578475077200940688e3684c70e0c01b82630a66181c33a82fd05b63ada17ec3690aba02cc101801b07021ef443182f705f21aec35c82fd07660c8c3e587c70f0a479c052876d230d098e1b4855d0672408c1319024867310ec00d83391d7110ee1b483810f7a0bdc17d843b067240da21dc3690aba11d4278848b16b61fec3ba814a871b15741b5841308760e3475e8275183a2bc43d4845921ee18fc205438d88360e3221dc36b084a410c8208ebd0c721d1460e442588363b0c0a68ec488370dac00d8c1d07021ea2209d29b216243dc08143f989b6459c5ce4373831e0a2412a804305120b2c1b983f907164114763905704ea11d45db838e87f31804190906486e70dcc822905923ba415a1b9c36525361ddc8588373183a1e942ad83f886e73b6c2e28ece8513) (ReplayFast.packedGroup 6 0x38f475a802303c906067328ed920f2367c0864147808e080c08a8035036e0e0c27d824907f648ac21f8053028e100424281810456071428e8175138216fa05fc06b017d08ce0158492817f15b492480bf05ce21ca0aec01302b908260e18208845301c41e7421b805e16e210ac37f0a1107560ea84f88427024c109408383c6020a106c1e3048905b6114800c817f0c5c05f408f811e00320b4c02f1f3d053e0a7800c82930524006402f805e0032062c01b041902ae22184f280ff151c2224047808e01fc02380ab01263bba055c0ab008e0e7c06240ab808e02ac062c04d1de902ae0238ef90942462c22c800d008e3ba40b6855908aa1ffc2bd86250e49011e0558093008e0f3c7e04047801a011c06280eb809a3e82062c39f001a011c0628fa5012615647ce918b0942116470a845500421ffc392801301d63a32062c047001a3e942ac8f99231613ec7cd845906ce115432787fb219e056c6be919f0d7619f46d440478126011c1098093008e0e7c7e28fc9055a156423e8ad90fee422c41782511f85011e01380c5008e01347e981091f7609347108723044e1e543a085911fb10316023804d02d2031412685570a11031601381dc808f0424013918b08b2085410d82ad08fa16dc19f87f7224a422c06287330c22011c70f421b9c42004c2bd8e9883bb1c943ff8811020503ae01e81150e1d03063ba8aac80a7118c27b840a80a313f418d802900061cd438d874b01d60144207805500a608140bb84d30181014618d801300061cd4075810d057a08140dd91e100a102ae05580710b92084a0c1c5ab15dd05fe010859a80ff03dc778405980520162024c15508ee1ce2021c5511d3900360218093001a01fc29c400d801a01fc02480310086060c0bf801d000207442ca8a4904663c420c1c00d00fe010c0bf83c3064218040b08f0e82ff01fc2e8804880ff05fc03f8049003a17242d7417f80fe1044021817d88ee045a0b0c25d02c101fe021807f015713a40aa407f82fa01240068043003605fc03f847704ba119c412840b02a210c426d8b5b0c0207cc81a888920ed01fe055801b03ba01fa055c01b015605fe25a825d08ce054430081f503e640a4454906c815711dc00080ab08ce096c5768336815711dc000829106e60fa4055417d86b6012400e801b0c020e7c742407f8c0207d40f98eb511523b62024c04900fe14e20b0c46702a1012607b807f00920f0a093d0b121ee1c8c644916a809301fc021840d0642180478780490c422c34093415180f20a2c310873f0c65046e3f488110235051623a8490824f2b7479b405988ee0a82006c00d00b2138c2bd8394813700a423f82ab072e437202cc00d008601646f9802503ae3c7202cc00d0086049c2068b7900b2026c920904e824f00a423b81272482411c1c3904e824f391c1c38e4a813700a40eb8e4a801b026c00686250af6189a006c09b001a010c0e88017003a03fc702409b80fe00340218127028a0644012809b02324a6c8588dfb08ea13c422b849f019505160938145004a0c846fb41458322049e6f8802503ae3c4202cc0590052162208dcaef20fe22da080c3671b3103fe27d8154816f1c94169404b860a02da006c03b001a010c206804a80ff010c5cf82d2801b03fc006859500fe010c5cf87ff08ee203a006c07f001a010a070c777017b157c880400d817a003431b40bd805218da03fc07f017a00740a840cb805200946ff40bd80fe095403f8043005218040eb907680ff03fc03f80cb008601fc05e8ee5061237aa05ec07f017a032e30084c91e5902f603f8043222e181c05e80251bf647746fe40bd897a0c1438e90cf016f15c417b400d804a003203fc07f00862e7c3f480bd222e17d405b8119108613f426a912d0b621b6c06583e5028a062a05bcf871c1602dc7c240bd80862ec43de8b9f0fd21034182860105ee0d740248713086245442b440b788fe490203fc417008702f403f8213017a01fc7da81011f9202dc0188eef023647240bf82671f8e14bc02140cd89b626ba05bc0bd00fe3ed40808fc9016e3ea470d91291dde033400980e11d26049c7e084eb135d049e05e807f1f6a04047e48fa906ce3bbc2ae83ab008503363178042816f00ec03f80bd02023f242af8e1b22523bbc05b8fc104262924749849108fa010a05bc07f017a04047e48fb51dde386c89480b7023603340098e9323921c3a066cd6f0e461c748e48160816f386c7a380e1024d01fe03f80bd019a3e9c0388fb702023efc2ac8eed021200fc304838306f20dac6228d130ef21c9c0ce84ed087e02dc14e89e722c21d52066c0bd00e201fc7db81011f7e156477681091c3200fc30482df09c6004c0be8e9080ff042405e8101030601c48c683cf019a086c08d836900fe00fc3048d1304e61de443180f8843709f403880bd079e0b1410d826a84fb02f408080cd04fa3bd40be804c84fb02f408080cd00e20f3c0c1817d009a090c12681271c41060e0c18101017a01c41448fd0830702f408080cd02fa05a2066c2eb04fa02f4080806304e6218c3de8559007e18241b48d130d760be418d8b19053a0ae40668ef5030610ba066c0630ab200fc3048d6f002603341bb8e98857337b4710847d00e23874710855d06d220cc16a427d817a040477c8e9d1c4a3f6c00980710f363f42139c5592162)) (q (ReplayFast.packedGroup 6 0x4a20a2c07501a214ac8e28777216205140bb80f7010104a600c81b70ab204a426141459f060064767407582b2058c22380d11ce63b8403a814482c701440688163181600ac8e290b121ee071403a81bc838b0204097c4e913b101d68e287770a5601d4097416382b2014406891c5216243dc0b18145037b08ec8e9802d0e6e3dea0b1c2cf010105168e2852b059e04be02f84268103474c764407580ea4402028c051010238dc0a280711c8e04bc72582a71a8a1ea42b28568825f392c72780d100e2391c63d8e07025e38da0a2c051010238dc068862b1c8a00ac39183451c9502060288081028a13243358e3a828b0204264808100a2058c06881450032474c7054145828a474c21685e51cb505168e98e5100561c8c1a28e5a810303dc028808101a238ec6ed8e051c860de41c18a05073a15740d08388810301440408071028a377c6f48367237237920a2c0d1028a0064709818186ce12743bb90b102ef157c2518b9c828b01c40bb8e5700561c8c0a2417780e203441b3849d0eee1c8c01580bd1c110206028808102c7474c6f0408182c6034424e90b121ee350470580811cb5058e8e98e5e82b300ac6054145868a39a206dc01500263a0a02ac47500aa06f2054c36b0abe0afa02ac4590b9901460288055015201c480a8023028902a602a805100e2008c068862b0e460d140ac405580a2015406d802301a2015c39287ff102202a403885911a8240b206dc02301a2164406d8c0a80ab014402a816300e24054068862b00461c9440887ff020640720b1c02300a20154068862b0e460d14038802302b3071482441118baa06d202ac11101a2015c011805500e23aec0ee8eb280ab034401180570152175402a87230f2a01c4101815903ba3c5481c834b055a06020acd02b1e1a153423e810c80ab01c40da80552059044613e807100460344605801523a63a0a02dc59b2055015e00a80131cf9015681d85a91ed5014606880510c56016c02a9013077a406422c81bc80ab0564050811f09b61324011874d0e4a0d14408805518b6130c2a7815f20aa1bcc1de845d0f3d015601180030e6a1d343ca9047044e152c32084350a7e04440b181d900ae11ac27e80551e3105660118723068a4102074cebd0143096c761405b80b613a489d840908c6117422585d70a7615ac268405b81a20144315802300b640748099015091e406202dc0d100a218ac0118723068a415c82482512081015614e831b01410146028805b01a201547588e7d002a3ad492084751d6d016e01180d100aa016c00a8e8104b63a1a02dc0d103c61c8c1a283bd1d0e32ac657845d00ca0d7402d40db8c5202542cc40558046034410180db1022187c0ac860b0992047c26d83bd08ba1e7c03286f306ba057c2a784c3227e201a028c05104e63ac40688e7d002a008c00187230e6a1e5475a8227086a09ec92081630222015402b84fd08d60c6c14e8267014303a40bb80a084e7008c0688c0b002a3a047458367237218a202dc43d0f3a482c14f82a305fe0c0c8a3405181ee09f40289035204e152c23a903880a3004c01180d104fa1c8c3ca80030e6a016c113816302220c6c14e8273086a152c13d81d900ae13f4074817708d60a240508050851311d481542738046407c2d48f6280b7016c009802301a2078c30190211ece35b4139902884af095c3ce427d8026008c60540a18fbe0282139c7251022472c15084dd09be11cc236881e84d71c8c3de836705ee095e5f8920a82671d8c0994249804e008c6ff42338e2e15843ce41e986220a4c10041b78ab20d9c17b917d0f7a1ee485887a510be131422b8c8f0d72125414f919080eb153c03a4153851a07f206dc02301b5051e138825681a30e7c06841438cb213ec035814282032e74429856681a3172410180bf01a204040a381532316116412484310202074c0f48233036e180410b905a8467083420841e9a31611641248431209208340f4415381a2054a0aac02b04e5054e8c58459049210c40e981550466156413581b70c02054c792827388ea107420c4153a316116412484310b6e054c3fb908b0e66088c4f5426b8ab2074c08a803d08aa18043fb87fb037e422c724924b1e3508ce0aa81d3231611641248431046606dc10b8f2b078e395a119c6010456414a0aac1d30466092421884fb0c0209ac0aa8f3484d73c9c72a822302ba26bc76642338c02413c115c1db010506de0138232820301fc0808147231615ec22c84ab036e18048108eb5074e40c20dbc1090c0206da105c5050c9d04060a3810108220834300905b20d200ac2ff41e9a0ba054c7974101828e07a42bd918b08b2082c26286010ffe42c43938101209e1294760420ba3161164029820b036a180483b8ed906764192105c58f0106180476c906520f2006c05d41e9828e462c22c857b041613143ff87270c0207a4135420b8c023b642348f3883d31ffc39387f72116009c1528d4d03d2082a0dac22b007218141c981b5080109ae1358c1d1ced09ae79c83671e35099e75b82ad1cdd096e0158553068909562ac82990939051675781e51c6d01460158051009215647378f11028a37c2028c02b203a3c5475d80511c85094601581c5068a42c4122c5592109071672581e51d8501fe27d856d049249248c58317020a18b403f405180260e8c02880b8836f) (q (ReplayFast.packedGroup 6 0x12c300900f1ff6078c09386570ab211d422b80550ff5049e097821a8097012c0f181490a6d012e04181e302921804806860103c605247fd81e30292012c09385c923160e7c802845904164042093c04b03c605240e984750b9204ac01482908097078c0a4804b1eba1884182801d01ee40142828bb91e0a01ec09387bd05ee0d7413789ef04c24042025c1e3029203dc0f18475028a1ef45868c551eb2012c8044145a162171410d412b88ea2c34780410f9c06098471a40f3a0fa3c1a071c0d10241013e02780d101c6014408484e301e6008c50740f381e6038c04c860103ba414a079c0e3009e01c420840e581a2014410181b881c70144063c0d1015301347dd40a182ca09342cd408781a20132027c051009e011c043804f00a2160a04ac601008d021e2d383ac809f021c22480d1009e021c028802b0b36138c03b85d2809f021c04c804f001603dc81e904d005603447b8801d0e461c6c3d48773221a01ba043c04f01ee01447db808702623ee2043c05101a23d147df80871c3201dc04a404f809e112402880d101421804015844d209d0286271818d0ba5013e028824f009e3ed204bce1d002a3d2204ac0511e8a3ed474880a91f7d01be2af836b101e13b40ce846b053a06ec1d8404386e6010a034c15f0782300a02dd1e300d101561b4855d21e61872028c18900aa080c084805080ab034402a805b04da01ec0ac841f06260bec1438b430baa1b6404a8203011609fc12e8097021e151420080e3025a11640508203011609741438b43083e0c4c04b80e301a20fac02a806f0636031a071c36f00c9031e136807b0f5a1fac0638ee71f1201247cb40c7883e1bdc06486650a3e1a5a02dc05b012b01540688f6f005602543d687eb1ee206147ba409581a201547b780951ec102860808f8280ab080c02a8109011606240ca805480a30144045c287218608048ea82ef06260f9c170851b06ea1f0202ac18900a901d630f86df060e0a5c0958631047e1952034c7991b12025a02ac0c7097a0154034841f04da0bec03d807501160064050835d0ad206f41b4814481430bdc3de87770769022e20f82fb050e06a415791810bde27b203ac0d1036e3c5c0c9904080d30154063802b083e0bec03481a7003204b422c80c905f61b7c33484090862085c0808eda80d3430c110802b00d20064079829d01ca1f02034c1851d85015602d80c700aa175425e80d1202606dc75e859b0046391412e81b30ab6068403a811f00ca136c1ae910322020bec3ba82010f4e051a02ac0c70056014402d825d0142006402a8c5b20aa022c02d9019097a01a2050c05b01423aba063c0d1018e038c0e287ad04da430c3f5807b0442019c7918d6720b9071601587ad083e09b486187eb05f601ec11081c50032069a0e2ce7507ae3b4a071c0c701c6139c81e40e3838a006401587ad083e09b43f582fb00f63c64071907f0bd507162738ebe818f016c06380f72079031e01581c500321c9402a90490ffe1fa432d80c6838b3afc63087ea830b11d42e287f70ff64254879841920fe2a02036c18500d901ce013914c80db0904036807283830d5c0fd41bd883e0bec0d341b78c5600640848ebc835f0bec22c810083533b3c08084590259069e86182210465065608480508303015c7028015035104ce00a8c5a81b7036c0998e0a82ef0b44243416799da062a0b1cba3035e10220acc02b004e3b820a2c02b004e3caa09dc02b00463822099c0db00323782094c02b243d04963b9877510161fec6a040878046005467e808681d300546f140e382660e1204bc37b0f320c52034c05b00d203a406880191ede025612d8f7480d3016c0348ec71d7e3af40158c15010f073c3ff809680d3016c06880690056166c7b880a9209901a602d80d1208a3dbc81e85590baa0de41c1852b03663042033cec900323dea02dc0510212021c068806900b6020404a80671d6d025600c80671ed1021e068806900b60204043809500323acc1128eb6812b03447b282251ed1021e068806900b602040438e7d1d663aec2ac85d507060de418c81b31d6e2a0c23a812516b5021e068806900b6020400080191eca33c47b68f670ab201241c183790baa0da40d98f69150611d40d68087034e0dc409d871f0a0213fc18f843307b902067b180191d61016e07b806900b60202045c065023e0d743cf80e3057d016e015805500b50206034805101a203dc7b18eb10342407c2ad825d0baa06cc03a8065023e0d74244407587060de42958a8280d30144084807500d20144040825b01a2474c25b808a810301d40688095054e020204ac07500020d94129408b9da600647c340819d9a00647bf407580ea056406891d301023dea03ac06900ea1324015857104ad01d60348075010313240344075810201d404a8075054e111c3578365238a06846708b170e861ddc0cd81950f461e9c18f831d039a16740e0882f219e1e043c2924305ee21fc17d8303046208043e8864304e20b7404540e38de617da03ad1d320b901a603a80d1028a01a4071801904b63e52071d1d301ee3b52034c0d1000201441b3849d0392142c129877721620a74071818100d239aa071c00106ce094c14e81c9093a43dc8588777237200640948ed300d201f408c816680d3157c22b8b9d033a11ac22c81bb080e01a4071412983c6) (ReplayFast.packedGroup 6 0x40548ee901a80df01bc0348119005e0294044904d1b4a416430382a90306393a044c0a500de04641b5819b0266412c6318e4701120d820cdc0a500de046401782a904ee181c138814320a904ce052806f026639341b08d45053a0f7a099c119014a00bc08a80250b36062431540a5823200bc8e980a481cf0464066d1d3005d022614e8025068d01be08c8069005e03348e98505240a47746a28c3910961ea44058773221a415c2ad800b047e08b403780e7011239c2066c11900d20294826835f209102960348119005e045415891c506ca1ffc43282d30eee485c11c80a51f16397c0128015181502962af8b9d0d761ae40cd819d014a15fc1c8878280d301140668133023200bc034819f004a04547c380150e4647143d68d50833f046472d4069819a04640178133022a036c70581891bc21eb471d91c506ca1ddc034910081b7067c23a9241023200bc08a818901b5067e08c8c971cb200540cf41338266477412040698352153c0344241826603342e78119005e002c8e98185004a09b472041338b9e04cc113ce671f26060e0128362826710342828c3908b2101c2058541044e112a066c5cf023203340228e4d1c8e01b68ee8e4a808b046401782a90bea17cc13b82392412001c0dc83bd0432118c316857d0536011424c806c819b046412090490b9e04cc120811520aa10d4012804118b6060c066862a8267009408a905102663dca120c11508ea09141208475048a009421a84190fc644342e24245804a04648238c63086a00549144241804a3dcc160904e839300942cd8185002a3da2078c00b01e207220a4c6210f5a05220a7c189029d03c611c80f08087072c02140a18142084a11fc36b024a066a11ec10923a6385211dc07100c63fba119c18902a108c61618218844b00dc00641d38a0e074c112422788ba0ef2107c3e3078a083a112c0191bb1085e0808fec83f7180480741af835e302c7f141af835e40241b484150f3906be0d7827f050e0a020d7c1af03f61c8c0fe82010f7a471417082fb1fc61e742b3835d2012188c13441af835e07ee39191c5050e3f8a0d7c1fd1686092a0b7c04f1fd9056e7f48fdf007a3f9c08f8feb0ab213143fd815b06d22c4208fc659023e187c11283bc828713c4859822c821700e404a40cb828602e2064c47708fa3ff205cc04b01263e7202fc10501ee02e478b810501ee02e40648f2b00be093c065405f81ee041400680b91e4e3c2c67c876f242a18840de81c11ce63b84795805f06ba09e456e8f28820b003407ec4c7007e182407a807f0352175417284410ade10040e3851d065605ba065c0b9001a3c8c12a8f0a8173103408280c901723cbc7998df71e5a009421a847508321f8c88684f08173042c00681a9065a181c03f8189081a0f4432b810501fa001c10f83cb0d3a13f406580b9035a18a207ec105001a01fc085865703520cb407e88470c0e20f2065c025019607ec12a8df28217003467c840d020a03240d7876f242a0a1c0e08201036e0d7417d810b0f3a06ae0d580da835f00340c4800d020a103406481af021506de01280cb1bf637dc0a68dfc835f103403f81af004a032c0fd82551bed06be0d78f331e1a036c13541af83561c6c62d910d1e76091479f41ab8b4607ac314410b881a03240828f211be63c647388f1f004a004c2c54105801a00c411c82eb0552482413b90c30c0e0bec13880750372086414e80f7020a042c7908f1d1e323c2411e8f1e82174a847888f151e1a14a478941059e2e3c2c4548f2a81bf0c2c3cc81b703f9032630f8b9500ea003406482fb03fe08dc1178060819303247918f17001a037c17a87bd21ee06a408f885b00d1037e006831b01be08dc11781050352047c1de806500d230ec277845d0cce0efc0b740df80760c6c00690c303fa0864147810b058503262e780c880eb003432c86df00ea016c01882392412023c1f3810b010a037a064c1af001a187c0d486590dbe0f9c03480c90356153c1de8065042e3c320d7c61f001a06bc0d486590dbe0f9c03480c90356153c1de80651e26085e1388616835f141400681a9077a01a422c854f1869025678180951dfa03dc78082171e0e095477d841f035e04b210bc659042e164430f811f077a00f4112c40308ba101210bceff01da182c77e80f71e023c142ad85c50ff643cc26184db0cae047c02a8f06841701a402d41fb9e1600946f841f780a2026402341bda4de06f40e041d986ca494a0e0d26f0f820a0c1a6416b804a316a09ec16b02ea484c1a981c0800b002c002813d02d501961de845d00c9074e02080150a0d07361a4928282a733e42158152801f007400741c9847246540ff808f06920adc93f41c5850e28cc5af4149801a0c9c0a441bd86da1d820dcc84f06561e620dbc2350f3232f20d9c2a9005d02163e18084835333e43cc81fd04020c4c11a41a7805e3e620cad1db13bd064e028809282b305640afc15f00a202640c6c0d10425057e0af8051013201c409880d102db01347e9415f80a202642ef804682b3026402880871f5d05467fd86011f39051e0c48ea4828b014412f412780a23f0c04c906481170424045404b8096049c30381e302d9049e29b804b03b6049a097c28b08ce20940a884b907e5049e093812b8c020e7c264835b1eb63a9c18281f6824f049c300900a824f)))) (q (q (ReplayFast.packedGroup 6 0x6fa091c007031d027e003809e8243001c1654119800e17e208ac007029500b6003802c820f001c0834113800e150a087c007107903fe00387e681e7001c94740f1800e068a077c00717e5039e0038b9a81cb001c07740e1800e1ad206cc00702e1028e00381748143001c0ab4011800e004204ec0f7011f001c80481fb1f4a028c04e9001011e17042cd80d90bbe02847f5409d83f63e940518e35201202740128095001217042cd40b9805e02e2069c6210389032606480d281b701ec0e5407980f2072a06cc0a901e5025e0908096818b0d0402740bda11e013a058c3e5041d02a60fb8248814f47040598046814b031402740a38146042480040a3813a025400380ef1fd603dc80480a1a3a63fda004c007001102460488454813b00a405b80ff1ebe007400c8fa503123ab2047c08f03123e92047c0070346059471a80f30981022601785748103062430d406f844627d202ac1d1032101167e080511ff1002e7168be7002a06ba003c0070016046402a804500a20d62022c119001601540b480450232002c6548fef00de06bc00a8e2d003202c4752406f8232002c02280071ff22f9c0588045001604647f787ad1aa60d940038ff917ce32a4752806700de44042a7820a80df0114005811924623fba034c6df062a2992033c3652012038424e4055800e002c022811903c601547fc8ca91fde0c140338be70052025403480b91aa501a630c80771d49019e00580451952007408c80071ff2075c802405580aa001c00581150232132c04c860120b641b4015806880ab002c291400780160464003805100aa018c82340558016001c02886010451001e005804502323fbc6548109047638b400a81af0042025408880450016046411d8fef1952001c3d681891aa63a94021d1c506ca047c3bb80bd2011002e022800b00863fc42ba800b008a010c08a8f5502321eb40c48fdf1d42156c0d0823f1fee0494044404380ce0624021805480cf010c02a800b008a04642ad91d3024a019c6df8e9f0c7644042b88fea80cf010c3d680558016011408a80ea808701540058043008a045400381090106166c30281731a2611ac3df916b0ff643cc54084db08161644231810f036a008404a40558016010c0228115003a005c0848e028017014402181150212002c0548067141d002e02a824f00a201140218109048e0464003800b0ab60d941808081008e165c047813106f20e0c58d820701ca0814037408f822a05b2040c0670c020c146dc406986d2003a02ac0430212001c0ac80550106181468987bf00ce18046dc82611cc9019e00b81de80ab04240288115009a14b40504043808601540258055008601a4022925680ab01a40228043011e02040338fe723ba17147f487fb0cae43cc02a8a8105e23faa047c00b04da024c0334081808601a4022800b1f3609b47ef404380ce0144049808100ce00ac028811500160264047855b0b3607d40528042811f0204033802b022a002c2cd81cb0ba502060348067032600ac2cd801d0c022df2034c081014e019c03480450102045408c8f55011e3a841328ff70ad23fcc1ae85c521663072047c06700d2011404081151eaa00740228417012a166c01280771c5102060338093008a019c03491d30232156c08a8f5501023fdc7f985c50ff61dd4044c1890ad245e47504081808a01a42ad81151eaa08fc0d081891d4101a60288069012501be1b2825901b2028c3d38123222901a62f6804e80cf019c08a806f00a2084a033c067008a05bc1b281151eae156c8e98301060a3e72033c067022a01a4109806f8892045409c855b03e20da4300812680d301147ce804b1fc1019e022800b00a209b47f04045822a04640178069029203c4044814100de019c04791bb01023ac478581a1052a06c42ad82c701b62ffc23e8e39152201141c1408f80ce01bc138808901e201a40478f170ab6044c06d408f81ce019e037827100d2052407880890282046401781151aea17f480f8ec900ce3c8c14a828f05fa0d940d081b100420b1c0d28e5114fe4824047808480df01a40a480f10112050408c802f022a09dc02f806f0bfa407c0338e511a0e4712037c08900be0464017827700d205240788141022a01bc040817f1c7101be044805f023200bc0fe822104ee01a40788141022a474c0378e450c5610c4010809c828304640c4802e811304640178189023200bc003808903fa06e410c82bb0351022608c802f001608e404481a8826706243cc80ab08c605e2078c119005e131c08a80f50ade06242ea80ab0209036e0a48069023200bc82091d32045022615d81c305c501be722815d1d7901a6034811900de022406d8149205d036e08c802f022a05247b6818903523aec00c9039082e477478a864b20750226037811900d20e0c206855f011203c423a80db23ba06145ad802509b6102c20484b104c6112c2eb8b6502ee28c4618814102f5036e08c802f001609b408c80db1c7503c603780f102923542078c08900d2103408c80f10266089c02487e10a0a11ac61c8459080e102c2188541032a112c0db84b9056e1f7a099c119005e49bc08a836109022bac15a8237086e18a42cd8417004a37ea078c08900de04540e48e3e8113157c0378119005e0aa490480f10c0e0bec04490191aa202961b48300811313c43fd90cf0ace) (ReplayFast.packedGroup 6 0xeec3de8065216243dc081808e80b30c342ea8051017e00f4008810902ce056c19484590a1e14740618406807f019403f8e431c6e18ec702400580b200247d68051018a00ec00283e507ea08dc1928230800b00247d68051018a0214043903300b23c3c0028609240a003a002c0091f5a0144062832b00760044051810f016238f4002818b240a003c01f80bd1d69021e0048fad00a2031481883e300b23c3c303809f014613f42908e3d001e00840d6408580b200247d68051018a00ec008815300f901660048fad00a2031402c800f0c1203d42638237115a037c2b7813280b300247d68051018a048475a8059008a38f202cc0091f5a014406282a9206247743039032808b00940f2403581ee002404381a68013180407b81e3005e009c04c903501ee078c0178027001200d40688eb51ece047480b403581ee12aa004c0f70c02078c0178027013226bc23384db006a002400780f107a640a481a8199039d00260048601006a03dc0f1802f004e0264814903500b23c3a01ac0f703c600bc01380d10c0200747b3402781ee129c0138537001a0da401a80451d3e04747a984fb081611640808a7b217230e417d87fb0eea0452022c00d135e15ec26d8f53060a28aa01ac3692536015487b801f2396136c09887a7183a18044d78ea6804f02740958536801f03dc0078035005e0542007c00f006a0632007c0f7001e01140138275009e0264068808520be3dec18288a8810b009c30081270826013a013c0270a65003e013800f0a660222007c0f7010a0224068804f015a0d9c04884131e463dec03b8129001d02b60428089013203447c1801d075a00247954089806a0024023408581ee00d40178232808b00d42288e92806b03dc0228189006a3b248e98ebc806b00d4042816f008900d60428189004e00d4154804101fe181c036807c810b02e407b80511ff2011401a81a919f2482413b83e705f609c404288a900ca417a01ac0f70112004c05d903d0ab6166c6a2812500421ea478b803500fe15a48bc8f6e806b01140139045015a13b47b7829d06c200d205dc089002602e407b804506ca471412b92171a0e007c11b8f23002201fc0d481c3065600140c580f28173474c022408981ee011472291d31ca101160c480f7004e01fc7b18eb1203e404c092855b22020d74032850c804f022430080b9011200340688017003a011483081271e4a009c18740b9817200340688017008a022403d802d0c02049c729812f004616a476540b9889202260068051026e011a022c0f7001a080c410804480db032403680b901ee0222036c0bb017201b40658ff5001a3f7c8ee80b4819702e47f6806d80da029c722406d8176029c0368e4c819302ec827905123ba40fa05dc0f70172391c07b800d1fde412c80a903d209211d4108904d017611641de40bb81ee00bc11c904908ea07f41388211209a15c48b140b981ee013c05c901501ee02e403d802d1c8d02e606481f9019202e403d802d1c8902e602780b900ee04fc71c40b9809e02e402880bb0749032602782031c9a01dc016807b019200ac05c859a81933ffc0279024818b00347f240bd867a088458c829d021a2b1c0ae40a381ee06ca01fc1e9007e131c22f823505ae02c428e832b014502e602880d103a9026e04d8be3111102d60278ff2806b037c195803b006a070c05140a7800e03fa048c5a70179001e11c8006806b0de48ab8208800f00d40fe8b2d03fe06e410c808301aa001a045c08b01d23a12045c01900263832041c2b305760dea038c04f1f35012e03b8f3302c20314817401781ee005c7c280171ee600340288243002e012c038808b0ab2020c0488f81009200ac23a8ee70772036c7444091801a0144121804b0106005c038808b0ab205341db81ef1dc201ec0168621027610a2045c00d01323e42025c04b00e3005c7c6404b801a012c04580710056156423a8091086210640aa87e508b2108a048c55901221fec8798da70985024623a83ae8117005c0ed8f7c80e303dc00b8f8480970034028824301323e4400bc00d00a21804121400d801a1b6400b403398462f740ae4017801a005c67c804b006649bc143826d01a6430c21081c1037a09dc37182350f8a0efc09e404b8246005a019d215001b003400b802f00e2012c109400d802e003403d802f044a161200bc08b014e005c04e8285012200cc20680bf03a6039404a80c9022d029e07b8033081a02e200bc0cb014e007c0488033002e02d47148e3102621fec27840cb816a000400b80910066061471840b5812200cc07280490129005e0198025014e005c0098015016a011c0048e8c816b024401980bf030a3d72053c1dd012303dc0458091011a1dbc752408d803202fc7ac408b8066023403d80950052022a046c011003e04dc04a808b816e00ce04680cb007200cc04580a70a7a04b4065801f0b3602d2065c04b019504b600b801b1bb1032e0458141008d02d6045809181ee086a045c08b011b03dc0468459025a02e2046c0cb1eae08cc751862101ee3fe400c855b0342297c53d80910fea1fec13890d30eea0234880819706ba02d49038094819703dc7fc8fed2316116406590b9187229ec04e87fb042e0da43ba82fb0229050603d8010800f001c0e6405d800e017209ec007027904de00381368273001c2ef4131800e)) (q (ReplayFast.packedGroup 6 0x3832005c001000618640034009800a02640004007800a013c0014005800a009c000c0030012001c002805100020034067800b047a38a2005c0f7002200340008007019e18140058009000a014405f865703a60774908808e80230034003800500a20004010811101290036007800d0022000c0048007000a01448e98e288023003c0088009004a0612008c00f001a002c0048007000a014471880451d510036004817d000e00140288095001a000c0048007000a474c05a400d8012001c23a8001222213f402b400b8312001a004c007000a02fc07b8003000e014400281891d4a002400780011eb23fbc005836500ce197490883bd200a116423a916304e201a2004c0f7000e01440008005019e38b40c48ea5007a05cc2908011072611ac00481130376035c15e8094801301fc003c00701a2084c00380d1008e000401c8119072604240b9852101ae044a003c00501d6011c000800700a606d2003c3fb008d000600080f70006001c00280d1231605a422c807114f6156c1b287fb221a030407740018002003c003804700720284002804d1f423f6410a8fd3001204247104009800613940274007800600040078051000a02fc00380091fea3d54006809d03123a8405a836b01f500360018051000a02d408f81e702150026007800323a6001e00180f7000a014405f81091c5a3fbc7ac8015000e007c010801100864832003c00301ee00140288fef04d6095c047835d00c90006002809300a200040038009012a000c0288005240a228c8e28ff48013000c07b800700820144206800500da095430580ed011d001e00180f700a210340028fef017e3d640038095005a4834033860b01d9001e07b802900a2001405b808d028d000607b8005012601440038009000238b40098146800300040288005001a38cc0f58e30801b00040288005002600340c48eaa801b000c158811a801301440028080800f03dc0288005000e3fbc714816b1fe9001e00191d301ee01440028be7035d001607b802f000a07f41008313046a003413b8cf90032043c30380f7000e00bc00281fd04020c4c11a800d04ee33e400c8017007604f406c81c702c5001e07b80fd005d001607b8005001e005c58c802f000e33e414a8082800f0014082800e800b00140a780070166002403e80fe801303dc0038029006a00cc0a78271001a002400e8e5b0c52316a003c0f7006a00cc3038271005e33e400b800700be000c07b802f0092103403680311cb6050c9508e5f05f60182018c00301ee1034066806c800f00c4003805e801303dc0018029005e339486e88890f4620bc2f1860f011600c411c8008806b00cc3038025006a00dc07b871b0e4a44343f48be908ea412462d9054806f000c138802505fa00d607b8025008200cc303814f001a06aa019c0f7005e028c0068033016633e400b803b043a087c00c8106806703dc051800d005e33e400b805f006e004410e821f00320354079401d8c0e399a003c0f7005e08e45988006803315bc61d8408802f03dc017832b0351003607b807f005d002604d8002800b093c001c005001a014400180d1042600140068051000604e402340038012003c002822b0005002600b8005001a18340044017800a003404c801d0036034400b80791d15005e001800906d2157400d801d03ea159c3de87b90eee217c07c40038006005c002800d01a201e42e94017800600140068051008e01ec068802d09c5000e002800d00a2031c0048017000a0034019800f021201cc38e87750686000c39a872510221c8c3ca85bd14be01bc4258a810c02167c6c58f1b00323922019c0090ab6005c5fa85388033037423240178c0203dc0048005001a034403c807b0c4230bc04c83830ab600b40288203002e091c03782cd1d81002607b8009000a00340688019006603dc00680510bb2025c0728046806703dc002800d01a2014405780f7000a0034300815f20da001400680d100a2018c007802b0e461ef41308016803304bc0024009800a0514006400781060862002c0f7000a00247d580511fc6001c07e800e800f03dc00280091f56062407b8005000e38ec0128eb300261c5c84a9029086a0784815400781ee00140048fab00a23f8c81580ff05d6003c13b9209047200c403581a903120a3c7b28eb30032001c1958f0d180a08641f68187079213f407040058066003c01a8051000a00fc04a802908ee0a447a98189016e006474f404999f208ba01fc03f006a00cc007805f005202dc024920503120604154860700ea40ea002c005007f01fc01a4005806a0144019803f000a182c7f38033001e00d40288475030a444401284fd1c4e015e02d832f0386039a002c005007e00cc00780350c0e015c09080591d7240dc23a854b014e390202cc55b0066003c28291dd024a30d475b8459077a406431d903880af3da48ee8f6a807f00d402b80590242028c6ed8e050ab604948bc803e80b300d40288f531c4e01dc74f855b024a440407681d91fbd015e01a8033001e00941b180511ea6048402b859a806b03dc019800907ed00ce0048033006a3eba019c0fd007a02fc2ea8033036a033c528817300ba17c2019c1890baa01640ff820104e20b9c11080511d3e04240ad8e27049611640198357080e02ac04a405981ee01447ef82fb061a016418d833305ea) (q (ReplayFast.packedGroup 3 0x642004c0030002001400480f7001600342d3804b0002000c0488004801b000407b80770785002e005800700020154001400b801600040018007000a00ac0078557003e028420980a880170014000800b001a00ac011800f0c0204246f1400d800e000c000800d00220d9c45481f30269004600180050002002400580d106e6113476d400d8002001c0018009000a002c182800d00220d9c0688e8a8023001c001800103ea04d2006c007000a0004182802b0046003c08480d11ba9002e0038001000a002c182801101a20032008c003000e0004002801b026a0bcc0f689e8801b000c0008005014a1804015800f0212) (ReplayFast.packedGroup 1 0x1000e001400180f7001a002c00480e303210026004800d800a0004003800b005608340074009800a03dc00380010006002400580d10bb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35529 : (runProg 6 (evenMask 217) (s35529,get4 s35529 0) p35529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h37 h50 h66 h75 h77 h89 h98 h101 h116 h118 h119 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,Z7604,(R u1 Z3 1)⟩,⟨(R (R Z934 u66 66) u114 114),Z4913,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1658 96),Z5749,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6750,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z261,Z3886,Z261,Z261⟩,⟨(R u118 Z1125 118),Z5141,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2002,(R Z6005 u116 116),Z2002,Z2002⟩,⟨Z3031,Z6908,Z3031,Z3031⟩⟩,⟨⟨Z380,Z4266,Z380,Z380⟩,⟨Z1312,Z5334,Z1312,Z1312⟩,⟨Z2200,(R Z6210 u116 116),Z2200,Z2200⟩,⟨(R Z3262 u119 119),Z7100,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u75 Z594 75),Z4646,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1521 32),Z5563,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),Z6492,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3460,Z7263,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R Z7654 u116 116),(R u1 Z89 1)⟩,⟨Z989,Z4933,Z989,Z989⟩,⟨Z1797,Z5815,Z1797,Z1797⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6802 u119 119),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z287,Z4042,Z287,Z287⟩,⟨Z1152,Z5186,Z1152,Z1152⟩,⟨(R u48 Z2045 48),(R Z6058 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3075 u58 58),(R Z6960 u89 89),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z475,Z4366,Z475,Z475⟩,⟨Z1375,Z5371,Z1375,Z1375⟩,⟨(R u75 Z2235 75),Z6368,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3325,(R Z7127 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R u13 Z676 13),Z4737,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1559 96),Z5586,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2407 48),(R Z6585 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3517,(R Z7497 u119 119),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3829,(R (R Z7701 u89 89) u119 119),Z141⟩,⟨Z1029,Z5062,Z1029,Z1029⟩,⟨(R u98 Z1846 98),Z5849,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6827,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z321 u5 5),Z4106,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R Z1197 u119 119),Z5233,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6121,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3138,(R (R Z6986 u89 89) u116 116),Z3138,Z3138⟩⟩,⟨⟨Z501,Z4462,Z501,Z501⟩,⟨(R u32 Z1425 32),Z5408,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),Z6416,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3375,Z7202,Z3375,Z3375⟩⟩,⟨⟨(R Z749 u11 11),Z4770,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1602 96),Z5685,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2456 48),(R Z6665 u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3564,Z7532,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z176,Z3870,(R (R Z7783 u116 116) u119 119),Z176⟩,⟨Z1078,Z5107,Z1078,Z1078⟩,⟨(R u118 Z1966 118),Z5899,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2936 113),(R (R Z6870 u116 116) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z349,Z4194,Z349,Z349⟩,⟨(R u96 Z1232 96),Z5291,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2159 u58 58),Z6168,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z3191 122),Z7044,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R u75 Z550 75),Z4546,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u13 Z1476 13),Z5528,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2327,Z6458,Z2327,Z2327⟩,⟨Z3415,(R Z7227 u89 89),Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4821,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1642 32),Z5716,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2478 112),Z6724,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3644,Z7569,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,Z7617,(R u65 Z26 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4920,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5765,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2617 113),Z6755,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,Z3990,Z267,Z267⟩,⟨(R u118 Z1130 118),Z5146,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z2025 u101 101),(R Z6016 u119 119),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3035,Z6915,Z3035,Z3035⟩⟩,⟨⟨Z391,Z4282,Z391,Z391⟩,⟨(R Z1333 u58 58),Z5338,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2214 u11 11),Z6226,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7107 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 Z601 75),Z4678,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1531 32),Z5571,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R Z6508 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3488,Z7276,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R Z7667 u116 116),(R u1 Z101 1)⟩,⟨Z1001,Z4971,Z1001,Z1001⟩,⟨(R Z1813 u97 97),Z5825,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u118 Z2775 118),(R Z6807 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z294 u66 66),Z4058,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1163,Z5194,Z1163,Z1163⟩,⟨(R u112 Z2058 112),(R Z6080 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z3082 122),(R Z6967 u119 119),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z479,Z4390,Z479,Z479⟩,⟨(R u75 Z1396 75),Z5379,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2247 48),(R Z6380 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3331,Z7143,Z3331,Z3331⟩⟩,⟨⟨(R u13 Z681 13),Z4742,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R u32 Z1573 32),Z5649,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2411 48),Z6600,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3524,Z7503,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z3852,(R (R Z7714 u89 89) u119 119),Z158⟩,⟨(R Z1039 u116 116),Z5066,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u98 Z1859 98),Z5857,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2840,(R (R Z6833 u89 89) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z328,Z4126,Z328,Z328⟩,⟨Z1201,Z5251,Z1201,Z1201⟩,⟨Z2112,Z6133,Z2112,Z2112⟩,⟨Z3152,Z7002,Z3152,Z3152⟩⟩,⟨⟨(R Z509 u66 66),Z4482,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1440 96),Z5416,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),(R Z6426 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3384,Z7208,Z3384,Z3384⟩⟩,⟨⟨(R Z774 u77 77),Z4775,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1606 96),Z5695,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2460 48),(R Z6670 u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3575,Z7538,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z186,Z3874,(R (R Z7819 u116 116) u119 119),Z186⟩,⟨Z1090,Z5114,Z1090,Z1090⟩,⟨(R u118 Z1970 118),Z5958,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u122 Z2991 122),(R Z6880 u119 119),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z353,Z4214,Z353,Z353⟩,⟨(R u96 Z1241 96),Z5302,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u122 (R u98 Z2170 98) 122),Z6180,(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,⟨Z3225,Z7082,Z3225,Z3225⟩⟩,⟨⟨(R u75 Z558 75),Z4570,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u13 Z1485 13),Z5537,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R Z2344 u77 77),(R Z6469 u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3434,(R Z7234 u119 119),Z3434,Z3434⟩⟩,⟨⟨(R u50 Z896 50),Z4860,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1646 96),Z5728,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2482 112),Z6730,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3651,Z7576,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3706,(R Z7629 u119 119),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z967,Z4924,Z967,Z967⟩,⟨Z1774,Z5779,Z1774,Z1774⟩,⟨(R u50 Z2641 50),Z6762,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨(R Z272 u5 5),Z4006,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u118 Z1137 118),Z5167,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z2029 u101 101) u119 119),Z6029,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z3045,(R Z6948 u89 89),Z3045,Z3045⟩⟩,⟨⟨Z404,Z4298,Z404,Z404⟩,⟨Z1350,Z5359,Z1350,Z1350⟩,⟨Z2226,Z6353,Z2226,Z2226⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7114 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u13 Z628 13),Z4694,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1535 32),Z5576,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),(R (R Z6520 u89 89) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3501,(R Z7282 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,(R (R Z7674 u116 116) u119 119),(R u65 Z117 65)⟩,⟨Z1014,Z5031,Z1014,Z1014⟩,⟨Z1818,Z5829,Z1818,Z1818⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6814 u119 119),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R Z299 u66 66),Z4074,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1177,Z5211,Z1177,Z1177⟩,⟨(R u112 Z2067 112),(R Z6088 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,Z6973,Z3108,Z3108⟩⟩,⟨⟨(R Z483 u9 9),Z4410,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u75 Z1406 75),Z5391,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2254 48),Z6398,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3339,Z7156,Z3339,Z3339⟩⟩,⟨⟨(R Z718 u77 77),Z4746,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1578 32),Z5662,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2431 112),(R Z6638 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3531,Z7510,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z162,Z3860,(R (R Z7721 u89 89) u116 116),Z162⟩,⟨Z1044,Z5070,Z1044,Z1044⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5864,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨(R Z2866 u54 54),Z6849,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z335,Z4154,Z335,Z335⟩,⟨(R u32 Z1210 32),Z5263,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2130 u97 97),(R Z6145 u116 116),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3157,(R Z7016 u116 116),Z3157,Z3157⟩⟩,⟨⟨(R u75 Z541 75),Z4510,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1450 96),Z5484,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2301,(R Z6436 u119 119),Z2301,Z2301⟩,⟨Z3392,Z7214,Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4779,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1628 32),Z5701,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2469 48),Z6712,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3614,Z7551,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3878,(R Z7829 u119 119),(R Z190 u66 66)⟩,⟨Z1095,Z5128,Z1095,Z1095⟩,⟨Z1984,Z5977,Z1984,Z1984⟩,⟨(R u122 (R Z2997 u114 114) 122),(R Z6890 u89 89),(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z359,Z4234,Z359,Z359⟩,⟨(R u96 Z1247 96),Z5306,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2177 98),Z6187,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3236,Z7088,Z3236,Z3236⟩⟩,⟨⟨(R u75 Z562 75),Z4586,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R (R Z1513 u77 77) u89 89),Z5543,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R u48 Z2349 48),(R Z6477 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3443,(R Z7241 u89 89),Z3443,Z3443⟩⟩,⟨⟨(R u50 Z901 50),Z4900,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1650 96),Z5738,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2487 112),Z6736,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3658,(R (R Z7582 u89 89) u116 116),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3718,(R (R Z7639 u89 89) u119 119),(R u1 Z40 1)⟩,⟨Z983,Z4929,Z983,Z983⟩,⟨(R (R Z1788 u33 33) u51 51),Z5787,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2646,(R Z6795 u89 89),Z2646,Z2646⟩⟩,⟨⟨Z277,Z4022,Z277,Z277⟩,⟨(R u118 Z1141 118),Z5177,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2038 48),Z6048,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3049,(R Z6955 u119 119),Z3049,Z3049⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4314,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R Z1354 u89 89),Z5363,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u75 Z2231 75),(R Z6359 u89 89),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3320,(R Z7121 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R u13 (R Z641 u9 9) 13),Z4730,(R u13 (R Z641 u9 9) 13),(R u13 (R Z641 u9 9) 13)⟩,⟨(R u96 Z1549 96),Z5580,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2403 48),Z6576,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3510,Z7489,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R Z7684 u119 119),(R u65 Z127 65)⟩,⟨Z1018,Z5057,Z1018,Z1018⟩,⟨(R Z1840 u34 34),Z5833,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2795,Z6820,Z2795,Z2795⟩⟩,⟨⟨Z309,Z4090,Z309,Z309⟩,⟨Z1188,Z5226,Z1188,Z1188⟩,⟨(R u112 Z2074 112),Z6113,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6980,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z491,Z4438,Z491,Z491⟩,⟨(R u32 Z1418 32),Z5396,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2269 112),Z6404,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3353,(R Z7162 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z723,Z4760,Z723,Z723⟩,⟨(R u32 Z1582 32),Z5679,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2435 112),Z6650,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3557,(R (R Z7516 u89 89) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z166,Z3864,(R Z7732 u89 89),Z166⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5087,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1924,Z5868,Z1924,Z1924⟩,⟨(R u122 (R u113 Z2924 113) 122),(R Z6863 u116 116),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z342,Z4178,Z342,Z342⟩,⟨(R u32 Z1218 32),Z5267,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2135 u97 97),(R Z6154 u119 119),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3181 u58 58),(R Z7026 u116 116),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u75 Z545 75),Z4530,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1457 96),Z5522,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u37 Z2312 37),(R Z6449 u89 89),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3397,Z7220,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4793,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1636 32),Z5707,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2474 112),Z6718,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3618,(R Z7562 u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3882,(R Z7842 u116 116),(R u65 Z226 65)⟩,⟨(R Z1117 u54 54),Z5137,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u37 Z1991 37),(R Z5986 u89 89),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z3006,Z6903,Z3006,Z3006⟩⟩,⟨⟨Z375,Z4250,Z375,Z375⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5328,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u122 Z2181 122),Z6200,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R Z3258 u119 119),Z7094,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z588 u11 11),Z4630,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R Z1517 u77 77) u89 89),Z5550,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨(R u48 Z2359 48),Z6488,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3449,(R Z7247 u89 89),Z3449,Z3449⟩⟩,⟨⟨Z920,Z4907,Z920,Z920⟩,⟨(R u96 Z1654 96),Z5744,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2515 113),(R Z6742 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3665,Z7598,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3677,(R Z7612 u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z936,Z4915,Z936,Z936⟩,⟨(R u98 Z1749 98),Z5750,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58),Z6751,(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58),(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58)⟩⟩,⟨⟨Z262,Z3974,Z262,Z262⟩,⟨Z1126,Z5143,Z1126,Z1126⟩,⟨Z2010,(R Z6006 u116 116),Z2010,Z2010⟩,⟨Z3032,Z6910,Z3032,Z3032⟩⟩,⟨⟨Z385,Z4270,Z385,Z385⟩,⟨Z1313,Z5335,Z1313,Z1313⟩,⟨Z2201,(R Z6212 u116 116),Z2201,Z2201⟩,⟨Z3264,(R Z7101 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u75 Z595 75),Z4654,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u32 Z1522 32),Z5564,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),(R Z6498 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3462,Z7264,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7656 u119 119),(R u1 Z91 1)⟩,⟨Z992,Z4934,Z992,Z992⟩,⟨Z1798,Z5816,Z1798,Z1798⟩,⟨(R u113 Z2725 113),Z6804,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z288,Z4046,Z288,Z288⟩,⟨Z1159,Z5189,Z1159,Z1159⟩,⟨(R u48 Z2047 48),Z6065,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3077,Z6962,Z3077,Z3077⟩⟩,⟨⟨Z476,Z4370,Z476,Z476⟩,⟨(R Z1385 u11 11),Z5372,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2236,Z6373,Z2236,Z2236⟩,⟨Z3326,Z7138,Z3326,Z3326⟩⟩,⟨⟨(R u13 Z677 13),Z4738,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1560 96),Z5597,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2408 48),(R Z6586 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3519,Z7499,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z146,Z3830,(R Z7703 u89 89),Z146⟩,⟨Z1036,Z5063,Z1036,Z1036⟩,⟨(R u98 Z1848 98),Z5852,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6828,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z322 u5 5),Z4114,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R Z1198 u119 119),Z5236,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6122,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3141,(R (R Z6988 u89 89) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z504,Z4466,Z504,Z504⟩,⟨(R u32 Z1426 32),Z5410,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),Z6422,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3378,Z7203,Z3378,Z3378⟩⟩,⟨⟨(R u75 Z767 75),Z4771,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1603 96),Z5686,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2457 48),(R Z6666 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3566,(R Z7533 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z177,Z3871,(R Z7785 u116 116),Z177⟩,⟨Z1082,Z5108,Z1082,Z1082⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z5930 u116 116),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u122 Z2984 122),(R Z6872 u116 116),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z350,Z4198,Z350,Z350⟩,⟨(R u96 Z1235 96),Z5293,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2162 u34 34) u58 58),Z6177,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u122 (R u118 Z3202 118) 122),(R Z7047 u116 116),(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩,⟨⟨(R u75 Z551 75),Z4550,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u13 Z1480 13),Z5529,(R u13 Z1480 13),(R u13 Z1480 13)⟩,⟨Z2333,Z6460,Z2333,Z2333⟩,⟨Z3417,Z7229,Z3417,Z3417⟩⟩,⟨⟨Z883,Z4848,Z883,Z883⟩,⟨(R u96 Z1643 96),Z5720,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2479 112),(R Z6725 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3645,Z7571,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3701,(R (R Z7619 u116 116) u119 119),(R u65 Z28 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z4921,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5767,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2626 u116 116) u119 119),Z6757,(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨(R Z268 u5 5),Z3994,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u118 Z1131 118),Z5147,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6022,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z3042,Z6916,Z3042,Z3042⟩⟩,⟨⟨Z392,Z4286,Z392,Z392⟩,⟨Z1347,Z5339,Z1347,Z1347⟩,⟨Z2217,Z6230,Z2217,Z2217⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7109,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z617,Z4682,Z617,Z617⟩,⟨(R u32 Z1532 32),Z5573,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),(R (R Z6511 u89 89) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3495,Z7277,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R Z7669 u119 119),(R u1 Z104 1)⟩,⟨Z1005,Z5001,Z1005,Z1005⟩,⟨(R Z1814 u97 97),Z5826,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u118 Z2776 118),Z6809,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z295 u66 66),Z4062,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1164,Z5201,Z1164,Z1164⟩,⟨(R u112 Z2061 112),(R Z6085 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z3094 122),Z6969,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R Z480 u9 9),Z4398,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u75 Z1403 75),Z5381,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2248 48),(R Z6388 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3333,Z7144,Z3333,Z3333⟩⟩,⟨⟨Z697,Z4743,Z697,Z697⟩,⟨(R u32 Z1575 32),Z5652,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),(R Z6629 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3525,Z7505,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,Z3854,(R Z7716 u89 89),Z159⟩,⟨(R Z1040 u116 116),Z5067,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1869 u116 116),Z5859,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2861 u54 54),(R (R Z6835 u89 89) u119 119),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z329,Z4134,Z329,Z329⟩,⟨(R u32 Z1203 32),Z5253,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2113,Z6134,Z2113,Z2113⟩,⟨Z3153,(R Z7003 u116 116),Z3153,Z3153⟩⟩,⟨⟨(R Z510 u66 66),Z4486,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1444 96),Z5417,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2287 112),(R Z6427 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3385,(R Z7209 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z777,Z4776,Z777,Z777⟩,⟨(R u96 Z1607 96),Z5698,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2461 48),(R Z6672 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3578,(R Z7546 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z187,Z3875,(R Z7821 u116 116),Z187⟩,⟨Z1091,Z5116,Z1091,Z1091⟩,⟨Z1977,Z5962,Z1977,Z1977⟩,⟨(R u122 (R Z2993 u114 114) 122),Z6884,(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z354,Z4218,Z354,Z354⟩,⟨(R u96 Z1242 96),Z5303,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u98 Z2171 98),Z6182,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3226,Z7083,Z3226,Z3226⟩⟩,⟨⟨(R u75 Z559 75),Z4574,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u13 Z1486 13),Z5538,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6470 u116 116),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3436,Z7236,Z3436,Z3436⟩⟩,⟨⟨Z897,Z4878,Z897,Z897⟩,⟨(R u96 Z1647 96),Z5730,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2483 112),Z6731,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3653,Z7577,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3708,(R Z7634 u89 89),(R u1 Z36 1)⟩,⟨Z968,Z4926,Z968,Z968⟩,⟨Z1783,Z5781,Z1783,Z1783⟩,⟨(R u50 Z2642 50),Z6763,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z273,Z4010,Z273,Z273⟩,⟨Z1138,Z5170,Z1138,Z1138⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨Z3046,Z6950,Z3046,Z3046⟩⟩,⟨⟨Z405,Z4302,Z405,Z405⟩,⟨(R u122 Z1351 122),Z5360,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u75 Z2228 75),Z6356,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7116,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u13 Z634 13),Z4698,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1546 96),Z5577,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2390 112),(R Z6528 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3503,(R Z7288 u119 119),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3822,(R Z7676 u116 116),(R u65 Z118 65)⟩,⟨Z1015,Z5035,Z1015,Z1015⟩,⟨Z1824,Z5830,Z1824,Z1824⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6816,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,⟨Z1180,Z5217,Z1180,Z1180⟩,⟨(R u112 Z2070 112),Z6098,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3109,Z6975,Z3109,Z3109⟩⟩,⟨⟨(R Z484 u9 9),Z4418,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1408 u89 89),Z5393,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2255 48),Z6400,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3341,Z7157,Z3341,Z3341⟩⟩,⟨⟨(R Z719 u77 77),Z4751,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u32 Z1579 32),Z5668,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2432 112),(R Z6640 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3533,Z7511,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z163,Z3861,(R (R Z7722 u89 89) u116 116),Z163⟩,⟨(R (R Z1064 u17 17) u53 53),Z5071,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z5865,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨(R u118 Z2882 118),(R Z6850 u116 116),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z336,Z4158,Z336,Z336⟩,⟨(R u32 Z1212 32),Z5264,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2131 u97 97),(R Z6146 u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3158,(R Z7018 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u75 Z542 75),Z4514,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1451 96),Z5487,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u37 (R u13 Z2304 13) 37),Z6444,(R u37 (R u13 Z2304 13) 37),(R u37 (R u13 Z2304 13) 37)⟩,⟨Z3393,Z7215,Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4780,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1629 32),Z5702,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),Z6713,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3615,(R (R Z7553 u116 116) u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3879,Z7832,(R Z191 u66 66)⟩,⟨Z1100,Z5133,Z1100,Z1100⟩,⟨(R u37 Z1988 37),Z5978,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u122 (R Z2998 u114 114) 122),Z6892,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z360,Z4238,Z360,Z360⟩,⟨Z1255,Z5308,Z1255,Z1255⟩,⟨(R u122 Z2178 122),(R Z6190 u89 89),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3249,(R Z7089 u116 116),Z3249,Z3249⟩⟩,⟨⟨(R u75 Z563 75),Z4602,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R Z1514 u89 89),Z5545,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2350 48),(R Z6478 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3445,(R (R Z7242 u89 89) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u50 Z902 50),Z4903,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1651 96),Z5741,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2511 113),(R Z6737 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3660,(R (R Z7584 u89 89) u119 119),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7641 u89 89),(R u1 Z41 1)⟩,⟨Z985,Z4930,Z985,Z985⟩,⟨(R (R Z1789 u33 33) u51 51),Z5788,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2647,Z6797,Z2647,Z2647⟩⟩,⟨⟨Z281,Z4026,Z281,Z281⟩,⟨Z1142,Z5183,Z1142,Z1142⟩,⟨(R u48 Z2039 48),Z6050,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3050,Z6957,Z3050,Z3050⟩⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨Z1360,Z5368,Z1360,Z1360⟩,⟨Z2232,Z6365,Z2232,Z2232⟩,⟨Z3321,(R (R Z7122 u89 89) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4733,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1556 96),Z5581,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2404 48),(R Z6577 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3512,(R Z7490 u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3826,Z7687,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1021,Z5058,Z1021,Z1021⟩,⟨Z1843,Z5834,Z1843,Z1843⟩,⟨Z2796,Z6822,Z2796,Z2796⟩⟩,⟨⟨Z310,Z4094,Z310,Z310⟩,⟨Z1191,Z5227,Z1191,Z1191⟩,⟨(R u112 Z2076 112),Z6114,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6981,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z492,Z4442,Z492,Z492⟩,⟨(R u32 Z1419 32),Z5402,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2273 112),(R Z6406 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3355,(R Z7168 u119 119),Z3355,Z3355⟩⟩,⟨⟨Z724,Z4763,Z724,Z724⟩,⟨(R u96 Z1599 96),Z5680,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2436 112),Z6652,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3559,(R (R Z7518 u89 89) u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z167,Z3866,(R Z7776 u116 116),Z167⟩,⟨Z1070,Z5089,Z1070,Z1070⟩,⟨(R (R Z1950 u34 34) u54 54),Z5870,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u122 (R u113 Z2927 113) 122),(R Z6865 u119 119),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z346,Z4182,Z346,Z346⟩,⟨(R u32 Z1219 32),Z5269,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,(R Z6156 u119 119),Z2136,Z2136⟩,⟨(R Z3182 u54 54),(R Z7033 u119 119),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u75 Z546 75),Z4534,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1458 96),Z5524,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u37 (R u13 Z2313 13) 37),(R Z6450 u89 89),(R u37 (R u13 Z2313 13) 37),(R u37 (R u13 Z2313 13) 37)⟩,⟨Z3399,(R Z7221 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4816,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1637 32),Z5712,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2475 112),Z6719,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3619,(R Z7563 u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3883,(R Z7851 u119 119),(R u65 Z232 65)⟩,⟨(R Z1119 u54 54),Z5138,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u37 Z1992 37),(R Z5987 u89 89),(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z3009,Z6904,Z3009,Z3009⟩⟩,⟨⟨Z377,Z4254,Z377,Z377⟩,⟨Z1307,Z5330,Z1307,Z1307⟩,⟨(R u122 (R u98 Z2182 98) 122),Z6206,(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,⟨(R Z3259 u119 119),Z7095,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z590 u11 11),Z4634,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1518 u77 77) u89 89),Z5560,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u48 Z2360 48),Z6489,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3452,Z7258,Z3452,Z3452⟩⟩,⟨⟨(R Z931 u114 114),Z4910,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u96 Z1655 96),Z5745,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2517 113),(R Z6744 u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3666,(R Z7599 u116 116),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R Z7614 u119 119),(R u65 Z24 65)⟩,⟨Z941,Z4916,Z941,Z941⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5751,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2615 113),Z6752,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z263,Z3982,Z263,Z263⟩,⟨Z1127,Z5144,Z1127,Z1127⟩,⟨Z2021,(R Z6008 u116 116),Z2021,Z2021⟩,⟨Z3033,(R Z6911 u116 116),Z3033,Z3033⟩⟩,⟨⟨Z386,Z4274,Z386,Z386⟩,⟨Z1315,Z5336,Z1315,Z1315⟩,⟨Z2203,(R Z6218 u119 119),Z2203,Z2203⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7103 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u75 Z599 75),Z4662,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1523 32),Z5565,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),(R Z6500 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3465,(R Z7272 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z7658,(R u1 Z92 1)⟩,⟨Z993,Z4935,Z993,Z993⟩,⟨Z1799,Z5823,Z1799,Z1799⟩,⟨(R u118 Z2770 118),Z6805,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z289,Z4050,Z289,Z289⟩,⟨Z1160,Z5191,Z1160,Z1160⟩,⟨(R u48 Z2048 48),Z6066,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3078 u58 58),Z6964,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z477,Z4378,Z477,Z477⟩,⟨(R u75 Z1394 75),Z5374,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2242,Z6374,Z2242,Z2242⟩,⟨Z3327,(R Z7139 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u13 Z678 13),Z4739,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1561 96),Z5603,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2409 48),(R Z6588 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3521,Z7500,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z147,Z3831,(R Z7704 u89 89),Z147⟩,⟨(R Z1037 u116 116),Z5064,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1851,Z5855,Z1851,Z1851⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6830 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z323 u5 5),Z4118,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R Z1199 u119 119),Z5242,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6126 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3145,(R Z6990 u89 89),Z3145,Z3145⟩⟩,⟨⟨(R Z506 u66 66),Z4470,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1431 32),Z5411,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),Z6424,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3380,(R Z7204 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u75 Z768 75),Z4773,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1604 96),Z5692,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2458 48),(R Z6667 u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3572,(R Z7535 u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z184,Z3872,(R Z7786 u116 116),Z184⟩,⟨Z1084,Z5111,Z1084,Z1084⟩,⟨(R u98 Z1968 98),Z5954,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u122 Z2985 122),(R Z6873 u116 116),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z351,Z4202,Z351,Z351⟩,⟨(R u96 Z1236 96),Z5298,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2164 98),Z6178,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3211,(R Z7049 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u75 Z554 75),Z4558,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u13 Z1483 13),Z5530,(R u13 Z1483 13),(R u13 Z1483 13)⟩,⟨(R Z2342 u101 101),Z6465,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3418,Z7231,Z3418,Z3418⟩⟩,⟨⟨Z894,Z4851,Z894,Z894⟩,⟨(R u96 Z1644 96),Z5724,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2480 112),(R Z6727 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3647,(R Z7572 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3703,(R Z7621 u116 116),(R u65 Z29 65)⟩,⟨(R (R Z960 u17 17) u51 51),Z4922,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1765,Z5775,Z1765,Z1765⟩,⟨(R u50 Z2639 50),(R Z6758 u116 116),(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨(R Z269 u5 5),Z3998,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1133,Z5160,Z1133,Z1133⟩,⟨(R (R Z2027 u101 101) u119 119),Z6024,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3043,Z6946,Z3043,Z3043⟩⟩,⟨⟨Z401,Z4290,Z401,Z401⟩,⟨(R u122 Z1348 122),Z5353,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2223,Z6232,Z2223,Z2223⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7111,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u13 Z621 13),Z4686,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1533 32),Z5574,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2387 112),(R (R Z6512 u89 89) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3498,(R (R Z7279 u116 116) u119 119),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3778,Z7671,(R u65 Z115 65)⟩,⟨Z1008,Z5007,Z1008,Z1008⟩,⟨(R Z1815 u97 97),Z5827,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u118 Z2780 118),Z6811,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z296 u66 66),Z4066,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1167,Z5202,Z1167,Z1167⟩,⟨(R u112 Z2064 112),(R Z6086 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3103 u116 116),Z6970,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z481 u9 9),Z4402,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1404,Z5389,Z1404,Z1404⟩,⟨(R u48 Z2249 48),Z6396,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3335,(R Z7152 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z714,Z4744,Z714,Z714⟩,⟨(R u32 Z1576 32),Z5658,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2429 112),(R Z6630 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3528,(R Z7506 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3858,(R Z7717 u89 89),Z160⟩,⟨(R Z1041 u116 116),Z5068,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1873 37),Z5862,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2864 u54 54),(R Z6837 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z330,Z4138,Z330,Z330⟩,⟨(R u32 Z1206 32),Z5259,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2116,Z6136,Z2116,Z2116⟩,⟨Z3155,(R Z7005 u119 119),Z3155,Z3155⟩⟩,⟨⟨(R Z511 u66 66),Z4490,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1445 96),Z5459,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2292,(R Z6428 u116 116),Z2292,Z2292⟩,⟨Z3386,(R Z7211 u119 119),Z3386,Z3386⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4777,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z5699,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2464 48),(R Z6696 u119 119),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3579,(R Z7548 u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3876,(R Z7822 u116 116),(R Z188 u66 66)⟩,⟨Z1093,Z5122,Z1093,Z1093⟩,⟨(R u37 Z1978 37),Z5973,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u122 (R Z2994 u114 114) 122),Z6887,(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z356,Z4222,Z356,Z356⟩,⟨(R u96 Z1244 96),Z5304,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u122 Z2172 122),Z6184,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3234,(R Z7084 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u75 Z560 75),Z4578,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨Z1501,Z5539,Z1501,Z1501⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6471 u116 116),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3437,Z7237,Z3437,Z3437⟩⟩,⟨⟨(R u50 Z898 50),Z4882,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1648 96),Z5731,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2484 112),Z6734,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3654,(R Z7579 u89 89),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3710,(R Z7636 u89 89),(R u1 Z37 1)⟩,⟨Z971,Z4927,Z971,Z971⟩,⟨(R (R Z1786 u33 33) u51 51),Z5782,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u50 Z2644 50),Z6793,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z275,Z4014,Z275,Z275⟩,⟨(R u118 Z1139 118),Z5171,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2032 48),Z6035,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3047,Z6952,Z3047,Z3047⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4306,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u122 Z1352 122),Z5361,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2229,(R Z6357 u89 89),Z2229,Z2229⟩,⟨Z3317,Z7117,Z3317,Z3317⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4710,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1547 96),Z5578,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2401,(R Z6532 u89 89),Z2401,Z2401⟩,⟨Z3505,(R Z7289 u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3823,(R Z7677 u116 116),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1016,Z5053,Z1016,Z1016⟩,⟨Z1828,Z5831,Z1828,Z1828⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6817,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z305,Z4082,Z305,Z305⟩,⟨Z1185,Z5222,Z1185,Z1185⟩,⟨(R u112 Z2071 112),Z6100,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3115,(R Z6976 u116 116),Z3115,Z3115⟩⟩,⟨⟨Z486,Z4422,Z486,Z486⟩,⟨Z1413,Z5394,Z1413,Z1413⟩,⟨(R u48 Z2259 48),Z6401,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3351,(R (R Z7159 u116 116) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R Z720 u77 77),Z4757,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1580 32),Z5669,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2433 112),Z6646,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3553,(R Z7513 u89 89),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z164,Z3862,(R (R Z7728 u89 89) u119 119),Z164⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5072,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z5866,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z6852 u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z340,Z4166,Z340,Z340⟩,⟨(R u32 Z1215 32),Z5265,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2133 u97 97),(R Z6148 u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3179 u54 54) u58 58),Z7021,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R u75 Z543 75),Z4518,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1452 96),Z5505,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u13 Z2308 13),Z6445,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3394,(R Z7216 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4782,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1630 32),Z5704,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2472 112),Z6714,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3616,(R Z7555 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3880,(R (R Z7838 u116 116) u119 119),(R Z193 u66 66)⟩,⟨Z1101,Z5134,Z1101,Z1101⟩,⟨(R u37 Z1989 37),Z5981,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2999,Z6894,Z2999,Z2999⟩⟩,⟨⟨Z372,Z4242,Z372,Z372⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5309,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u122 (R u98 Z2179 98) 122),Z6197,(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,⟨Z3250,(R Z7091 u119 119),Z3250,Z3250⟩⟩,⟨⟨(R u75 Z564 75),Z4610,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5547,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2351 48),(R Z6480 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,(R (R Z7244 u89 89) u119 119),Z3446,Z3446⟩⟩,⟨⟨(R u50 Z903 50),Z4904,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1652 96),Z5742,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2512 113),Z6739,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3661,(R Z7586 u89 89),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7642 u89 89),(R u1 Z43 1)⟩,⟨Z986,Z4931,Z986,Z986⟩,⟨(R (R Z1791 u33 33) u51 51),Z5810,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2648,Z6799,Z2648,Z2648⟩⟩,⟨⟨Z282,Z4030,Z282,Z282⟩,⟨Z1148,Z5184,Z1148,Z1148⟩,⟨(R u48 Z2041 48),Z6053,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3051,Z6958,Z3051,Z3051⟩⟩,⟨⟨Z471,Z4338,Z471,Z471⟩,⟨Z1362,Z5369,Z1362,Z1362⟩,⟨(R u75 Z2233 75),Z6366,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3323,(R (R Z7124 u89 89) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4734,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1557 96),Z5583,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2405 48),(R Z6578 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3514,Z7492,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3827,(R Z7698 u89 89),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1023,Z5059,Z1023,Z1023⟩,⟨(R Z1844 u34 34),Z5836,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2797,(R Z6823 u116 116),Z2797,Z2797⟩⟩,⟨⟨Z318,Z4098,Z318,Z318⟩,⟨Z1195,Z5229,Z1195,Z1195⟩,⟨Z2083,Z6116,Z2083,Z2083⟩,⟨Z3134,(R Z6983 u89 89),Z3134,Z3134⟩⟩,⟨⟨Z497,Z4446,Z497,Z497⟩,⟨(R u32 Z1420 32),Z5404,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),(R Z6408 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3357,(R Z7169 u119 119),Z3357,Z3357⟩⟩,⟨⟨(R u13 Z739 13),Z4768,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1600 96),Z5681,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2437 112),(R (R Z6658 u116 116) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3560,(R Z7520 u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z172,Z3868,(R Z7778 u119 119),Z172⟩,⟨Z1071,Z5095,Z1071,Z1071⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5871,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u113 Z2930 113),Z6867,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z347,Z4186,Z347,Z347⟩,⟨(R u32 Z1221 32),Z5287,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2140,Z6162,Z2140,Z2140⟩,⟨(R (R Z3184 u54 54) u58 58),Z7036,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u75 Z547 75),Z4538,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1466,Z5525,Z1466,Z1466⟩,⟨(R u13 Z2314 13),(R Z6452 u89 89),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3412,(R Z7223 u119 119),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4818,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1638 32),Z5714,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2476 112),(R Z6720 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3620,Z7566,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),Z3884,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R Z1121 u54 54),Z5139,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u37 Z1993 37),Z5994,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z3018,Z6905,Z3018,Z3018⟩⟩,⟨⟨Z378,Z4258,Z378,Z378⟩,⟨Z1309,Z5332,Z1309,Z1309⟩,⟨Z2189,Z6208,Z2189,Z2189⟩,⟨Z3260,(R Z7096 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z591,Z4638,Z591,Z591⟩,⟨Z1519,Z5561,Z1519,Z1519⟩,⟨(R u48 Z2361 48),Z6490,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3454,(R Z7259 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4911,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1656 96),Z5746,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2519 113),Z6746,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3668,(R Z7601 u119 119),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3697,Z7616,(R u65 Z25 65)⟩,⟨Z944,Z4917,Z944,Z944⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5764,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2616 113),(R Z6753 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z265,Z3986,Z265,Z265⟩,⟨(R u118 Z1128 118),Z5145,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z6014 u119 119),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3034,(R Z6913 u119 119),Z3034,Z3034⟩⟩,⟨⟨Z389,Z4278,Z389,Z389⟩,⟨(R Z1330 u58 58),Z5337,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R Z2212 u11 11),(R Z6220 u119 119),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7106,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 Z600 75),Z4670,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1530 32),Z5570,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2376 112),(R Z6506 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3467,(R Z7274 u119 119),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,Z7659,(R u1 Z100 1)⟩,⟨Z999,Z4936,Z999,Z999⟩,⟨Z1808,Z5824,Z1808,Z1808⟩,⟨(R u118 Z2774 118),Z6806,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z293,Z4054,Z293,Z293⟩,⟨Z1161,Z5192,Z1161,Z1161⟩,⟨(R u48 Z2050 48),(R Z6077 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z3081 122),(R Z6965 u116 116),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z478,Z4386,Z478,Z478⟩,⟨Z1395,Z5378,Z1395,Z1395⟩,⟨(R u48 Z2243 48),(R Z6378 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3328,(R Z7141 u119 119),Z3328,Z3328⟩⟩,⟨⟨(R u13 Z680 13),Z4740,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1572,Z5631,Z1572,Z1572⟩,⟨(R u48 Z2410 48),Z6596,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3522,(R Z7501 u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z153,Z3832,(R (R Z7712 u89 89) u116 116),Z153⟩,⟨(R Z1038 u116 116),Z5065,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1857 98),Z5856,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6832 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z326 u5 5),Z4122,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1200 u119 119),Z5247,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2110,(R Z6128 u89 89),Z2110,Z2110⟩,⟨Z3147,(R Z6991 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R Z507 u66 66),Z4474,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1432 32),Z5414,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),(R Z6425 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3382,Z7206,Z3382,Z3382⟩⟩,⟨⟨(R u75 Z769 75),Z4774,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1605 96),Z5694,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2459 48),(R Z6668 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3574,Z7537,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z185,Z3873,(R Z7792 u119 119),Z185⟩,⟨Z1089,Z5113,Z1089,Z1089⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5956,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u122 Z2988 122),(R Z6879 u119 119),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z352,Z4210,Z352,Z352⟩,⟨(R u96 Z1238 96),Z5301,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z2167 98),Z6179,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3222,Z7051,Z3222,Z3222⟩⟩,⟨⟨(R u75 Z557 75),Z4566,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1484,Z5534,Z1484,Z1484⟩,⟨(R (R Z2343 u77 77) u101 101),Z6468,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3433,(R Z7232 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z895,Z4854,Z895,Z895⟩,⟨(R u96 Z1645 96),Z5727,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),Z6729,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3649,(R Z7574 u119 119),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3704,(R Z7622 u116 116),(R u65 Z31 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z4923,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1770,Z5778,Z1770,Z1770⟩,⟨(R u50 Z2640 50),(R Z6760 u119 119),(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨(R Z270 u5 5),Z4002,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u118 Z1134 118),Z5164,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2028 u119 119),Z6028,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3044,Z6947,Z3044,Z3044⟩⟩,⟨⟨Z403,Z4294,Z403,Z403⟩,⟨(R u122 Z1349 122),Z5357,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u75 Z2224 75),Z6349,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7112 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u13 Z622 13),Z4690,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1534 32),Z5575,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2388 112),(R (R Z6518 u89 89) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3500,(R Z7281 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3820,Z7672,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1010,Z5030,Z1010,Z1010⟩,⟨(R Z1817 u97 97),Z5828,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6812 u116 116),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z298 u66 66),Z4070,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1175,Z5206,Z1175,Z1175⟩,⟨(R u112 Z2065 112),(R Z6087 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,(R Z6971 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R Z482 u9 9),Z4406,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u75 Z1405 75),Z5390,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2253 48),Z6397,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3337,(R Z7154 u119 119),Z3337,Z3337⟩⟩,⟨⟨Z715,Z4745,Z715,Z715⟩,⟨(R u32 Z1577 32),Z5661,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2430 112),(R Z6632 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3530,(R Z7508 u119 119),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z161,Z3859,(R (R (R Z7719 u89 89) u116 116) u119 119),Z161⟩,⟨Z1042,Z5069,Z1042,Z1042⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5863,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2865,(R Z6838 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z334,Z4150,Z334,Z334⟩,⟨(R u32 Z1209 32),Z5261,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2121,Z6142,Z2121,Z2121⟩,⟨Z3156,Z7008,Z3156,Z3156⟩⟩,⟨⟨(R u75 Z539 75),Z4494,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1446 96),Z5483,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,(R Z6434 u119 119),Z2295,Z2295⟩,⟨Z3388,Z7213,Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4778,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1624,Z5700,Z1624,Z1624⟩,⟨(R u48 Z2467 48),(R Z6700 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3613,Z7550,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3877,(R Z7828 u119 119),(R Z189 u66 66)⟩,⟨Z1094,Z5127,Z1094,Z1094⟩,⟨(R u37 Z1980 37),Z5974,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨(R u122 (R Z2996 u114 114) 122),Z6889,(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z357,Z4230,Z357,Z357⟩,⟨(R u96 Z1245 96),Z5305,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u122 (R u98 Z2176 98) 122),Z6185,(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,⟨Z3235,Z7086,Z3235,Z3235⟩⟩,⟨⟨(R u75 Z561 75),Z4582,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨Z1507,Z5541,Z1507,Z1507⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6472 u116 116),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3441,(R Z7239 u89 89),Z3441,Z3441⟩⟩,⟨⟨(R u50 Z899 50),Z4897,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1649 96),Z5733,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),Z6735,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3656,(R Z7581 u89 89),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3716,(R (R Z7637 u89 89) u116 116),(R u1 Z38 1)⟩,⟨Z980,Z4928,Z980,Z980⟩,⟨(R Z1787 u33 33),Z5785,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2645,Z6794,Z2645,Z2645⟩⟩,⟨⟨Z276,Z4018,Z276,Z276⟩,⟨(R u118 Z1140 118),Z5173,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2035 48),Z6036,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3048,(R Z6953 u116 116),Z3048,Z3048⟩⟩,⟨⟨(R u65 Z441 65),Z4310,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u122 Z1353 122),Z5362,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u75 Z2230 75),(R Z6358 u89 89),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3319,(R Z7119 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4718,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1548 96),Z5579,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2402 48),Z6574,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3506,Z7292,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R Z7683 u119 119),(R u65 Z126 65)⟩,⟨Z1017,Z5056,Z1017,Z1017⟩,⟨(R Z1839 u34 34),Z5832,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6818 u89 89),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z308,Z4086,Z308,Z308⟩,⟨Z1186,Z5225,Z1186,Z1186⟩,⟨(R u112 Z2073 112),Z6102,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3121,(R Z6978 u119 119),Z3121,Z3121⟩⟩,⟨⟨Z488,Z4426,Z488,Z488⟩,⟨(R u32 Z1414 32),Z5395,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2261 48),Z6402,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3352,(R Z7161 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z721 u77 77),Z4758,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1581 32),Z5671,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2434 112),Z6648,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3555,(R Z7515 u89 89),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z165,Z3863,(R (R Z7729 u89 89) u119 119),Z165⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5083,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z5867,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨(R u122 (R u113 Z2921 113) 122),Z6855,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z341,Z4170,Z341,Z341⟩,⟨(R u32 Z1216 32),Z5266,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2134 u97 97),(R Z6153 u119 119),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R Z7023 u116 116) u119 119),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R u75 Z544 75),Z4522,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1456 96),Z5521,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u37 (R u13 Z2310 13) 37),Z6448,(R u37 (R u13 Z2310 13) 37),(R u37 (R u13 Z2310 13) 37)⟩,⟨Z3395,Z7218,Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4785,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1634 32),Z5706,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2473 112),Z6717,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3617,(R Z7556 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,(R (R Z7839 u116 116) u119 119),(R u65 Z221 65)⟩,⟨Z1116,Z5136,Z1116,Z1116⟩,⟨(R u37 Z1990 37),Z5982,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z3005,(R Z6895 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z374,Z4246,Z374,Z374⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5312,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u98 Z2180 98),Z6198,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3256,Z7093,Z3256,Z3256⟩⟩,⟨⟨Z565,Z4626,Z565,Z565⟩,⟨(R Z1516 u77 77),Z5548,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u48 Z2352 48),Z6485,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3447,(R Z7246 u89 89),Z3447,Z3447⟩⟩,⟨⟨(R Z904 u17 17),Z4906,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1653 96),Z5743,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2514 113),Z6741,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3663,(R Z7587 u89 89),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3758,Z7653,Z88⟩,⟨Z988,Z4932,Z988,Z988⟩,⟨Z1796,Z5813,Z1796,Z1796⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6800 u116 116),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z283,Z4034,Z283,Z283⟩,⟨Z1149,Z5185,Z1149,Z1149⟩,⟨(R u48 Z2044 48),Z6054,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3074 u58 58),Z6959,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z472,Z4350,Z472,Z472⟩,⟨Z1371,Z5370,Z1371,Z1371⟩,⟨(R u75 Z2234 75),Z6367,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3324,(R Z7126 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z671,Z4736,Z671,Z671⟩,⟨(R u96 Z1558 96),Z5585,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2406 48),(R Z6580 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3515,Z7494,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R (R Z7699 u89 89) u116 116),(R u65 Z130 65)⟩,⟨Z1027,Z5060,Z1027,Z1027⟩,⟨(R u98 Z1845 98),Z5837,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2807,(R Z6825 u119 119),Z2807,Z2807⟩⟩,⟨⟨Z320,Z4102,Z320,Z320⟩,⟨(R Z1196 u119 119),Z5230,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2084,Z6118,Z2084,Z2084⟩,⟨Z3135,(R Z6985 u89 89),Z3135,Z3135⟩⟩,⟨⟨Z498,Z4450,Z498,Z498⟩,⟨(R u32 Z1424 32),Z5407,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),Z6414,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3372,Z7172,Z3372,Z3372⟩⟩,⟨⟨(R u13 Z740 13),Z4769,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1601 96),Z5684,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2453,(R (R Z6660 u116 116) u119 119),Z2453,Z2453⟩,⟨Z3561,(R Z7521 u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z174,Z3869,Z7781,Z174⟩,⟨Z1076,Z5097,Z1076,Z1076⟩,⟨(R u98 Z1963 98),Z5872,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2933 113),Z6868,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z348,Z4190,Z348,Z348⟩,⟨(R u96 Z1229 96),Z5288,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2143,Z6164,Z2143,Z2143⟩,⟨(R u122 (R u118 Z3189 118) 122),Z7039,(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨(R u75 Z548 75),Z4542,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u13 Z1474 13),Z5526,(R u13 Z1474 13),(R u13 Z1474 13)⟩,⟨(R u37 (R u13 Z2315 13) 37),Z6457,(R u37 (R u13 Z2315 13) 37),(R u37 (R u13 Z2315 13) 37)⟩,⟨Z3413,Z7226,Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4820,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1639 32),Z5715,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2477 112),Z6722,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3642,(R Z7567 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1122,Z5140,Z1122,Z1122⟩,⟨Z1996,Z6002,Z1996,Z1996⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6906 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z379,Z4262,Z379,Z379⟩,⟨Z1310,Z5333,Z1310,Z1310⟩,⟨Z2191,(R Z6209 u116 116),Z2191,Z2191⟩,⟨(R Z3261 u119 119),Z7098,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u75 Z593 75),Z4642,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u32 Z1520 32),Z5562,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),Z6491,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3456,(R Z7261 u119 119),Z3456,Z3456⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4912,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1657 96),Z5748,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6747,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3670,Z7603,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35529 ok35529)
