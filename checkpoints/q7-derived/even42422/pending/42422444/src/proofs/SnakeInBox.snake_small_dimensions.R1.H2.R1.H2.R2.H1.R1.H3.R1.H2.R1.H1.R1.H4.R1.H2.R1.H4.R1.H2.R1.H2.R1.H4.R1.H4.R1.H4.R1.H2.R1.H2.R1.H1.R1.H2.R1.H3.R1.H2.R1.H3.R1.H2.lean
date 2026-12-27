import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s31332 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7379454321087469649950) (lf 1106053) (lf 1106053)) (node (lf 11611234445) (lf 1157533965281181708) (lf 11611234445) (lf 11611234445)) (node (lf 999913480378728646) (lf 747682210068611086) (lf 999913480378728646) (lf 999913480378728646)) (lf 8389566557)) (node (node (lf 95118293082253) (lf 9372080988917983051816) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802102669479) (lf 17248239720) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 134151559610406) (lf 14564368585) (lf 14564368585)) (lf 3326251)) (node (node (lf 972878685320454280) (lf 9371900852629469298742) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564849) (lf 17248698472) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 7453232293481722200100) (lf 1777873) (lf 1777873)) (lf 3342711)) (node (node (lf 161631833489447) (lf 9298276019115222040654) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455614661) (lf 7453124193896525578252) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528306159669) (lf 115462009323590) (lf 66528306159669) (lf 66528306159669)) (lf 9372062961325334003728))) (node (node (node (lf 11208351879) (lf 7896134291938117009438) (lf 11208351879) (lf 11208351879)) (node (lf 97318524510375) (lf 765700456868823054) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432137) (lf 7453232281387094294542) (lf 14027432137) (lf 14027432137)) (lf 2105597)) (node (node (lf 43433863667727) (lf 9150404811357684154414) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622825) (lf 1157560355171254308) (lf 16711622825) (lf 16711622825)) (node (lf 999920078253867162) (lf 14094483526) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162439)) (node (node (lf 10478164998020239958028) (lf 8855401027962940342330) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1663171) (lf 78074452492296) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 765703203097755686) (lf 1876133) (lf 1876133)) (lf 1144021519950659638)) (node (node (lf 57727112241189) (lf 9372063002007264231514) (lf 57727112241189) (lf 57727112241189)) (node (lf 181425459003467) (lf 891797398010511372) (lf 181425459003467) (lf 181425459003467)) (lf 1135041811574325428) (lf 7895918115857467949080))) (node (node (node (lf 110510650499205) (lf 7379517376979811090472) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703085) (lf 1319066) (lf 7583703085) (lf 7583703085)) (node (lf 121510330785989) (lf 9076689875064563744782) (lf 121510330785989) (lf 121510330785989)) (lf 3293453)) (node (node (lf 7600842271574581174406) (lf 9371864819434403758126) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8389107765) (lf 1157533967294447658) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 882795697253416996) (lf 16980353229) (lf 16980353229)) (lf 3473761)) (node (node (lf 1318945) (lf 8043744296414825070664) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 135249057988616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925291) (lf 7453367404769078444074) (lf 1925291) (lf 1925291)) (lf 6420169578360718196752)) (node (node (lf 828759099802157192) (lf 738678858701897736) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 42336231399437) (lf 765688909446594572) (lf 42336231399437) (lf 42336231399437)) (lf 1144050661371723958) (lf 7896107267041817853976))) (node (node (node (lf 13624270987) (lf 9371864816135868874792) (lf 13624270987) (lf 13624270987)) (node (lf 12483739828) (lf 2105554) (lf 12483739828) (lf 12483739828)) (node (lf 135804653068499) (lf 16510042230) (lf 135804653068499) (lf 135804653068499)) (lf 3178789)) (node (node (lf 7674638256168252850316) (lf 9372062977818008420398) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228243487) (lf 1157559257807093828) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 115461875515460) (lf 17114587295) (lf 17114587295)) (lf 3260783)) (node (node (lf 95119098552453) (lf 9371900864724097204300) (lf 95119098552453) (lf 95119098552453)) (node (lf 118210990497927) (lf 765686710423339016) (lf 118210990497927) (lf 118210990497927)) (node (lf 7583948847) (lf 1108000968463532074) (lf 7583948847) (lf 7583948847)) (lf 8043555114444149587984)) (node (node (lf 1053937981860438154) (lf 1098966828892192776) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832738445) (lf 115458117009420) (lf 14832738445) (lf 14832738445)) (lf 1153058410315055288) (lf 9371720694350722990108)))) (node (node (node (node (lf 1597579) (lf 8855220868584682405918) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 141301338177548) (lf 103915460010125) (lf 103915460010125)) (node (lf 999913480378695822) (lf 84671925649422) (lf 999913480378695822) (lf 999913480378695822)) (lf 1153060609204125884)) (node (node (lf 112711552835717) (lf 9371765739143089799212) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974287311014) (lf 1157516374705487908) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564270233) (lf 111062083518506) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 102814874558603) (lf 9372080996614564446262) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548465) (lf 135250735710312) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 7453250307880231714852) (lf 1712289) (lf 1712289)) (lf 3449251)) (node (node (lf 127005338443943) (lf 9372062998708729348180) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125705) (lf 10335911948) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727329169461) (lf 1108000970611015754) (lf 68727329169461) (lf 68727329169461)) (lf 6346382606463792283672))) (node (node (node (lf 1122313) (lf 9372026940224896368670) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 891801246435426318) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027399313) (lf 945849389765967886) (lf 14027399313) (lf 14027399313)) (lf 3252619)) (node (node (lf 96217938927759) (lf 8043618181331607306286) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228341803) (lf 1157532867514368038) (lf 4228341803) (lf 4228341803)) (node (lf 8389369941) (lf 14094516298) (lf 8389369941) (lf 8389369941)) (lf 3293511)) (node (node (lf 121508719730843) (lf 9150566947541339553850) (lf 121508719730843) (lf 121508719730843)) (node (lf 178125984563269) (lf 945833996200296456) (lf 178125984563269) (lf 178125984563269)) (node (lf 16577781959) (lf 882796793409601574) (lf 16577781959) (lf 16577781959)) (lf 5756068777307456864272)) (node (node (lf 97318121824421) (lf 9372081032898448162936) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813212455051) (lf 1107970180124688396) (lf 113813212455051) (lf 113813212455051)) (lf 69827109511223) (lf 6420223625954293252120))) (node (node (node (lf 6198790635083801870468) (lf 7379535391378320605224) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702701) (lf 11141390374) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206597) (lf 115458251227150) (lf 134705007206597) (lf 134705007206597)) (lf 3408145)) (node (node (lf 44531361898505) (lf 9150512897748741242926) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685107381) (lf 141301338423338) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 1107975678622351396) (lf 6376087631) (lf 6376087631)) (lf 3195235)) (node (node (lf 270353) (lf 9371909869724328706120) (lf 270353) (lf 270353)) (node (lf 8412670172895966150788) (lf 84671522996232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772262573) (lf 9076680883258471776298) (lf 15772262573) (lf 15772262573)) (lf 6346391609265000529936)) (node (node (lf 163830319906859) (lf 765700456466169864) (lf 163830319906859) (lf 163830319906859)) (node (lf 14027432139) (lf 7453367388276404027404) (lf 14027432139) (lf 14027432139)) (lf 2039929) (lf 9371873814539030609944))) (node (node (node (lf 7453250302387237781643) (lf 9371873823335123632168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 17248977012) (lf 1482805) (lf 1482805)) (node (lf 1108007568621101266) (lf 108862657576996) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3326245)) (node (node (lf 450585) (lf 9371873829932193398836) (lf 450585) (lf 450585)) (node (lf 17114325179) (lf 141301338652742) (lf 17114325179) (lf 17114325179)) (node (lf 761937) (lf 115462009733190) (lf 761937) (lf 761937)) (lf 3408241)) (node (node (lf 99517413499013) (lf 9372081008709192351820) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 945863683014688776) (lf 127008023044231) (lf 127008023044231)) (node (lf 201219084238894) (lf 9002902928456405270596) (lf 201219084238894) (lf 201219084238894)) (lf 9371729694952907980816)) (node (node (lf 26941055131685) (lf 10805673996) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435743043599) (lf 9076897039547911536652) (lf 43435743043599) (lf 43435743043599)) (lf 8523849787) (lf 9371765730346996776988)))) (node (node (node (node (lf 13221568645) (lf 8855274911780210950174) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 1157560353560641548) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965261) (lf 6272631653468280750094) (lf 7583965261) (lf 7583965261)) (lf 140754603131070)) (node (node (lf 7527046280383705464964) (lf 9371873825534146887724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639157) (lf 1157532867380150308) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 135251339690026) (lf 121510733439179) (lf 121510733439179)) (lf 3506497)) (node (node (lf 120409073868939) (lf 9371846811632964010042) (lf 120409073868939) (lf 120409073868939)) (node (lf 1515681) (lf 693631317555904520) (lf 1515681) (lf 1515681)) (node (lf 1925349) (lf 7305793448880598712356) (lf 1925349) (lf 1925349)) (lf 3244411)) (node (node (lf 127005875298439) (lf 9150666042126304673878) (lf 127005875298439) (lf 127005875298439)) (node (lf 936859236700815496) (lf 108861046964236) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905641074869) (lf 135254024044648) (lf 136905641074869) (lf 136905641074869)) (lf 6198817661073102192664))) (node (node (node (lf 40134926082057) (lf 7527055300772736909352) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697969082534) (lf 115459526606862) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 117661972979906) (lf 7453367389375915655182) (lf 117661972979906) (lf 117661972979906)) (lf 3449251)) (node (node (lf 113810124955787) (lf 9371783754641110941742) (lf 113810124955787) (lf 113810124955787)) (node (lf 103916399583387) (lf 141301338390566) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369885) (lf 1720424) (lf 8389369885) (lf 8389369885)) (lf 3195211)) (node (node (lf 4228112399) (lf 9298276008120105762874) (lf 4228112399) (lf 4228112399)) (node (lf 125907840344261) (lf 91268592222216) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642313) (lf 945866983562887206) (lf 66528037642313) (lf 66528037642313)) (lf 6420151563962208682000)) (node (node (lf 101716168335497) (lf 141303753916449) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058124478226456770) (lf 7453232280287582666764) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 13798732086666477846614) (lf 7895990173451506008088))) (node (node (node (lf 7379454317793767399558) (lf 9297996775047603634216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686313) (lf 13154656324) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716100) (lf 11141333030) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3408153)) (node (node (lf 82209907429036952849055752) (lf 9150548926545760272430) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 1157560355573907498) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 1107976778133979174) (lf 14967070927) (lf 14967070927)) (lf 3342691)) (node (node (lf 1319057) (lf 9371927884122838220872) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 6272640657369000624136) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1135039063198040268) (lf 9002902914162754109482) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 7526983229984559317008)) (node (node (lf 96218878664843) (lf 891801246032773128) (lf 96218878664843) (lf 96218878664843)) (node (lf 112713566560397) (lf 9076680866765797359628) (lf 112713566560397) (lf 112713566560397)) (lf 66528306077785) (lf 7379409283991684235292))) (node (node (node (lf 42334217707533) (lf 8855419032465845207080) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443220149) (lf 141298385502246) (lf 16443220149) (lf 16443220149)) (node (lf 8120901717) (lf 134151425392676) (lf 8120901717) (lf 8120901717)) (lf 3260711)) (node (node (lf 5838921753) (lf 9372080995515052818484) (lf 5838921753) (lf 5838921753)) (node (lf 12819226783) (lf 1157560357452955718) (lf 12819226783) (lf 12819226783)) (node (lf 1827033) (lf 14094123112) (lf 1827033) (lf 1827033)) (lf 3506545)) (node (node (lf 1026919682631073957) (lf 9298122896727891165262) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466154191170060422) (lf 945864782526332936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161131920359472) (lf 9076707919149887209540) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 9371846788543219826704)) (node (node (lf 11068316686594672459788) (lf 738678858970333196) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5302181903) (lf 93468018163726) (lf 5302181903) (lf 5302181903)) (lf 8523767899) (lf 9371846795140289593372)))) (node (node (node (node (lf 882795696314450053) (lf 8043681222930297585694) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3154468903) (lf 738678859104550926) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 738668411193950222) (lf 14027448525) (lf 14027448525)) (lf 1056893)) (node (node (lf 1171471) (lf 7600869301964008489006) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 141301338374180) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 13154189380) (lf 122610245066907) (lf 122610245066907)) (lf 3195205)) (node (node (lf 981886983818403978) (lf 8855364999165921312826) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2105505) (lf 945832896688652296) (lf 2105505) (lf 2105505)) (node (lf 1925315) (lf 909817291662245924) (lf 1925315) (lf 1925315)) (lf 3473789)) (node (node (lf 1035927981128999046) (lf 9150666044325327929434) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1663051) (lf 134149814779916) (lf 1663051) (lf 1663051)) (lf 1135043461982748884) (lf 7379409281792660979736))) (node (node (node (lf 92918464454791) (lf 8855220874082240544808) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780147877691534) (lf 1098966829294845966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1531287651155116117) (lf 9076680867865308987406) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 3178761)) (node (node (lf 6420178585566483398790) (lf 9371846805035894243374) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855787295844155546) (lf 1157560355305472038) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853149) (lf 16509747304) (lf 14832853149) (lf 14832853149)) (lf 3391821)) (node (node (lf 855771900802187406) (lf 8855365006862502707272) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125907571875973) (lf 111059801817096) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621361844068098088) (lf 115459861839910) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 7895891089861657165840)) (node (node (lf 828759099802173604) (lf 1157503178686709768) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8634058124478159274122) (lf 9076545758776975998988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136905775308983) (lf 7600878297068635340824))) (node (node (node (lf 11476770955) (lf 8855337967672552390696) (lf 11476770955) (lf 11476770955)) (node (lf 16174686377) (lf 17248632906) (lf 16174686377) (lf 16174686377)) (node (lf 7986667591) (lf 13557252170) (lf 7986667591) (lf 7986667591)) (lf 3440925)) (node (node (lf 97316511015049) (lf 9371927869829187059758) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980091053) (lf 1157536168062566468) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 93468823978026) (lf 17114587351) (lf 17114587351)) (lf 3342697)) (node (node (lf 160531650773029) (lf 9372062992111659581512) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393167559) (lf 9076545756577952743432) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135035764260307116) (lf 9002920928561263624234) (lf 1135035764260307116) (lf 1135035764260307116)) (lf 7379454313390888255504)) (node (node (lf 102816082649227) (lf 115459526557704) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027432133) (lf 9076689873965052117004) (lf 14027432133) (lf 14027432133)) (lf 113643749955257345633878072) (lf 7379454319987958022172))) (node (node (node (lf 112711552835723) (lf 9298239969427482083368) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 141300532985926) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 108862791794726) (lf 14564384981) (lf 14564384981)) (lf 3162411)) (node (node (lf 10330573028833030774792) (lf 9371846809433940754486) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 466993) (lf 1157559258209747018) (lf 466993) (lf 466993)) (node (lf 1810649) (lf 135250265948264) (lf 1810649) (lf 1810649)) (lf 3211639)) (node (node (lf 1368103) (lf 9371927887421373104206) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 115457848573960) (lf 40136939708425) (lf 40136939708425)) (node (lf 974963) (lf 9076897070334237114436) (lf 974963) (lf 974963)) (lf 8855364976076177129488)) (node (node (lf 103915460059301) (lf 765700456734605324) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439695047) (lf 14094024718) (lf 122609439695047) (lf 122609439695047)) (lf 1702429936701030490) (lf 9371927859933582409756))))) (node (node (node (node (node (lf 1138821) (lf 7527046288075924013086) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 909815644810723340) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 765696608578125838) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389566525)) (node (node (lf 112711552868493) (lf 7600842279266732589100) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292327) (lf 141303619993716) (lf 12819292327) (lf 12819292327)) (node (lf 16711885013) (lf 135251071254566) (lf 16711885013) (lf 16711885013)) (lf 3391789)) (node (node (lf 972878685320454280) (lf 9150666024534118629430) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564833) (lf 141303620452468) (lf 1564833) (lf 1564833)) (node (lf 2105561) (lf 945847192219074596) (lf 2105561) (lf 2105561)) (lf 3375481)) (node (node (lf 161631833538599) (lf 9372062995410194464846) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502125765) (lf 945833996468731916) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727597867093) (lf 1108000970342580294) (lf 68727597867093) (lf 68727597867093)) (lf 9372080975723843518480))) (node (node (node (lf 13355835527) (lf 8855364983772758523934) (lf 13355835527) (lf 13355835527)) (node (lf 97318524510351) (lf 1157518572252381198) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948557) (lf 7231889366900686536718) (lf 16174948557) (lf 16174948557)) (lf 2105593)) (node (node (lf 1216014783430770703) (lf 9371765740242601426990) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622809) (lf 765703206922960934) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253801626) (lf 13288407110) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211591)) (node (node (lf 10478164998020239958028) (lf 9298122885732774887482) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1728707) (lf 6051171642093026263048) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 9076563787469136674854) (lf 16443547845) (lf 16443547845)) (lf 1144026468625399884)) (node (node (lf 57727112241161) (lf 9298276037806919712880) (lf 57727112241161) (lf 57727112241161)) (node (lf 181425459019851) (lf 115459056828428) (lf 181425459019851) (lf 181425459019851)) (lf 2023543) (lf 8043492068447412797464))) (node (node (node (lf 110512261111941) (lf 8855256902879259574312) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288670225) (lf 2105498) (lf 3288670225) (lf 3288670225)) (node (lf 134705007206611) (lf 909805197034340366) (lf 134705007206611) (lf 134705007206611)) (lf 3211535)) (node (node (lf 7600842271574514024582) (lf 7896134300734210031662) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094009373) (lf 909820594022334506) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 891802896508174372) (lf 14832738461) (lf 14832738461)) (lf 3514795)) (node (node (lf 270367) (lf 8855401035659521736776) (lf 270367) (lf 270367)) (node (lf 7822338331541218279556) (lf 765696608175472648) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772246187) (lf 945863685296390186) (lf 15772246187) (lf 15772246187)) (lf 7600761199080276983824)) (node (node (lf 1400875) (lf 1157515273314795528) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458444) (lf 9002776796880513089548) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1144050661371592886) (lf 9298059816646293913624))) (node (node (node (lf 11476885643) (lf 8855364989270316662824) (lf 11476885643) (lf 11476885643)) (node (lf 1491124) (lf 1319016) (lf 1491124) (lf 1491124)) (node (lf 135804116164807) (lf 91270471270436) (lf 135804116164807) (lf 135804116164807)) (lf 3195173)) (node (node (lf 7674638256168252850312) (lf 9372080992216517935150) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325111) (lf 1157560357318737988) (lf 12819325111) (lf 12819325111)) (node (lf 778329) (lf 107762475139140) (lf 778329) (lf 778329)) (lf 3285391)) (node (node (lf 125905692598437) (lf 9371927886321861476428) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007083520135) (lf 9076563770976462258184) (lf 127007083520135) (lf 127007083520135)) (node (lf 8523472943) (lf 9076897056040585953322) (lf 8523472943) (lf 8523472943)) (lf 9371720687753653223440)) (node (node (lf 1053944578930204810) (lf 1157559253780561928) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8117504253868195217548) (lf 1098993767195508748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1153058410180837560) (lf 7379481341585722294300)))) (node (node (node (node (lf 106661890015364) (lf 9371729702649489375262) (lf 106661890015364) (lf 106661890015364)) (node (lf 12684992677) (lf 88520082128908) (lf 12684992677) (lf 12684992677)) (node (lf 999912930287337614) (lf 1098962981004148750) (lf 999912930287337614) (lf 999912930287337614)) (lf 1040503)) (node (node (lf 112711552966797) (lf 9371783753541599313964) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639541) (lf 765702107411333156) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 14094254122) (lf 16711884953) (lf 16711884953)) (lf 3408193)) (node (node (lf 120409073885339) (lf 8855337977568157040698) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548449) (lf 141303753916520) (lf 1548449) (lf 1548449)) (node (lf 9445732885817342951584) (lf 765702103586127908) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506553)) (node (node (lf 127005875314855) (lf 9372081013107238862932) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455598217) (lf 90169349013516) (lf 114912455598217) (lf 114912455598217)) (node (lf 13724918087124272185396) (lf 1098989367538286666) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 7379400274593406222360))) (node (node (node (lf 22541666230281) (lf 9372080983420424912926) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015105904783) (lf 1157533965415399438) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948497) (lf 765690008958222350) (lf 16174948497) (lf 16174948497)) (lf 3318163)) (node (node (lf 113810124972175) (lf 8855274920576303972398) (lf 113810124972175) (lf 113810124972175)) (node (lf 1414164371881812010) (lf 1157533967026012198) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 6241820701) (lf 13556842570) (lf 6241820701) (lf 6241820701)) (lf 3342663)) (node (node (lf 990895282853224602) (lf 9150666026733141884986) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 178126521434181) (lf 9076437670186895654920) (lf 178126521434181) (lf 178126521434181)) (node (lf 16577781927) (lf 9076680881059448520742) (lf 16577781927) (lf 16577781927)) (lf 5829855753602429288464)) (node (node (lf 101716168335525) (lf 1319041) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314784459) (lf 6272631652368769122316) (lf 129207314784459) (lf 129207314784459)) (lf 66528440148023) (lf 7379454317788934766616))) (node (node (node (lf 7379382255801213173892) (lf 8043618178033072422952) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702697) (lf 17248337958) (lf 11879702697) (lf 11879702697)) (node (lf 9003002018649834406084) (lf 1107963581578412046) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3440913)) (node (node (lf 44531361882121) (lf 9298086850338686091310) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107373) (lf 93469293740074) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 765703206453198886) (lf 6376087583) (lf 6376087583)) (lf 3228003)) (node (node (lf 1319071) (lf 8855419050058031251528) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 1098962980601495560) (lf 1630279) (lf 1630279)) (node (lf 16174915757) (lf 7453376411968333201450) (lf 16174915757) (lf 16174915757)) (lf 6420178585559972954128)) (node (node (lf 163831125213227) (lf 1157518571849728008) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912724082829) (lf 945863683283124236) (lf 114912724082829) (lf 114912724082829)) (lf 66528440393833) (lf 9372026936926361485336))) (node (node (node (lf 1155085) (lf 8855401018067335692328) (lf 1155085) (lf 1155085)) (node (lf 12416622757) (lf 16510099574) (lf 12416622757) (lf 12416622757)) (node (lf 1108004270019068102) (lf 111061680865316) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162407)) (node (node (lf 712729) (lf 8855419039062914973748) (lf 712729) (lf 712729)) (node (lf 12819292335) (lf 108862456528966) (lf 12819292335) (lf 12819292335)) (node (lf 729169) (lf 108861986766918) (lf 729169) (lf 729169)) (lf 3441009)) (node (node (lf 125906229502117) (lf 8043744299713359953998) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093634) (lf 882780300735184904) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1974385) (lf 9076689904751377694788) (lf 1974385) (lf 1974385)) (lf 8043600150440423374864)) (node (node (lf 24741897609229) (lf 17248124940) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 10335928334) (lf 6375989323) (lf 6375989323)) (lf 8389550171) (lf 9297996768450533867548)))) (node (node (node (node (lf 11074117765) (lf 7600959365160463040542) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 10805690382) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 7231862345302922264590) (lf 7583965257) (lf 7583965257)) (lf 1153061708849987774)) (node (node (lf 7527046286980976582794) (lf 9371927868729675431980) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639145) (lf 1157533966891794468) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439131) (lf 108864805060676) (lf 121510733439131) (lf 121510733439131)) (lf 3522881)) (node (node (lf 837756402579759242) (lf 9371864826031473524794) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2105529) (lf 6124949611188743929864) (lf 2105529) (lf 2105529)) (node (lf 1876163) (lf 7453367401470543560740) (lf 1876163) (lf 1876163)) (lf 3277179)) (node (node (lf 819750800968704134) (lf 9372026971011221946454) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 972888033719779464) (lf 111060070252556) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104664461525) (lf 1108019662845558900) (lf 139104664461525) (lf 139104664461525)) (lf 6346391613663047041048))) (node (node (node (lf 1188972293469110281) (lf 7600842277067709333544) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 792729753094504590) (lf 141301338193934) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 119860996235458) (lf 945863683417341966) (lf 119860996235458) (lf 119860996235458)) (lf 3482023)) (node (node (lf 113811198697611) (lf 7600959373956556062766) (lf 113811198697611) (lf 113811198697611)) (node (lf 12819325099) (lf 91270270484518) (lf 12819325099) (lf 12819325099)) (node (lf 14832853205) (lf 16376283252) (lf 14832853205) (lf 14832853205)) (lf 3244363)) (node (node (lf 10551960982613844549646) (lf 9372062984415078187066) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 112713432342661) (lf 93467615510536) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642281) (lf 909818391173873702) (lf 66528037642281) (lf 66528037642281)) (lf 6862873421732043227152)) (node (node (lf 97318121808009) (lf 725156514947497992) (lf 97318121808009) (lf 97318121808009)) (node (lf 8043708269824413548682) (lf 945847190608461836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13798732086666477846582) (lf 9371729699350954491928))) (node (node (node (lf 7379454317793767399556) (lf 7600959370658021179432) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686289) (lf 13288874054) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 11409768490) (lf 1761367) (lf 1761367)) (lf 3473689)) (node (node (lf 79724190736521) (lf 9371909855430677545006) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 891820489163980868) (lf 12685058205) (lf 12685058205)) (node (lf 17114587355) (lf 882798995788300330) (lf 17114587355) (lf 17114587355)) (lf 3178857)) (node (node (lf 1351717) (lf 9298239987019668127816) (lf 1351717) (lf 1351717)) (node (lf 179225630408775) (lf 7231871349203642138632) (lf 179225630408775) (lf 179225630408775)) (node (lf 1135039063198040236) (lf 9076689890457726533674) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 7895918111459421437968)) (node (node (lf 102815948431499) (lf 1157533965012746248) (lf 102815948431499) (lf 102815948431499)) (node (lf 14832738507) (lf 945864782794768396) (lf 14832738507) (lf 14832738507)) (lf 66528306077753) (lf 7526983236581629083676))) (node (node (node (lf 42334217805837) (lf 9150566937645734903848) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443154597) (lf 141298653937706) (lf 16443154597) (lf 16443154597)) (node (lf 5973385241) (lf 135250937036836) (lf 5973385241) (lf 5973385241)) (lf 3309863)) (node (node (lf 450591) (lf 7896107283534492270646) (lf 450591) (lf 450591)) (node (lf 17114325167) (lf 141301338685514) (lf 17114325167) (lf 17114325167)) (node (lf 1827025) (lf 134154512711796) (lf 1827025) (lf 1827025)) (lf 3539313)) (node (node (lf 1026915284316102788) (lf 9371909873022863589454) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486466157489704943750) (lf 909801898499457032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753663295664) (lf 115461875105860) (lf 140753663295664) (lf 140753663295664)) (lf 7600977371862391160848)) (node (node (lf 97318390292645) (lf 1157515273583230988) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 107761669537806) (lf 114912858300615) (lf 114912858300615)) (lf 8523767867) (lf 7600977378459460927516)))) (node (node (node (node (lf 9597689991) (lf 9150485867354883948574) (lf 9597689991) (lf 9597689991)) (node (lf 4228243499) (lf 1157515273717448718) (lf 4228243499) (lf 4228243499)) (node (lf 14027448521) (lf 9076536752677232869390) (lf 14027448521) (lf 14027448521)) (lf 1056889)) (node (node (lf 25840603766799) (lf 9371756733043346669614) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622745) (lf 90170758856740) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 134153572876356) (lf 122610245001371) (lf 122610245001371)) (lf 3227973)) (node (node (lf 981886983952621706) (lf 9298086856935755857978) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9445588753034933305504) (lf 630578721601978376) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 128658297356482) (lf 9076707901557701165092) (lf 128658297356482) (lf 128658297356482)) (lf 3506557)) (node (node (lf 1035927981531652230) (lf 9298239996915272777818) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033081294923) (lf 135249326424076) (lf 50033081294923) (lf 50033081294923)) (lf 1135043461982748852) (lf 7526983234382605828120))) (node (node (node (lf 110510650499207) (lf 9150368779262130241576) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719377) (lf 1157559254183215118) (lf 3288719377) (lf 3288719377)) (node (lf 12544308438262711230532) (lf 945864782928986126) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3211529)) (node (node (lf 7600770206283894702214) (lf 8855355985369596788782) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094124077) (lf 882798996258062378) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 135256305746036) (lf 14832804045) (lf 14832804045)) (lf 3424597)) (node (node (lf 999903581619609754) (lf 9150512912042392404040) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125908377247941) (lf 14093975560) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621357445551554600) (lf 1107976775717945382) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 8043465042451602014224)) (node (node (lf 792726454291169416) (lf 10805641224) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 7231889365801174908940) (lf 1679437) (lf 1679437)) (lf 140204310192311) (lf 9371765728147973521432))) (node (node (node (lf 13624254603) (lf 9150485872852442087464) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 1720353) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 1720474) (lf 119311441748167) (lf 119311441748167)) (lf 3473693)) (node (node (lf 114908697059465) (lf 9150666020136072118318) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091037) (lf 141301338636356) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 1098971777902477354) (lf 14967038111) (lf 14967038111)) (lf 3162479)) (node (node (lf 160532187643941) (lf 9372081006510169096264) (lf 160532187643941) (lf 160532187643941)) (node (lf 127007486189767) (lf 7231889363602151653384) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135039062795190444) (lf 9076707904856236048426) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 9371702673355143708688)) (node (node (lf 129205167055019) (lf 141301338144776) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724033677) (lf 945866981818056716) (lf 114912724033677) (lf 114912724033677)) (lf 136905641107641) (lf 9371702679952213475356))) (node (node (node (lf 86321394720901) (lf 9372026945722454507560) (lf 86321394720901) (lf 86321394720901)) (node (lf 7986405415) (lf 141300801421386) (lf 7986405415) (lf 7986405415)) (node (lf 14564384969) (lf 111061815083046) (lf 14564384969) (lf 14564384969)) (lf 3195179)) (node (node (lf 101165808427144) (lf 7896134305132256542774) (lf 101165808427144) (lf 101165808427144)) (node (lf 96718788214909369626001440) (lf 1107996569813041226) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810641) (lf 1108019659087462516) (lf 1810641) (lf 1810641)) (lf 3252619)) (node (node (lf 30239724216359) (lf 9150666037728258162766) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 1108000966181830664) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007157) (lf 945866985710370886) (lf 2007157) (lf 2007157)) (lf 9150512881256066826256)) (node (node (lf 95119232770189) (lf 882794047046451212) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813078204559) (lf 9530310670) (lf 113813078204559) (lf 113813078204559)) (lf 1702429936701030458) (lf 9372026939125384740892))))) (node (node (node (node (node (lf 1138823) (lf 7379481342685233922078) (lf 1138823) (lf 1138823)) (node (lf 11879686309) (lf 1157536164304470028) (lf 11879686309) (lf 11879686309)) (node (lf 936862535504150670) (lf 882790198889971726) (lf 936862535504150670) (lf 936862535504150670)) (lf 14020102025498824769596)) (node (node (lf 95118293049477) (lf 8855220876281263800364) (lf 95118293049477) (lf 95118293049477)) (node (lf 16577454263) (lf 141303754211446) (lf 16577454263) (lf 16577454263)) (node (lf 14564368537) (lf 107763548586026) (lf 14564368537) (lf 14564368537)) (lf 3457325)) (node (node (lf 102815008792731) (lf 9372026953419035902006) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105535) (lf 141303754670198) (lf 2105535) (lf 2105535)) (node (lf 1777825) (lf 9076545771971115532324) (lf 1777825) (lf 1777825)) (lf 3408249)) (node (node (lf 100617059377319) (lf 9372081009808703979598) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 639588119879991308) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727597867061) (lf 9076897071433748742214) (lf 68727597867061) (lf 68727597867061)) (lf 5829873772398985314328))) (node (node (node (lf 13356032135) (lf 9150512888952648220702) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 882794047180668942) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 7305676343195658960910) (lf 14027432081) (lf 14027432081)) (lf 2105585)) (node (node (lf 113809185431691) (lf 7379535394676855488558) (lf 113809185431691) (lf 113809185431691)) (node (lf 9150418326558640242840) (lf 1157518573862993958) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369947) (lf 134153707094086) (lf 8389369947) (lf 8389369947)) (lf 3227975)) (node (node (lf 103914386186381) (lf 9371909862027747311674) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 7231763262812585050120) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 7453367402570055188518) (lf 16443547813) (lf 16443547813)) (lf 1144046259834699888)) (node (node (lf 57727112224777) (lf 9372063014101892137072) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 84671791431692) (lf 120410416455883) (lf 120410416455883)) (lf 66528440377431) (lf 8855148807692109463576))) (node (node (node (lf 110512261177481) (lf 9150404808059149271080) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703081) (lf 11007172644) (lf 7583703081) (lf 7583703081)) (node (lf 134704470319301) (lf 9002920913168100835342) (lf 134704470319301) (lf 134704470319301)) (lf 3293455)) (node (node (lf 1187857) (lf 8043708253324154880046) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 1157536166317735978) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 115459728031780) (lf 16980353181) (lf 16980353181)) (lf 3539297)) (node (node (lf 270365) (lf 9150548940839411433544) (lf 270365) (lf 270365)) (node (lf 8412634141899923931268) (lf 882790198487318536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980467917) (lf 882798992432857130) (lf 16980467917) (lf 16980467917)) (lf 9371648630159615164432)) (node (node (lf 32438747504683) (lf 747686057956655112) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249052440094493409292) (lf 9076563773175485513740) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1117028512710705334) (lf 9371864807339775852568))) (node (node (node (lf 13624369291) (lf 9150512894450206359592) (lf 13624369291) (lf 13624369291)) (node (lf 1523892) (lf 2105448) (lf 1523892) (lf 1523892)) (node (lf 9076798002144061571270) (lf 93469494558756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227941)) (node (node (lf 7674638256168252833928) (lf 9371765743541136310324) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325103) (lf 909835987185123398) (lf 12819325103) (lf 12819325103)) (node (lf 778321) (lf 1098986071553638468) (lf 778321) (lf 778321)) (lf 3309935)) (node (node (lf 99517145063557) (lf 9372026965513663807564) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023109831) (lf 7305793433487435923464) (lf 127008023109831) (lf 127008023109831)) (node (lf 201219084517422) (lf 7453376426261984362564) (lf 201219084517422) (lf 201219084517422)) (lf 7379481334988652527632)) (node (node (lf 1053944579064422538) (lf 1157560353292206088) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695823) (lf 1108000966450266124) (lf 1695823) (lf 1695823)) (lf 8523849843) (lf 7600842270470639566876)))) (node (node (node (node (lf 9463472261) (lf 7379517371482252951582) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 141296640262156) (lf 11611185293) (lf 11611185293)) (node (lf 7583965263) (lf 1107970180258906126) (lf 7583965263) (lf 7583965263)) (lf 8523800671)) (node (node (lf 6346382602072256233604) (lf 7600977387255553949740) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8120639529) (lf 1157518573728776228) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 11409358890) (lf 1794139) (lf 1794139)) (lf 3440961)) (node (node (lf 102815008776331) (lf 9150485882748046737466) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105533) (lf 1157560360539963508) (lf 2105533) (lf 2105533)) (node (lf 2900082) (lf 9002776810074652622884) (lf 2900082) (lf 2900082)) (lf 3187075)) (node (node (lf 127004935774343) (lf 9298140915524447191126) (lf 127004935774343) (lf 127004935774343)) (node (lf 972891882211819716) (lf 91268860657676) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 139104933028053) (lf 1107996566927245386) (lf 139104933028053) (lf 139104933028053)) (lf 7526974227183351070744))) (node (node (node (lf 40133852274697) (lf 6862972514117985091624) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015105872015) (lf 909815644944941070) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 9076563774274997141518) (lf 120410953392339) (lf 120410953392339)) (lf 3350935)) (node (node (lf 113811198713999) (lf 9150422825756193669166) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107371) (lf 909818394999078950) (lf 12685107371) (lf 12685107371)) (node (lf 8389369933) (lf 134153975529546) (lf 8389369933) (lf 8389369933)) (lf 3490121)) (node (node (lf 8117414157133615939724) (lf 9298239979323086733370) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178126521466949) (lf 10335879176) (lf 178126521466949) (lf 178126521466949)) (node (lf 15503777959) (lf 7453376409769309945894) (lf 15503777959) (lf 15503777959)) (lf 6198790635077291409424)) (node (node (lf 92919941079177) (lf 17247830049) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410282221707) (lf 7231871351402665394188) (lf 120410282221707) (lf 120410282221707)) (lf 69826975260759) (lf 7527046284777389129752))) (node (node (node (lf 7379454313395251101828) (lf 8855274917277769089064) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702673) (lf 11409825834) (lf 11879702673) (lf 11879702673)) (node (lf 990910679573217476) (lf 9076897040647423164430) (lf 990910679573217476) (lf 990910679573217476)) (lf 3457297)) (node (node (lf 82209907429036952849072140) (lf 9371873826633658515502) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107357) (lf 141298653528106) (lf 12685107357) (lf 12685107357)) (node (lf 6375989279) (lf 882796796765044774) (lf 6375989279) (lf 6375989279)) (lf 3260771)) (node (node (lf 1319069) (lf 9150566955237920948296) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 7231862342004387381256) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369609389) (lf 945864784808034346) (lf 15369609389) (lf 15369609389)) (lf 6862900443329807499280)) (node (node (lf 163831125229611) (lf 882794046778015752) (lf 163831125229611) (lf 163831125229611)) (node (lf 121509793849541) (lf 882782499758440460) (lf 121509793849541) (lf 121509793849541)) (lf 66528440393817) (lf 9372080980121890029592))) (node (node (node (lf 24740957921293) (lf 9150548923247225389096) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443187381) (lf 17248993398) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568621101254) (lf 14094204964) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3211559)) (node (node (lf 3691241497) (lf 9371927873127721943092) (lf 3691241497) (lf 3691241497)) (node (lf 12819292319) (lf 141300532576326) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 1098987171065266246) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457393)) (node (node (lf 125905692565637) (lf 8855401038958056620110) (lf 125905692565637) (lf 125905692565637)) (node (lf 7896134315035445444742) (lf 9076680864566774104072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584161873) (lf 945866985576153156) (lf 7584161873) (lf 7584161873)) (lf 9371765723749927010320)) (node (node (lf 90671650296583557193433100) (lf 88521021947916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302214671) (lf 90169483231246) (lf 5302214671) (lf 5302214671)) (lf 8389550139) (lf 9371783744745506291740)))) (node (node (node (node (lf 13221601413) (lf 7822320294045380313118) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 17248141326) (lf 3288719403) (lf 3288719403)) (node (lf 5436416017) (lf 7453223274187839537166) (lf 5436416017) (lf 5436416017)) (lf 140754602934462)) (node (node (lf 7527046286980775231620) (lf 9372026947921477763116) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639129) (lf 909817295487451172) (lf 12416639129) (lf 12416639129)) (node (lf 121510733373595) (lf 111063828348996) (lf 121510733373595) (lf 121510733373595)) (lf 3547567)) (node (node (lf 981871590655615114) (lf 7896134307331279798330) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1450145) (lf 7231754255613330292744) (lf 1450145) (lf 1450145)) (node (lf 1925351) (lf 882795693897973796) (lf 1925351) (lf 1925351)) (lf 3391869)) (node (node (lf 1035927981531660455) (lf 9372062999808240975958) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 972891882211819656) (lf 14094008332) (lf 972891882211819656) (lf 972891882211819656)) (lf 139104664330421) (lf 6420178589958019465240))) (node (node (node (lf 1188989886728896521) (lf 7895990182247599030312) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 855780697969082510) (lf 88520216346638) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 119861130453186) (lf 882783599270068238) (lf 119861130453186) (lf 119861130453186)) (lf 3547567)) (node (node (lf 113810124955783) (lf 8855337970971087274030) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819325083) (lf 141298385092646) (lf 12819325083) (lf 12819325083)) (node (lf 14832853197) (lf 16510500982) (lf 14832853197) (lf 14832853197)) (lf 3293515)) (node (node (lf 105014032031887) (lf 8855355999663247949896) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 107761266884616) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129453998121) (lf 9002920926362240368678) (lf 62129453998121) (lf 62129453998121)) (lf 7379382255796850196496)) (node (node (lf 101716168319113) (lf 1157502079175065608) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634004080183119200394) (lf 747674510937079820) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13798705064518622036022) (lf 7379508360984463310872))) (node (node (node (lf 9597722763) (lf 7896107275837910876200) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 17248600134) (lf 16174686381) (lf 16174686381)) (node (lf 7986683991) (lf 13154598980) (lf 7986683991) (lf 7986683991)) (lf 3375389)) (node (node (lf 97316511015053) (lf 8855419035764380090414) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091061) (lf 1157533969039278148) (lf 16980091061) (lf 16980091061)) (node (lf 14967070879) (lf 891806195043057706) (lf 14967070879) (lf 14967070879)) (lf 3211625)) (node (node (lf 1315079681447624741) (lf 9372026963314640552008) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167279687) (lf 945847190340026376) (lf 179226167279687) (lf 179226167279687)) (node (lf 1080992568731861164) (lf 945866983831322666) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 8043492064049366286352)) (node (node (lf 129205167038635) (lf 909815644542287880) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849485) (lf 891789699013197836) (lf 121509793849485) (lf 121509793849485)) (lf 113643749955258445950812216) (lf 7600770212876601507868))) (node (node (node (lf 1207006484530069517) (lf 9298140890235679752232) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134702859460773) (lf 107762945310788) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901705) (lf 93469628776486) (lf 8120901705) (lf 8120901705)) (lf 3326247)) (node (node (lf 712735) (lf 8855337975369133785142) (lf 712735) (lf 712735)) (node (lf 17114325151) (lf 111061479784522) (lf 17114325151) (lf 17114325151)) (node (lf 2105567) (lf 135254024339574) (lf 2105567) (lf 2105567)) (lf 3178869)) (node (node (lf 1026919682362613892) (lf 8855419053356566134862) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 9002920909869565952008) (lf 1646665) (lf 1646665)) (node (lf 7986913395) (lf 1108000970208362564) (lf 7986913395) (lf 7986913395)) (lf 9371864802941729341456)) (node (node (lf 97318390292621) (lf 747686058225090572) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 108861181181966) (lf 114912858300559) (lf 114912858300559)) (lf 8523571259) (lf 9371864809538799108124)))) (node (node (node (node (lf 11208302727) (lf 9298059819944828796958) (lf 11208302727) (lf 11208302727)) (node (lf 3154468879) (lf 747686058359308302) (lf 3154468879) (lf 3154468879)) (node (lf 16174948559) (lf 7231871352502177021966) (lf 16174948559) (lf 16174948559)) (lf 1056881)) (node (node (lf 43432789811215) (lf 7600878309163263246382) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 141298250874916) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 135253084520516) (lf 120410684874907) (lf 120410684874907)) (lf 3293509)) (node (node (lf 1279072873855819788) (lf 9371873833230728282170) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1614019) (lf 9002641686692668473352) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 7231889380094826070054) (lf 2007269) (lf 2007269)) (lf 3383707)) (node (node (lf 1384489) (lf 9372026973210245202010) (lf 1384489) (lf 1384489)) (node (lf 1486237360290627659) (lf 738675010679635980) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1135043461982617780) (lf 7600770210677578252312))) (node (node (node (lf 110512261111943) (lf 9297942731852075089960) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583703087) (lf 1107974028549603342) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530437) (lf 891790798524825614) (lf 119311307530437) (lf 119311307530437)) (lf 3326217)) (node (node (lf 7600842263877932630150) (lf 9150503890549486485550) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389107771) (lf 1157532867782803498) (lf 8389107771) (lf 8389107771)) (node (lf 16980353237) (lf 747687708432056356) (lf 16980353237) (lf 16980353237)) (lf 3318163)) (node (node (lf 8191210140627843104910) (lf 9298086864632337252424) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 9127657480) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621361843598065704) (lf 9076897053841562697766) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 9371630615761105649680)) (node (node (lf 828755251310133384) (lf 88521021915144) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388921925) (lf 7305676342096147333132) (lf 44535388921925) (lf 44535388921925)) (lf 135805189939383) (lf 8855274908481676066840))) (node (node (node (lf 10403045515) (lf 9298059825442386935848) (lf 10403045515) (lf 10403045515)) (node (lf 8855234388183685070992) (lf 1720481) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415315) (lf 1261672) (lf 135804250415315) (lf 135804250415315)) (lf 3490077)) (node (node (lf 114910844559503) (lf 9298239972726016966702) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228341807) (lf 107762944901188) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 1107978977157234730) (lf 17114587343) (lf 17114587343)) (lf 3211631)) (node (node (lf 160532187676709) (lf 9298086866831360507980) (lf 160532187676709) (lf 160532187676709)) (node (lf 113812943986823) (lf 7453250292487068925960) (lf 113812943986823) (lf 113812943986823)) (node (lf 8523751503) (lf 115460130275370) (lf 8523751503) (lf 8523751503)) (lf 6420241635954756255760)) (node (node (lf 837765199746654346) (lf 88519813693448) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027432077) (lf 909804097522712588) (lf 14027432077) (lf 14027432077)) (lf 1153058410315284696) (lf 6862963500321660567580))) (node (node (node (lf 95117487743109) (lf 9298275998224501112872) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416639143) (lf 17248698522) (lf 12416639143) (lf 12416639143)) (node (lf 16711885015) (lf 14094221350) (lf 16711885015) (lf 16711885015)) (lf 3244331)) (node (node (lf 118757994471560) (lf 9150512902146787754038) (lf 118757994471560) (lf 118757994471560)) (node (lf 1564861) (lf 1157560357721391178) (lf 1564861) (lf 1564861)) (node (lf 2105565) (lf 6272640672762163413028) (lf 2105565) (lf 2105565)) (lf 3277175)) (node (node (lf 1324087980348211239) (lf 9298239990318203011150) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259970569) (lf 1107960283043528712) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727597867123) (lf 909835983359918150) (lf 68727597867123) (lf 68727597867123)) (lf 9371873810140984098832)) (node (node (lf 11611234469) (lf 1157532865769537548) (lf 11611234469) (lf 11611234469)) (node (lf 122609439694991) (lf 134149948997646) (lf 122609439694991) (lf 122609439694991)) (lf 1702429936029745210) (lf 9372062967922403770396))))) (node (node (node (node (node (lf 1597575) (lf 7600842271570151194654) (lf 1597575) (lf 1597575)) (node (lf 11879686285) (lf 115459526590476) (lf 11879686285) (lf 11879686285)) (node (lf 999913480378728590) (lf 891797398144729102) (lf 999913480378728590) (lf 999913480378728590)) (lf 16980549821)) (node (node (lf 112710479093893) (lf 9371729710346070769708) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577388711) (lf 747687708901818404) (lf 16577388711) (lf 16577388711)) (node (lf 16711885001) (lf 108863060230186) (lf 16711885001) (lf 16711885001)) (lf 3359035)) (node (node (lf 120407194837147) (lf 9372062982216054931510) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548473) (lf 141303619682408) (lf 1548473) (lf 1548473)) (node (lf 2105553) (lf 7231889378995314442276) (lf 2105553) (lf 2105553)) (lf 3424633)) (node (node (lf 96218610196615) (lf 9372026969911710318676) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614601) (lf 9076437672385918910476) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528305913909) (lf 115462277759050) (lf 66528305913909) (lf 66528305913909)) (lf 6198808653873847435288))) (node (node (node (lf 891803995215036551) (lf 9371873817837565493278) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 105015105904807) (lf 1157532865903755278) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948553) (lf 7453250295785603809294) (lf 16174948553) (lf 16174948553)) (lf 3219847)) (node (node (lf 113809185431687) (lf 7600896323561772761134) (lf 113809185431687) (lf 113809185431687)) (node (lf 1531963) (lf 882796797234806822) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 135253218738246) (lf 6241869853) (lf 6241869853)) (lf 3260743)) (node (node (lf 121506572230797) (lf 8855419042361449857082) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463857270853) (lf 7453124191697502322696) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15369543845) (lf 945863685027954726) (lf 15369543845) (lf 15369543845)) (lf 1144052856904466556)) (node (node (lf 89464347826477860678565896) (lf 9372081028500401651824) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129206509478091) (lf 1098962980869931020) (lf 129206509478091) (lf 129206509478091)) (lf 69827109511255) (lf 6346436649659320827928))) (node (node (node (lf 110512261243017) (lf 9371765736944066543656) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703057) (lf 17248321572) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771141) (lf 9076707889463073259534) (lf 134704738771141) (lf 134704738771141)) (lf 3326223)) (node (node (lf 9346855575561) (lf 8855364992568851546158) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107741) (lf 115460130742314) (lf 8389107741) (lf 8389107741)) (node (lf 6376087639) (lf 90170289094692) (lf 6376087639) (lf 6376087639)) (lf 3162467)) (node (node (lf 270361) (lf 9298122893429356281928) (lf 270361) (lf 270361)) (node (lf 8412670170696942895236) (lf 891797397742075912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980467885) (lf 9002893906963499352106) (lf 16980467885) (lf 16980467885)) (lf 6198817656675055681552)) (node (node (lf 1342104577880981547) (lf 1157516372826439688) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912724082885) (lf 7305793435686459179020) (lf 114912724082885) (lf 114912724082885)) (lf 1144050110474928310) (lf 7896134288639582126104))) (node (node (node (lf 13624500363) (lf 9298086847040151207976) (lf 13624500363) (lf 13624500363)) (node (lf 1523894) (lf 16375881844) (lf 1523894) (lf 1523894)) (node (lf 999917878962176198) (lf 107763145932836) (lf 999917878962176198) (lf 999917878962176198)) (lf 3309861)) (node (node (lf 253977) (lf 9371864822732938641460) (lf 253977) (lf 253977)) (node (lf 12819325087) (lf 1157536168196784198) (lf 12819325087) (lf 12819325087)) (node (lf 761945) (lf 1107993270808395844) (lf 761945) (lf 761945)) (lf 3342703)) (node (node (lf 125906229469349) (lf 9372062994310682837068) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393151111) (lf 7453367386077380771848) (lf 118211393151111) (lf 118211393151111)) (node (lf 201218144714798) (lf 945864786552864836) (lf 201218144714798) (lf 201218144714798)) (lf 8855220860888101011472)) (node (node (lf 1417261) (lf 725157614727577612) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1107962482066784268) (lf 5302214727) (lf 5302214727)) (lf 8523849819) (lf 7379517370382741323804)))) (node (node (node (node (lf 11074084997) (lf 7527091324072197799966) (lf 11074084997) (lf 11074084997)) (node (lf 12684992653) (lf 1157559254048997388) (lf 12684992653) (lf 12684992653)) (node (lf 5436465169) (lf 6125057700878335901710) (lf 5436465169) (lf 5436465169)) (lf 140754603131102)) (node (node (lf 7526974222789667537028) (lf 8855364991469339918380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639513) (lf 882795697723179044) (lf 8120639513) (lf 8120639513)) (node (lf 6376087627) (lf 134151828045866) (lf 6376087627) (lf 6376087627)) (lf 3473729)) (node (node (lf 120409073901723) (lf 9298059835337991585850) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515697) (lf 76974940848136) (lf 1515697) (lf 1515697)) (node (lf 1892581) (lf 9076563786369625047076) (lf 1892581) (lf 1892581)) (lf 3219847)) (node (node (lf 127005875364007) (lf 9371927891819419615318) (lf 127005875364007) (lf 127005875364007)) (node (lf 7969930299079227113608) (lf 107761535320076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905641205941) (lf 9076897073632771997770) (lf 136905641205941) (lf 136905641205941)) (lf 9371648634557661675544))) (node (node (node (lf 40134926016521) (lf 7379481348182792060968) (lf 40134926016521) (lf 40134926016521)) (node (lf 7010555477762724118670) (lf 1157536164438687758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 981902380739748034) (lf 7305793436785970806798) (lf 981902380739748034) (lf 981902380739748034)) (lf 3416479)) (node (node (lf 96217938911371) (lf 9297996778346138517550) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685107355) (lf 1157536166049300518) (lf 12685107355) (lf 12685107355)) (node (lf 6241755165) (lf 135253487173706) (lf 6241755165) (lf 6241755165)) (lf 3162443)) (node (node (lf 990895282853224588) (lf 9372026955618059157562) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111747322053) (lf 90169080578056) (lf 117111747322053) (lf 117111747322053)) (node (lf 135255433986214) (lf 945864784539598886) (lf 135255433986214) (lf 135255433986214)) (lf 6346364587667236257808)) (node (node (lf 97318121824393) (lf 141303619682337) (lf 97318121824393) (lf 97318121824393)) (node (lf 129206375243915) (lf 7305658327697637818380) (lf 129206375243915) (lf 129206375243915)) (lf 69826975031351) (lf 7600842268271616311320))) (node (node (node (lf 7379454317793297612932) (lf 9150422822457658785832) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174686383) (lf 17248370730) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854716114) (lf 11007115300) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3490065)) (node (node (lf 82209907429036952849072136) (lf 8855401021365870575662) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 1157559256062263338) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 891803996019802150) (lf 14967070935) (lf 14967070935)) (lf 3309923)) (node (node (lf 1319065) (lf 9298140907827865796680) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 7453223270889304653832) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980222125) (lf 891806191687614506) (lf 16980222125) (lf 16980222125)) (lf 7379409277394614468624)) (node (node (lf 102816082665643) (lf 1157532865501102088) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980293) (lf 9002893890470824935436) (lf 13758980293) (lf 13758980293)) (lf 66528440393785) (lf 6346391615862070296604))) (node (node (node (lf 42333143965709) (lf 9371909852132142661672) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685058213) (lf 141298251284516) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568553951430) (lf 11006705700) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227943)) (node (node (lf 5838725145) (lf 9372026952319524274228) (lf 5838725145) (lf 5838725145)) (node (lf 17114325175) (lf 1157559257941311558) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 1107994370320023622) (lf 1827037) (lf 1827037)) (lf 3482023)) (node (node (lf 810742502202318980) (lf 9150548944137946316878) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486430125394151096454) (lf 7453376393276635529224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584161841) (lf 9002920942854914785348) (lf 7584161841) (lf 7584161841)) (lf 7600959357463881646096)) (node (node (lf 11068316686594672508964) (lf 141297580081164) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6375989319) (lf 91268994875406) (lf 6375989319) (lf 6375989319)) (lf 8389353531) (lf 7600959364060951412764)))) (node (node (node (node (lf 13221798021) (lf 7896107270340352737310) (lf 13221798021) (lf 13221798021)) (node (lf 25841409253391) (lf 141297580097550) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965201) (lf 945846091231035406) (lf 7583965201) (lf 7583965201)) (lf 2105473)) (node (node (lf 7527046286980976582788) (lf 9372080991117006307372) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622839) (lf 1157536165915082788) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 14094467140) (lf 122610245066955) (lf 122610245066955)) (lf 3178821)) (node (node (lf 981886983952629915) (lf 8043708259921224646714) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105521) (lf 7305541231908302716936) (lf 2105521) (lf 2105521)) (node (lf 1892547) (lf 9076680879959936892964) (lf 1892547) (lf 1892547)) (lf 3416479)) (node (node (lf 1035923583082487942) (lf 9372081014206750490710) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 972891882211803272) (lf 9396092940) (lf 972891882211803272) (lf 972891882211803272)) (lf 134705544077493) (lf 6862900447727854010392))) (node (node (node (lf 1188989886728962057) (lf 8043564134837543878696) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 855780697969049742) (lf 141296774479886) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 9002893891570336563214) (lf 1744981) (lf 1744981)) (lf 3383707)) (node (node (lf 113811198828687) (lf 9150485876150976970798) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550758555) (lf 1157559255793827878) (lf 12550758555) (lf 12550758555)) (node (lf 16980353243) (lf 16375513192) (lf 16980353243) (lf 16980353243)) (lf 3342667)) (node (node (lf 122606218076303) (lf 9371864833728054919240) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111478853765) (lf 108860778528776) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500509225) (lf 9076707902657212792870) (lf 66527500509225) (lf 66527500509225)) (lf 7526956208386795044880)) (node (node (lf 6789194545579406164104) (lf 725157614459142152) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634058123378647646346) (lf 9002758782482003574796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 13798732086116386258998) (lf 7527091320773662916632))) (node (node (node (lf 10403029131) (lf 8043681228427855724584) (lf 10403029131) (lf 10403029131)) (node (lf 11879653521) (lf 13557309514) (lf 11879653521) (lf 11879653521)) (node (lf 7986733143) (lf 13288816710) (lf 7986733143) (lf 7986733143)) (lf 3391773)) (node (node (lf 114908697059469) (lf 9298140893534214635566) (lf 114908697059469) (lf 114908697059469)) (node (lf 12684992669) (lf 909834887673495620) (lf 12684992669) (lf 12684992669)) (node (lf 14967038159) (lf 115460130684970) (lf 14967038159) (lf 14967038159)) (lf 3309929)) (node (node (lf 1315079681447624741) (lf 9298276015816687157320) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167328839) (lf 747672311913824264) (lf 179226167328839) (lf 179226167328839)) (node (lf 1135039063197843628) (lf 909820590197129258) (lf 1135039063197843628) (lf 1135039063197843628)) (lf 8855148803294062952464)) (node (node (lf 129204227498123) (lf 1157536164036034568) (lf 129204227498123) (lf 129204227498123)) (node (lf 13758980237) (lf 9002902897670079692812) (lf 13758980237) (lf 13758980237)) (lf 113643749955258445145505848) (lf 9371657643955939688476))) (node (node (node (lf 95117487743115) (lf 9150666016837537234984) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098981675520925860) (lf 141300398768196) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901657) (lf 107763280150566) (lf 8120901657) (lf 8120901657)) (lf 3424553)) (node (node (lf 712759) (lf 9150485880549023481910) (lf 712759) (lf 712759)) (node (lf 516145) (lf 141300801011786) (lf 516145) (lf 516145)) (node (lf 1826977) (lf 134150754304104) (lf 1826977) (lf 1826977)) (lf 3342709)) (node (node (lf 1026919682631049348) (lf 9298140911126400680014) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259987013) (lf 9076707886164538376200) (lf 57729259987013) (lf 57729259987013)) (node (lf 958579) (lf 1107993268392362052) (lf 958579) (lf 958579)) (lf 7896134284241535614992)) (node (node (lf 11879686315) (lf 1157516373094875148) (lf 11879686315) (lf 11879686315)) (node (lf 114912858267791) (lf 111060204470286) (lf 114912858267791) (lf 114912858267791)) (lf 7718264891) (lf 9371873816738053865500)))) (node (node (node (node (lf 13355786375) (lf 9371846796239801221150) (lf 13355786375) (lf 13355786375)) (node (lf 3154436111) (lf 1157516373229092878) (lf 3154436111) (lf 3154436111)) (node (lf 14027448465) (lf 7305658328797149446158) (lf 14027448465) (lf 14027448465)) (lf 2105599)) (node (node (lf 43433863553039) (lf 7896026214343152943150) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416524441) (lf 1157559255659610148) (lf 12416524441) (lf 12416524441)) (node (lf 999920078253867210) (lf 111063962566726) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342661)) (node (node (lf 1279072875734892573) (lf 8043744288718243676218) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1630403) (lf 9076428662987640897544) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 7453250308979743342630) (lf 1876165) (lf 1876165)) (lf 927848737299611694)) (node (node (lf 22542605918217) (lf 9298276025712291807322) (lf 22542605918217) (lf 22542605918217)) (node (lf 181424653697099) (lf 882790198755753996) (lf 181424653697099) (lf 181424653697099)) (lf 1117027413064843444) (lf 7822131139562495524888))) (node (node (node (lf 92918464454789) (lf 9371729708147047514152) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288702993) (lf 1157560353694859278) (lf 3288702993) (lf 3288702993)) (node (lf 134704738771155) (lf 9002902898769591320590) (lf 134704738771155) (lf 134704738771155)) (lf 3178765)) (node (node (lf 7600842271574581174410) (lf 9298077843139431333934) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4094074909) (lf 891806195512819754) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 765702106941571108) (lf 14832803997) (lf 14832803997)) (lf 3408225)) (node (node (lf 999903581619609742) (lf 9371873840927309676616) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125907840311429) (lf 134149546344456) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925323) (lf 7305793452179133595690) (lf 1925323) (lf 1925323)) (lf 5829873768000938803216)) (node (node (lf 828759099802173576) (lf 141297580048392) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 51132458688581) (lf 945849389631750156) (lf 51132458688581) (lf 51132458688581)) (lf 1144050661371723990) (lf 7822320290746845429784))) (node (node (node (lf 11476787339) (lf 9371846801737359360040) (lf 11476787339) (lf 11476787339)) (node (lf 12550856885) (lf 1720449) (lf 12550856885) (lf 12550856885)) (node (lf 122609976631495) (lf 16375824500) (lf 122609976631495) (lf 122609976631495)) (lf 3359007)) (node (node (lf 97316510998665) (lf 9372026949020989390894) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341791) (lf 141300398358596) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 891820488694218820) (lf 14966972575) (lf 14966972575)) (lf 3244399)) (node (node (lf 99517413531813) (lf 9371873843126332932172) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 945849389363314696) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523751471) (lf 1098993769208774698) (lf 8523751471) (lf 8523751471)) (lf 7600833256674315042832)) (node (node (lf 1053944579064430763) (lf 141296371826696) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13758931085) (lf 9076707888363561631756) (lf 13758931085) (lf 13758931085)) (lf 9445854497302812229816) (lf 9297933718055750565916))) (node (node (node (lf 112709673787525) (lf 9372062974519473537064) (lf 112709673787525) (lf 112709673787525)) (node (lf 16577405111) (lf 10805788776) (lf 16577405111) (lf 16577405111)) (node (lf 14564384921) (lf 11140923430) (lf 14564384921) (lf 14564384921)) (lf 3309867)) (node (node (lf 118759605141657) (lf 9371873831031705026614) (lf 118759605141657) (lf 118759605141657)) (node (lf 1564857) (lf 14094180456) (lf 1564857) (lf 1564857)) (node (lf 1810593) (lf 7231871364596804927524) (lf 1810593) (lf 1810593)) (lf 3309943)) (node (node (lf 161631296618535) (lf 9372026966613175435342) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135754527527676485861384) (lf 9076897037348888281096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528306159701) (lf 9076707920249398837318) (lf 66528306159701) (lf 66528306159701)) (lf 9372026932528314974224)) (node (node (lf 12684992683) (lf 891801246301208588) (lf 12684992683) (lf 12684992683)) (node (lf 122609439662223) (lf 135249460641806) (lf 122609439662223) (lf 122609439662223)) (lf 2072701) (lf 9372080982320913285148))))))
set_option maxRecDepth 524288 in
private def p31332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ade1938eaf8d3e38c40ae46698c4a18840f885510776154c0f387210c46067475785990b3610dc222826902be19a275ace1703013ace3338eb18d7a1a72757c61f0c4a18840f8855306260c3475788e51c97057c13b4669953a2b7c0ab86691c960cb2757c61f0c46241c310872112123a9e2c28b068e4307c430f8623120e189448287210c42141c28185330a62211c47c8ea70a3a154c2a885990c4e3ab6197838c9d5314b428d4ea78c3e18944828623120e14c447c8533108e07c43908313061a099c1318ea70a4209da753c6250c420c5c18985530aa2057c0e0803d0086002c0e980791ce5385609787e88c4f188c31083170626146c2cd852d02be06e2120c32f0b3107c630f8623120e1894482831706260c1428a854103e2189c12085330a62211c47c81c1037200f40cd8dd10469090631381f10a8214fc12048ff807a2226021800a84830c4c28886230c423a9c2cc861f0a0e140c18c831711fe2c042228dd1020607041cb89df04821eea313c5110c4618842a081f11d4e166429f861f120e1894482850709fa0c5c18682110ab60f8c742844511f214c458041f18a2a187c31185c10a7e1504483862112121c841868305111215ec2c1857d1202385413382b903e22c2c42788ff0d920174313800b0df2008c2db84a988b22bb20f8c61f0c42242431189071112160c480857b03e212a429f85110c4a241428385330a62211c75488f89d5729b42e58a649d53057c742855a91133a5c53444a98a22187c31189070c422424472859b0b0a29a2120c8f90062211a0f8c51100d6187c31189070c4a241431089090c2e140c27e8ea702a60834444855b04820b140f883df0d0a114431989010e32160c25486049d4f0c4c1868dd29d4b0ca4751c50d0d2e3a8638686c69d3f1894310850709fa148400b85530ab614fc1f148ff8c3e1894482850709ea0c5c1828235080e228c2b088fe9d3b140c18c831301fd3a6e15b82609d3315e42864e978a4a37fa74ac05d02353a4e02b800a9bf30f046fc4e918a0e140c00a800d072d18e601a866b0e1a18e23f5c317060a0094011822e8fbf017400547dd8c4a18842a08550821b0b9c086813c85771f7415e82bb0fbd1f763ee82c50fd50dce18f83729d1310847444e8f89ea1022746c30509ea04f2084c10900153a2e02b80908f2b027c04e87949d130cbc1c74e878902113a73ec31d083613447418e7d0a160e94240834893f727ec4fe831a9d0b0cbc25d83e29d0712cc25a8348948f291c522831a8f3b1e7404d87ae9b6714346d981c89cfb106c73e850a900b3a0c04f809d10093a0e409809b11653a0618e83469cff057c0e04e7d8706100a73dc31f06ba002a362c057011918d631a86c49cf318c43834e77837e00941ca4e7595222a3c18d49f38506099a4f8c9f313e20c6a739c25105a2057c1084e71829e0404281831a9cdf0b44128831a81f7053c07d4a4b89021084197839694932924525831a8f23052c0a7879095472a8c552831a9cdb00940054a4f949a293c18d4e6b873e39a66fa81ca8203053c080413982960b9c09c46438c861c3c3584e218a1a38840bf4e678642150c1dc436b863e0daa732c7170cad398e17d86ed0dde1a3a730c6fb0e21397e292851a9cbb1894310861f130a157c4be4e5b8432087c511484f8aee1432426c50706320c5c04180e090931894311884f109214c44264e399c720d4a6e0c6bd0d5118a63148dc09cb3172c5414e578426073272ac2170399394e6e48a829ca3006c05d4e4f82fe39360ad8e179c1e19aa4c8c0551c2d1a063128623132118b631686809c9718b434f4e498016003c1084e47874639166fa81cc9c8737941a94e418c5a19d271fc67506ae18b43554e3d8e1e190a71dc00f02e538e635486bd0ce538de008800a9207189431185350a6e240a4c8c5350a6e264271ac0111b9937f66fe850c9c671bec3594e318c5a19a270fc6250c42387a717c321002a0f441a44e2d8422154a715c15d1c53383c33c4e278c4a18840fe85529c4b08640e44e238a1a3886336870f0d91387e1e785509c3b06840ad4e1b843e060a70cc3e715e1385e00a800a9c2b140c27e801708a1384e00581d302ed384622285989c1f1c343304e0d8c560e82705cdb10d653826069801b1c0f015405e4e058b5e2382701c5af1c0316ac4c14dff8c461884139859a9bfb1b3c6fdcdf3074537e61d08df79bc20ca26fac67f1be71af435a4df1952e068457b462b8d6a143431586ce9baf08646eb8da69bdf2a7c0d08b0690ef1894311861f10fe21dc2af883a9bdb01546f5c023001537a61f383a31bcf0d5c6f2cdc30d61378e1d0832d1bc31abc6efc70d0d2d3776311861f08c616fa6edc19d02fd3766313866d04f2060a6ebc67b0c4e19b40bf4dd584f606026e9c27704c5374600685191b9f01546e6c01b0015372e02a800a9b9315d42864dc78a1a0d5c6e2c6c91b871c3c3514dc18cfa072a6dfc50d1b6607326dec6fb0cf936ee3148db98d96143244cc6230c4222644648585119536de23385be9b6b14346d9c67d1b631bec3654daf9b4e36b60c18dab8cf636a6387866c9b4f08640e64da58432060a6d1c1e70aa5368610c8acc9b3f0f9c1d14d9d8c46188430f85c30b7e097c287859a9b370a1c6ccc52b0b81365e10c8ab09b2b141c28183590719) (ReplayFast.packedGroup 6 0x103c068864b0c621c1c76d80ef01da168c4c980830baa119c2c18585071a261c477832f085a097c047811b0255103e30f86250a0e13d4207840912fd3b762838503062e0c4c0df839512c13b6e312861f0a0613d4189830508da0a244c980f101053b6611e85709daf3adc76a83771b43368455a4ed5955608645604eb7957a08645544963959e086455b491380c2244a017c535005d176657683e715ed139e45c88cd069a234a17cc6250c46187c4d289830ac22382145c58505160be427385d885f3161417c48f992c623e456a837b15bd3856312861f1c2a14c475b4e158c4a187c70a89549da70c5c1898e7e90c314cc4304ed189da0334360871d8c66193232fc71d0cbd3b3e033800a9d9b03e437681229d971c3c37c4ec9835a39da763c6230c3e14a42e04ec580ae3a324b1c8f906fa258a761c2690b353b0602d800a9d670554759832a9d7f03943bf4eb78a6e21ea73bc52502e93856299885e805f00bc4ef4e0b8c42187c31189a90c4a269c2838503072e256c298802d13bd273e47185611309259e3128621062e0c342ab851d0fba08424b2c28904c5258e1bc8aec8cd30a3c33449618c4a188c30f89a50f9621ec4aa85370062277a49bc32d11cf3acc0ad48c180be3732430c02b13bd1fd618981c1037200743e2c00d00151dd66e2850c8e4708c411a80211b951a3e31186210b351a362838503062e0c4c01e8e768cef141c18c8317008a03920d3c50d1c160e7a040c6250c420c5c18685570102069c28e87dd0ab73a5c10841a78ab609a404086210c4a155c0f3861f0c46259c4b489650a0e140c27e8317061a1a3c2c18961034e08443ee850f0a3e112c20685cb0a6224dc1c68ddd15c63adc550440d953a3abc56f41a78c3e188c4b3862112d2156c312855712ca185c18b830502a6057c0fe8861051a09142998acd135a180c3918029034e19dc318868d0dd60bec2b8821b081a105c460895f0eea02b411a47238102156c31286210aae188c30f896712ca057c43085330a0e140c18c8317062603944ef877500561f12347c55b0102188431285570c3e188c4b389650d1e057c4308533160d156e040855b0c4218942ab861f0e46188c4b3896912ca141c18c831711ce3af42c28a0f0d1e07f4290855102ea14fc4b187f5035a03944f18775018e28ec4d7c05d1227008400547f5959e187c18b830504622adc10c88c08d1f1884312855703ce0c5c1868211153e1f7428f8b0715c214c429982c18652042675981588103156c31086250aae187c391862312ce25a44b2861709fa0c64186806b041a080404080291c2a273c47382c105163af45678b07135e14c4299893710c2011401e8775048e105c06886490c9a18bc31987150d1e181417d84b105521fd4095810912253af631186210a3a166a4e7c6210c4a155c04082010c3e259428384f5062e0c144e7851d0aa214fc6e88235080e23042b0895e939f18843128557041a273a70ac6230c3e259c310896906260c342bd858504ee239a376c6570e2e1942040c6230c3e259c31089690102161470a88e6810318843128557041a187c18b83130382218431086250aae188c30f896712d2259430b828d048a14cc75e80810fea12c416386690c0a13ac38c85710c661bb275ec6230c3e259c31289650a66091414686170a060c641898775082e15c437586310e0e176423b87c582061f1275dc0a70015385631083130c4a155c106830d0af609da4b1c61f0c4225a427e84f5061a0c1415c84a3122617bc4b1455b8c4218942ab86230c3e259c4b486170a060c64189830d1c2a02143fa855b001a040c75d87c511ce11dc14786690af6004c13b455b8c46187c4b3862512ca14c474889368aaf156c28885569d77188c30f8967051618844b485850c2e140c18c83131c2a02143fa81030cd211dc3e24e158c46187c4b3862112d218944b286170a0613f418c8313061a3854007816902c2239c4308103025e161414585330f8a1fd423b86689c2b188c30f89670c4225a431289650a0e140c18b830d04221f7428e851f139e239c2c28b070a6214cc49b886100860e5a4e7c313061a09da483c6250c42241628a855291f323e44e949018c46188428e859891f3273c1bb89de91cb00e40054847862e0c4c0dc81bf0fd3003c6e647bb80ca002a390c35503e30cac045cddf0d41020e30f8623120e1884484850309fa1c84041851f0a3a2c1c2c184511201020e0f8861f0c46241c31286210a0613f42a88083011611c423a890111f20cbc226476d848e105c2b842f985821812045c0830c4a18840f885510aa6187c27e8319061a1db417c87e9011604ba17cc7210c3e188c4838625120a188448486170a060c6418984b1058e1814334871505f20a34147862f108e1eec37481030ae2011c20988f88edb187c31189070c42242428184fd0af6160c22789008cd30b1c25885d90c0a1c14274c7170e29020e312862103e215442a987210c3e188c48389051212185c27e8319061a19a4423828d048a239475d85d90e0a1c1c31786310e2a1bac2b884e9082e18143b682c70106385275dc61f0c46241c2818319062611dc07f87ba91cb07c431286210aa6079c390861f0c46241c4848313061a15ec2be858511ca09dc1338e27054e2b346da81ca9d73141c18c831701060392757ceaf0659)) (q (ReplayFast.packedGroup 6 0xaee2818319062603fc02541ef8c3e1f840f781c50fd902ae3128621057501a606586250c4202ac03482bd075e0aee28e855280d301a4146c6250c4214742a0855283df00ec31186210c3e185c18b83130ffa1d143f087ed0fae0aec0a48417048e0b7c14687db081e1c5438c862f0c661a2c374868505f615c40f7828f0a62054c3c781c1008e1fc2207c6210c3e1ffc30b84fd09ea181425284a30ff10a36299828d03af398c2b840ab81960c64283831701c213f400183130156019c0eb8e9712ce14741f18243037210ec580840f0076188c30f87810a661d6a21dc3850099103e4f78a17018e26fa0ebc0ab00ce07440eb831f0a5a065c20785230a35103e28384fd07c6259c0b1815f0d1d047e310861f11c623642f788b08197032c08f42ab85561d140398762855701bc03887e081970194031850700ba1894310851d12023a1406580ab0aa5032e18f850709ea1454203836e81570c5c186855a805f00ec311861f12b21e04017887e8077189430f84fd06320c3401d80ab025e1fea05ac05d1bd502ae01d861f0c4a141c18c8317016a03943bf80ab010201bc4f540ab8c3e188c31289a5062e0c141868313016a39c43e58507063200ec072877f015618844d380cb0556160c2c2898711de3a144aa8961005a26d40368e4b11290aae53480cb8a0e00ec05584fd07c6147c30f86230c4a269418b8305061a0c4c05a8e710f960a3c23b831901ca1dfc31089a7058e12c40a286170a0613d42bd82430c0a1c5431786bf0e0a17542d184691326115c50489db019613b2098c00f0015047e74b8966816b187c31280291d3a1f2c31089a709620b1c31189a508ee047a055c6210c3e18944d382c70962188c4d2850306320c4c05a80290156261c1558471023f051414780f90dda047a055c0b50d0e189430f80ab133a1274032850309fa1134312861f0e4a140c27a831906260c14008800b0036007c09f84671052264c07782aa816b189430f8131016a261a098c61f0c4618944d28317060a0c341898e710f960a3c23b8507063200ec072877f0c42269c16384b1028a140c2c18131023e18bc32c86510c6203e435d802d087625541928396816b187c3128317060a0c341898e710f96141c18c803b01ca1dfc34380ab133a12740328725016a002c264840f00561a3443d440f8c3e18942838317063200ec072877f0a0626d4207806f1d120202264c61f0c4a0c5c182830d062639c43e58507063200ec07284c90efd02d630f8625062e0c1418683131ce21f2c2838319007603943bf86870156267424e80b50993255401689da898f1a5c19640b58a0613f419b844c81571a1c032861f0c4a1c9428184f506320c5c189830d060a123432b84e309ca132426584c712fe20a44c9813f013202ac05b80b507f61dfc46f846708da08ec2d1800b086610543258e711db9192e0a2861f0c4618944d286170a0613f418c83130052004406780ff08a2192c3e5857b0c620a3c38385d48caf00ec312861f0a060c6418980ff13d61f2c30f86230c4a269414784770c42269c16384b1028a00ec30b850706320c5c08f86570c5e194435f80f909da00a40658ebe8d0f187c312850306320c4c155861f0c4a0c1427a83190276039c4144683885a113215ec6250c42155a155c0ff0f95061e030800a8263187c31287150c42269c16384b10c46269430b85830c0900ee0c3861f0c4a00ec31189a51d3a1f2c147847700d618844d3872509fa0c6418681311d2e002c02a8057057a04ac3fd84b1058e0aaa098c1870c3e189401d87250262002c02b8a82826304c420a81870c3e189401d87250c46269400580570c6f2a042e58a848baf3aac53444158c46187c6cd43ef850e170215ec6250c3e141c18c8317062600a40e080e310f600ac3bf42ab828e3b32121c6230c4238420c3c013062e0c4c00681c1001a3a740c3423f889a16720f6c31900aa3b12098c03b0c4a187c39281ed0262002a0f6ce9d062e0c4c009800d036e061e74889608263188430f8625134e13f427a830d060a016402b805b0572128c49785ef133900ee30f8625030e3a743e5803b0046006c0108edc8077187c3118625134a0a3c23b86170a0e13d418c8317060a038c00f801d007600e409f8e15105228dc55a8edb0262168c54085d70e0618dc34381ed045e2b3410b88de83db188430f8625134e070c15b892f057a0aaa0c3c6250c3e0fbc00e8317060a006c3bf8029048600f44aa8415062606e40f6822f11be007c2838e8f030e3b5a0f6c1530c3e189474e87cb028e01ac31089a7038607ec44a82c5047e07b406886830e2e19221f7c2430c3e18943bf8e9d0f9639ec1f78955005a3b7c4dc89d30c4a187c28384f508120fc44bf4edf800a189430f87250d83008442343ef8d1a090a0c3c2430c3e18943bf8623134a3a743e58477028e01ac31089a70c2e25fc0c388df013e08ec51580cd07de0f9c3268a2f0c660f443608081095a13b20c3c317060a061c11b4e7b862e0c4c01281be8487187c312877f1d3a1f2c43d824312c200ac2838503072a103e00280010c4a187c27a8319060a39ec011897f137204fc04e88288487187c312877f10f6090c74e87cb005600140008623134a0a3c23b814700d618844d386170a0e140c27e84f506320c34182801b003e0074029813f1052) (ReplayFast.packedGroup 6 0x142a0f6c1ed0ed208f43bf41ed848e08ec46f4123828a0b0c036812281f311fc07f403183da132400d80f900be091401886210c3e1c9c534800b001e0eaa07cc24503da188430f85070a0603e400d8023071d03e607c82bd03da015425242bd848a004c31840f9848a00c4310861f062e0c3415e80f9001e08441d58897153e283c0f58ace81f313f4283824501f20f8c0f68061057a006c252c6210c3e1c9c00540f98076187c310896908220af431189a90c4a0c5c18683050aae084429085510a7e03e43c184a5008a06b44ad82310a623684471464b84322ad2252c2450c42187c31189a900762204299864a81f30af401481ed0132188430f8623135200ec30b8149048e033c327864d0d861bbc37886530eda14c4299895b1102011c3e6828f08ee03e215ec2450c42187c31189a9007618942838503062e0c342528969057a084429083970aa2256c29f85310c972bdc56f83c11419129628383170632039412281ed0c42187c393850309fa0c141f18061094a008c1fd80bd046214b41cb836e894b187c3108507094a0916310861f0c4626a4393803b0a0e140c325824514ca14c4299895b110223fc1ca42458c9607b404c86210c3e188c4d4803b0632141c28184fd061a015402e812d0ffe051432885310a66256c4408395008a00a412280470f061f3420b828f08ee033c32686ef0ca603e2328c65d03d90d1e28f83468c9707b4310861f0c4626a4393803b004619444ad85310c96002c32ec05d1501192e00880170c95195e11481e48ca30e14264c61f0c42188c4d4803b14ca14cc264464b8c42187c31189a900760c5c18981c1110214cc532410982120caa319c21107c6155a318c031075629a2317ca3b146e172c51f45d78a8215c62908e2683db07b4310861f0c4626a401885708bab14a46ee45718bae156e2948ddd14c11326264888089cb015c02d84a2899300c4310861f0c4626a418b83130bae10540df44a58a060e3e1c788f912b511c61e8805b011d07b650a81ed14a910ee0f38556848b00ec310861f048a091c44080450f0507b6310861f0a0e13d41f881ec875700c4310861f0c4626a428184fd06260c3413b845111e2161c4c541ed88122612081c6c30c9d03461238417019902ae18c8507062e039400d80e08063188430f862313521c9c01d83190a0613f4189830d006204ac09780570156034408187cd03da256c29889df005a1e0c03d800a83db188430f831901560c3427e8031025e04ac02b872703ab3a4400540d181560c3427e8319006204bc09580570c42187c39387c48157188430f8623135200ec06880ab003e188430f8623135200ec2838503071a00f412181d48157187c3108e9d0f9a188c4d4803b0632141c281831703da256c34683951102008c43080e30f0500c6310861f0c4626a401d83190a0e0c5c0188e9d0f9a0eac0f680ab12b60394346878310c222021d5c6210c3e188c4d480310076007c1d580d181a2256a207c42d02290eae283850307560e32055c61f0c4200c474e87cd0002001418c85070a060c5c05581ed12b60e541d7802301c6023a0f6c61f0c42188c4d4803b01a314c453240ab8c42187c18c85070a060c5c1cb8e0b12b61e0c47c802301c500c630f8621015623c431189a90e4e00ec18c85070a060c5c18983ab01a2040c1cb87cd12b6382c29888f90f06277c01780e30062015444081c102ca002a068c3ab0c3e18843ff81450af6188c4d487270076185c283850306260c14014840f051e11dc53285310a66256c440838d00860114017878300d6091c20b80d10c9e1b0c38585d50b46002c0f6882b01de03b44cb89091b2a0a240c289ce881f188430f83190a060c4c07f87cc875f1474311862104810eae1218a6083ab22042998b008157147431186211d8501a628384f5080d00be0178069063e0af405585230c4618840ea85988157141c27e83e30a7e02aa121c523048500be034831f062e0c3428e802f0756084216fc6c30cb900be28e802f00d20c7c16f83ab801605a434742df8a3a0c7c4b385491d520c7c1898305056e146c13385290511075619e800a81971894310850f1209029628e851a805f3a5c4b38305061a00bc74b8a6f057201a418f86230c420eec052850f0a5a166c2cc8a71150209a421b81a100160cf449b8a76814b0a3428e81d50a3500be065854101960b7c034831f0c46188418b830503c6079428e85990a3614b411b8627014a3a5c27e83190a0e0c5c4b383e31d0a0cf474e804f01ca00bc70a8a8085bf147406584fd09ea128c2a180690942078c0f282df074a079c18f86230c42166c2cc82430a3609a421b842d0a5a0db40fe8375150229bc5388a7703423aca16fc31f062e0c144b383b50a4a0fec28d852d046d032e065830d062e3a5c10884fd0c4a188427a84a30aae0aee1d580aa81973a5c06541ef867a0f8a065c30d062e0844310861f13de29cc53781eb05bd029618f83fb0a7e0ee2034c317061a01a402f855b014902c627e84f509450296034806100be13f41868319019604b4001857b063e189431186210a0e13d418280ab0a2214542cc85571d0a128c15c836f014a02c4059811f03de0ebc4f7803b0c46188430f86170a060c6418982bb020601b43c087830ee21cf429884750cd10ebe310861f05bf225c44985ef1115))) (q (q (ReplayFast.packedGroup 6 0x64631381910d1e12a44048829031e099c15381cd0cfa1bec3658e989057182c2b448298d1e14b430f850309ea11b41c9818b0ece182c46682f90bb10e4e311861f07252026254852d161638643b387ff031e202413347ff8c4a188c46488c70a6222ca254c52d0c46187c28184f508da1ffc3b386ed0c16260c01d8973127e14c425442f99c2a0be23ffc52d161638643b387ff10130a9c3b147ff9cba1894133818b0ffa157c2f489188ffb188c30f8e15130507be4b9855f12d906460c881ef0c4d0e4e1c987fd0b52169c44f47fd8c3e188c1c980830b56234a3fcc45912e507be18b830504621fe40f78a6d062e0c14118810d0a2e188c30f860b007623843f8c533108e20fa0f7c52f0046043428b85150a1e1894310850709fa2c2c305800b0fe22c042a88553086602240f747f18fc21fc41f287fb8d6215a436ec70f0db91fe628a850f0c4a18843f685790dda143436785510d7a0eec35a839e8fe312343f083e507451fb610c8ab88fd338fc0c147e1821a030c08787188c4f145428786250c46188430f85070a060c5c1828069147e08d4305803b0c4e396c3768a1f130614b451b862f0a62166449f8ead0aa1189e01d85170a2a143c31286230c42187c47088cd07ce28ac51b862f0a6620fc31385528fb714c443647d788da10d23e6cb0d160a090c57147cb931a17a44c7478f9c46060a3c1c6d10a191e06387877f8d9214323b8caf7021a145c6f881a30fd2275a3b6c9a310f214dc4a94767821a145c2838503071a38d41ca47638a2a143c31286210aa2154c1dd81e71cd51d162fa85ef00611c6618983050c7d1ace28685ed8be617b4018419183221acc53947038c9e25e4377c5e912ed1ace53d830d060a0ae428a850f0c4a188418b85510aa60eec0f381c90cfe1af435a839f0dde08c41f3852d14f119a61dd83a0832329cc109830d060a0ae408685170a2a143c3128621062e29ec2a8855307761bbc35986fb0d960864538852b0e0637fc108808900160644133464f8c42187c48b891d0bce246a31fc28904cd18c62f2850c821b145428786250c42154c33486310e32193c032863f043a026403483170632141c02b80e1060a08d428a850f0c4a188430f84fd09ea079c0e485510cf619f41f1870f0df61a8c36587450ec62bf430588cd0ed2047c04e810d10151d8e31f86690c621c6410e809900d20c5c18282350c4a188c2948af715ce0fc41a988c70a6223223a2c06509fa13d424f8243109e2be2393c55d0ece02744044725910a1574441464f8c7e026428a850f0c4a1884392864f00d11c96392830d0cd20c1415c863f01320c5c11a86210e4e047c3a2875b919617a44534745823e189434b873d8aba2352393c6690c7e087431847258a2a143c312862109fa13d425183ad0aa11c6606586690c7e18c428a850f0c4a18840f3855107761c6438ac715073d1c661f6863e8e2b1ad435e867f0e1708740e44707843a0732347c50709ea14b4200463f8e0e018402e863f0d1e29ea383c63f0d1e145428786250c42193c517468f87ca145428786250c42141c27a839900d20174200852d0aa619a431885150a1e189431081e70aa20eec1cf86b50d7a19fc34781c88e07394c542463f8c7e1c0c030870580ba29ea381c63f145e019450b468b86ee0ca231fc5150a1e1894310863f0aa51a1e0d681728c7f145428786250c4218fc03c85508c7f079c33483990a2a143c31286210a0e13f418b830d042215441dd83e30d1601741cc850709fa189428786210a2a0c5c334855107c6079c31883050c7e084c11881c90a5619f437d86cb0d0d18fe02e84f5061a19a418282b90632189428786210a2a15441dd81e7000a1bbc357870d0c7e04ec06080c500ea27ba377c39909fa13d425183a1073e1a5e34b86ed8ac6158401d46978c4a047c2ae85f511551a3e10c8a708d1719a431886230c3e0c5c18282350d160e7c1f38a331456090c2968529143e28fc31782190c162382345c6690c62143c35986b50df61af4365867f0392396c50f852b1bfe28fc6e48a3a8d0f2a146e48a7d04862a0a334c06700c629ec031805f0cd20fb450b466980ce13d402f8507080e019c27e806309ea128c02c806700c61454311861f06260c343348a7d0d0e090c541868b0062260c2c288e90ae209da345c6210bea179c72e891b03b2232a343c9ef0c42141c27e83e314ee0f0404085e712b919a631286210c3e25d44bb89790abe17a446281d9122d18c628a850f0c4a18843188551079e0eec562866914460fb41cf86b30df61b2c4278685959e090c564466980ba29ca329c50d1b8a0d4a318c65300aa288c02d8ac5159a2af4312861f0a0e140c27a8317060a101c11a83ed0c622b041c683770cbb22cc49f855f127118c618b8055060a08d4189830d0a5a14a4551863115a1194e28a850f0c4a188428384fd0ca60f8c2a8465380ca29ca328c5cb159d193e1d485508c9b20143b746318c3e141c27a805b00aa2b142038a231cb60fb4029c60b11990146029800100a1164e2c9851a8b2b094c07045658ace0e7c264cdf30dc90e4e4508e0511a105f633686dd0df205f42b285330b650e461c885010725129621084b50a150eae21480e0871f165425e8608825f053409742bd863609ac10842458a3e0d1211ec51f069108ee23d84d70836) (ReplayFast.packedGroup 6 0x22c60e78552915b14d443940cb839e032a44bc5790c16225a455cda90d31229615b84a291433a8c196489f8262043428a8317060a08dc0f282b7142d1f2e310861f0f96247a44bc5fd1b761c42438c6250c46252c4cc853710e121be312862310dd22560d081589127043428b8623108e1d9c42488830a6a14cc486488b95d211645824885930623242af897a83df189430f81ef118521e6311861f0076265429889488b5323ec2d4896e902314b433e818b1022116457448118ec61b342af87f18c4a204233ec517021a002c28786230c42140c27e831706260c34131819302ca19f20c8c02103211f860118191821a0c6427a83050fe105f670c8afc82630c5c18281910262288c0be852d04621f843fe417d8c46187c18b8313061a0c14560817d0a562b341188aa310f2170c13c8ac9021a145c18683050fda1d9c42382b90ec6220c2ae855f1089220e3b186250c461db42f48849125614dc485476d8c4a188c310876c90f314ac08685170a2a188c28184f5061a0c1422985bd04ce0ae42338767108e12743b184a907720f941ab86a50df61b7c0e38651906e20f42b341c78c4a18840bd855f10f2179c438417d9582145428786250c46188430f85070a060c5c1868ad10c162b342a88553079e0f5c55e838d04220ddc3b1815f12b2166c32841318322140c27a813102fa14b429581c704f2063c0c5846d0fda1e043b3888110d713d4281846d0c3e2bb458585790c16116401d88d30b6e158437f882d9b820d5a408c86b0d02250a3c0c4f50a0611b451b8a3f1456182c22c8810838f05f4295852d026206440e387670f02062441687ed1602220643f87638c46187c01d8e150ec614d44ac487f8c162c12416c50309ea11b23c0c517021a008400582630a5614b428786230c42140c27e84f5062e0c4c186819308da05943f6867d83820044226859904ed071e0be852d026220b40c8417d8262064418b83050462071c29487e1146e287c51f867d043215e430582790f0205f23f0c529021a145c28a83fb00461f841dc467d8a52188c30f8a37143e28fc10c860b072600ec470835f0a6222e20e3c317060a08c40988191021a145c33e882d108e1d9c0e382790b7a1fb46cb8b0115d2139e36686250c3e2ac442283e5069a139c2ae88b4908b060c33986750d7a1a2435486e706a6159c298853510ed1b3631286230d99071e3b38517021a211c18b83050462145431286230c3e140c27a85c304ce114c1538467093a0ee41f2887f106e071c41e884511b520f62998535116d071e28a850f0c4a188457683570d461c3c33d8da3038d20de310861f107e20f42f3883690ff0c5c189830d060a0864524486f91b620e4422c537116920b608685170a2a141c27a840907721274519467d860a0c4c1448317060a08c409881910a0613d4236867d07262c143f6c517093a10d233ec4f50a0611b428b861f0fda3b54376860b0cfa11644b983a5086a365a408c6230c3e00ec4ca853310dd1ef61d285508263064454081310a5a14ac28a850f0c4a188c310861f0a0e140c18b830d150a29e430585510aa60f3c1eb838d14ee08441bb8dff1cb22562366c8d1106a14cc467413195020c3418282b9021a145c3128623062e0c4c118826704f220b40988a810d9a14a418683050572099c13c882d09ea0c6409d85bd032218942818313108a157c490881101de03fc3de482d8bda29c43c7c2190f1d04c645688ab0a6614c441688a5037206fc01e8130908b188c30f85070a0600ec499867d0a6224441e7838c90871bb4312861f1232157c48e484184f2060c414c66d0e1e19ec6d181c88ffb043418c84f5060a0fec01187f18276030a366c3050d1f0c3415c83130c7d19f628a850f0c4a18842a846278d9a1432254c6250c4612a448188f50a6623da254c6250c46210c42285311081090671181808323145428786250c46188430f85070a0606445118ac5095214b4295868f159a2b0456883e70c1600ec4c185310b9624fc567855104820e32254cac5021a145c31286230a0e13d418b8305046212a42948acd158210041f388470ece1ff43ff44a9821a145c28a850f0c4a188428384fd062e0c3425480230aa2154c005808907c6005c10844a995a20c5c1828313061a2a8c56285070a0613d4560840107ce11b4144827b08b223ea0c8c5150a1e18943108191145e12a4296852b0d1e2bf42bc860b0aa6079c31387f1031e143436586fb0cfa071c3fcc2a704cd1fc657e8ae70c3e140c27a846d08b2234a313cafd15ce187c28184f50dda11b43fc44a9821a145c3128623062e0c141188aaf043212a42948af7108e1d9c3b8882f107214c441d44a9955e086418b83050462043428b86230c3e2bf4305803b11c21fc457b42f98a0613d4189830508da0a241c94191821a145c18c85070a0613d418b8313060a06442958529046210042548829108e1d9c43685d907ce2aac17c82a7039a19ec387866d02fe06840d18a930c4e274a17cc6250c420be42ae887b915617a446e486d8c42187c431c8cd119621862f485e71c8d20a629585290952043428b86250c46192c42387670dda1ff63fe855f10c625ec29b89389013218c432853110a51d8e311861f1c2a21fa313c01b001e03fc02744a9862e0c1411886210c3e287c5158e5b07ce233446585e90ec5)) (q (ReplayFast.packedGroup 6 0x26420483b50a1e189431088b10ea51dc61f88aec8ea702ac04c810d0a2a07843b8884d0ea6208404d87768b5316a44b948098a0e140c199838c8ea7027c050875286d3064408685150ffa0da23f8c6230fe11f86312862310111d6e31187e08323140c27a84670156064441486ef01320c1418b823709ea141c20486230c3e170c13c8ab1030619b4387867b10761d6c1f88ae88eb7188430f875b119920ee05584f50a0e0264204861f0c46170c1538d9d04be20ec44c83f11caa2b0241dce55159d20a60558099021a1454408c305062e08dc0f287fd856e29f20c8c19116091fc6437883d107614c441747e190e21f6e439853110ad1ef6310861f09fa13d44b9897111e217a425082b71229064628184f508ca02ac04c85150a1e18943108317060a064411786ef072609e45648ab11052386a3b8c6250c3e230c3b3c8cf0aba234a377c21f043a2a92098c62302621bba37cc3571b8619ea0c8c50309ea11940558099021a145418b8305046e079415b81908c5f0fb41f88ae6832302641828317046e0c4c1448a71043e0e4a098c6230fe21a043ed40cb8c4a02042af8934815702ac29581310a2a143c31286230c42032c51f85790c16154c2b881e7143619f428682690d92166c131870f0c5e09e437c85b2819702ac2968131021a1454287850709ea08a40f282b70322100406583a50fb91bbe3f889450a662152065c0ab09ea14b428b80cb0a56140c3eb467d82ba19462868ea10cc10da60f2818f04cd032e51980ab0a5614b40988229004219f43b3818b0196220458540cb8cfa09e4295852d0a0613d4232881110d502ae377836909fa13d409880ab0ca2128c2948313060a032c51f46ef86d213f427a813101561944251848d021a145418b83050af2182c3778a1f046e28dc0f081e503ce0a9c2fe85710e22286c37d81a10cca0562377c6510a520c4c18280cb8ffa0a2406582668ca314a438c45bd8a5213f427a871909410da605585290262043428b8313060a1c642de843506d2002c144826704c619440558517086a0d7c2948313060a0a241b281310a1e1ad451f87e1039e241a35ac60b01061d8c13d8ab48ca30c5c1898165037116f609880ab0a52139e38c8a7c881b1894310803b133617a449340ab8262043428b85150c42141c27a889f01560adc0f288470ece16f457687631126220c2f4855d09ce100405b840d023516f6098889f0a5e02ac15b82670b7a09e4086851503ca084c3288ab5030619cc33a86bd0d121ad437386ef0fda2c02377c10d0a2a0794109850f0a0e13d420085d915ee1bbc246839d07761f72328c2b704ce16f43b38517021a211c28a81e50c42141c27a87631126220c2f4855d09ce100405b86510235139e4338535127902ae0558a78881b1d9c28b810d108e2bb43b18aab0a2a143c31286211126220c2f4855d0aa215c41d28a930342219a0e3c8b30d4902ae098889f09ce14bc18c84fd09ea0c140e384a3081a16f4133813b01551ace00b81728157043428a850f0c4a18842a8855304020e940e780aa881b043428b8515063213d41828431086e04ec32886b30196078c13282690a2a143c31286210aa20eec20646b3821a145428786250c4207842a88201074a02ae06180ab017d19463b38517021a211c3b186510d66032c441855d0ece145c08688470ec6145428786250c42224c2f485511c3e0e94554837712791ace3b38517021a211c3b185150a1e189431086b310de15743de87fe8d671d9c35946518ece145c08688470c3e188c2e182790a2a143c31286210ee2084c0c186750d121b4445886508c6318c43b647718ec6187c31185c304f21acc437855d10891ace37686b3074a23bc32e46b38a1e1f72328c6b31125071e29784e70ece145c08688470a2a143c3128621086a10cc22985bd086e099c13182690ee222c40868e6707ca188c0e38ab506ae1a9437d86df0ca221963b1855f11ea21c20e3c10d0a2a078473383e50c460d5c35286fb0dbe071c41b8567107a2a020e3c10d0a2e14541db83bb038e10360f385150a1e15c470f840c838f1d8c0e384a88ee3139c28b843508a61d9c08688470a0e13d42008771042621942ec87630aba21c4456c5e70ed9219631083570d4a1bec36f88ad0ad11dc628384f508020c1418c851702761d9c086884711de197443283e7106e1dc455744e795d213d427e84a10a5e140c27a846709cd22b66e385f10bca25da273c7670a2e043442385150c46187c2e1827909ce399c1f288b703ca084c5588b0111a2224c44187450a6222b245bc61f0c46170c13c85150a1e1894310825f1b3a2ac458088b1108a188c30f88b711d6157c018876313423a9c47648eb8c4a188c310899b10e223ac7538998916f22dc47ac55f0bce1db454048658c4a187c432894b0abe2542432c865116f1d8c54048658c4a18842af85e712a5139e18284f5063204ec28384011562139c10988b7030619d434486e70c46234454085670a6214d443244e78a0e13d420088ef0cba176437684e68cbb189430f865c91e3188430f897112e6179c4b548ef821a145c28a850f03c2030c05f800100363ae41a288f891bf188430f89491282179c4a348d19c72060a3e5c6210c3e1f2c3a289250bce248a45bc3e715e51bbe31085690c9e1d1437748b38df61b7a38cc2b70e31) (q (ReplayFast.packedGroup 6 0x1c62322c9190bd225f2273c4e7064600f428184fd09ea146c2a185bd89461f5a2d7c05f0185139e0bc84e68b4f00f428d44a9801a3a4a1b4c03d0c46187c28184f51b6d055e0d081831c2e055a19ac03d0c46187c2e085bf04f2114c3f441fb81460646344864683171af4322418988b20d5a086c3170626059c0dc409f8a0e140c19a838c80a7141c2818331071900f6029810d0a2e145428786250c420c5c189830d007a06340c5800b04c605940e0800d013e38b2055cac1159a0ddc55e409f86260c340298517021a00f40c6800b0316098c0b28317038209dc006801104ce13d428380ab013214b420481890a560c6428184fd056e259c74683e308da1d4c41e8069150900f6029810d0a2e0c5c1898369032202ac04c810d0a2e145428384f5081200f4317881110dd00f631085150a1e18942a9809f01561bbc27a8507013200f204fc10d015602641828317046e145404f81e5056e21ba04fc09f015602640868515060a0c5c11b81e109ea141c01ec409015602641828317046e014c08685170a1e0c4c0dc81bf1bfe057c0b0889900162c1c01e87fe813f1bb418c80ab0132043428a8305062e08dc0f282b71d1a078427a85070812014c28b86250c460c4c0dc81bf03f60584070800b013e00f4254821f156912a6254809b0ede14c43bc44a9904614c44094363904e026c3be409f904a026c3bd40698c46187c0348e01010501a62d385af11f9014e0348881062e027c18280ab013208d429684f50a0e1024295861f06c61fc43b8805316150d8e04f80ab06c60874566436380d2220429684f50a0e02ac04c840906b71bb429b406980d2027c18b83050156026411785150a1e1894310835b0a521bbc55a8acd16162104435435b80d2027c0c880ab0132043428b85150a0e13d420484a9102213d428380ab0132102430f8317060a08bc377862f119a1884465887315690aee57e886d15a101a60348317060a027c0558099045e064408685170a2a141c28184fd061a16f429486ef0fe20d8c1ad835f0016219c21a84311d220cdc1f6839715fa003c1da845104220aea2dec191062e0c1404f80ab013208bc08685170a2a141c27a84a908121bbc427886689530c5c182809f0156026411786ef10e101a62d18317060a027c0558099045e064408685170a0613f403486ef0a5e1fc4433836306be002c2de84311d220cdc2288857005d01a618b8305013e02ac04c822f00d212a41ad86ef0fe112a60c885a30a0613d43f684a88d1f188c31089570bce2532254c305013e1a3a17cc3190a0e0c5c071800d01c1027e17c852d09ea141c0558099081214ac440809f16162bc41f88536813f0be429684f50a0e02ac04c8409013e2bb43b8860b0952084c0c7856901061b946e088548953043428a81e5056e2a0204fc2f9110214b427a852b0a061d8c04f818f095216bc2368130813f0c6405580990a2a145c086819105f214b427a8507081214dc31788111d1a0ed431281e10fe2213404f80a10eae1d3c29a8746910314b408685170a0e140c1c68395003a38da17cc0ab01320c5c182823705f12156311861f1c060d5a3f0c2b70c7d1d9e2e585b48a6f18943f087670a6e14cc49c47678c4a188c4bd8535127507be3b1850309ea0c4c182846d051207bc09842f9832202ac04c810d0a2e145431286230c3e0c640f082f90ece14a455c8b0b043e1fc41ad886707da2bf41da8811109a3a34393885490e702ac31786230c3e14bc5768af70bce0e8c358870f0d4619b41ab8e1b08a609e42e147678a2a1d9c08681e5056e21c627a850701560264204886f10ce2a02437c0ab07e229e237ec1a303010be637e82f910d6168c434486b87260d7c35a484f8c5e204624e83b885f31bf42d182f88ecf043428a81e5056e204453846fd8b4602ac37e8811109e0d6c3b34811843e02aa3f6c46d0fd91bf62d1852e8dc71b8c37e47138dc61c4a0f7c5af095106460558099062e0c140c8852d0a5208dc0f7845310221bbc4358393160921ae0c885290a5a21a618983050511219e31286231066232429988c690af189431185a70aba236a42ac03b11c214cc41f484f8c46187c376821f156a2ae430588458076260c29988689023043428a80ab01320644296881090771b444274767956a2ae4305876283df06442968317021a145c18983690156064429681ef0dde14a428184f508d216f605580990a5a0c1418b82370a52187c46986cd0c162c2a0f7c0ab013206442968305062e08dc08685170a2a143c18981e103ca07bc0dc81bf02be058400f8e1283df07bc1f2810d0a2a02ac04c81910a5a0c1418b82370a2e1d9c1af86ed07da1fc457b83b9032214b42de476783de02ac04c81910a5a0c1418b82370c4a187c376876683df04340c8852d062e145c18981ef06d306e40df800f06cb007c00541ef815602640c8852d060a0c5c11b85290a0613d41b2846903dd0d9605580990a5a0c1418b82370a52187c1ad836502622ad4585821f0c16234a0c8c1910a56222c18b8191060a02ac04c8369046a140c27a852b08ca141c20481ef1076062c41ec6ed07e20e4c578483b89ea145428b8507015602640c88409021a140c2958465062e0c141b4823503de18bc1da877102620e544048829803a002a3bbc769013a202a3a9c10d0a2a145c27a85070156) (ReplayFast.packedGroup 6 0xd0e18e834286930c741a44431864610c2217c323085d0d0618e834086e30c7c1b8436d863e0db21b7c31f06dd10ce191843287630c841d843b986420ee207ec14f01f903fe0a780fe87670c841d943b786420eda32bc53f1c3d178e31185e28bc3188c2f045df8c46177a2eec6230bb904f60a5813c8c2b187c30a46138c3e184a308c61f0c21183e30f860e8c131884304463f80b219b231ac0671ccd18be0298ac08c570bec27686350d2516f617d86950d2515c6011837289cf01540698090881706840c044058a1a36c436f4239881613cc202423384660c0411c44658646140c27e84f506260c34228827708662294132439384ee0992034c0690dda0e4a18ccdc30cc504c609881e4813f15e458240538a82014c04f8aab082a014c18c8a2b09ea141c204846506462bb42818af10af2182c2b88a9309ce18bc03383b507720f3c246838d0ec614340ce86cb0d8e1bec38687110cc217f40ac82a703ce078a273caed0c46187c2838503130619d42e584e707190c6604f805306322aaa2d4c65102b1165e363850c89cf090c577446580a62ba218cc3190a0e13d418284650452008419c84010b5e0adc09d40538a82014a263c05f04520084061433980be195a029c053013e0c5c1828415067208dc538836980c60cfe15b81e486730da402986230c3e00f42df809f156a0c8c28d845300be211c19c84c709ce1434364870f0d460d5c1aa83e506f60ddc1da89c71552006c19f800a89cf15dc28e8ab6898f141c27a8401155e0f9c29b43398a0e140c1c68395067237321b4c36900a511962a18067064200f42de851a886b18ac1d1848d0b2e0cee191843482af00441ca406980d2188c30f85a880a7131c273854300ce055c191803d0a0e140c27a851b0b7a10241da881108da014c19184310676187c232868107e228fc513863f0c160ddc4a444659616182c22c84648d0319d43058a848ceb188c30f803b130614c449f45bd807a08a401081e5032e0adc0b144e78a86027c2838503062e0c4c55a8ab90c1615c40dc8763071a147c70f44c7813e055c28384f5080216f419183190a0613f41868305098e11b421a84a300c6139c09f8113025e19b62a0820103c518fe22c8a3e8c6318bc1f38a2e8b7b188c30f85070a062ad455c8aaf0c160f9c01d89830b9614c455b893f04860e322cbc4531b8d022e045835482c70c6427a831706260c14114802103c2002c0b1813b038200fc05c44e7807a0c6428383170452008405e81dd032e002c03e803f01c9131e191850309fa13d415b85bc88cb187c283850312e60fc451b8879071a014c70f416d9bca0e8a0abc1570a8605b20abc88b007a055c0b683210a36019c28184f508ca141c26381e50452099c20481850f7a0fc43c044c780ce0c8428384fd09ea0adc2508e67076e1024114854d03c107c61148021033505b628184f508ca222c27e84f5093e1ff43e54157813e2ac2098c2b70941027e31184e7007a187c04f86310b8209e4576815700ce04c433a86890da214342bb851d15dd04c628985110306060470d82130342068c51581e11526274c0b68dcc813f055c03384e70a26144404f813103c60794109833507ca15341da41318a06139c311861f007a027c2df84f50b82119c229827902ae188412f813103e210b42ce8b070aee1434364870f0d4619b41ab86ed030507c6311861f007a16fc22980670a26144473383b708660f941dd833b086e0d5c56f81ef8d421c3426341318c46139c01e861f013e170412f82b70a0616fc27a846708a609e42888621026207bc216859d03e20d5c1aa86ed06ee060c33a86890da214342bb851f15c107c635186a90e1e1af436486730a1a06042bb85711bdd07be04f84e709ea055c033851302f2141c73383e508120cd442388648263141c281851f071904360f88352813f04c4273851302f2140c27a8313060a11b4144843104c610dc04f810d0b2e07bc2ecc6b5161507be0f78b0d0aee1434367851f0d7a2b8c34e8377065504c60bc8313060a1f8428184f508ca055c03384e70a26144427e84a11cce0edc1f280531602222c098416b81160ca2098c35711be1aac720851102f20c5c1898681026205fc0dc821302c607820abc62309ce00f430f85d90c62170413c85bf15da14440bc850309ea119c31f826504d20434372806303c607940f3816b0426055c549463f8bb20adc53c463195da139c28881790a0e140c18b831315e2182c2b8851f03720e343b145d989ce188c30f803d0c7e16fc22985c104f214440bc863100c60adc0f282650426043419a81830bb219cc33a86bd0d121aa436883550a1a0dd42f688830a6a2122318c50309ce188c30f803d0c7e16fc27a85c108ce114c13c85070802144c0bc84fd094610cc04f87190c5e176437683e7030628bc33a805f108e1a243b186d10aba18c231fc17906260c143a3863e8dcb141c27a840109ce144c27e84a30c8e10cc2ec809f0dc91d1e28384f50802139c289817909fa0adc2518a7d086610d404f84530e3218bc2ec83e715fa28bc305805f108e1d8a38cc17906ae1aa435e8673150214dc0ce810d0302193e13c82628c8f193c3a2864689cf139c01e86230c3e140c27a85bf08ce0c8c381c5410a35191601d86250c421912372c7630aba220a323c6210c3e1c0a273c4e702f2))))) (q (q (q (ReplayFast.packedGroup 6 0xf942f780530786032c0ce86570a4214742d2858114022a4c31787f515dd16062c08acd141a2a743fa8b068b5307ac2d44581862e0c4c18683050d8220c42c089fa9063160455e8ae10feb07ac2bb85a88d830c5c189830d060a160473a45a580c20c843fa458186ee00f4311861f06521a646e1869d069e14f422985bf0b021694752458186521a7c7188aa1161a3a942c0815a8caf17bc06584f50a0e1024030853f0642014c3128621062e0c342a9855107ae08440b086c1001517be28f865681970f0c029803d10be065c47180cb12962b34576864b0bde20c24a5c5030a0e0e3431287f10ec6186c4b7416b86ee05aa471c0530a7e13d428384090a060e3442f88e3078600f40cb83e50196252c5668aed0c9617ba471c6250c420c5c18685570aa21484108896b12b517be56683e50c42187c1d283351616182c41588e311b21b9c2f7862d0399252e2818507071a014c3f8861b1d6e1ab40b5c16b06a5032e01e885f032e140c283838d078618945548ab515561fc43b183770196157c1d288ad1295217e2818507071a13d4204853f0642014c01e8021003623e442f896d12d3148428d485f8c4a187c4b4882f10be25be2af8858878713d4283840900c214fc19080530c4a18842818317061a0eec2ab85510a42147c108838d07861fd44b5895b0042006c4b4896c92b700f40cb896d12b625a24b6ca89153a2a3410c87f092d700f406980a7032e25a44e18a8903462a724b4c96913be06844e34969833e069455a43c380a6189431083bb0aae0c5c18683210732018429f85510a4208443fa83c300fa3aea1e1c06b0a06141c1c68099078623e400d895b801a01323fac3170fe90f0e312862110b221743ac8411095a03441e186a30c91254e583831f02a6189431083bb0aae00f418b830d033a37bc0d28ab713c600940cb895312b602cc11487c50421256e01e8025032e054c31286210776155c18b8313061a0c1411a81cf0725254e0ce803d02a637bc55b8025032e0c7c31286210776155c18b830506de256c4b08af912a6283c100823492c318943108557062e0c1429f83b503a208d24adc3bb12b62be4030895d8a7e0ed24adc15312a6283c4aac05503a9254e31286210776155c18b830d00d60f041088ae10a3e1f724a6c2970bc1252625984a2928f005c1a24945804a066a4a1c48108f20daa4a0ca25144e142a29cc5cb0a7124fe1328263127b0a9c13c8dae9277030c05d8939849a039249bc2a71cd524d61f3839e925f37cc1cf48df886e237a48bc217122d24ae2298927886e10c2492c437085d248e1918e9292430c8c3ef491f8276030a48ec2d104920c6a48dca09140e0c6a48cc48d0741245e6dc877f1b7a36a448ac1c903ce376c0b9490b870a06fa484c48501fd19c63718670920f0dec1a9490583ce072a481c379169123fe20e836e91fb0a640df48fb84e6098a47bc45306e523d60098dca91e30dd4229837090d721ac35b48ef8a1e0dba476c62d0dcd025e1d1848d0676114c4244093812e000c04945df852e177a475c3a311bf123421948d3888610ca468c375033a0b02367c3e90d9d18a631486648d9f1b3c1a948b78a1a3ac445b48cf8426060a463cdb90a1a38cc75883a11187123445bc433086e0cb2458c523088a0d22369c3750da5227e2298878913311ec2184893802a0d12445c27b0815220e2208432910311142184879891a0cea439c0d5011921c66e0835490df04540a681270a15062e0c5867e90d718b40e44857851e18aa42ac38106dd213e6dc8dbd1c4921360cf81588eeb1dd4424c3e706ad211e1f3834e8d9336e46de81cb054e1b22420c27b030520f610b8182904f1dd41aa48259c520722411cde1073d204e0d18e209023067c71047fd854e1fb613c82668fc3085c0e447d786f60d523e5c39709e611a23dec279033a06623cec37d168d1e562e5858a8f030fa46f3839e8d271a4c0d68275032e0664175831a8ef70dd41aa477987ca069a368c5270da11dc626282db025d1d5e15381ca8ea706a40cb474785da04fa03ac0c700e91c9e134859e8e330de41aa46d38da60dba38bc1a502b11c460e5815d0e1f0a9c361470d833a065a384c1c91c52056237dc62d02b207240ce8213032d1bd602b80150dcb0c7400546df8b961dfc76585b48dab149c00b83488da70f941cf46d1802e05da367c39f06ea0eec1a246cb870a007c02546c984ca09a433e46c785220a22361c26904c91afe134815c8d7b0fa41ab4697891a1a5a15ec2d10579158e2b18726868f0c741a3461b80a63b5a145c61b05151aee3ca879c8157014c05546b980ca204235ac05315911ab60298ed48c33187476c4145853239ba090c145024104760a2811c819b052406646058c321812344c6c30d5918f6344863c8c831af432046a98e121aea351c7170d711a7638786d48c771c3c31d46958e1a1bd2348c70d0da51436367850c89db1afc27642fb8d220bea0a1c31d132104ce0a18132819f0524067438f8c420e3a2cac1510b290eae0a883aa88e3005423840f9829e03e2122c31d048908f618e823c81a305240684693801e3b22340c0131d3d19b618e8e828cc31bb472e40e582a20392071c15101c504ae0a6812a868b0c741a240e182a20382096c14d02590ed619083b4827f052c09f413b829604ea2b9c6250ae5) (ReplayFast.packedGroup 6 0x2b2474b8d97153215b60dc81a1106d123e2bb87831c822ac46d28ac887d709e428f86230c4213f427a821507d62c1c57b8acd1616166c12185790c16097c24f85cd0dda047a1f5c0430a3e09e410a83eb064a1f34342860b0af2010c01e85cd0c4e0f9437686e30c9216dc01288f687d7188c31084fd09ea2b1457e8af90af2182c2cd82431d2e09a412f849f152e047c10e867d145e07ac01181431409085602182150552123c57e42a98c4a18842bb848f13622b443c1862d0b9a1bb436083eb039a174c2e882a90ada17a42ae88dc8adb185c01d80310ade15b430086030c5517362868df30f0618b43128621034e0e8c1dd8745120a155a247c5770b96182c208c5b304371b8c3134215807a185c4d68af7159a2c2c2bc860b0c4e00ec01886e30c02180c2d985b70b9e1734229821507ca0fb41b98023146d08562bc8db9116614346f981a7074620ac208848f0436085431546498c46187c470803b062e0c4c2998531107e242c45c46318bd2235a30dc03d00c20fec05e867706dd186601e8945062e0c4c0dc428b862e0c4c18683051cb60a2c55145bd959e087451d45ab8c162b42274c6250dda1a5c39e811e895b003c1cb44758c1629b21e2ceb502b10dfe3bf869d0a790d6e27a8305017a030417dc05d02750b76721839e858b2b3c2bb86528517087410c8a1e83db00840a140cb8c4a187c443404783ce0722021c03d0c360c7428f851b00a6186c02380cb03da2814562851f0a0e13d4200803d05161524021821d043220c45178aaf038a07ac0108843152e066c081c01704be05da021c0cb00a6011c5628af70a0e13d420086250c42010c2c088b50ffd010e065850709ea100430d851f008e07b4502828b0a920b1418e8503072a010c346804502061c1405e42c580a62b1457b803d0c4a187c283850306b60e5440485a502e62abc54b821903d61c92145c0cb00a6186c0238ac503da2bdc573851f0a0e13d4200803d0c4a188c310861f0a060c5c186855703ce08444a38375072a0a2c2d28aaf0432219c0e486c10cf6370c6d483550306114c2d585bf15f90a2e18683170c4a18842ab8211158a067473981ad1d7a2abc57c82190aee3882081c053158a2b9c0818af683db032c029861b008e2b145738af70a3e0c7428384f50802140c00a83df068a0e547048103945e18c410e8474808f186c18e80cb0a0e13d42008503051616041ca8011008e0fb41f38a2b0036002c02e8a78819f06b42d24047858a186c283850309ea032c200828b0b020e54008831d00a600f4311861f019e2b3402385a50dde288c00d82fb1089011e2c0861f09ea0c143468045008e0bec0818099027e0d8a081c6250c3e07b43308029061a0c145118e09017a040c02e82dd0572210a17dc6610c4a0c34182855f0bce19141bf8974819f0b1428384f5019610043308503051616041ca861b007a188c30f80cf0b4a192c4718844819f087410a821b0a0e13d406584010cc200a4192861f008a011c471803b0efa040c20b806b07be033c0408649095a1a8c1e241038c46187c30b84fd061a00ec4c1877d0f92052420b80cf051e040c17d82c7025e1fda162c61b0a0e140c27a80cb08020a2c2c0839500220c7402982c508eb219c34684138c42232c30f88cd061a0c142f485e7114e23141bfc2b90222002a162c50709ea032c200805305890a2e065850709ea100402983750d5a0f9c14587ff058b21b4566428b8d5a0f9c30d83250a0e13d4065840100a600f44a08acd0c96087451b8021032e252c0298acd042a086c4d686610c46187c30b85030626104c2af861913061bc437986e90dd611d434484e91cf20dfc145802911d23b4c08088910f920b1414785bc929700ec30584151615250628384f50196100433086ad07ce0dd433a88e38bca236e2f38dfc8d5b0dd428384f50196100457688db0ffe19d4356860b082a2bc246dc62f0c4a188437688b58d8214c401d88dd0bca17a46df46c18dda1894311861f11b61574470461b8a0e13d406584010a060e342c0861b15ee2b9c1bb8ad88c3722d44a583e70c361b0456f461b8a06141c1c684f5019610042c088f900a60d6c3ff861b11c625024a5c5030a0e0e3427a80cb0802160447c8aed15aa252c3ff83c107da217c7048a2a9283140c283838d09ea032c2008581015613f410e894b12820ddc51b48bb8a42154245ac5030a0e0e3427a80cb0802160405588f90c4a13f445a86c1129621b41f68a2b1c120f8c040855d1175252e2818507071a13d4065840115da0d6c2c080ab11f2014c10e861b1456238e0d688e28d83140c283838d09ea032c2008581015623e402983e706ee21b432586c1043a06b451b88e39c1218ca45ac5030a0e0e3456a8adf07ce1ffc33a839f0cc238cc2f28db88bd717ac2f880308c671894310850709fa0c5c1868632819717bc065865d0a421fd41868053062e08442818507071a189430f85810156217c44781eb110f20c4392c725110d223e18b8313061a0c1454e8e7506ee2a4a42fc31706260c341828a0d14020ddc4fd48318dda189430f888f0abe22423fac53f00b60f5c1da46c1807a23e42d2861a8cbb14fc32bc3210b4d169600e819686b70d6c3f845818c4a187c32e86ed116a157445c43c380a636e42868dbd1d62072455e80ab0651032e27a85070812)) (q (ReplayFast.packedGroup 6 0x1640f04045808a00b42eb8043063e150401e851b0a3a147c31286210a0e13f427a83e30aae079c03484070b9e19841b48083043e285a041ca89156e16142be867c80d31bb402f8083067e00f430f86230b7e13f427a84a3067601a4558809f0b2e383c0ac81a11501020e02f8083067e0c5c18981b909fa13d423284a310ca2c02041c05f00460c7c2838503072e0d6404280bc808b010c18f802d0a8200f428d851d0a3e175c2838317008a008c02f81e103ce1534100808307ca02f41b780e5010b01040054083862e0c4c0dc86230c42020c57b8adf160e28341e081a7117e15f445e4083807a188c30f87f110ce0dd41ac85bf0d9a01a40418afd155e2be42e581a110ed020e0428e0f0106225455440858db6165c2b485ad0aee2c32041ce0f1bbe056419481a1078227da034c31706260c341828e75152e2a7c4f88aa1078215d40d34045862e0c4c0dc803d0a0e13d42038045003e0dbc1ba8069152e286c54e83ed10cd01a603485cf0c42020c43388cb15be2c1c2c1857d0add020e04181a1155e0fb450f408395ee0fb451b40698c4a187c41f88390aba20ca022c317062606e42838503072e1fc457b8ab513be28dc54e819f07da20ca01dc21902fd00b602186250c42141c27e84f5060a00b430580830076008c012840700d204fc14580450aba158c46e8a3f0bce175424f88d4808b188427e84f50576232c2ea85e7093e231201dc08300760214145841500890216021802d0a0e13d4041803b080e021c034860b0c4a188427e80850aba23742f388d5093e043c2ea8563147d0216021803d0a0e13d4041803b080e0dbc10a831f0826021408f40878c1613f427a808701c2157432382bb0baa127a070c6250c4221ea043c6ed0abe1912041c02d0c4a18841868305057202c404187450bce24b42af88ae81071884206855f07d622a2040c16904c900ee10a8043063e00f431286230c42187c28384fd00ba002c01d80bd008a175476385bf050e09e41ac808107c618cc2ab8e9702c22c0424789630fe1020627e84f5093e085401d802d062e0c4c009800d036e2c044ad87f10eb6157c456404588ea00b201dc507062e020a016c2150086141c18b830d060a00ec15c802d008a008c49080810107020c319800f01c9020e31286210c010206182830d00760ae40218215005a0114011805d0baa140c27e80b9017a043c19d843306b2020475e84508103010c01e850309fa097c4a284511d2e18643b185d8808b1754182830d057200f428384f5080e04fc022825f128a020c0348081143e09ec51f4069863e141c18b80e101c60be402b8364808b13d4182813f007a141c18b831304c609e41448025032e0dbc1b9845300d2020402280e28103187c04087771199020630f86ed06c501a651f85790ad900b6182830d00760ae4021803d0c46187c283850309ea0c5c189806904be0204011801f004a101c09f810101c60a2414585bf119a202c3d9876906c202742c0802d1371020627e84f5093e0854021831f007a020402e800b010e0dc40eace91023f141c28184ad0c65021e021831f00ba002c28184f5062e0c4c2348287010e0d640ea8013001a06dc08f41d5842a1894310850709fa0f8c319855702c2047e3b18b00810f010c18f805d001600f4283831706de0d6c042804101c902060188215008600f430f85070a0613f427a84070b9e0dbc1b98469050e0a2c04288d9113623341f1802f0b0a02041cd8af880d313d401e86230c3e140c2e08469060a0c3401d82b904c6188c01e861f0b82010c10a831f0c4a188428384fd00d2008c1b8808500ba002c1f1863302d2155a042c31f00ae0752034c4f50a0e101c0348b048077099c10a8043063e00f431286210a0e140c27e84f50076174c0128197010e127c2348373080e29f402e8265001604640428602810f174c01e8043004a065c10a831f0c4a188428384f5060a09943018087016204ec08f86ed0c8e101c02a80b90016180603e807f0aad021e10a803d008600940cb86030c4a18844918601010b021404385568c03085401e8043004a065c301805709ea0c1408c81130c0204fa301c6250c42141c27e83e31ce6155a300c4fd09ea128c01e8043004a065c10a8317062624840b28633001a07022e9c869007700ec02184fd09ea1754143849f1b2e047a01dc04300760aa62ea8ac88077099c5688579042a2af401d86230c4209e41548acf0a3a166421b86270a1a1b8c75885b3065614c456642a984f22b141548acc8ba310dc2b7cea3065515b610d85b687d7157c3184215808600f4311861f07d625142e0821516162ad4305827b01050856021803d07d62514311861f0b821894310821515fa2b4455c82190c9215b458685770b9a1e0c2ae862d11ba17a40e6456d957213f427a83170626090c74b849f0ada2a8210ac043007a0fac4a282150c16192210ac3eb042a00f40218945062e0c4c18683050dda0a2c305856f155e2a8c2bc85cc8adf008c10c8acf028600ba10ac623007a187c2e08043128a172c2ba86c1042a15bc01185d10efe1b0436e882b1d961a7401e860b02f616c4478853c8ba30c5c189830d060a2abc2e68aa28b9f1b0431286230c3e22122b7c6c10c46141c27a8407051623221f5c04307d6175414382791602123c27e84f5093e0c5c1898b031562) (ReplayFast.packedGroup 6 0x852121c0310c4a188428384fd07c622ec31941638062085428f8163048600f401687eb06e20dbc1f282c50aee188c30f85cd06b50be628f86250c420c5c1868557128e091400a8210858b15dc31186210c3e13f427a8ac515a2172c6dc895712b238cc34785e7073a127c21683bb0681090e28f831f078508560b1803104862be4586857903a60d8c56787831b72165c7188e331bbe0b1410a8ae10a3e19a43ee42158c4a188419483bb12a608542ab42c58a8200b43128621091a0c9c0e78b030aae154c1dd851f08660b14570424382c60c7c018802d007a188c310831706260c1428e83eb0fd60fbc121859b0a3608d411882f9064e097c74b81990c6637440e042f982c60c7c1f7851d007a00b41f587eb06e2188c3108599085a090c30f8951129e179417c85aa87df00f40b1802d063e0fac3f583710a0613d423443278e8a188430f832687d714741e1c03d0e050e6e2a0896886c72a7c2eb8ace864f24442f3890e82c7014c0b186230c3e0c9c1b180cb15a10d8e0b1832706c315dc01886230c3e074c1adc0cb15f90c9e1928031064e0cfc0e98af904862bca19fc5790f99074e28687831be618b40e9432780a62b3c0bec2430d69058e029816302fa15e417c8abd159e147431186210ba2166217cc031005a084c2cb850d0f06377c6f9862d03a62b6457c80470c4a18842ab890107760b1621b832683a700b410986250c4207240e681e70e8a19a42ab417d80a600c4016821315fa2b440be85cd0bda17ac723417d806205f20b1c053006215dc0b18afd15a238642e641638c46187c065c5cb0c162562022c317060a08c2018c0450aee17bc018853f005a084c3128621019614842a885530776079c1e140cb808a15dc06585ef006200b410986250c42058c2ab83bb07ae074c2cb8ddf0652217c44781eb0785074e0558ea482c701142bb85ef0062014c2bd802d062e0c3410887f507ca058c31780ab0589058e0f382131b65047e1bb8652819717bc0188053008a00b410986250c422af4065855703ce15dc6d940cb819617bc548803100a62af4022802d04260eec1eb89fd03d615dc1e140318bde00c40228577005a021c10981630c16047a0b1cadf0efe3b2c36e803d0ad20f941b98453023e172c2d84031805a14fc0438045007a074c033857700620dbc1da837507763a92018c4fd0bde140c022857b05f2112c32e85210aee00b418b830507f608dc0bc833f03ce058c311861f15322c04582887f0b9619f4018858913110cfe18b8305005a0fec11b804505f215dc04386250c42155c1dd84151d4600f428184f506520dd4234837085f3074c1ad802d008a084c19f82f886b71894310820107ae155a19fc577080a0fec1f285d500ce13d4182813f067e20ac542433f89fa0c3424e812f02290cd64158aa085f314fc0e98067008a00b4043803d06de0ed41ba83bb06520aee75885770a19074e32e8521005a14fc04385ef0642084c01e85070a0613d418b8305046a01841fd87f506de0ed41ba839707760ca434d8dbd03a61ae409d800b0517010405d41d3862e0c4c18683051532246c56480e183d60722065c53f064200f44b44045808a00b418b8305019603841fd823703a60f941098db9116620ac20a8b0c81c3032c1f285ef008a2b845778b0706ee00b410986530af2074c5868335156d032e29f802d01c2001404383b50776032a070c0450bde2b84016803d062e0c140708237046a25840e9805307760dbc1ba8ea4842b079c0ac40e1808a14fc2f78ae1007a01841da83bb01960dbc1ba83291d6214342bc80e11619074e01e86230c3e15e41f78b0c819701142f78ae1005a084c0298aef159e2c1c1bb83290d363ac46de850d013f17b40e64087862e0c140118025046d011629f851d0cad010e1dd8328805b010c0168045013e021c28e80e1161a15e46dc88b303a6021c022809f0a3a2b3c01e8043063e00b429f8969153e0c5c18687f50422032c50741d387ca0fec2de882a81c317545814087810e010c0708131961617545804087808603842bb8045010e0aa45684087810e010c070803d0b2e383c098871702b206740d081d313ca169455c41d38baa058e20a8ab08263021c021802d01c21894310831706260c3418281e703d6155c1eb8a110baa246a08fcae30baa2b6a070c575008a00b4021803d0b2e189c34886e301c2047c2e585cf07f60a2c0128945032e09e40ce85b30abe14e208fc045005a010c01e8acd043a192c51b8025032e0fec3fa861a81c315d40438db9116600f4021831f005a14fc4b48045062e0c340708acd023e1fd41088a0d019707ac065411f87ca20aa070c5751b7222cc2e586c11055021e01e8043063e00b429f8969008a2a340438aa10aea36e44598a9d0b961b042e783fb143602c610e882a813f00b429f8043063e169a043c03d00860c7c016853f12d2175454c40858aea1d9a041c21f02fd0116021802d0a7e019c18f803d0a3607842a683b7008a12745214045805a019c29f8043063e00f428d81e10a9a0edc27e84f5026100b6312862100860c7c0168541007a146c28f850709fa01a41f185570bae13d4022808300c6074c02f80b1080e13a4323408386260c5c01e8025032e070419f803d004a065c18f851b0a0e13d40418163080d020e18f803d11120dba034c5410402))) (q (q (ReplayFast.packedGroup 6 0x16b617684db027d16ae1f683a30b4f190c051458585ce04fa0e7c543039d160e12882cb063515b6010856c8afb05440a7801d001e15f22c0c14b029a0adc089457d835a01222b6c229017115961dd832c8abf05440a5814f0f8e1ce404e87a08abb154c2aa82d5098218222adc539083a15cc200823904b6137c05c4539883a093c2b945379b821b5a29ac52d06dd14ce28a850f0a6315642a9850b884615ca283c4790a07135c20244fd85ce1354087813a89eb0b5c09544e98b72177a273c47d0bc112b616882cb04c9122e26c848a85f7030405e84db05da0bea245c2ef0b76184a151c3cf12b9040624582a30201032e0d1853d01960602252c27104c1123e1ef889288eb12fc2194465896a12ec219402d805a2472225c02d0d251056016886e882700b4252423b805a08ea15ec02d057910360168e7c828b00b40a24405805a142a18dc02d06350fbe2b9824f03ef07dc0f043eb805a07840cb819b03ee0a4c18d43c387760ebe1f283b4873b150c28d439382be098a1b1c4050ad10d86314815c86b7239c195434f87f60ee2090c09d013604b2068c12101a21c7432d433f8d3a3b2c29e87bd0b690cd60d1817e86670f946fe4331801a248a193c5790a190c5e031811a8627128c219430d801a139a182cdf30ccd0be6328815a858b0f040d342a9905615e4202421b804a0662018c579043600c2121ceb1065508560f386be83df388c70d41d583de0d5a0e9c01b12410746032849d076d062e0e6818b0145073e03381e282fb01fc072416380ce0792059c453069d027e0128370810f15d436f4045803a0112029c01b0285011600781ad009d00f600786868063182c2d8402f8d2a165a016c03114b2011402983e5005e0dd40168213010e0c9401e82f9077602cc0b1839f0d6e18b404f41638552058a059c087005e0dd401e82f9077601143bc8052807b011418f803d010e02ae28f8702810f0114043802f06ea175c18b83130a0e014c01884f5080e00b411481b901661d8c05585e5005a0114043850700a600c427a8407045202cc01785d7062e0c4c0dc80ab06ea1d8c1f288da826306840bf40b3842a011402983e515be2c1c0e88131034d021e0168045010e014c283803109ea101c059831f062e0c4c00581cf0c6600340e0817d14c9073e022805307ca003c340816102fa2b341628ade82fb011402983e5005e0dd401682130ec602ac4308abd06fa272a055c3750c4618843b685350a6221f2029c02f06ea00b401e808706dd0116017802d062e0c1402980450a22144c28f88f9048600343914045808a18bc0e980530af2073c578404587ce00b410986250c4202ac0be80ab008a00b418b830500a60cc411a8021005e0dd4109830d0a3207540f3854903920be433f88f91be60e8c24686470572374402e8e4883ab02ac0228331005e00c40168213007a189431186210c3e141c27e8557077604b41cf86b10d6e1b7431681cd066a0f8c19981eb03aa005c0b981ad030a1704193837506f619d430589e4866b00b418b830500a608d401783df1ba223e2199c02f06ea283433a85f30b9907560178375005a084c01e86230c3e2a7419a81d50a6d02ae1988053005e0dd401682130c4618840558acd05f20eec33a85650a6226042f281a6866300c428384f5080101160298044805f00bc532432790562c2a098c575026105f62a9817d0aa10b160188af7005a084c0f3820d0392283433f83c1125d0a362ba850c842b150401886250c42141c27e851d051a15440ecc20107c507460188af70c4a18841dd83c10aae0804506402f83a200bc2ad805283ab06142e041d1805e073e20a80448197390436c40af86460292023c279008709a4131402f8086032c0178047054e0c940b18db51cae00b2023c32502c600c402381d315fa172c30580ae82fb0eec0f3812d90d60e7a023c32502c600c401682130f06074c3168af9008e189431083af0aad02be311861f126617b405786230c3e24cc2f6877f1d961fb42d940af806202ba017c0cb005e010a057c1d315f900be0e185030a0e0e34022802d039e1fac18f8397006213f427a8317061a0c14005823500aa017405786330572128c09681ad02fa00ba022c0450059073e01881d48197010c018802d0a0e13f4189830d0196014c2a085d7039e18fc0ec81d1042a0b141f1896707250b1628f83330fb9085618f80870015076601886250c42141c27e85570aa60cc41f141cf80a60c7c2a08031005a189431085070a0613f40ec81cf0aae154c198839707c6007c3e2417d8c4a188c310817d0e8a179c49689310a6621420bec621081a05f429988750bd2212a0bec6230c42267c2f4892882c715dc19f402f805e05f408b86371505032e021802d062e0c1456880cb159e08d411880210b56058c18f8955005d05f6311861f13421d1449941638a0e140c0be838c819715e430585cb005a189c3bf86e30d3a16cc29e8279033a00f418b8305046a08c401081988087058c10a8577006200b431286230c42187c16280cb15b22bf456285cb12ae25642f4890d0a1a073c75880430aad032e0b182150c46187c19380cb15c50c9e162831706260c341828a4f042a15dc01886230c42187c27e84f5064e172c4ab89590bd21a3c452890c864f1894310850d1d620ca41dd83c10aae080450842c586c2) (ReplayFast.packedGroup 6 0x122e24583b68f930ddc1aa462583ce1892245c48b077117362e687c7890610c23e1c4b308091f0615b82648f7f056c2c3853c8eaf1d5c13247bd86ee15ba1eac3d508091e562e983b888ef0f943fa427f84fe098a1f5c54107d50cfe10c893e83af15d419f4147828e11da0a4c14903ad1ab617186ac88970074225441580ae1052270c52109c101160d6804485bf0b7c50544a78a4a129a314c0670c511df62ba87948dd310643be4439879e10e22ddc5bb0bb1077e2a081de8d53008437441bd8a7e1aa20ddc1bd061e06ea271c1fd09c5048e030812289db016c27645e980b617a23b1c29501fd17ae00e85ea8adb017c2b64317856e0c5a35cc3230d711d1629087628dbf0ba43a246c185da1b7a298c4830d8104ce030813285eb14b429840c18a42030209ec2f50279027e296809e8b03018c2c044e988fa13a2247c51f091d058e2a181628f6b149c4a3439d86420e72270c54103fa05c40bb8003001e078427082628f430df41954799863e3aa213ac52504ea05c23c5c6b504c51df627d850108360d141a18523089d1de615685888e3b15e438e477788b20d523b6c4b70c111da6124822e8ecf096430f4763802608340b9475b987a0f9c621474589a6185239ec5050622142418a81bf0a620e520ebc247082e075a0efc1fd03bd0cfe2e5833e8cfb07ac33e47398296053408b8a408e6b118c19d472591da15a2391c315060608d223bc47710ad1c7630585b68e3714fc02d83d7076d1c5622284328e0b13dc28484068de70fb438a46f1897204aa27ac4b909e91bbe15782648ddb0e5c21384210aad194634186508dd70ddc41346e98452065a370c21d0acd1b7e26d813a8bdb150c2f646c1853a16442f14449888e112420246a9879e0eda341c37108360dca32fc3b708320ee232dc609059e196613782648cab1a74331461f883a15ca306c32312d1181615b81ce8b67003c460458d893a0cea2c4c22b04460c6a283c2650522099a276c3d1076513ae27884f3072e0db2271c5410a42187a253c2e302ee16cc73b448b8832119419d8507086511ce0068dce88730a8c26883b685ef09cc73b42df8622054418a814f06ea0ddc1be89ff136614d400f80510096003c0dc42bf82a2052c18a8303017e02ec0108230828305440a58e50826705440a5812380460fec05d411d9c2e0562084c19f0581033655f83791391032673483a0805700ac0a8814b0e9e053c0738734805727a400680130d82000400180cd023a00ac25384ab01ce052c40c88150d0603ac40b402b800600044f48013001a033408e89bb00560c2c18883150606291c36081330192052c528850509fe11cc23b835b0212205440d82bf024611442c682df0af6207438d86048267039c066411d937600ac188814b029a0c543e887d9036e04740c280ed0fcd04760a6814b0fa2054405c81330fc503264f4800d13760334015831100260c54000800302a2052c0738801036e0bdc0c280b9142603244d5814b028203ac40b811d050e39942458a6b09da183440f42f7829603a440641338136284a066c14f029a1e2c36080030296290408a813309560332099c14f02961e643df868301ea1f02066c9e900260c4418584ff029e03342bd82770c121ed42c487c2819b053c0a6878b023a196c38e86590d52195432f8a5d1482052c3cc80030872138c27586df02660bdc06646df8296053408a849d14ae044c153848d029e1e6404d809d1c8e160452646db8a0a13dc295852d08d91b5e31d80e9006d1a0e28284ff0d051b3604d89e68d8300544f446bf86fa0ddc4e846b585320a440cc468586fa172c19586850a790306009820d02ed02fe05f800501811ab6157831a8d47044c25c812e8d2f012402784290b291a4e13d8aac8d1f098c237c2c904cd11ae23784f108d51386149824b030a06fa09ec4e1027d04e609e813904cd04f617685ad027a135419d468d890211e41b8468989de13ec20342098416081418d42038406082418d438f85aa0e3a343c53f12d11a1675886d68d0301841fd83b48cef180c47f85728ceb14b4012853506e611ec1cb4661849e14e430185348cbb14ac28d45dd88fa177232bc41f09a210222f4c01307ae083404843ab8a4e05d2022c01d001e011414d82950bd205d2022c04907560112328c39706e105960008165032d192e0f08003000a19260cb850f02e5191e0fe85210aa919162a182eb05c6058a321c2ef0c2518fe2a185ed0c6a0dbc1b985d3899e174a31bc3c1065118ce0fe85210ab118c603181e28c4b084c0f0461f800a00040f181e102e605dc30f82c90c4918be1e0862b90460cb2314c543039e0784312c2e504960c6a311c4c3025d188625f812e8c3f05dc14c81728c37003c0da81748c330df41944617867610cc23c846c8a6b009429a4035818e00d2301c4270ae517be00781ad0bdd180625d84048bdf05cc16881748a6300941b941f98a4215040fc830903c6000c0bb82d50a6117b603383b48bd700f40d685e98a1e06622f3c419080d179623e85e289bb137430a45df803a06c40c945d98a5a251229bc5370a79175e26884d7067517560f282cb03c1174e23d84128ba30fb41d145cf8dc61b822e6c297014a178a2dec4b507c5042e166810b025516ee03385430a5a00940b1819703c20b8c2d9c2930b0516c60f2858303c1)) (q (ReplayFast.packedGroup 6 0x33619281e70776142427f839907c6083410085490a9a022403c812d133e033441282c189ee05440a585090042100405d40cd933e1e0428b800710da0e6427b8509062a0c0c20082bf046a065c0ce81590582199c33280cd1be636f41d081cb091a0a9c39c4781933e0e6427b85090a36100415f86db0f020cec218848d086e378a3c0cac70de628c20dbc415057104b627f8509064a0e641f180790112080410683bb073213dc0a8814b0a120c541818231025a02e405f8023080104b61cc81e706220c54412812d036e1e02412ca8b0de628623c0c4f70a120e642038315060608c4188830b0f0227245518a2107da087c0cf88328f031bcc4db8a1d04322094426412d83ce13dc284830310da007c00d8769080604b451486f3157d04b6188814b06160c54181814f025a2a8c51083ed043e1e043d780ef100d04b63798a1d04320f9c096410983ce13dc0a585090606053c54a8ac3021221b400e801f00362ab45728769145a100c10b83f10f5e039c403486d82a2053c4364109952a04244ce899f863e39b24cec9d515ca0de416081a515e904264ea8a95155a04241be8af4830f006c0c3499b85d20ae24ccc26b04c5265e26b8468932b14ac2e2499384e614942cf494586ee1c82173c2e71289264623f80fe88df0a1c23787e6832b14ac0ca498f867610cc23c84d708d9263623687f08f8f018406145e589ce1f9c29882730bca10c2273c5e109ce1f1a4c5c1990496066a4c4c1af044a16924c3c29b04c511fe23f8485086119261298648930b36644a8898388fa21424c0c25701c925fe61083e7183d25f623c84bd080925ee16a86088f770c843dd47338a4205ca398c7310e5e071439949798a1e14542a8486985d621a24bbc42507c525d6129821092e7149c0b944a784e6129a4b8c52d019d25be169812e92db045c4b5c2d30c411d4e112875292cf067c7274963850604ea4b0c27d0bbd25762a180670566089c0f243ab802e0eaa4adc2830325244e3e889128c671504319495980ce150c0f0495784d609fa4aac4b50945254e139852502e10596110816492a30a1c29585c68d8f099c3638264929f1ac44a5c6dd10550b5e03182d7022511ae235846908f60dba4a3c113128b0bb413341658352059243ec0b910fa02f24a0c54103c924fe21585728c9712fc095416583e6192c28a851102c924ce15b806303b9192e0f982210c9524c6000827304c6129e2538264925f10c400085230ba524b6175824f063524a62aa8551123b0b6448ac4bd0c11122e28a848a922711e41dc4911896611e426784048ba7174c740490f87820e82486c291052e166a2e9c3490ba610ca485c4d306751806740834508f21802482c21f1a3924066d486fc850314ac14048d78026235a462c0651189112e292844a829318740a440cf803a033a022c30f008912262958488887314fc21c46cb80221b2a0ffc06303fd23fe1908023030d23e61908ece91ef0c7c6f648f1807e21ba476c51d0f3123a645587a091cf2fb40078b2082cb05c40b2817291c7003c0ba48e180be078a340c06107f6008c34048dd8642244a2b8c3fb0ae1236e23c85c491b3150429f8d0891af05d40bb81ab0405189672086248bf3182c2fc41ff8a8207fc15881e291ab19c438e40e3883e095c07148d189b2183a462c53f1189233613980c0919710a41cb48bd8b42166c3e888bc9193150405248c587e60fe420283d3117f12541db487584d221d42cf48bd8906113245dc94d0b3d22e626c86148d030dbc340837285df0bbc2df48b58efe36a410c88408e4f172439348af8c4e1b8c38e40cf8afa033a3cac3bb07651a0609983fb0f2a1a02456c219122922a62bc8d88819f17bc06781ad007a06640ba824905d61ad418d48a78d6a00b2452c5a10b320a74273489b8fa210ba44ac5791ac1112e01e80cf0492112a449c8510b890f861ee83e0861b2cc41868b8c87ff0ffc1fb84048da73ac46f986d3065122461f68dfc85030884140462583421892447c51d1a690a0611382809113034c047411d8342086408e42ef8b8a0bbc26e4887852e178a442c2e7027505b61f4816d0d7921fe28e8cb690fb137c09d487b8342047608e813090ef21dc2cb42d785ae078a43bcddf0d150ebe1dd83af06a521d62e4853c8c4b05643128130811b034c046486f832e066c14981c08f7f06943df486d8096234402440fd88fe03f2435c185009b01340244869849a0c6a244c28703e10bc614385c481f70bc409d404d81f603fc244804c90cf023404884c3025521961dd88a087c30f84202486189a2252242fc45305e9215e28882b304ce0bac0f24851853a178a1adc37d034a0d6a425c14d02a20232422c4330676210e23c8450832b0a1c0ca483f87ca0bd21eac50108d90f2e1e583d490730fe422f84ea90630b8c41848378a1e207a418c2e50bb11c3671882130e1a056a411c4fb0d1219d240fc45b0d1a10c240cc2cf0c11140e0d2868487730ee432f850285030c6c1408818903b13bc2788450903713ec2808450903306c40cc4815984e0f9c6124331803a0cc2404c6090aad1ffe62085cb18791fde178813e8fe310c419d84b308a11fb617986148fd708d40cb420f841e081c18d42a18542178a3f3c28704c51f8e10c81308fbb0de419547d1896612ec1db47cd834209ec0c086710109) (q (ReplayFast.packedGroup 6 0x27403787ce81370424037809a821305440a6875f00e61d0a03cc31106160c5418189b313fe0de44fd402b82be000418a830309ee14240eb840103b208d401580790afa079c282839502d20424163812d0a4e0d141dd86f313aa0b8457241698a0a00ac03c857d0a12075c1ca84f7080207640a8814d145a26dc51a8a2902d20dec10682dd0ede1fbc03789e682bf0c5418184f70a12075c20081d9046a01e40af852b050e066a163c315060613dc28481d70802076411a802b00f215f44e48abf05be2b2a0ecc07902a2052c01082c70175075e03c802502be14ac0158287072606620afc07902a2052c0a6815f004206dc02e80b90176044c08a821307ca0a9c246816081e303c447980ef101903c607880ed102d072602e811482bf297403c81d90a5a009418a830302be1faa0b0c31106160c541818a571c8e293a0afc07903b214b4012831f005615f427b83110616142418a830302c2002c0af833b0866101c22985350cea0dd42228a4f14d6298c53381c903ae19ea11fc21d055102c61f680b08393079c0e481cb04260a9c35f819683b3294c0ec845914d5076628284f708da1424201814b1426157c52b83e901ce20820afc02b02be0764132412d847e04b456942e195ea0b7e28284f70a120d2c1bd8403072a0422163c05d036d08fe0968add06f6273203cc07903ce05440a584f70a12100418a8303046202fc11f818d149a294c10e814b029e07243d788070cf6370c0778356851f1f84123cdab107908fe0a8814b09ee14242008315060608c405f8a1283b304440db41b982960534089409b829605343f2809b0fa906de27b830b09fe0c0c15c84a30e7101e60db807900ba290203cc079142506de03c81b7062a0c0c1188151029602e450941b78046284a03cc0790a5213dc2848099080e0c7c015814b029a13fc181861514ba118c1b583730b8e0cec0028001003e128c0db81130a22097c39e8174836f25a401540798a120c542b98078811313dc27f849e80f30c0c27b861300f2142404c8407062a08c4188814b029e0a240dc87af100e03b444e407986220c2c18a8303036d00ae0a8814d06160c5410880790056005404441b986220c0c144815102960fb42b18afb0d26228a0dbc21d043e2a8a0c6c3f102d22b92015c079062a0c2c1088151029a00ac044c08f00ae02220b4c3e707da28a2015c315061608440068a5100d61414284839700560556531837d1375051e6de8756811313dc27f84a3036d01e618a830b0422079c1dd80750a92153404483df151e2b5c55d8147139a01e4553819f02aa23dc0b4415595ae0634153873904ca123413483a1060a05520c6cad315762b5c1f38e6a80f301d418a830b04220f7c0f383bb0a92153403c8abb15ae052c0a6879905822b4c5128a7507d224dc08941478a0a0544284814f028e00743cc838d0095051e56b8abb028e006c0b4c6f31449051e1888151062a053c0dc804880eb01d40a38067029605340b48115148105a603a81470a860e9452e86b9148105261f88356828f01d4192850909fe0762066c1a503462a1a03ac32502960534185850909fe0c0c06683e300ea0e941d482c680eb05241858315019a153c2a6854909fe142419283e3042201d40c6800302d20c941858303117a1ae415c808080eb05240a8814b047e000c05d831506160334108844d0a9213fc284832507c60eec2828075051e1c8c296852b072e04b40848a39146a28a451e857510ed01d618a830b019a084427f8509064a0f8c190854912d205240a8814b047e000c05d83030ed2033427f8509064a0f8c226854b0a9e079c1dd850506220e5c2f18147025a0b7c294824706fa01d451a4247939227144f08577109d01d61be807516121904193423f829213fc2848325019a0f8c0c6c32106160c0c00587bb075a0ae439c414786220c540df8247028d0526226831506160334108854f0a9a152427f8509064a0f8c0c68149051e1b6c11f428f864225a20a4c0cd09fe142419283e3061615242268005029605341818149051e0e94163c739022a0ae2147c28f058e2bfc35c8a7e858f0c4418583150606068c524428f93b21ae44de424786061da40848a1d146a068c4db410982a2052c084423f864a14143264149819a1534188844d09fe142419283e30a92153c2a5818d0a0a178c11f814914b908fe1888315037e0c942828509072e0c0c099812d0462051a0a4c30b062a03342a68311089a06fc27f8509064a0f8c2a4854f0a96063428285e3072e0c841818769028e04b40a486b905721b1c294851a82930e941b3833a828f05440a5814d029e21643d588010fb2217442d8759105e1874123828f09620b1c20b82e1028e052426584cd0fb60e94429418d80020c8418a830b04220c9417b8505062213fc18a81bf02be063432e860d0bc208fa226c4ff0a120c9406683e306160c54108800f0642152428281510a1213fc0a7874f0096002c33283ad089a0e34306835f06751d3e181800f030e152428284f702a20c2c284814f003e2974204838d0d72014415c86bf82be0992332c00f0642002c1d6843314b9061e1908186819b083406641b78e72141427b814b0616142418181b68c9b1fc452e412d8d7e27741bc8aea82132014084876501421d3a084c15102961932066c079011203341dd83d70211) (ReplayFast.packedGroup 6 0x16ea099c02b07d500b6015802c825b00ac2094111805608ea068c02b05790336015840c818f00ac0a2409f8056101204ec02b0635026e015850f06e613443418431106e1f0a044c27908a6021203ac3c700ea000c1da407587020f1c1da8345000a23ba039c02b079e147c11e834100060e0c1c08439037a101425b85510ab209543014071840a09644b9406f80c210e2036c05d026e24ea015c14d02a201cc520802b002a11c41d6402b948200ac02e8065000601cc52e8a5700da1114440843308a61234088809b025a0992036ca4100560174509806514ae018c52684f70616142427f83150606182430a8235080e01d410e8862805729740a5814d1482044c15b8115091a01b41a582a700560eec27b85090726295c52683a10d6e18b40e68401057e0874509402b89960b7c0158151029e27a404e80e700e101b60638a5301d6114c04482f507ca2904037806500c600ac02e805702a2052c0a6814f01ea1e143d1872b0f260444036879713ce27e406881c50b4d0226520806f00ca018c015807300ba015c001814f02a21b2c188814d062a0c0c11781bf12e60334075813280df03ac27b8509013e132c0378407011104ce3c3872d0f4e1ea43c8806d0d990226015814f00e6054436584531482052c0a6831506060bd41178115011210c40b0813300020cdc1b6413380e60c440a8814b029a0c540a781bf12e603343c3872d0f4e1aec0af41038a5216fa044c14b029a2904044811480df05340a7814b00de03d43c2406f80e60f3c07a8a41072601cc0a6815108e20c440a5830b062a0c0c0a7872b0f3601bc48d409f8996027a076c5270d65027e0a8814b0046114c28483150ae602e4099809901ea027a068c3a31405027e0a5814f0f4a05440a5814f0e5605343c28073062a0c0c01582310f26027c03682c301a212ac257879f065e1e6a063c2df02aa294c04dc4cb029e01cc0a886cb1482141427b831102960c2c2848315060600ac52689bb01361ce420a89e9018e1d543b0873b01da07ac28f876b0206291a04dc07314ba295c0a781510d9626ec526802b14820c541818161018e026c0018111036e08bc0398267050e09e4535857914c638343bf83bb1d9622c40428a66836f05440a5814f0e62039c3a6874b038a1d2204dc073005605844f48a57029e05443658a41063a0c5418181b9054e026c012852d0016005c11a886e8137284c526831106160c54181822f1492026c6fa8e5482c301cc27b84ff002a1394425415f80da279a0aaca4102a2052c02e83a9054e294c01180bb01720f9410984cb02c1050628f83cf0546000c1a241218022061a066c0cd13ba27040d089c481d300140254079879e14fc2a8407587da295a039c2df14ae2904039848d00f20eec1d0807914a201d41dd86af1bbe055419440758a1213fc03c83e314a212c403a407380f2141427b814b0a1213fc20a83e280e30484038806f00e61cba038c151029a053c090878900e21ca204ec0e9013904860a6814f0f1a05440a787ad00da1cda074c1510296053407487d300da1d42074c1510296053403980710e7d01e652080790b02293203cc07914a102760a8814b029a200c3e7806f0e9101e604e807905be048452b81c3036e00ac1e0815f073e050435b80e90c5a395a0afc15102960f9450981c9017e12341098e45121d05060a8814d0ee6223403687f281d3070c0db802b02a2052c1f282c70e0a0ea402e80b90002008400d80e904be091c522412185be01e40e1802b14ae052c0a683c1024101e604e815f093e279c20b854913fe070c0a8814b036e280c02e81c9058212344fa8141042602fc05c83e500360e8c03c8e42828327fc72381cd07ca19ec0a08dc31b5201e40c180f706a915260e18151029604cc01181b7140601740e480bb017212341f282131c8d127e0e18151029a024c16f802a82bf02740af862d0e0d057e16f815e882f281c1c989ec82bf1adc0e18151029a00ac0db80931406174434f8151029605340a7848d022a281c0018005086610dc1958375009626cc3d08a0a813b13dc27f82a70e72127c27289e9054e1ce404e849f000600140af8a4107260ea45268a510056295c1e08a1302960534090c549082e15240a6814f01ce0484036878c8a9305440a5814f0ea2039c39b44cd9c561f8224fc2a7029605340898a40813b1ce427b814b029a13fc250809d093d03a60a5814f01d2203c07387b681d3052c0a780f301d21e6a201c53f0ab10b7e2018a4080eb003403a82de8997160452044b180ae2902226c2a706c1105e3e9806d1005100e52e8393829605341c9407580ea212a1d4c14b029a0ea21d6c58100561b121d4c05d02250e4e24e806502290d9e0fe8732867b14a446442f7843e0aa2063c9e9018e284a170c19f02b50b7e0a8814d001a023a0e4c14b029a0722163c1eb1cd5091e1888315037e05ba066c247019a2aca123c19f03462a6a0ecc2471ca9026e24683a107460f9404d41d78c5a063641e87fd1ca904b6188830b068e04b436a83490a4609da096c48d07760e843588dc306ea04b452941698a3e1562096c12d108e28b20afc4f709fe018c47c84a2825b06341a84109879e0912050c33d086502760328112813705440a5809b013a0424039874901421d72084c151029605343a080a10e7d02760a5814d00e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6279806c8f5f0a1c4c244b189621b42274c51d09d1184617f861085eb009417a47ad856a251a2f2c6450bc9105e14c84168eb30c843ac417d884205f22e9c0210ba50fae02c83ea8f57003c4b847a782be23e2039c53f00e501e628f807880e3005c038475380421d4a32cc2ad0cb1033e00780ce895f120425747a5896e20623d1c579115d13662e284d90b811e7e1ef820d096203023cec22103ed1c2e38587828cc319843a644b181da005c11e87b5071e12c42ab46398c7205fa1b3c01706ce1ed2160c733058117660e081bb05261762332c011001a1e421eec3dd012110ae21586648f3711ec214809e8f2f307410c8c228f2706843a4c1eb0e911cf6172802c882f094473f4415882a1cf420b479189f214041f1425584aa15ca25ac4b5099e027a38fc21f0e3d1e3639c8b6b03422d4a3c4c3f1047d1e1e1f88dc68f0b14a4231836a8f031bcc24c809e8ef31f9c143852b0d691356131833b086214c426a4773899e11b427c84a28edf018c15b836909ee078a3b5c26d04e202723b4c00d11ed17e62bc85f88ecb0f3c28f810909020d223b0c52900ce150c23182ef0b76124444d45bb87f20fcc04f84830b751d7e383821d129619ea3aec29b12111c2e316870a84870ddc121475980b6004c3a288e50bd105be04e81b9036605ba13fc26d04fd1d5e15b81628eab1a7c71886991b521d460c08647808e056a1b3c54106ce12c4323474f84960bac0c282308e9b009429681968e97127403283b307f20fcc219833b0b0611e425f809e8e9300ec6d58e24838f071c41547438be215a23a0c5f50ad103ee05d80fb01791cfe00183b98a460ee239ec19f034a31fa074c00301d11cee12d893e8e732d3468a81a319fd1cde3bb8dc1064d105659e8415165d05f6020817c8e6713cc28084668e6304441a2454b8a961ac2397c3f700460e041b6472d878e027a2e1c1a10b11135613386df0b851346000800309a21354061472b84c61ad635a82668e5314fc35c4723892e072629f84fe80eb0fcc03a406f80de01840e483f5054517361bb877689d3144c288850f09d21732382c5c50b820ba445c46b59316066c35a84a68db70b24012852d1062262c36d46f3867610cc374c45f0882027a017c575005e1df2306c60d04c513d604784f501211b6e35a809c8dab111400a8523066d1b3620d842901751b2e13d82408d7f1f9c14382670dbe26122a7c3770a9e1f2235dc371132e0dba05bc4df016e1fda050c523088a0d040508e8086a30de41a883a308a61234492832a8d6738bc1e8805b0d5b14441da41d984ca098c153827903b11a4e26784a288070f5c2014683850e2652332c4250aa9195602a88728ca70a240d4809c8c230c0414181be85e715e46c942f185e60bc4295861085e30bcc322861511721844278828705e223ec2f141c7838e0d5a326c6590139191613e89988c831fec2e8434f80c20d3a31fc0010c5314a42318623867610c430ec3730d061344259868d013d184e23187f083ef15040fb460d85c605dc0ba82930299180624188da8ba708940c94485932212143b1898682c709940b182668b7710cc218849108ba027a166c49d07a20f1c1e68065087a027c16685b189b61632166c11b022a0b34311437f8e361fd426883d7002a042428f86e9047a1204336809e839f15d42e5837e82c70a440b181cf0c8a00b210dc52d04350f0e1bd83c28b4f10ac21285568b17162c1bb89028b171e74675404f809e0124214838c8b133ad40ad45858782231a2c1c1150b0a04622c0c55f0a1915f61f484348ac70df40d2815b0caa14f22afcdc11d620d542a7c453124e0caa2a6c45301150f0e1f38652875f3704758835307860ca2121c77f10ee370c1d740cb8dfa032c339858704850c0e24e83030675152e6e188488a9300bc2c5409b81360cea045c37701161a2a284c50d06f621c2181c511093a019418145058862124408844ff86760c0e181843289ef0994283802c89d70964149809c8477007411d448b88f60d6424544e585fa0c2411a44e389a2101a265c3b107661444001834882af0d240ab8340898b11ec04f402b805623ea258c2590c0512be25d8421013d12ae230833a894f0b24172809c8757005c012852d032e086c1d5897305d60cba066c2a30a3e06f40668108893f10f404f435d86ba122e20d839488e30f9c10c8e46858f1114163444b883e26020eec30905fa08dc0ee4449890e106c04f441798c6068c637441583422cc2209c4811131103626884ea85eb14b417a868309a2027a202c1eb02b90ffe26a84db06750b5e15b826685630ac416b43eb83ea08840ee42db87da253c1d141b1835e06c404e412b898a0b6c09543e18862218419d43cb9176098a1dcc445066f0cdc21843ad9c7e05fa1d4c26704c620c4164809c816702cc218402b8056129a1c9c02b12610cde01585d2865f00ac453431b805621a218ac02b0c010c46015897c861700ac49643038056244a16fc02b07710b1e015892e858700ac24542c18056244215fc02b11ad0af601583e0850300ac46242478056112a11dc02b0501083e01583fe841300ac1e542038056083a0e4c02b089107160158778837300ac10141b780561ab20b0c02b0411057e01584e282ab00ac2c44151805616c20a7c02b0c5105360158582829700ac31f41458056) (ReplayFast.packedGroup 6 0xb6111822b005a129c470435b861e09da194c1a10af210ea17cc5770af22fa217ac221052b0ab404e40f1804a0bd2044c0890b3a2e72065c0890a26143c28889691715022607883910a3a0224065884b0fa62edc17c8be31032118c00f8431108e10dc3d040cb90e203c41c880890652032c1ad801f10322e52065c2950db20be40d0837d0f42032c3df87c30dae198a1adc329034214742878b1908c610c41ad86631b52102c13c82630c02224a1adc15b04d2098c13284e910e50a567188e4105290ca63e98b8c85f31a6434f8da91c620a560d08647081502260448b9483f703d40fd42938d22383c1be81a50f7e1a12044c39101e2161c044835b08a60a4c0d080f10f46143c13c878b17190a4e07883910b0e02241ad843308a614741498493052a021c5d3429581e2147428782790f160a52149c39101e2161c044835b0a3a14dc149829584f2098c13482950aea0be214ac27b176d0a4e29b80f10b0e117c22d809f072202241ad843308a614742da884b176e375442683c50ce619ac13481e71d62383c348826304ca0b8c3d282890b4e0a54149863b06520eec207463b90960dd41be8051108d16d604287011c8206045c645378a1e03c43c58587072202241ad850388a612f613c87a286b710cc22f845b0a1e0d6c04f84bd004a1e2c13e8503033a069458f838706de107c07c45038a6e2f7c219851d17d2123443185771c1e1a446fe8e0d07ca0eec29a8375081d12f65dc81a1177214745f485770877165c3c18e0f1c821d421adc493175102265cd80f10112161c1c8835b08a616d400f84370a3e14740a9884308ca12f4148843b0a06098a21dc51d02a6143c13482c90efa09dc37b830f1c6219dc21d815c8b6b143c3c5850384f2021a1adc51d173103e607c8050811310dc2c384530a3e14741c8808903420d6c281884b163a23a46ea45038f9a0e42044cb9b086e14741c8808910962c743d08eb1064d02261c8851f01e2140c04486ff1d622e3c3d08b0e8a07140c5d6458781e2147c28e8391013610c4012801f086e161c5db8bad1772140e2818b128b0f03c400f851f0a3a0e442c3835b97a22fa458f837d01960d6a2c3c51d17320e442ba82fd83421b2a148c26504ce1b1c14882fd04ed14f624b8491093e10c21c8cbe107222ed4078853d170a008c04d881908a62f9c2bfc27b0f4514f61c88bb510fe15dc3c18e410c5a2e940c6859d17810e460788025106103c60788be101e20e442c343198f6e0c643eb439181e214745f1839101e214f45f28287100a098c00e826916320d6c3db85631c1e15fc2cb439181e22f4c078858701e214f428e8be30aea172c1bb84590eee04f43538b190dc600741c885b481e314740788b98881f056c0ac853b04d2079c2b582650f4a155a078c0f1081e2e6a29bc3031751103e5c8857510e211643758b96872309e4402413d834a0dec29b87d681e3103c078851f178d03c629e840f0ef2008400e87e7109615ec13482870a3e0e443d78bcd162a04f40d287b706f6198c6e1863b06aa00dc22980f0881f14f420786bf803a1de2207c6bf0a7a1f9c134840f174a0d6c5884561885a1b7c4a8440f8a7a1f9c23785610c420a1c28786010ef20084002851d0f5e214409e840f0b891afe21b85618a7a10cc28e86be8a7b2e345cb85610a7a21a42054877855a017c0fb809c90d314745eb8da910d121ce287833b0dbe16fa29ecb970ac2102c3398dc11d6214f42a788718a3e2e3a29ecb970ac214f42c3c51f179514f6205866b0d22383c3398eb1034214741bb815b065614f42c38be290db019c27f48698aee1dfa2b0c561172d201e40386aa8ac315845d7851d0a3e2edc5d685770dd61ef4229843708622eca430c3af0a19158613c81a110c221a443685610cc6010c0ad486d8b3a2e82434c27904c60684134815b0cc636a42b087e31779218e2bb85968ac336a40bf869d1b860ddc1a985610a752186425857704f20684131885d84d20be242dc4370e4121660d088070eaa214e355854e909b068413d85889097147428f8bce908f147458e483d835e174a418c805050e2f9c13c883117aa20de22c87a2906320141438be704f21e8c22988309067114c3d1483181362f82417c023124120ae219826512d6046237cc3f10df21c1a412c8810e2a114c246816c9043099c13285ad12d92066231809a902f24f4132480f84260382388c1eb0e2120360068800900f390471887508b3b144403188570edd139e21882630b3a0a5c2dc84e6900b143c39540898a1e00943c580890135193e02e80c285330a4c14c8262819709a432780ca900715e43c1446788f6119a2b2c4370ac91f6618087d88b4b06c42d24295852a261a400c3211d8100d61be80348ff7105c13147f387da0874723408f9c0e02fc0008885020a023a3e9c50f0fa510462e5857508211e2e012898b0f160ea23f7c27d01391fae1f38188876f197c1db83d3013d1f961fe809e8fc310fc22e842e87070e0c22d83708fb7068c01d47d984ae21f204ac3d7012918967188624898f150c31a84c709fa0ce23cbc797043a24122cdc491013d120e2cd85a1090625323eac5290fa700943e7c7e70d6b0a1c35a47c3833e1622346cb8303d6305a17ac4b30d1a0bd2306c60d04c91ede0d2815a8b1f163c4c146538526194a320c3ed0c81)) (q (ReplayFast.packedGroup 6 0x1e2a387c3c103d636d40e5870f07b51d5622980f08db309e441980f08cdb03c4281872a8c4b11642a5443587ce10d2300c353021a1a9421b8e3311d5010e0218c508a770b1c39f8600887713e427884a30fc101a635a843a808701a44268c4f0c4a1b6429d884d00d2010c008851f0cda0cdc220843d013e118425584d389a6106a021cc5900d202ac44280430fc6086443b8811168d010e439804316851b6662d868b8a460ee438a888100220284230845d072a13ec2514625909a01a4627833d087614ee4418cf08877118c39a8431087a106c2698948867b1ad462d42018e0a099a034c069109a33041008cdf19c6068462c8ce1064610ec2bb8ce51192132466942018c3a33820bdc57718bd03de0bd815a80d3213462c886300d23314678833d19d203dc43a851d06ee06842a088c90eaa0024345862507760f0436c8ba30a7608043f248699c1e387242fc1a110bd0cf6678831f067a220a034c84d0c3a313c1918703119221fc62c843b0efe06846e18ceb109201a4229827909a9218e426887110d2218a07bc1a10dd603dc120487f90ee21642bb887e910f11cc604486398b2218c442ccd9099233aa434c61d10d1220e43a873290d321a466b48778aee33b243ac57719e521ce2bb8cda90e331646628cbf10e21876231833b08620f844a4861d0f0a250c279801f072d21c62648cc290d7068470e8047048121a63618cf08fc7068410c83e70fc60eb433984531be60cec24683a290c7218c361c1a10fc619ac6eb8e0f054e1b0c70e48638342335442fc377100f0f9c403835290a3192c219484d98a2102e2058c6090970c040e0440b989e15e43bf8da904f6102c62e40a1888a02844408341099e2552423c5790f9902ae18e80aa8d27111444087150d961a4a2e1c2790b85113613c844c906338a47124819886610c4392c48d08a637a235ac6b5110117d617182b9060e0a222f8c3c10da5132610c83e706c617c42f985f70ad213241d145f187ce086423881cd0be21c921b1c2191b7e37f42fa836280d31dfc6d483230b0a1c0c06588cf00d12006219877308610d9600683648ff315e445a47ed8d1e1fb2164c26304ce0b243f6c2b905fe09da2e1c2690b851d8e6038b4708e62e82399c1a108750dc6011876306e11136131826704d211322e2c33b08a6152a2e0c2190ff236fa26cc52702c2157436844678c8a05844a943158a5617042e284d90fda066c399846706291a463c185970ade38c4348843710ea056a3f2c56b0aa917ee132826309060a9c2ff85fa84371d3410d821304f20aa43d183e510bd1f5e3b582648087067c3c182411c6209e402187b683cb00b40f241c5838a0acc43b47d387e2087c1d647cd833e1dfc2cb8da91c1e0b860c0804705c11f0e292827311f6099424182e30c0e138415c473d801e00aa393c13d0e4e0c62308c611114917ae0d6801d0bd61cf40c946118c2210ca35ac46308be116c29184450d961ad404f479b91d21bf23c6c21f066b1e8445583348ec71ab41b7475b903a2522386c2a90e1a1e0a2d0c523088a1c5444085a1099e184625b84a2859f09cc29288fb0906184432982cf04c90d9618f83648e63087c710456186761584218472d8eb60fc41f68d7c898b133c26242c587ce0b12356c45b041d171e0f585048b7f135c04f4539870e027a20dc5bf110e171a1f9c2550ab105a629f816880eb0e041f980750e02106a27ac5390aad050620e8427028113b62918445110204441a044298a3e14fc03c81bd0e5a15521a1c51f0e950b7e02d844106860b7c36b84f50852107c356834485bf10f4220833b05be13b4088841b8a220d121a1c49d06060cec39884ec84470d0c1a4841b04451d2e29f89288e730fd43f2472d85b21db2380c00100060ed428a836e8dff187c0a042ad80ca127415683b2819b005402d80cc8ce3124444144bb8882166c04f86710675127e25d849e8df70cec2188499093d1b96173813a8daf10f42cd45bb8a5216ec177460180221b921c6c4210719132e22d8208862b000418a43b188b6117c1e6860107621444265460188b60fcc37486008997117c22d83cd0762145426583810dae2152265c45f08b60f34374859b09950ec603a859b07611bde030859b013e11941d9438b802620020a6c14d02c50ab61fd874a829f018401180fb0f360dba0a6c299055a0acc0a6814e8097004400d838b01b6012a36bc00106891b2e29188a5096e1c521a3c011070a0d1a35ac3811d020d04000841910a91a9e07d80e512720c0448f43cd879a1cb234dc2a70e0d1a662eb853f076e1a641da428180ca0f4c29f806505020ed21e9c53f07a60f2425a82de8d330fcc2cd46858ec6261c07f4671899e135c1d8466d87b20e2c00882448c8f0dd4247454b8a9624d2078c52d086203c419d463b8a561cd423180f10861075e72081d68587019424e82c28b0f1e3439c8587034a34a2300c4330b37125c2cd45d787a60f2404f45b7895e10ca2dac27b108219c42db4587833e1ce229bc2170669141610c8dad1c4913a617582e3128106ae0d481ab0139129e13e886a889f07ac71886fa881f01841e78765037a0d24336806f089d051e1968eaf0d3609a40a343db82ba3abc33384371be624642194391800a1ad2115c3db002a3a2a111c5110bae100411185050865088e3e88481013d) (ReplayFast.packedGroup 6 0x7962a081e48edf14ac3f242f5844e0bd2374c43d0dd11bfe30186fe8ebf14b43c543b78a7e0eda206c4cf081905a61e78168872314ac1c844b98646002a216c54310d90f1e1918e5e858310b41604075878e01d2085c4b90215077613b82d103b91bb616b876f05d60da22ecc3230b3a1c0a2e7cc7509d30adc03182d709d21b1a2d2cdf3064d13963a38112897f12fc63f40b187da02c43fe875e896f0a246e94235896e139411a8249101112de3a685d90612094440444ad872e11941888556872f12b4101821104921692188c4b7062210ca07cc39709f6173c3a685d904a20c2407c45cf872e13ec2728235049203e630486ec81631c742e780b081d303e4132896f132203a408940f9850609f415781b101f11e0614180250a5a235c132897b0aae0cbc063874c897f009431d852d0e5609e407884530f4632e2253c0f108b600942968855084f1e0424986f2882f0a0c012852d072e13ec210842711ae09944bd86ed065e105c3a6424d8a5a0094395828304fa03c42d6845f08b60e1c04f8493086612fc08b8583055e06dc00185a5049a129a46bc27d055e06dc304855704a209240cb442f813e124c21784bf0b05234e24988d288eb124c23a8582847f0fb411f48cf80ae13bc09384930b05232e6fb839e918f0fdc42a48c596821da45cd48c3977611cc5ad48bd972e11cc59e487387be21ca029cbbf1a86014c5af48bb8826232c22f80fa90bf217c59d48b996fa11cc5f348af97ba11cc5b948ab978211cc5b048a780ba226a451cdb90b2e36f47078710848b0eec12243ad84320f9c1d647e987ce08643f4485f99421da45ca484d803601323e9c67f0cce1c4204bc3e7012e217a38cc84d1b823ac43e98718909b067c42640f784f2099c13182a704d203dc6df46af828e237c357489d84320cfa44dc31d1c69226664a8b9300a62ce2357c90f0d5e1adc707862d0e21224e599801f190d224643d8c488fa7114c49387dc8c030de41f386008107020c3e9867308a637cc19d848d0ba1138e23187350c2610c428084e3128522366fd818c910f147c1a04885842e06840ec813104d23932441c21710ed21fe13c82690b1120b61f8882d031921de36789668f93114c3e44035834600d243ac379075d097610c878f0ffa36fa0c6c6730cfe06320fac0d503ea0972439c2030121217e33f86730432369c3fe8182909b199c33982e0848b0dd4122444d889a0a3a418c2a70df10cfe19f89668f9f086440847bd803e203219fc269067d1b3e13481d88d1707ac418815c878b07ac1e2456d80b2316a205c84d19de14b466840b3998a016602180590a5631440598059008614a4205868b02f5102e62a8c5d189e01640218c5910be14a462b40b380b2316402185290a5631746278733086a333a02ccc590086102c62e8059016614b42b68cef0aee0f9c67d869305f6339a2b6c57900b10bee1bb8600816715e4668405998b221cc02c843519dd0166439840b18ba313c0218c590b2e36e43bf8e0f1b7a38cc6e1805905f602cc62b83c30a1e1dfc6e18db91c66145c59687bd002216a43678c5311822faa059cc4f18ba010c62c81a50a1e145c059801118ae1ef43678beb11821c4462940b38fd62d1a02cc5970a1e02cc667805906fa069414987ce80b316145d085170ada2d1c34e800d00b23352439c40b008614b46284869864e37043f5484f8782230c487484d8a5614a466747cf8d2233b23dec50f0a2e2cb400886cf17d611cc5c440b386ee14343de83e71b8210dc059414783d60f040a34763891a0a9c3f94725826221a4335465d8aee10d2243c3e7090d079602f81c503ca0992317c8810e4a1c522b6c5170ad9025e6e08df3012d18962bc84348adb16143b144a583ae1e0a243c62f086e206218ac3c10c490a860f5884e84c3171c0f5844c84770de430041db863a0a1c243801d100a066c0cc865d062a089c11d81db094a098415087af09e21852243c2870f9e098c1338201000a000414e853105660bd40ca81510a223a041a48421090e0e5202cc05910510cf622c808683e31aa40f883f713021b042b640899b8237cc3674043811202ac02187bf18c20cf40218c5918a621cc010884c90e71cac13c883718ad0cf60448043067a316c01280f10e56114c13c887198c231740438c5e8fcb1f3c003865c82671504010822900be07c42ea84e9026502260448c5a8f7f0a1c3bc846f04ce00743df82b88f8b15dc2be408981120c8c02182870fce1de423784d504ce00743df82b9040223244c147bf85fe0c0417281c103291c8644f83a28113316c0448c608d3b1e0c316877f0dba0874383889107da1d022afc56d0452017c354825711e2002a044c04318b202242bc850d1b821f8c17dc7eb19bd022662c804305f60c8c3f28801086e1a742bc88c90e0616142b7855f0112162c02c87c48d3b316434e85790efe1ef439086dd01623352390c3230b0a15bc3de837d0ec51a761918ceb08b21c842bc83270b1616146e08ba50d7a221a2e6c60705710bee6608cc70af214346e087e30b9a330a01bc03701ce028a06ec45f08b6027c01286ad044a037417d455f803a162c3bf87830a1a157c2b7869d1c6233ac67687bf168d218e06b80fa909b15e4193877f1b821b7405887eb180d20ce3c18dbf1c620a9c0ad826904c11f9602187e38db2))) (q (q (ReplayFast.packedGroup 6 0x114c3d1827904c6099c36d8c0084670a9c13386d91801032e08180cb050208cc17b849d055a10cc2168735077610dc6878d17065a3ac40c642f78196313a119c10302720a042d185cf01dd04e609c82e70b6204fa077c27b0af205e410f860b1c3616d433784531cc20cec218848d0bfa0a9c13281630eba08cc3d980ef10150a06065810305020bdc6828735093a314217bc10301960a0467f83271d62159465e42818206032c296802501e21cac181845304f21e8c0128779199108de1e98102825b116c14040cb8206032c1b582f70a86058c376812d056633442a186ed19f2087c098887b0cd6079c70789591c3a08dc134830f12c90bde1b582f7020612bc1e98363110a33e44418629003e2d221b1c34b19ba118c3148431086e0d8a257c0cb02060f4c628436b8206113c08180cb05ee12bc0f7857906d631422e7c8d11216183a2b2c49d055a159421943d3893a0ab4032833b08b60f4a257c579034a12ba26ec49d00ca13fa257c36b19950bde065810305ee12bc2a186ed025a339a257c4af09ba18a439a801f093a2d144418ccc89bb34ac4428d76895f352439a849d19a50bde065810305ee113e0b1842d054e123444b42f785ee15e43c181d718ed0bde0d28d1c8197040c012877901e2116c22f82f7083a0c0c012852d063e337429f86990a36016c065851d089e20ec67d42f7804a14b4395827d02c60bd40a24103806e040c60a8d1305ee340410f81a51a36118c3148431003e10dc5a783351a310bde01b852d004a1de4078872b0a06346a081c03717ee016425782f7006e13742718caf08c610c421b8735093218a400f821f0206173c4418b388b9f2d7419a8d5689c700dc2578c7a89bb35c46928629043e007c5b3888312ce350413487c085ef12bc01b80590b46137417b8c2089bb00dc0d28c7a897f099c16b82a70e0e347a257c41d004a1de401b8cae885f14b4336441f806e2fda20ec52d0fc5106e25e872a875735045ae879b1aad0e9e0a2814b04260f94154430386060ab424e80f10f3210cc22f83a7095e14d21b5c49d055a0eec45b412d8a52118c39a87610862125c2f6836b128604b21c0c52d004a1cac1d582830355045e08b8266862713ec40d831285df14843d541178b5a045a07cc5f50fda098a051c33b0eb610c2034c52900d214a423188810c521cd42188005093210f4217841b07021e1430a82ef05fe178a01bc0a3073206c407c80370146148420f80170772107220fc52102f2054c20f802b11f609cc13282a705c60a2414c829712a6167c0f381fd086e12fc7588bf311ce1e845fd44bf8cfe072c5f8441f82f20e5c5f58bff116a13a45f8441d866e183421b826917fa2ffc0178bfa872f15e42bb8c4c848f19cc33f88ac81f3028c1cc80f9036318fc015824681f300dc07c81b10c3a31821c3c5771af102ce2938017122d028e1cc80b30a52118c39a8431014601a424c810317da00dc5fd86c317e1028e05984630732091c44084310e6a14a40348499090a00dc0bc8103046618a400f81bb01461e5c2c387a901d620d2051c4630862121421b8735091a18a41a58363042e0fb40514363991a1e34449424788c614a4034843109c6202421e82ef0836178c17f84dc81470e8c3588e3d014603d407387b08167091c1b18c1b0af2306c01b8179073222d460884e901650d8e1238bff048e00dc1cc805905ef15e413d81790efe09046d481a1108208642748c2a842b1f0410a8932849b1a4c22286b510da2202123c037048e06c401b839900b205e427441b183623242123c0f9006d07be0eb8802834b09ec0d241b1842e0fb41b1888d046a17dc3168e54834b15e40f741918af215dc6b140f987da0bda01bc5cf0a5a009431d872b050609f407c803701d3091c1678466806f173c07c8399006e03c422d852d0c761a14012872b04fa0a0c22f831f0a3a23241cb80e90c22110c04f83870a6a179c20f841d0aae014430381b081d303c4012852d0e5616b413e845f08b6234c198824d013e14d420f80e8806f03e42e784bf063e14b4464851d0d6a18ec012872b04f203c422980370f462ffa01bc0250a5a1cac13c80f108a618ec3d18c7319222d0464e821d07da0df40d28691046a18f40c88036846b0fb435b86e70e86174207cc5cf004a14b4395827901e2114c31d831f046a03e2344c745018209bc0d540f981f20e6e1cc805881f3173c012852d0e5609e407884530c760e6418f80f9046b0e6c3d18cbb17fe32442bb869c81f303c4012852d0e56117c07c824d0a6a101c2f38689083a1e0207cc0250a5a03c439585d90506117c22d82350a6a129c07c4235880e179c344841d046921e60b2865901391a8e15b8063062e196435145cf8732173c294806908c610c439a8499020612345f78c7507da174410e87f30d6237cc36e850d10e717cc2b4486d88b60d7c213885587b20d022e7cc5119062fbc05885ce90130cec218836b096612644a1809f07021fc22d5c21d0b5518762a086ec80d301a430e47e58af2348a298c5770af234f2277c5791a09040e3e082d70a620a1430a810285b715e469540b181620874229887905b512ee21e84ba811f0154047447589de11d23ecc01510e5028629180a085bf005416f4343879e0d0a365c4450d9510a61e784288f17092c3ec431189de0c42207c51f081d) (ReplayFast.packedGroup 6 0xbbe04d82ef025a0a2c22d845f03e213a417bc4110626027c18884650c6507c622f8031063e16cc01188f50a5a08a43af832903e2258c2d742ef8062026c177832905ee0bf419d849d18f50bf62068c7a85ef026c018802305de0ca418f88f503460bdc298858517190bde0188023063e026c47a82ef1242003c194805d04e623ec46982650dde09e417182a70ca60a244a9829703ce264c21f820f00da0a4c2298c75039619ec765871c85df026c17782f7083a0d7c1e58c7b01f7117c22d8031004601841fd88ff0dee0bf407d84250e010bde04d839907f2114c628803100460bda177c09b05de31421edc40d0b19068e0d183da881b117c22d803107f6040c37b849d103610ca1edc12d19290f2e09680a286bf09cc47d852504ca120c17185cc834700c4011809b06be0f6c02e83cb04f6068c229833b166a1234249840d08360a4c1f287f108260db220dc3a319322404358429388620cec018802304e610fc132820f013e13f4366836c83470d7c20d82930346326220dc3cb1669104613984e087b7026c1cc83f908a60f6a1fcc7c301450f6e1e5835f19322d140d1829287a70c3c11843cb87320d7c018809b001e20bc01580a30763114c1c4c27b10e10dbe322828310f10d7e018809b18aa31dc194c0230a5a19143958753036e0a0c326428b8062008c02f84b9067610c431184b30a2a1bb41f084a306da0ffc145840c813704b404d42fd86b20ca204dc09b00b2094637685150bb104e628a86ec821f00c4011831f0a5a08a43af86a90abe21bc36082511265026e09c810f02f20ab401880230afe114c19d84310136188c20684b31292145402e8921003209241488451056a0abc27e8413096e0db4187861f046202e403f8928855b00c4011883911fe040c00c80f90b1a132c156429384f623546ea412980ba124c15781290231043e087841d18c5043e09c80310046043c1fd88390206053c07c82c3093a0ab42db836e81f303e4148410f85fa04e41af841d0712016429887830b2e38c459883b1021e0a4a1d8c1eb0e1e1c5c6994293976e0a4c5da410f8a6214346f98eb10062008c14882b5055e12dc1878231021e0cec218848d09fa10dc32787a107ca0e8c699410f8a621434758810f092610cc21b87a118fd0e261af841d027200c40118c5100ba248446980190492234c08742498062008c19d8431081a10fc04f820f01ae02ec17384fd0d8d043e018805d0046116c22f86ad013e035c05e80bb05ce1b1c118810f020a09242198093086e0eec2bc88a086d700c4011852d0e560a0c13e80f108be116c02a834f057a080c18183130cee0c442ab40dd8062008c296872b050609f407888d301ba0d8e0db87d686bf107463b434f80620154011845b08be1ab4431809e865300c401188ba8607008c112878b0e990bf6018802305fa10bc67e414f8062008c41c83fb0a5a03c4181867509f6053a17ec57902720bf463a80f108a61e0c71887a304f2098c13382690db61edc69042fd96a21d54018802316a20bde296841a85b7182c10c85b4850315e42c24139827200c43b48281025a0b6c3fc8bab0af2161468442db8ff215e4096803100520c7c3c18e4105b616144458d56825b04b401842db911622aa140c1390ff235141948d06849b15e43d180470cf904e60188139025b018429f812c827300dc01887690272347c5d88d01036307ac2bc86c8827300dc1268281027206c40a3c3c1028e07ac387843707b614c421882690a3a116c1e542819a3a33fc0f582db0d91093601880370ed22e320d8c4ef0b0900de01880230a5a03c439589890cee00dc22f827d050613ec25641398fca1612081c139020504b6018802307f61ae409641a5889602e209cc8d300620b0c24e82ad006e0dc45258432820704e4081415f836638ea01bc031004600da09cc5150062008c03083fb025b0d3c1da849701f610942cd845b06da0e243fa86a6820700c403083fb0d0215c4288845f029e124422183b30982229201bc0370c4503be29f86808197008c463403788be116c018853906e100c60af80370062058c216812d054e123406588971819032e01b80cb0062057c09685cf027231440778c608063032c081803102be0692018c15f0f8600c20d2c17b18c2314445a8c528197057c296802501e21cac065845304f21e8c630415f806e01d4018852908c618fc39a8431005612442dd89430c2504b601b80670a8600c424e82ad05861ae432f83f90b06130c04f815f103d040e01b858d025a00da074c5550aa2082c3b640cb860600de20f80cb006200dc0d88cae8197069427140698c8a03a2018c0cb00ea00dc0818031019601a46238579182a310c17e8c208063040c0658037006201a46234031820600dc065852d0d6a311462185cb0eaa00c2081c0cb00ea040c0658037049a01a468d4103819601d408180cb006e01a41268d8d046606846c785770e6109360d28102846f0e3c4bc42338a461ad422288810d96116c22f835f10aa027a081c0cb00ea00dc0818069195d01d603a83b10a7a0cea081c41d0af2032c3c1862d00b200dc3058d330b4612fc13c84111a6a223c12640cb82060f4c08180cb0466303429484630c521cd421880050922125c2dd89430d3108ce08180cb046608dc2278579116a300a119c0cb046e08cc44b848d0676)) (q (ReplayFast.packedGroup 6 0x7946898313023e346c14382d700b1047e2bc811f1a31079663680970a8610b40b1849d091a0a9c36f81e50a560a1c3f389510ede163c10041f1812e122419a8d1b1a2615e416f41dd84521bb416b87c11266145414180c70d5107060e08c6d012e07c41cc81f50c5e016403182b70f82141c0ee41e5912e33220e0c1c118da18bc32e8c70838307041a580868383025c02f889b038209f40f241c1804208a402f82d703260a643c581c0869f12642004347821e0c5219ac54300ce257401088dd0452131c4ac83690baa21f41fa825300fa03944b0809c86530de44304315854610e4214814108110c4e1f383f118290bbe35586b70d3e0d4216dc579046711643c34097812e3192081c3790b01025e04b82db18da040c177823318c60bde128889f10590bbe1f382ef043a0bdc188c28705fb099c15386f901ea062a17bc0b118e50bbe60982ef0d7e180459142ef90d2306a04bc2db18da040c177832308e60bdc04b8c63171609441e0848d0b89025e17b809719fd0bde191847318ce0aec639831517150bbe6338601165d0b6e16d8c6a838f11640e342df88b21bac68c42db98da021462742bb80421de2156c32d06ae0eec1f283b285271274219833b08f211b426b872885230b4c089428b88a6216a140c76b04c5029629f80a484f7000c00084d10dca030a081c10318c9092623086fa84671324607410398da040c02c8c6d03e207d440c862f04f6123419d8453049208cc02e8057054e208213dcc6304a30f9c1d186b11b5211c43fe8da4849320641a58453058208cc15382650a0e20ac08c812504ed08ce42486a51b7a073410c8c6284470b0423684db022907d663681f10c5e088c3f3846f0a560a1c0fa422398e607c43128c6c841f1de43f3846f0a560a1c16381f584020a7413b41f1820631aa0e4c45904f61fa20ddc10f079e0a8c0de842902821b5c443848b0861068e03281bd085212540a086ff04aa0c2430481688207040c63641578af2116416d41038696040c627414f87e21b82087c3cf0e7e19c408740f980b603e2081c065093a01d408141478a3a09b42ed843f0b3d04b61e781bd0872128427c84fb0fa2055a087c4ed054503c61bb80f10dd5021e0438c6a81f7086419a87db086e19cc2188dc10f91021e627808718da31a424e833b08a610cc21b806509fe10b407d810f025a30644168d0a825b04b441688d8825b2514609410f80ca1274081c33b086603e4166882b07660abc26b86210b0503ee6378075093a0cec2298433086e25146334075893a10cc19d847900ca1104166807481f30f4400a82df04461aca078c92b0add037629f80610e72175c1da40cb80020014151876506ba0422043cd01197a340c042c065093a072203ac739076501a637a8b94809707ac38540378f0616a4316819d006d010e02e803106e602ec09b846a806f203c3a640318062008c3148031004600dc03a80430096017c25c801700d213a402c4069821e03c2025c0370096005c018882f18c200dc0258527002e18341378381006220bc628827b0af21e3c629404b8062008c01b8143009601a4119845b084e13ec1fb80cb094e0a4415782b50c1212dc18782110a6501a601884310e5e10f4213404b809600dc11980f88097010c0188023006e050c29680f10706032c22f84270de61ba425a8023047a221c00183590d4d010e0188023006e0d1c1c28441087a1214107804b0dd20db201bc085006e010c0bc84e918c1010e0218037025a0a2c042806903e2320a034c28b021e320a021c03704a204b4018802300be12e40078058806f010c042803100460c7c01b88f500d2327406e8caf17360f0465c8b41010e32ea06ec3db01f60f2a034c031006e0214007882f18c100de0218085006e01a46398b410f9a026e2bb8cba810f0aec30c4069806e01a40a782ac80d301a40428c831922021c6398b9b0d5e32ba043c0f108be116c01880230a5a1cac141827d006e010c15e836b0406105c29a837107ee049c18880930e76155a01bc037010a01a40188769013634146918bb90d5e04b469b4069810a3272021c0310046040c043804300be0a2c25c8069021e00640dd8251069e13ec2218311114a139c288885704da1dac1f7802d03e901a62088043810e0214021827311f6099413c82e300d20a2414b8c83132610dc64e8cb90f362d02034c27304ca23ec171852d00d1010e08180870062010c00c882f00b1010e018805500d6021404380431906008c0a388d30492116c22f86ad013e035c70380bb04260b9c36382a71922073433d8da9192232e43ed88c48087040c29680dd0085021e39e808704a2051e0818058810f1cf404280310ed2040c01b808701372e6c6488cb90f2631ca043cd231a5634dc68281471771021604d808505de05e4274812d0516117c22d82f6810b0bf4177832907b60a4c04385790f061dfc7208ecb04f60c4c0428453086210dc45a83aa810b021465540878062008c149808708a60cec3f8848d08260db41f285a50745021e0d1803100460c7c04d88f505de09ec14080868527026c018832900ba234c011831f11ea0bf447d82ef02f209cc13282e305120a5c4c9843f041e01b4281829286530bbc04d835f0796114c1af83888627362c37e8b7485fb0bbc018809b001e20bc01583b10795021e5cb80871731) (q (ReplayFast.packedGroup 6 0x1e408080b10062321a080c063056e0b5c3e084750a0e0a0c07381e50231039e169809d01970fac4b7407980820e6c025c04b008200c403c80cb1afe1f9c29582870d7e08041348b6f0b92158c6be40cb80f2010404280ca819b0cec219847908ea1f9c14382010b221142065c03101961efc67740cb806205e4216816300ce12742058cef0fce0a1c065820080f3012c020807b006201e4042821d0af20aa445183e50fea2e8203cc031089e168c03c8579093a0194219898f086e21941d9404b808200c402580cd1aca083c6bf40cd80820334161849d0866039c3f3846f050e080414e80f38b2209da073c49d086601940188d6b131e0b341d940cd8062337c67787e70d7e0e440dd40b7806234fc1078d5280970104025807b8062327a025c085089e00c403c8cdf01f215e40258ba080f300c466a404197f201e4020807b0ada32d414382d703d2322a03dc2db008301e4020825500f6360c6bd8287034608e467482d70d7e08041338d4d02020a9c10e818b01ce03cc3dc407b804a0544020c04100f6068c11f80cd1a9901ee020823f00f215b40f18c8a808301e46bd85a31152086c3c1819d1c6205640ad856d03ce09a40de80411aa901e65fc807900f60b6c05b83f1043a0c4465a40b785b602dc0e3852b050e07fc3f386bf040209a45af85c90ac635720e3c7571ac102de67a81ff19ad01ee05b807b038e360c14387e70d7e099c1348b71054e1c1c33c8e0f0f6e36020e3c02502a31de465a407b84aa01ec6c18d4d050e071a065c29d02a101ee01287791ac201ec67a40b7816e032c020c21d004a14b42bc8215008102de1048575046635344ae85430f0638c467480b706d2181424d82210fee079c1588228846714b4145807b191508262d182090a22150c44a8d4d1abe086c30586270b2e06743898e0f02b609a42fd4209841208cc145420984121bb46a6420980f608246af428b99d200941d38cd684ab14b42958d82846714b46744229813a057413e82691d3502de2a18369062e02dc31a415192ba150c0a8421588a620fc15442098a7e23b203cc079192d07fe143852b038f019c4ae85430402098c133829d02a30bd40a8819481c3114c341407980f203845fc81c719160a1c0f4c21d07e20bf20e3c1e9043a071c65a41fb8aee076a0e3c3f1038d07a66b088950465076e10e83f10f0607ec3c340e180f21504376834b01c215b209ecc43027a2c9a096c3f106a501e603c8bf8819b200c1548e310426085467440cb843a15e438582a903d60f943fa8bd280f301e4066852b050e032c6b381db1af6353410e869d046a18b434d82668197033403c8d670d7e032c3bc40cd819a01e40968d7b1a9a08fc6c1412d819a01e46bd8d8307da0aa467482130a820da2066c0791ace360c0708d4d0af2012c0668bd281c3150c033895d062a04b43ce82b70fad01e6012877900f207a40708d6d1aea08fc6a140e1804a07fc6c48d61043a15b434e82350dea18b40708be483ff00940ff823f191507fe4548d5500962f6c37a856c83d301e40f48d6d1aea15e410d878307da067471882a919c2056410981f183ce24ca0f4c52d0155078e2a080250a5a0adc03181ff06d2078c3ce8227065e027413e8e9a837b3a6c0c2893280f3009429680790faa35d42bc83a70436182c3bf8d43033a1b742d4821d0ad211dc5e5407983e214b40de404380f2050402141e18d3e214a0eecb270fd62caa0dec31f0a7e147c1e7807300f2164c3a541a387da30ea0ccc0610331066e19d828b0865066624e88d30fc212ac39c8209076504ce030889b037504ae751861881d70354433406d9aae0c645ae406982561cec049404382d2095403c4041897a0662019c033006f017c114802103ba04cc28a833903c21754159887d04a6027413e85df0ff6064a019c06d008231b4645856d008232a40108779196a15e452d8a5f0a5a0d2c04c803703321e0c10d83270c4e217c03482790c7a38c40ce86e3192e1c740ac80eb0da6115c22a81e900660efc1de8ed080830104021406d9942066c036856c833701b4010819b0ef2068c02e889b1ada36242bc84590dd6361a0cdc06d004232a43bc819a8347068c2868dc10fd632d20cdc1a319620f0c59d40a58f462f7a037c321014901b60368ce903360084037419b80da01840de419983360664109819d106506f629f812d8a3e04b2036cca10042047c036806f8ef201bc0d1c579196905f62bc8d9080df1de46588cb508b21bac64b406d8a7e00843bc806103da229c28f81bd08720f3c15181a300da123424a83e500de05f41ba84490b3e166413485ff06a61a843528dc31c1e398417987b70efe15e45bd42f38bf2364216fc57705e509662bc8be482fb148c0be41af92ea08440d7805083eb15cc4bc417d888e0d02036c06100da0ff439c83cd117d01b6030806d079a0ed20a5c37706f22dca0a2c0310525048e08f8c6d006231a203dc0250a5a05142a1895d0c0a052c110832f016e3a6c15887ee808700943bc852d11fe15c41fd80610a6a1cac23d86c108d20c0c09184cf02fa0eca020c0250ef2017418f87df0a5a15c41fd8535008611ec0208469093604dc036807b022907c6012852d0cc2096433b41e58932139208fc11f073231b402c861d012d047e1a5811f010d07062bb8102823f07040f88c6d012e) (ReplayFast.packedGroup 6 0x42e62a816702f2042c62f416783822cb2085c8fb04e6099417182b906120c1c16581bf04e900d60f0863d006903062bb8bc2817f15dc672404f838e321201ccd511aa600bc6a74027804e00c40534027802600ac191879f004e11cc02780570952233c422848d017e1d14060820d033a06cc0da803904de027404882b50776099c13c81810ce637cc1d0808b048102fe009802b064611cc467884500ae00c44ab8991012606e405f826504de07fc04e816701be02441148050817f0abc085809d01be1b12049c28503f5013e3cf80130056049c013879f002600ac01889571322028c22e84610a42030410682bd04de013c10d80bf0126145439d855c809f06e4009816f03fe02740b380df009e0014433422988260e32110c577167d086e3788850824f041c01887730145041e219881d01e5009e290802681d700c44c640bf814600c417f80bf0ee60a1422e821a817f0bfc219881d08f208840794027804e01543cf8013005600c4306826f04d603ac11481b9013a05cc06a86550496049c1ee8845020e0d3c05f4229802618341358179045103ae009860d04d609bc013817901d608a618081bf0e8903ae02a8013037203ac04e4221850a086e2f18200804f1484018879f002600ac0bc860d04de1d1410688fd04ae086c0188179004e088210dc4330862133c01384a30de2086a110c0a30c96210c10dc465012508560178c40804f009c491420f8af22dfa104c39705ee022a0ffc09d0372057a0f7c5270c1a09a419b8437005600c40ff8d8503de30fa0ffc577122e1ffc2a441fb856a099a0f8c031192507a65c281d31749079600b810c83c7245c5fc41dd802e0ee2057c53f058602ba0d1c3770345076e2bb8c3683ab15dc6a341c78a1a3ac43bf8dc30206153c5b041bd85660a520ddc4f1099e134a0d1c37916c1062e3378dbd1b4d050620c8400814f05041c587f5014e17a20b6c8c3184505664578c4282a30f9c6a04149886a35020a2c1b902e505063fa85e90cae1c6a09ec453104d04e62bb8d58823715dc5eb41198aee2f8a086c527048e0f9c6e08df3073e09141a94101835a0b3a07cc0310d75022e2bc808a81eb00c407c40f38062185a073c05511110336018898e808b0114031404b82a6012a020c153008100ce0198062816315e4386407380e60d0c37f804306122452055c4ab0b05026e08f8c6880c7048c020c041009600c45fa80410096018c35f811908a60a1c04d852b04ce1c142e480b101e604f2031c0630082012c055809b010a033407380f5188e1abc3008b8706622caa07ac4590af214342cb878302061dd46e08e0f0c5a077438883311701039e61886251871018e0208031009602ac04d80850646039c03180f5185a167409c870281eb00c422c83270af23704375872d0311018e020804b013600c46208c2505ae140c03140e7985e30c44348c3881a309f414040b7861e0342055c0ab0096010405b80cd01ce10d4317839681cf311c2bc88a30e6e191c5c040cd8082012c065c03117e902ae0258bf1008201e40558058816f01040a2809b80962faa045c5771b1d01b62bc809a80c70cec24c843109660adc16b87c100c601b414187470ed6032c089406d856e0b5c3e080630a0e1d1c14882768097012c020806d01160a1c08c826708a620c2045c06d0096022c06680b70082114c19d848d086210dc025845907e204341bb80f51b190336045806d0096010406684530676123422c83f1043a039c6b887f30746190471985f31b71039e229888108b2039c07ac0f50b55039e0fd8d8e819b01b405b804a811701b402580410062022c05b845918c102de1f8821d02921be40ed86a5116621ca045c065093a0cec30b845307fe20c408d406d8096010404587e70a560a1c35f8269072202dc08c845301ce0c9402c82d7019a12340b6806c81cf022c05b810101cd0466143856104cd040602087e70a560a1c100829d05ae1de4237804b020203ce3f3852b050e080414e846f01e62062080cd41058e09da073c56d016f0104045828704ce1f9c134846f009607fc058899b057225441728453032a06740ad86631b860522058c7e7072214ac018849d08ea12ac066858301f225ba045c04b008202c40458119028202dc6ad83f1090e08ec5e2833116c502de15b82d70f82018c283828308ea039c3e0826905ae0a0c08082b707e21e1c1ab85770d4202dc6c741418282356c6a48825032210d20a0c2b705ae1f040318507050611d40a080e788a60cec24c874701ce044a0a0c101195d04662b6808b8162012c020803101161374032849d0a860cec219898f08a610dc1d983f107760b340ea8d48811702c402580410116114c218843702320fc4086837719f1022e020804b0162046466e8031085a125c1f88cf906ee022c08683bb086e17b421883d508110466058804100f2339a080c2d7020205b205bce0f0fae057411081f0815704e405540b185b6012a03cc031021e14fc1a3851f079e000c11e874b028212ea025c079016202dc025839900820164192803102a21f9c29582870722099c06682a7091a1fcc6434101891a0cec2d6831680f301040808078816f012c1cc80410162046402c80b702b200c46b587e70a560a1c1c882670ec603320acc041041e05460188ca6823300c41cd82d7050e329a058c04b0082))))) (q (q (q (ReplayFast.packedGroup 6 0x234c24e809310561f841578739013e02741d980db084202f4125805081f703ec0cc8c5481f702bc07f8749173d02fe0478145017e051c013832308e6070c10c8085059209e40c18da90efe171c07d40bf811e051409e8b350f9e021405f4147804e070c0864145821e01d407a802703860b2413c809b0b8e2e2209ec0270135023e047813d0646070c013810d08e607c409fc26109922f2209ec08f01fe32540f8812b84a2227c1d6410b96ca042c3e6411789922d9a086c0971a21023e047853b021a044600a8027013605e408884150e9104465c9862f1721043629182c7088a22c47408921084210ec1ca408f811e005410c8027013604340f5868b1c4a09a433d8dd904c50436086825c811f0444013817903860f7c11e848f0902015425c805900aa226c24783df01260e541ae84f301ae08ac3ec82070a0e08c4047411184ba045c0888b92822f009c04d81eb023a15dc65b41118992046a086c5771731042e2bb8d6881ff009c0bc858681f715dc5e740e387d21aac35b87210d7902ce4678844811b015404640718eb201c202bc0130289009e01381fd0a82015c15b8630814f140407f40718026029c2f487450fea23dc0714027804e01c2027c00f030d010e29383cf00860d2448e84b080730c84343402782ce009c01c80b3001e013c00f87bb18b502ce0138089167608644098cb0809f00e40278027001e02240c38073894a2fe2027c04f00af009c62d404f804e00e4027806501122cec650853f0651013e027800f0072009c64b80890a4e103c0f1404f8072009c0278073192d013e01c8027192e148400b8109079e1d941ca834909f63a1a01cc07102ce02cc01c8013004e022465887831c82316c47b805717f20d9429b8b3a807300e402780b3004e0c7c07d8b95011232c41e0812b1676316c00780b50a42078a07dc027192d02ce0138ca9004e02ca064c26b0c3502ce2648ca0809f01c400b802b009e009c0648017063a32840598bf9016a316a064c027011315dc6594071804e322a027c0271916079401cc027195100b6044818c804f009c01680a300720adc351850705ce0ffc04e81f31266055409f4039805a021401c804f0062321c0388273005a099415a82a70146009c469812f0056000c47d803102f203ec1448653052e051c4a9899303ce088c19d848d1926327c06483c1172103ee016827304ca0ad415388fb04f2255c0b08953033a062c0c0408b8a4206ca038c031194a00c401381f10aee327c2868df31d6200c44278b90807300b4045804f0062149c00b860d04d20cdc21b802b007200b42938017066e022c220807109620f6407d86fa80e300b404580a3004e149c00b83370c421834135816100e21eb207dc031005a028c0138527002e0cdc310843d044601c602e81ee809f00b40278527002e0cdc2208071093a0194166833b068a04441d94071809e005c0158071005a022c29383370c1a09a421b8c8d191e00bc648408b8a4e005c306826b066e1104049816109620f64124849e80e3013c038802d0a4e005c19b860d04d6110404586fb07b212c40f38161056a099c13c85048117009c00b802b005a028c29383370c4210f430680310116088c12f805d04121702038c04f0a4e005c306826b00560cdc01680a3012602740b08071096213641ec85150216127a045c031058220ac02e8116809f00b4042804f005a028c013803102f2022c086813d005623ec292827311a6000c09787ad01f504f60188d631a8e35645e183c10b9e20641f3854b0c16206c40e845308021fc43c8895e821b022c027802d12ae024c64788fb0e7a09e40b08953033a06043398e411b8232140d181e106a60f9c6ab408b82ce022a07dc52f09060f1c2a3865312a5022e07d8027009e043409e808b04b904f621a848705f104362648d6e81f7013c0868167005a028c0498957013a14840b0815f0992362c07d8b74821b013c0b38c9a809f00b4042857b021a013c0c8813d0291013e0868521005a028c4ab8093013a05840af8577009d04360a585770219052e2bb8435192904f62c083771919043601680270a1a12947588df3027a003c0e9858106ee043209ec50d1be63ac4081858106ee052c4278b1a821b07a44278c42814709bc377402d805a05ba01acbd5005e2f62016c02d006a00b400b8527066e00ac033802d002e00ac62c865d002e028a085c1bb0955028e0868cda80cf005c1a1810900e2180a01ac0170a4e183401581fd0a820d9c2ae80710a1500b60188c570216009c191802d001e230439e80350f4e028c62c813d06ee1f146044035980a02fc2be87a718b100b603381b5037214840858163056619642a1814d004e00c40bc839d0a5e255c04e81f312a625640b8802d16962e9c67b8035181506e6290810b036a150c018857b02c60acc32c814d02f20e742978957013a07cc4ac8171049e15720dac03100ce162c013810b027a1044051cc59174e028c67b83c10a9904f662c857b0146114c1aa86a11bbe18dc5c4406782162d14671837b00ce10446724067821615ec2bb813d00ce316209ec399027a028a033c067085a150c32c876d03fa1484319855307920fba085cc5302de042c39e8c5f021631542648c59001e061c2bb84a50b020ddc60441b3813a05840af410b821605be0188c5682cf086447d8273102d) (ReplayFast.packedGroup 6 0x5c293860d066e10dc1348031016a2ff41cb859700ce029c1ba87b502120eec621872d034d019e031803b002e149c3068337086e09a401880b517fa0e5c2cb877f1b86029c033872d06a5029e34a877d17fd00ee01d8bef00c6191405a80cb01ba098c133868f0bd6029c056839702062c82053c03b17de037413380630c8a098c2f580cb016a17940ed8c35164a142407080a681bb032c01d8bef016a2ff413c828701ba30d419e8c3881bb00ec5f7828704f2032c06e88371895037601d8bef016a0a1c1cb877f1b86032c1bb877717fd02d603180dd06de23ea01dc031016a03dc6038027024600c401d8c3c81ef02d4013812301ee30d40d080ef180a03de05a861d004e048c42c8c08816b005401880b5184903be013812305ae21fc3e040dd817a03165f7801517e102f60598062816b009c09180151846216461540b391f60a1c057c2830202119a056c7af01570bc417481ab0329029e61c8c3506f61cda04ac1ad11c501ce322807302ca06f2049c52102ea05dc10581aa80e7059403981de811f0a6c14f817480eb0f3c21e888680e7089c0fc809c808b011400781ad003a01cc01e40518066018c03084ff0922125c06e847f0826008440684dd09720c841d280750a1e20144b18051007e02b40cb4051804202e40c2805080eb146c03a873b0ece014203ac9790aaa0b640d74073809a1a5c053859480df17ac13340658a4219140b0803c80b700dc031405980ba02f201dc7c10b860b5a011c5771a19007e2f985f70c810056011805b002a00ec00f87bd00b1007e01d802300b6005418f802700b2007c254856c80b300c410c806503b209a44b3805880cb0cfc594403b8046016c00a803104322e540f5803b089a06846244023802a008c02d8769113a0162011c06504ba005402d802300de07ac03980ee80df00c412c81190a5201ba011c0150046016c0188b9503d61f4c03985f1195101ce0188529023a05f2032c01500b6019400f831f00e612a40188ce1070a123a039c03100e62f2c0f5811d1ae501ce0188075011e01cc62486cf0d1501d6008831f004e048405a856c80cb005402d803100ea0864032809316d221dc6194093806208640498059033e38840bf8e4106fe00c462482351b0d024e018888517f101960188065011f068407d4075802a00c464b80150046016c03a814300cb01940cf80310e922f8203ac01500b6008c0a181a1006203ea039c03117c101960188b7880b300c459d4015802a097201dc1eb0e11005601d8ca10076005402d805900ca02bc62b406580ca01cc5fa8c9f042e075c11a4073864611cc44e8b3680cb01cc03a8b9103d601942268bea80cb12741498065086620ac05582af0c4101d6039805917221f4c758807518ad01ce5c886af193d016e0138122807700b401d8015005a01cc049808f012a016c339818d043204c4624405b80b632c41bb853f075d025600a8073005a024c047832108e6025433386731676067c1704095811e0c84239805b167614fc43a408f90b2023c38c80b3015e2fac0ec826904e2133410d81e700b62d240068094816701ac38c8859064222f2047c08f0ce60c94062817b093a02ca062c0270642070c23980c5059209e40c0819f0441031624e819b06f20882047c08f02f5024e00a802d04c22e541308859172d023e7588dc100ca127419d843308a610dc156407580c2234c149849d08661f8421b87390f2a0cb2039c4c9005a00546548859195500ee3bf8da91b4a165c70780f6805b009c08f401580760054016807300ea009c09188851ae501d629f8027024613744428ce280e730cc29f84dd180900b600a80270076048c016807300ea22146c04075804e048c0eb81d90dce09a429f83cf0a3e13340f385550ad6053a039c53f03b219c40e18027021e13744bd82c904f20a3c0f38168805b01e4013812304320dfc3468890802b005464a84c91ace13240f84015807600546508bf5094a009c09181d904d200b436a80598aee3292016c21712ce13340f58b170a76046a00ac03b00b201cc03a801517f232a40448523005901d6013812317f2076413484cd03d613245ed405984ba15dc02c83b90a76044202cccad05ee2ff201dc059192e016403a808f01260c74239837f19422cec0cf8219007619cc3378df31b7a22cc06283e7039a1d041d140c582ae3622047c059011d01d618e805900ea023c049805508e609fc24783751676067c10c8dd70c720a9c0628267050a1f62049c0931676067c07dc7491729024e4538c5a80eb016403a408f804e31b203acc5b114e04f459d80890f99016602c808f00ea024c1498c5481b7018406e8491076d024e0a38323012611cc06d8d6b108e2d9206dc323012611cc0a3815716da35c40cf812a8127051c5c781b1193901d60bc88810e2a133c2918445064614bc452851b0a8a221c209846c80b3023c02c809304b9016602c808f027a009c09081c300ea0b2413c80f50f1e036c17c819f07890166047832300b2051c07d8473012604fc1508bc681f7051c08580930432204408b40938af20e1a02cc08f0126009c02c40bf8aee15e46c24093827a024c05f88a700d62d0444c81c9166d036e2bb820e817f04f4453809304420a84587409380da1f32047c0bf04fe023c0a28061064604f407d84730e46264462a801b00c2)) (q (ReplayFast.packedGroup 6 0xa6404f80e9030a1a3a04fc073020e12641cc80310802030c27e885d04c90176132804704c60a0c15c82cb012a02bc3688126806b037c018803518ad00fe055835b0a6500d607a8399008e022c0028091006a0c3c183827d050208443958263015614ca01ac0f5073200140318091064626bc02e809501b20c2437782710d1e04a415782d105aa0b4c134882b00a6044c246864301da00fc0548031013602fc02387831c1a38c41dd85570ae601242188437006a1014155860b1aa500d601a8bd6807f01642d380e5013e00fc33281f5032d03b601880bf0665036600280630122017404580950062027407480ed04ca03cc32780b9019a094c06c849901d602440cb850f0a2a10ac20040f387fe13f407940ed800a018c04880ed00ba025412f882b00a6124c07d81970a1e145407f805904a6096c2aa855d006e25da07fc0310ab610040248419046e10c207dc00500c60244076809504be014c0458047006239cc275825700b2100407cc03100921064218838f0aad03b602e809504ce20f42e9825701d6016427e80cc800b0014045c2b513e5001600280b301461484322809502c206ac0b880ed0156041c039849301160f8c28a85570e560c2c0cb40058146148432280050002008423a812f0f5a03de0b081ab02e502563bc82870fce025404840f5806205bc077c085193d034e29f806109fe036c2808491092e237415d80210a4202bc007865b0d4e0e941f980d2811f1e245b64077805a318a02bc0030002030a024c4f307a900f60d58056802706b4009801d064620a401e80770092023c4c840eb834a030a074c225045a027206dc49701b5039e01088f481c300c43b980cc81bb0ffc09d40c5808e00c463d8087002a350442c8d56811322e4625405f8cce19cc3a840478a82011c3768c5c80b7002401d404780b6009c09181a1008e162413487c118b6031402d802702460684023858904d2060472087c10062315c13487c103c2017c01b8c5480bf09a43e0817a808f016c0138123018a011c13c826704c61c9410f805f011209b40e28bf880bf016c0138123008e1c9410f80c504f2099c1598263042600c401d805f0aee03740708ca481bb031402d8027024609e40d0804702b638c4392821f0076017c2bb82670566098c10981e101ba03860fb876a81bb01b464d84d51136114c18c8b3e818b016c0138733024502d629680b480e713cc28080ea80b7016c03980dc816b02d428080310189016e02d80dc81bf00c463c40dd8c3a3142058c43f0b3e11f42184043802e010a03cc13300f10036006897e813303d41bf404b8132012a020c0410161034e29080e8819f0f9c2b340c788b21c72055c38f0eda10ca020c021008102460108062811b009c5aa408b8ab2154c21185bc80cf022c641803700cd022e137895718fe023404e803118f200a4045820518f62cc425883e706f60eec16e408d806e32040188c79050a135422985770eea00a463d40679902149c00b8c7d0c1a0cdc1348437005e31fa01bc08d04d200dc033408d888a10c4291859f04c611f414b85b90bc1019e29d86d5161e077459782c700ce1de402d8b4103622cca033c1dd0a762cbc0188b371662105400a8067166500de0ee8031012209e401b808d0136077429d8415088a10c422985230e4e31fc00a8067191902360188c79002a321c16b8c56806f1114218845303ba1b5416380310ef2018c01b809b011a2e44653824d190d02460ee86d5058e00c40488b91194631a43db86631b521bf463c877900c6329c01b85791146321a048c4450862114c0ee853b0a4600c4046841501220e6404387270b1231fa048c1dd088a10c422985230062026c39388191955023622284330862133c22981dd0a460b1c018877908da104c1a083bb021e026c393854b1955014e24c81371d2900a629f83cf03a23142004c00908e500361f883ed1a590026004832318b500260048323015631f2004c01500121464376831f0642003401483ed07e2352a014c015063e0c8440a400d8a321bb400a8009064630a400480cf063e0c8411c871e8013033c003831f00120c8400680d31c1202e426f80dd011a0c3c00380cf0012034c05c81351c120f9428c86ed064602ac18e831f001a01ac0148265109a031c04883bb00a6037c00a8c8a81bf349c69783771a71014e28c86ed06460c7418f832101be00540298d4d02d6357206fcd27119634c2046c007019e002406980b9026a003406f82650a0e027409282d10119037e00380cf0012034c05c8e0909be0c7c190800d01bb04140a080e6819f146437683230156033c1e980cf0a321bb419180ab001a0374117809d055e049427b808c81bb001c006824b01be0132067c2eb03f502ae2898517019e00ca054c0a90fed025613782730f5e02ac133406f8c8a003c00e81ad012a09bc026806f01971914141831b0c92027204ac5210129031632887cb01f102d641180250a5a19d420384f10b7e1942057c0af11f502b601d8bf8814f0274486828081430a0c0b040679102043c229806704d216240ad82790cc60b5c6e1877b0141019e3e085a0807700ec5f780270246019c0d08bfa80cf00ec5f7806701de2faa033c0c50077018c2f2803b0a560a1c100403b80c600ec00b85270c1a09a419b8437016a2ff40188067042a30f2033c0630076) (ReplayFast.packedGroup 6 0x1401a83e7103210dc63b86af0c0218ac1dd830c801b000447d827304ca0b8c0238023000a254c3a7829907261cf40098015006206fc1848257057200741f2805900190076002800112a60a6439e8273037e095c011803504ca0a9c47d80470e9e00ac00188cd006e0e4c009801518f631dc00e862d0e0e00ec05c84fd0676114c2a583c1171900760098015006a07841778b56800b004c00a802318f6000428e8035008e079c002820d005623ec10582050102000c15382e30396058405382b90cfe09fc3b88df301e604542468d9e800b079c0098015004631ec0008037006a011c6318c5118ee0f9c35782fb047610d42bc800504d2099437782a7056a072c316801d01c60c3c13f803b042200245ac401d84062ed2002c3610bee0f9c0ae8305074500060008095002600540028c7b190215dc039400580020254011400180da0014021802d008a00d40238097000200a400e85970f06383c316802f00e62f22017c711002500b600e80130002005463b40058002010c0098015005200bc0168323000a018c00c89ae807f03841f0402f800200a4093401185fe0c1c15c85068003012c0218029006a000421b8011000a0174022826918be00fc0178c5c807f32e45a083c3195d004602580430052004413e803f0ada010637780d8807f012c0148043002209f413b830900020e3c168853304d200d40238097002619f402040118122011c131868f04ce0b2439580d9056a02dc01f40018062012c28f80430052004c01a8047066e10c42198001002e00442ee804901fa12343b98493098a025c1a083bb00b60364187829904fa0a94108803f0e55016e229868f0dde09e4134867d1b7238cc1d080a480832e4c5cd83e70081012e28f804b002e1834009801500cd012e009801500862e340098035114601da021c02900260054021879f005a07b40314043803a00a40398c94805300a403c8085003a2e7c03c8085002600540258ccc805300a403c801d010a338a014c01300d6021429f801d008e00c402d83750086018427f80db00ea00a406988a30219010e01a805b06f601ac00e8013007600a40318043008a023a014c085002600540148ccc80b700d43bf8dc300b604b401d405b806a1dfc6e1853f003a018427f80db082601d43bb8c9c803b00d4078801c805b01cc63d4023810a004c00a8c50803b00740428023005a2e94025c08500e202a2016c023003a004c00a8035190234ec5da828d0fea37041f281888047004c00a8c7f006a040c00e806b010a004c01a88a3023e034c02280ad0f122df200ec013002a00d400e8c7b1b1a040c5b9802300d6228c0228d188047004c01a83230f12056200ec013002a00d42c2801d176a040c2be805b16ad00762c280350646007408f804b02061dfc0448dc30fd500761928b9701361a22009c099004600d40238083002634841bb87368027019400e80630a42004c022401d8106168c01a8065005a007404f851d04f2017c31386e3018d00b60328009008e020c01a8099010a00b43bf80f11b861fac6ab402d8106168c0168047015500760328009008a020c2d1809f0506037400e856c815702fc055401d8012011400e8047064614fc028851b031e1f1a04fc009008a0074023803104c61a3c133883d0e56084407982b905ca1454299838f100201443e340458a420112041c083008e008c63a4099805a011c64240658046011c63a8083012a00b401a804700ca2d6c04f80f116c101962bc80648107011c04a8c9080cb00d4023802d02063212022c065008a06b400e822d12b500b601b805f00f200d402384351911008e03d80230b2e383c435802d0069008e03d80470046017c01b8c85006a009c0bc803110b20ddc0cd8087091a37e202fc0470aee323a011c07b004e00d4023805f0106075442c80228107020c023805f018201ec01a8027091e0dd404b81a1100d020e023805f018201ec0138179006a00c4043813910b202640ea405f80f6009c0bc8035008e00c401b805f010e031442c808519a5017e01b807b006a009c02383230732025c42c81a102a2017c0418dc1120e05b205fc035008e15e45e284871a9102ae2bc8d5a813f15e45b1407b808e3232039c435006b00d40188047002a321a01ac03100e603bc03980df006a027c0318009015201f413e8283040601ec034c51d0a7e0f5c20180690aa902a6031809103da015404a8047024e0b2408383d70fea09f41418491040602a42ab84f50e7621f2054c97b0f4a099204fc03501be025405780710f3e049a039c0df006a02541cc8073015e1a243cf809b8116049a039c39901be00d404a8063012201cc0b780538116014c15780f30136089406880e88137015401880b90186035c1a780cc80a7022c02a80950062099428380530fae080c06a82251c0e10042ad80f880fb0244031804704c61a3c133826d01d20ae4425819280e7037c01a806303da0e6404a81270646037c048803500c6015400581ed07320254018810700e61264200809b0a0e09f407988050e5602ec28a807d013d026e04d80df012a024401a832300c607b4039810709320e640188401091a022c05f80550016080c054822501d21bbc16a85731b72155c71986688153065c02c850f0a2a027e03f873b0aa9026e06f809100c600c404a80bf006a026c0f68055033a))) (q (q (ReplayFast.packedGroup 4 0xafc137803c801300040048b3b000231f400080330a42003c064801b035a17bc02680e90196064a004c001001600540238d4d16be002444a80111a86229c629401180022efc1628d54801b0004650400b801600341cc8011010e011c0008013002a22543994013800231f2008c04f00020232006c001006623740078b3a801701ec00a8c7f000200cc46e800f1679001600080b3006500060008005012a02bc006856d000a0004045800b061e0342005c00d0016001400080d904e20102006c00b000a025400080af008e02f428e80370a7e021446e806109fe004400c80db00a202c413d827101d1002e0058001008e001405e8009012a02bc042801100d201f41418202801700d400e8005012a00040578047017a0024191802100aa002c01b801300620034008803f100201f421b82790506037410180570176084c11280e900fe1f5c30382a70aae07342b5867b0cfe1b747588c950ace0cac3ee834d0f462dda00ec005012a00040578047017a0024191802100aa002c009803507320034008803f00fa0a0c06e820300ae02ec109822501d201fc3eb8607054e07342ab867b0ad61b74067400d800a025400080bd0042014a002c0050076004c00a802318f600d410e80e30c5a1c1c00f857c800b004c00a802318f6000401b800d18c6) (ReplayFast.packedGroup 3 0x1c3228021012a0a0c13780e90356065c3a6851505be0004004800d06f22e54752850d0782002c6544003803a001c322802100de007c176802302e205dc0ce81a9030a000c014809506c60044015800106fa32cc0e78cb4805700046584029827621f427989808047007c17686450a1e1d4c04e80010146316a00fc001003a001c322806f003e143c3a98265036e316a00fc02102e205dc0c2800301d5007632280a0800f001c073401b8002325a00cc645012609bc29080f6802b048c000802718f9003e00a800e8023000459d400f808e0004645400b801a018443a8008800f145c289800700160a0c395400b8c8a)) (q (ReplayFast.packedGroup 2 0xde42868dc10eee32d2002c001000a025416f400382460054001802500de025405a852d0071000e00d8123002a000c0038001012a23ec16f4007802a048c00d80030c8a001c29687530751001e00a81230036001c04a8001001a00241bc85971bbe2e5431b8cb1195214fc03082428007000c13980010006) (q (ReplayFast.packedGroup 1 0x54c00181230002009c63e80010066001400b80010066316c0fd8018800b0004019801705060062001c123002a006c0018001001a01bc04a80050022) (ReplayFast.packedGroup 0 0xf0026000c00080328007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31332 : (runProg 6 (evenMask 217) (s31332,get4 s31332 0) p31332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h11 h50 h51 h55 h61 h74 h75 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u10 := (R u11 (R u9 (R u1 Z408 1) 9) 11)
  have u13 := (R u11 (R u9 (R u1 Z417 1) 9) 11)
  have u25 := (R u11 (R u9 (R u1 Z420 1) 9) 11)
  have u41 := (R u11 (R u9 (R u1 Z421 1) 9) 11)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u61 (R u55 (R u49 Z2692 49) 55) 61)
  have u54 := (R u118 Z2734 118)
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s31332 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5198,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u118 Z1131 118),Z6068,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z2024 u119 119),(R Z7069 u13 13),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u61 Z3164 61)⟩,⟨⟨Z287,Z5417,Z287,Z287⟩,⟨Z1395,(R (R Z6328 u13 13) u116 116),Z1395,Z1395⟩,⟨(R u112 Z2279 112),(R (R Z7224 u10 10) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3525⟩,⟨⟨(R Z616 u75 75),Z5692,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1645 96),(R (R Z6632 u41 41) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),Z7493,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3857⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5835,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z6893,Z1845,Z1845⟩,⟨Z2950,(R (R Z7776 u41 41) u116 116),Z2950,Z2950⟩,Z4902⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5286,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1175,Z6122,Z1175,Z1175⟩,⟨(R u112 Z2067 112),Z7099,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z320,Z5529,Z320,Z320⟩,⟨(R u96 Z1457 96),Z6396,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2344 u125 125),(R (R (R Z7258 u10 10) u41 41) u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3642⟩,⟨⟨(R Z695 u13 13),Z5739,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6731 u10 10) u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7572 u116 116),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z4512⟩,⟨⟨Z993,Z5867,Z993,Z993⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6937 u13 13),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z2997 u121 121),Z4931⟩⟩,⟨⟨⟨Z180,Z5353,Z180,Z180⟩,⟨(R u32 Z1216 32),(R (R (R Z6174 u10 10) u13 13) u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2167,Z7143,Z2167,Z2167⟩,Z3378⟩,⟨⟨Z351,Z5558,Z351,Z351⟩,⟨(R u32 Z1532 32),Z6460,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2388 112),(R Z7401 u13 13),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3761⟩,⟨⟨Z777,Z5774,Z777,Z777⟩,⟨Z1759,(R (R Z6762 u10 10) u74 74),Z1759,Z1759⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7644,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z4754⟩,⟨⟨(R Z1041 u116 116),Z5974,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1931,(R Z6976 u116 116),Z1931,Z1931⟩,(R Z3047 u121 121),Z5015⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5389,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R (R Z6208 u10 10) u41 41) u74 74),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2227,(R (R (R Z7200 u10 10) u13 13) u74 74),Z2227,Z2227⟩,Z3488⟩,⟨⟨Z403,Z5585,Z403,Z403⟩,⟨(R u32 Z1580 32),Z6560,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2437 112),(R (R Z7446 u13 13) u41 41),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3822⟩,⟨⟨Z921,Z5801,Z921,Z921⟩,⟨Z1800,(R Z6823 u116 116),Z1800,Z1800⟩,⟨(R u55 Z2797 55),(R Z7671 u41 41),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z4808⟩,⟨⟨(R Z1091 u81 81),Z6018,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u118 Z1970 118),(R (R Z7016 u41 41) u116 116),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z3103 u116 116),Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5231,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,(R Z6076 u41 41),Z1138,Z1138⟩,⟨(R Z2028 u119 119),(R (R Z7076 u13 13) u116 116),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3207 u125 125)⟩,⟨⟨Z292,Z5453,Z292,Z292⟩,⟨(R Z1411 u75 75),Z6352,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2286 112),(R (R Z7230 u10 10) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3613⟩,⟨⟨Z652,Z5707,Z652,Z652⟩,⟨(R u96 Z1649 96),(R Z6666 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),Z7504,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3861⟩,⟨⟨Z969,Z5851,Z969,Z969⟩,⟨Z1853,(R (R (R Z6902 u10 10) u13 13) u74 74),Z1853,Z1853⟩,⟨Z2965,(R Z7801 u41 41),Z2965,Z2965⟩,Z4906⟩⟩,⟨⟨⟨Z141,Z5309,Z141,Z141⟩,⟨Z1186,Z6134,Z1186,Z1186⟩,⟨(R u112 Z2074 112),(R Z7111 u41 41),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3322⟩,⟨⟨Z334,Z5537,Z334,Z334⟩,⟨(R u61 Z1481 61),Z6412,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨(R u48 Z2360 48),(R (R (R Z7265 u10 10) u41 41) u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3649⟩,⟨⟨Z707,Z5744,Z707,Z707⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6741 u41 41),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2615 113),(R Z7591 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4733⟩,⟨⟨Z1016,Z5872,Z1016,Z1016⟩,⟨Z1901,(R Z6944 u13 13),Z1901,Z1901⟩,Z3006,Z4938⟩⟩,⟨⟨⟨Z188,Z5363,Z188,Z188⟩,⟨(R u96 Z1229 96),(R (R Z6182 u10 10) u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2179,(R (R Z7152 u41 41) u116 116),Z2179,Z2179⟩,Z3393⟩,⟨⟨Z360,Z5563,Z360,Z360⟩,⟨(R u96 Z1546 96),(R Z6468 u41 41),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2403 48),(R Z7409 u13 13),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3767⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5778,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1763,(R (R Z6787 u13 13) u116 116),Z1763,Z1763⟩,⟨(R u118 Z2770 118),Z7650,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z4769⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5982,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1953 118),Z6993,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3052,Z5035⟩⟩,⟨⟨⟨Z244,Z5396,Z244,Z244⟩,⟨Z1307,(R (R Z6224 u10 10) u74 74),Z1307,Z1307⟩,⟨(R Z2238 u75 75),(R (R Z7206 u10 10) u74 74),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3496⟩,⟨⟨(R u11 (R u9 Z515 9) 11),Z5631,(R u11 (R u9 Z515 9) 11),(R u11 (R u9 Z515 9) 11)⟩,⟨(R u96 Z1602 96),(R Z6576 u41 41),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2462 48),(R (R Z7454 u13 13) u41 41),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3827⟩,⟨⟨Z926,Z5816,Z926,Z926⟩,⟨Z1811,(R Z6841 u41 41),Z1811,Z1811⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7738,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z4825⟩,⟨⟨Z1096,(R (R Z6034 u10 10) u74 74),Z1096,Z1096⟩,⟨Z1990,Z7034,Z1990,Z1990⟩,(R u61 Z3109 61),Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5264,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1142,Z6096,Z1142,Z1142⟩,⟨(R u48 Z2044 48),Z7083,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3259 u119 119) u125 125)⟩,⟨⟨Z296,Z5487,Z296,Z296⟩,⟨(R u96 Z1440 96),Z6364,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2326,(R (R Z7236 u10 10) u74 74),Z2326,Z2326⟩,Z3618⟩,⟨⟨Z664,Z5716,Z664,Z664⟩,⟨(R u96 Z1653 96),(R Z6716 u13 13),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2507 113),Z7522,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3869⟩,⟨⟨Z982,Z5857,Z982,Z982⟩,⟨(R Z1867 u116 116),(R (R Z6908 u10 10) u74 74),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2988,(R (R Z7821 u41 41) u116 116),Z2988,Z2988⟩,Z4921⟩⟩,⟨⟨⟨Z161,Z5331,Z161,Z161⟩,⟨(R Z1196 u119 119),(R Z6142 u41 41),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7129,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3333⟩,⟨⟨Z341,Z5541,Z341,Z341⟩,⟨Z1500,(R Z6424 u41 41),Z1500,Z1500⟩,⟨(R u48 Z2364 48),(R (R (R (R Z7272 u10 10) u41 41) u74 74) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3663⟩,⟨⟨(R u11 Z741 11),Z5750,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1750,(R (R Z6751 u10 10) u74 74),Z1750,Z1750⟩,⟨Z2645,(R Z7605 u41 41),Z2645,Z2645⟩,Z4737⟩,⟨⟨Z1023,Z5946,Z1023,Z1023⟩,⟨Z1918,Z6963,Z1918,Z1918⟩,(R Z3020 u51 51),Z4973⟩⟩,⟨⟨⟨Z192,Z5371,Z192,Z192⟩,⟨(R u96 Z1238 96),(R (R Z6194 u10 10) u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2188 u74 74),(R (R (R Z7189 u10 10) u13 13) u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3433⟩,⟨⟨Z379,Z5574,Z379,Z379⟩,⟨(R u96 Z1556 96),Z6488,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2429 112),(R Z7421 u13 13),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3774⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5782,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6806,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u118 Z2781 118),Z7657,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z4775⟩,⟨⟨Z1071,Z5994,Z1071,Z1071⟩,⟨Z1957,Z6999,Z1957,Z1957⟩,Z3066,Z5063⟩⟩,⟨⟨⟨Z263,Z5408,Z263,Z263⟩,⟨(R u89 Z1340 89),(R Z6300 u13 13),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2254 48),(R (R Z7212 u10 10) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3503⟩,⟨⟨(R u11 Z522 11),Z5652,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1606 96),Z6596,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7468 u13 13) u41 41) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3831⟩,⟨⟨(R Z931 u81 81),Z5826,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1815,(R Z6849 u41 41),Z1815,Z1815⟩,⟨(R Z2866 u54 54),Z7746,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4867⟩,⟨⟨(R Z1121 u54 54),Z6046,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u55 Z1996 55),(R (R Z7041 u10 10) u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u61 Z3117 61),Z5156⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5272,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u55 Z1161 55),Z6114,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R u112 Z2058 112),(R Z7089 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z300,Z5513,Z300,Z300⟩,⟨(R u96 Z1450 96),(R Z6376 u41 41),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2334,(R (R (R Z7251 u10 10) u74 74) u116 116),Z2334,Z2334⟩,Z3633⟩,⟨⟨(R Z669 u73 73),Z5728,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1657 96),(R Z6724 u41 41),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2516 113),(R Z7540 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3877⟩,⟨⟨(R Z986 u81 81),Z5863,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1871,(R (R Z6914 u10 10) u74 74),Z1871,Z1871⟩,(R Z2993 u121 121),Z4927⟩⟩,⟨⟨⟨Z173,Z5336,Z173,Z173⟩,⟨(R Z1200 u119 119),Z6158,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R (R Z2159 u10 10) u41 41),Z7135,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3351⟩,⟨⟨Z347,Z5550,Z347,Z347⟩,⟨(R Z1516 u125 125),Z6444,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2378 112),(R (R (R Z7281 u10 10) u74 74) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3672⟩,⟨⟨(R Z771 u75 75),Z5764,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1754,(R (R Z6756 u10 10) u74 74),Z1754,Z1754⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7612 u41 41) u116 116),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z4745⟩,⟨⟨(R Z1037 u116 116),Z5960,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1923,Z6969,Z1923,Z1923⟩,Z3035,Z4994⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5378,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1245 96),(R (R Z6204 u10 10) u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u11 Z2209 11),(R (R (R Z7194 u10 10) u13 13) u74 74),(R u11 Z2209 11),(R u11 Z2209 11)⟩,Z3454⟩,⟨⟨Z385,Z5580,Z385,Z385⟩,⟨(R u96 Z1560 96),Z6540,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2433 112),(R (R Z7428 u13 13) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3800⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5787,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z6816,Z1796,Z1796⟩,⟨(R u118 Z2785 118),Z7664,(R u118 Z2785 118),(R u118 Z2785 118)⟩,Z4789⟩,⟨⟨Z1082,(R Z6002 u41 41),Z1082,Z1082⟩,⟨(R u118 Z1962 118),Z7007,(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3078,Z5078⟩⟩,⟨⟨⟨Z283,Z5413,Z283,Z283⟩,⟨Z1360,(R Z6316 u13 13),Z1360,Z1360⟩,⟨(R u112 Z2269 112),(R (R Z7218 u10 10) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3517⟩,⟨⟨(R Z591 u10 10),Z5671,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1636 32),Z6620,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2477 112),(R (R Z7477 u13 13) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3852⟩,⟨⟨Z936,Z5831,Z936,Z936⟩,⟨Z1822,(R (R Z6863 u41 41) u116 116),Z1822,Z1822⟩,⟨(R u61 (R u49 Z2904 49) 61),Z7766,(R u61 (R u49 Z2904 49) 61),(R u61 (R u49 Z2904 49) 61)⟩,Z4879⟩,⟨⟨Z1126,Z6054,Z1126,Z1126⟩,⟨Z2014,(R (R (R Z7046 u10 10) u41 41) u74 74),Z2014,Z2014⟩,(R u61 (R Z3126 u53 53) 61),Z5186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5213,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1133,Z6070,Z1133,Z1133⟩,⟨Z2025,(R Z7070 u13 13),Z2025,Z2025⟩,(R u61 Z3165 61)⟩,⟨⟨Z289,Z5423,Z289,Z289⟩,⟨(R u89 Z1397 89),(R Z6340 u13 13),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2280 112),(R (R Z7225 u10 10) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3528⟩,⟨⟨(R Z617 u74 74),Z5702,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1646 96),(R Z6644 u41 41),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2482 112),(R Z7494 u41 41),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3858⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5836,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1846,(R Z6894 u41 41),Z1846,Z1846⟩,⟨Z2958,(R Z7780 u41 41),Z2958,Z2958⟩,Z4903⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5288,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1177,Z6124,Z1177,Z1177⟩,⟨(R u112 Z2070 112),Z7108,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5531,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),Z6402,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2345 u125 125),(R (R (R Z7259 u10 10) u74 74) u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3644⟩,⟨⟨(R Z697 u10 10),Z5741,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6734,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z7576,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4620⟩,⟨⟨Z999,Z5869,Z999,Z999⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6939 u13 13) u41 41),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2999,Z4932⟩⟩,⟨⟨⟨Z183,Z5359,Z183,Z183⟩,⟨(R u32 Z1218 32),(R (R (R Z6176 u10 10) u13 13) u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2168,(R Z7146 u116 116),Z2168,Z2168⟩,Z3384⟩,⟨⟨Z352,Z5560,Z352,Z352⟩,⟨(R u32 Z1533 32),Z6462,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2389 112),(R Z7402 u13 13),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5775,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1760,(R Z6781 u13 13),Z1760,Z1760⟩,⟨(R u113 Z2726 113),(R Z7645 u41 41),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4760⟩,⟨⟨Z1042,Z5976,Z1042,Z1042⟩,⟨(R Z1948 u54 54),Z6979,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z3048 u121 121),Z5019⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5393,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R (R Z6210 u10 10) u74 74) u116 116),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2229,(R (R Z7202 u10 10) u74 74),Z2229,Z2229⟩,Z3489⟩,⟨⟨Z404,Z5586,Z404,Z404⟩,⟨(R u96 Z1599 96),Z6564,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2457 48),(R (R Z7447 u13 13) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3823⟩,⟨⟨Z922,Z5810,Z922,Z922⟩,⟨Z1801,Z6827,Z1801,Z1801⟩,⟨(R u55 Z2807 55),Z7685,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4812⟩,⟨⟨(R Z1093 u81 81),Z6020,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1972,(R Z7019 u41 41),Z1972,Z1972⟩,(R Z3104 u116 116),Z5105⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5234,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u118 Z1139 118),(R Z6078 u116 116),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z2029 u119 119),(R Z7079 u13 13),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u61 (R u55 Z3222 55) 61)⟩,⟨⟨Z293,Z5463,Z293,Z293⟩,⟨(R u32 Z1426 32),Z6354,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z7231 u10 10) u41 41) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3615⟩,⟨⟨Z654,Z5713,Z654,Z654⟩,⟨(R u96 Z1650 96),(R Z6668 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2487 112),(R Z7506 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3863⟩,⟨⟨Z971,Z5852,Z971,Z971⟩,⟨Z1857,(R (R Z6903 u10 10) u74 74),Z1857,Z1857⟩,⟨(R Z2970 u50 50),(R Z7805 u116 116),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z4911⟩⟩,⟨⟨⟨Z158,Z5312,Z158,Z158⟩,⟨Z1188,Z6136,Z1188,Z1188⟩,⟨(R u112 Z2076 112),(R Z7112 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3326⟩,⟨⟨Z335,Z5538,Z335,Z335⟩,⟨(R (R Z1487 u13 13) u25 25),Z6416,(R (R Z1487 u13 13) u25 25),(R (R Z1487 u13 13) u25 25)⟩,⟨(R u48 Z2361 48),(R (R (R Z7266 u10 10) u74 74) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3651⟩,⟨⟨(R Z720 u74 74),Z5747,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6746,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2616 113),Z7595,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4734⟩,⟨⟨Z1017,(R (R Z5887 u10 10) u74 74),Z1017,Z1017⟩,⟨Z1905,Z6947,Z1905,Z1905⟩,Z3009,Z4942⟩⟩,⟨⟨⟨Z189,Z5368,Z189,Z189⟩,⟨(R u96 Z1232 96),(R (R Z6184 u10 10) u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2183,(R Z7161 u116 116),Z2183,Z2183⟩,Z3394⟩,⟨⟨Z366,Z5564,Z366,Z366⟩,⟨(R u96 Z1547 96),(R Z6470 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),(R Z7411 u13 13),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3769⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5779,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,(R Z6790 u13 13),Z1765,Z1765⟩,⟨(R u118 Z2776 118),Z7652,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4770⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5984,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1954,(R Z6994 u41 41),Z1954,Z1954⟩,Z3054,Z5053⟩⟩,⟨⟨⟨Z247,Z5404,Z247,Z247⟩,⟨(R u89 Z1335 89),(R (R Z6226 u10 10) u74 74),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2239 u75 75),(R (R Z7207 u10 10) u74 74),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3498⟩,⟨⟨(R u11 (R u9 Z516 9) 11),Z5643,(R u11 (R u9 Z516 9) 11),(R u11 (R u9 Z516 9) 11)⟩,⟨(R u96 Z1603 96),(R Z6578 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2465 48),(R (R Z7455 u13 13) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3828⟩,⟨⟨Z927,Z5823,Z927,Z927⟩,⟨Z1812,(R Z6842 u116 116),Z1812,Z1812⟩,⟨Z2840,Z7739,Z2840,Z2840⟩,Z4844⟩,⟨⟨Z1101,(R (R Z6036 u10 10) u74 74),Z1101,Z1101⟩,⟨(R u55 Z1991 55),(R (R (R Z7038 u10 10) u13 13) u74 74),(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R u61 Z3111 61),Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5269,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,(R (R Z6102 u10 10) u74 74),Z1148,Z1148⟩,⟨(R u48 Z2047 48),Z7085,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3260 u125 125)⟩,⟨⟨Z297,Z5502,Z297,Z297⟩,⟨(R u96 Z1444 96),Z6368,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2328,(R (R Z7248 u10 10) u74 74),Z2328,Z2328⟩,Z3619⟩,⟨⟨(R Z665 u73 73),Z5724,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1654 96),Z6718,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2509 113),Z7523,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3870⟩,⟨⟨(R Z983 u81 81),Z5859,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1868 u116 116),(R (R Z6909 u10 10) u74 74),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2989,(R Z7830 u41 41),Z2989,Z2989⟩,Z4922⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5332,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1197 u119 119),(R Z6144 u41 41),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7130 u41 41),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3335⟩,⟨⟨Z342,Z5543,Z342,Z342⟩,⟨(R u89 Z1503 89),(R Z6426 u116 116),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2375 112),(R (R (R Z7275 u10 10) u41 41) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3665⟩,⟨⟨(R Z748 u13 13),Z5751,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1751,(R (R Z6752 u10 10) u74 74),Z1751,Z1751⟩,⟨Z2646,(R Z7606 u116 116),Z2646,Z2646⟩,Z4740⟩,⟨⟨Z1027,Z5954,Z1027,Z1027⟩,⟨Z1919,(R Z6964 u41 41),Z1919,Z1919⟩,(R Z3021 u51 51),Z4978⟩⟩,⟨⟨⟨Z193,Z5374,Z193,Z193⟩,⟨(R u96 Z1241 96),(R (R Z6198 u10 10) u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2189,(R (R (R Z7190 u10 10) u13 13) u74 74),Z2189,Z2189⟩,Z3436⟩,⟨⟨Z380,Z5576,Z380,Z380⟩,⟨(R u96 Z1557 96),Z6534,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2430 112),(R Z7424 u13 13),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3793⟩,⟨⟨Z883,Z5784,Z883,Z883⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6808,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 Z2782 118),Z7658,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z4778⟩,⟨⟨Z1076,Z5996,Z1076,Z1076⟩,⟨(R u118 Z1958 118),(R Z7002 u41 41),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3067,Z5064⟩⟩,⟨⟨⟨Z267,Z5409,Z267,Z267⟩,⟨(R u89 Z1342 89),(R Z6304 u13 13),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2255 48),(R (R Z7213 u10 10) u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3505⟩,⟨⟨(R u11 (R u9 Z524 9) 11),Z5666,(R u11 (R u9 Z524 9) 11),(R u11 (R u9 Z524 9) 11)⟩,⟨(R u96 Z1607 96),(R Z6604 u41 41),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2474 112),(R (R Z7471 u13 13) u41 41),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3832⟩,⟨⟨(R Z932 u81 81),Z5827,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1817,(R Z6857 u116 116),Z1817,Z1817⟩,⟨(R (R Z2891 u116 116) u119 119),(R (R Z7748 u41 41) u116 116),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z4868⟩,⟨⟨Z1122,Z6048,Z1122,Z1122⟩,⟨Z2004,(R (R Z7043 u10 10) u74 74),Z2004,Z2004⟩,(R u61 Z3118 61),Z5157⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5274,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u55 Z1163 55),Z6116,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨(R u112 Z2061 112),Z7093,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z308,Z5520,Z308,Z308⟩,⟨(R u96 Z1451 96),(R Z6378 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2336,(R (R Z7254 u10 10) u74 74),Z2336,Z2336⟩,Z3635⟩,⟨⟨(R Z670 u73 73),Z5730,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1658 96),(R Z6725 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7544,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3878⟩,⟨⟨(R Z988 u81 81),Z5864,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1873,(R (R Z6915 u10 10) u74 74),Z1873,Z1873⟩,(R Z2994 u121 121),Z4928⟩⟩,⟨⟨⟨Z174,Z5337,Z174,Z174⟩,⟨(R u32 Z1209 32),Z6160,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2162 u10 10),(R Z7138 u41 41),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3352⟩,⟨⟨Z348,Z5555,Z348,Z348⟩,⟨(R u32 Z1521 32),Z6454,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2385 112),(R (R Z7290 u10 10) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3710⟩,⟨⟨(R Z773 u75 75),Z5765,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1755,(R (R (R Z6757 u10 10) u41 41) u74 74),Z1755,Z1755⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7621 u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z4746⟩,⟨⟨(R Z1038 u116 116),(R (R Z5962 u10 10) u74 74),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1924,Z6972,Z1924,Z1924⟩,Z3044,Z5001⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5379,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1247 96),(R (R (R Z6205 u10 10) u41 41) u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2217,(R (R (R (R Z7195 u10 10) u13 13) u41 41) u74 74),Z2217,Z2217⟩,Z3455⟩,⟨⟨Z386,Z5581,Z386,Z386⟩,⟨(R u96 Z1561 96),(R Z6544 u41 41),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2434 112),(R Z7431 u13 13),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3818⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5788,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1797,Z6819,Z1797,Z1797⟩,⟨(R u118 Z2786 118),Z7665,(R u118 Z2786 118),(R u118 Z2786 118)⟩,Z4798⟩,⟨⟨Z1083,(R Z6004 u41 41),Z1083,Z1083⟩,⟨Z1963,(R Z7009 u41 41),Z1963,Z1963⟩,Z3094,Z5087⟩⟩,⟨⟨⟨Z284,Z5414,Z284,Z284⟩,⟨(R u11 Z1380 11),(R Z6320 u13 13),(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u112 Z2273 112),(R (R Z7219 u10 10) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3519⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5681,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1642 32),Z6622,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2478 112),(R Z7486 u13 13),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3854⟩,⟨⟨Z941,Z5832,Z941,Z941⟩,⟨Z1828,(R Z6867 u41 41),Z1828,Z1828⟩,⟨Z2946,(R Z7769 u41 41),Z2946,Z2946⟩,Z4880⟩,⟨⟨Z1127,Z6062,Z1127,Z1127⟩,⟨Z2016,(R (R (R Z7047 u10 10) u74 74) u116 116),Z2016,Z2016⟩,(R u61 (R Z3127 u53 53) 61),Z5189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5225,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u118 Z1134 118),Z6072,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2026 u119 119),(R Z7072 u13 13),(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R Z3184 u54 54)⟩,⟨⟨Z290,Z5427,Z290,Z290⟩,⟨(R u89 Z1399 89),(R Z6344 u13 13),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2281 112),(R (R Z7228 u10 10) u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3531⟩,⟨⟨Z647,Z5704,Z647,Z647⟩,⟨(R u96 Z1647 96),(R Z6648 u41 41),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2483 112),Z7499,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3859⟩,⟨⟨Z967,Z5837,Z967,Z967⟩,⟨Z1848,(R Z6895 u116 116),Z1848,Z1848⟩,⟨Z2959,Z7794,Z2959,Z2959⟩,Z4904⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5289,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,Z6130,Z1180,Z1180⟩,⟨(R u112 Z2071 112),Z7109,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z330,Z5532,Z330,Z330⟩,⟨Z1463,Z6404,Z1463,Z1463⟩,⟨(R u48 Z2351 48),(R (R Z7262 u10 10) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3645⟩,⟨⟨Z705,Z5742,Z705,Z705⟩,⟨Z1712,Z6738,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z7589,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4720⟩,⟨⟨Z1005,Z5870,Z1005,Z1005⟩,⟨Z1899,(R (R Z6940 u13 13) u116 116),Z1899,Z1899⟩,Z3002,Z4933⟩⟩,⟨⟨⟨Z186,Z5360,Z186,Z186⟩,⟨(R u32 Z1219 32),(R (R Z6178 u10 10) u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2170,Z7149,Z2170,Z2170⟩,Z3388⟩,⟨⟨Z353,Z5561,Z353,Z353⟩,⟨(R u32 Z1534 32),Z6464,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2390 112),(R (R Z7404 u13 13) u41 41),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3764⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5776,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1761,(R Z6783 u13 13),Z1761,Z1761⟩,⟨(R u118 Z2768 118),(R Z7646 u116 116),(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z4767⟩,⟨⟨Z1044,Z5978,Z1044,Z1044⟩,⟨(R Z1950 u54 54),Z6980,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z3049 u121 121),Z5028⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5394,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R (R Z6212 u10 10) u74 74) u116 116),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2236,(R (R Z7203 u10 10) u74 74),Z2236,Z2236⟩,Z3491⟩,⟨⟨Z405,Z5597,Z405,Z405⟩,⟨(R u96 Z1600 96),Z6570,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2458 48),(R Z7450 u13 13),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3824⟩,⟨⟨Z923,Z5813,Z923,Z923⟩,⟨Z1808,Z6839,Z1808,Z1808⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z7733,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z4816⟩,⟨⟨(R Z1094 u81 81),Z6024,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1977,(R Z7020 u41 41),Z1977,Z1977⟩,(R u61 Z3106 61),Z5107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 Z1140 118),(R Z6080 u116 116),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2038 48),(R Z7080 u13 13),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u61 Z3223 61)⟩,⟨⟨Z294,Z5473,Z294,Z294⟩,⟨(R u32 Z1431 32),Z6356,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,(R (R (R Z7232 u10 10) u74 74) u116 116),Z2295,Z2295⟩,Z3616⟩,⟨⟨Z658,Z5714,Z658,Z658⟩,⟨(R u96 Z1651 96),Z6704,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7509,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3866⟩,⟨⟨Z972,Z5855,Z972,Z972⟩,⟨(R Z1865 u116 116),(R (R Z6904 u10 10) u74 74),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2984,(R Z7806 u116 116),Z2984,Z2984⟩,Z4912⟩⟩,⟨⟨⟨Z159,Z5329,Z159,Z159⟩,⟨Z1191,Z6138,Z1191,Z1191⟩,⟨Z2110,Z7116,Z2110,Z2110⟩,Z3328⟩,⟨⟨Z336,Z5539,Z336,Z336⟩,⟨(R u89 Z1497 89),Z6418,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2362 48),(R (R Z7269 u10 10) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3658⟩,⟨⟨Z721,Z5748,Z721,Z721⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z6749 u10 10) u13 13) u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2617 113),Z7597,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4735⟩,⟨⟨Z1018,(R Z5930 u116 116),Z1018,Z1018⟩,⟨Z1906,Z6961,Z1906,Z1906⟩,Z3011,Z4957⟩⟩,⟨⟨⟨Z190,Z5369,Z190,Z190⟩,⟨(R u96 Z1235 96),(R (R Z6186 u10 10) u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2184 u74 74),Z7170,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3395⟩,⟨⟨Z377,Z5565,Z377,Z377⟩,⟨(R u96 Z1548 96),(R Z6472 u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2410 48),(R Z7413 u13 13),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3771⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5780,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z6796,Z1770,Z1770⟩,⟨(R u118 Z2779 118),(R Z7653 u41 41),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z4773⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5990,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1955,(R Z6995 u116 116),Z1955,Z1955⟩,Z3055,Z5056⟩⟩,⟨⟨⟨Z261,Z5405,Z261,Z261⟩,⟨(R u89 Z1337 89),(R (R Z6228 u10 10) u74 74),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2240 u75 75),(R (R (R Z7208 u10 10) u41 41) u74 74),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3500⟩,⟨⟨(R u11 Z518 11),Z5646,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1604 96),(R Z6580 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),(R Z7458 u13 13),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3829⟩,⟨⟨Z928,Z5824,Z928,Z928⟩,⟨Z1813,Z6846,Z1813,Z1813⟩,⟨(R u55 Z2846 55),(R Z7741 u41 41),(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z4848⟩,⟨⟨Z1116,(R Z6042 u13 13),Z1116,Z1116⟩,⟨(R u55 Z1993 55),(R (R Z7039 u10 10) u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u61 Z3112 61),Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5270,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u55 Z1152 55),(R (R Z6104 u10 10) u74 74),(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨(R u48 Z2048 48),Z7087,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z298,Z5505,Z298,Z298⟩,⟨(R u96 Z1445 96),Z6370,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2330,(R (R Z7249 u10 10) u74 74),Z2330,Z2330⟩,Z3620⟩,⟨⟨(R Z666 u73 73),Z5726,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1655 96),Z6721,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2511 113),(R Z7525 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3874⟩,⟨⟨(R Z984 u81 81),Z5861,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1869 u116 116),(R (R (R Z6910 u10 10) u41 41) u74 74),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2991,Z4923⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5334,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1198 u119 119),(R Z6146 u116 116),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7131 u116 116),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3339⟩,⟨⟨Z344,Z5547,Z344,Z344⟩,⟨(R u89 Z1504 89),(R Z6428 u116 116),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2376 112),(R (R (R Z7276 u10 10) u41 41) u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3668⟩,⟨⟨Z764,Z5757,Z764,Z764⟩,⟨Z1752,(R (R Z6754 u10 10) u74 74),Z1752,Z1752⟩,⟨Z2647,Z7609,Z2647,Z2647⟩,Z4741⟩,⟨⟨Z1029,Z5956,Z1029,Z1029⟩,⟨Z1920,(R Z6965 u116 116),Z1920,Z1920⟩,(R Z3023 u51 51),Z4981⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5376,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1242 96),(R (R Z6200 u10 10) u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u11 Z2199 11),(R (R (R Z7192 u10 10) u13 13) u74 74),(R u11 Z2199 11),(R u11 Z2199 11)⟩,Z3451⟩,⟨⟨Z382,Z5577,Z382,Z382⟩,⟨(R u96 Z1558 96),Z6536,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2431 112),(R Z7425 u13 13),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3794⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5785,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6811 u41 41),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u118 Z2783 118),(R Z7660 u41 41),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z4779⟩,⟨⟨Z1077,Z5998,Z1077,Z1077⟩,⟨Z1959,(R Z7003 u116 116),Z1959,Z1959⟩,Z3075,Z5065⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5410,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1351,(R Z6310 u13 13),Z1351,Z1351⟩,⟨(R u48 Z2259 48),(R (R Z7215 u10 10) u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3506⟩,⟨⟨(R u11 (R u9 Z525 9) 11),Z5668,(R u11 (R u9 Z525 9) 11),(R u11 (R u9 Z525 9) 11)⟩,⟨(R u96 Z1608 96),(R Z6606 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2475 112),(R (R Z7472 u13 13) u41 41),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3842⟩,⟨⟨(R Z933 u81 81),Z5828,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1818,Z6860,Z1818,Z1818⟩,⟨(R u49 Z2895 49),(R Z7752 u41 41),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4875⟩,⟨⟨Z1124,Z6050,Z1124,Z1124⟩,⟨Z2007,(R (R Z7044 u10 10) u74 74),Z2007,Z2007⟩,(R u61 Z3121 61),Z5164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5275,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u55 Z1164 55),Z6118,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u112 Z2064 112),Z7097,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z309,Z5524,Z309,Z309⟩,⟨(R u96 Z1452 96),(R Z6380 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2339,(R (R Z7255 u10 10) u74 74),Z2339,Z2339⟩,Z3639⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z5731,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6728,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7568,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3881⟩,⟨⟨Z989,Z5865,Z989,Z989⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6932 u13 13),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R Z2995 u121 121),Z4929⟩⟩,⟨⟨⟨Z177,Z5338,Z177,Z177⟩,⟨(R u32 Z1210 32),Z6162,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2164,(R Z7139 u116 116),Z2164,Z2164⟩,Z3359⟩,⟨⟨Z349,Z5556,Z349,Z349⟩,⟨(R u32 Z1523 32),Z6456,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2386 112),(R Z7398 u13 13),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3756⟩,⟨⟨Z774,Z5766,Z774,Z774⟩,⟨Z1756,(R (R (R Z6758 u10 10) u74 74) u116 116),Z1756,Z1756⟩,⟨(R (R Z2652 u50 50) u51 51),Z7630,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4750⟩,⟨⟨(R Z1039 u116 116),(R Z5970 u13 13),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1925,Z6973,Z1925,Z1925⟩,Z3045,Z5008⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5380,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1250,(R (R (R Z6206 u10 10) u41 41) u74 74),Z1250,Z1250⟩,⟨Z2218,(R (R (R (R Z7196 u10 10) u13 13) u74 74) u116 116),Z2218,Z2218⟩,Z3456⟩,⟨⟨Z389,Z5582,Z389,Z389⟩,⟨(R u32 Z1574 32),(R Z6546 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),(R Z7432 u13 13),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3820⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5794,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1798,Z6821,Z1798,Z1798⟩,⟨(R u55 Z2795 55),(R (R Z7667 u41 41) u116 116),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4799⟩,⟨⟨(R Z1089 u81 81),(R Z6006 u116 116),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u118 Z1966 118),(R Z7010 u116 116),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R Z3099 u116 116),Z5091⟩⟩,⟨⟨⟨Z285,Z5415,Z285,Z285⟩,⟨(R u89 Z1388 89),(R (R Z6324 u13 13) u41 41),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2274 112),(R (R (R Z7220 u10 10) u41 41) u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3521⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5684,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1643 96),Z6624,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2479 112),Z7489,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3855⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5833,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1834,(R Z6872 u116 116),Z1834,Z1834⟩,⟨Z2947,(R Z7770 u116 116),Z2947,Z2947⟩,Z4882⟩,⟨⟨(R u118 Z1128 118),Z6064,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2018,(R (R Z7050 u10 10) u74 74),Z2018,Z2018⟩,(R u61 (R Z3131 u53 53) 61),Z5191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5227,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u118 Z1137 118),(R Z6074 u41 41),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z2027 u119 119),(R Z7073 u13 13),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u118 Z3202 118)⟩,⟨⟨Z291,Z5430,Z291,Z291⟩,⟨(R u89 Z1401 89),Z6350,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2285 112),(R (R Z7229 u10 10) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3589⟩,⟨⟨Z648,Z5706,Z648,Z648⟩,⟨(R u96 Z1648 96),(R Z6664 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2484 112),Z7502,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3860⟩,⟨⟨Z968,Z5849,Z968,Z968⟩,⟨Z1851,Z6899,Z1851,Z1851⟩,⟨Z2962,(R (R Z7797 u41 41) u116 116),Z2962,Z2962⟩,Z4905⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5291,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1185,Z6132,Z1185,Z1185⟩,⟨(R u112 Z2073 112),Z7110,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3320⟩,⟨⟨Z333,Z5534,Z333,Z333⟩,⟨Z1466,Z6410,Z1466,Z1466⟩,⟨(R u48 Z2352 48),(R (R Z7263 u10 10) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3647⟩,⟨⟨Z706,Z5743,Z706,Z706⟩,⟨(R (R Z1733 u33 33) u50 50),Z6740,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2558 113),(R Z7590 u41 41),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4732⟩,⟨⟨Z1015,Z5871,Z1015,Z1015⟩,⟨Z1900,(R Z6943 u13 13),Z1900,Z1900⟩,Z3005,Z4937⟩⟩,⟨⟨⟨Z187,Z5362,Z187,Z187⟩,⟨(R u32 Z1221 32),(R (R Z6180 u10 10) u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2176,Z7150,Z2176,Z2176⟩,Z3390⟩,⟨⟨Z354,Z5562,Z354,Z354⟩,⟨(R u32 Z1535 32),(R Z6466 u41 41),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2402 48),(R (R Z7405 u13 13) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3765⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5777,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1762,(R Z6784 u13 13),Z1762,Z1762⟩,⟨(R u118 Z2769 118),Z7649,(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z4768⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5980,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1951,Z6992,Z1951,Z1951⟩,(R Z3051 u121 121),Z5030⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5395,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R Z6222 u10 10) u74 74),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2237 u75 75),(R (R Z7205 u10 10) u74 74),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3495⟩,⟨⟨(R u11 (R u9 Z513 9) 11),Z5624,(R u11 (R u9 Z513 9) 11),(R u11 (R u9 Z513 9) 11)⟩,⟨(R u96 Z1601 96),Z6572,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2461 48),(R Z7451 u13 13),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3825⟩,⟨⟨Z924,Z5815,Z924,Z924⟩,⟨Z1809,Z6840,Z1809,Z1809⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7734 u41 41),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z4822⟩,⟨⟨Z1095,Z6030,Z1095,Z1095⟩,⟨(R u55 Z1989 55),(R Z7025 u116 116),(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R u61 Z3108 61),Z5128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5249,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u118 Z1141 118),Z6092,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2039 48),Z7082,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3258 u119 119) u125 125)⟩,⟨⟨Z295,Z5484,Z295,Z295⟩,⟨(R u32 Z1432 32),Z6362,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u61 Z2309 61),(R (R Z7235 u10 10) u74 74),(R u61 Z2309 61),(R u61 Z2309 61)⟩,Z3617⟩,⟨⟨Z660,Z5715,Z660,Z660⟩,⟨(R u96 Z1652 96),(R (R Z6714 u10 10) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2506 113),Z7510,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3868⟩,⟨⟨Z980,Z5856,Z980,Z980⟩,⟨Z1866,(R (R Z6907 u10 10) u74 74),Z1866,Z1866⟩,⟨Z2987,Z7815,Z2987,Z2987⟩,Z4920⟩⟩,⟨⟨⟨Z160,Z5330,Z160,Z160⟩,⟨Z1195,Z6140,Z1195,Z1195⟩,⟨(R Z2130 u121 121),Z7128,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3331⟩,⟨⟨Z340,Z5540,Z340,Z340⟩,⟨(R u89 Z1498 89),Z6420,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2363 48),(R (R Z7270 u10 10) u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3661⟩,⟨⟨(R Z723 u74 74),Z5749,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1749,(R (R Z6750 u10 10) u74 74),Z1749,Z1749⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z7598 u41 41),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z4736⟩,⟨⟨Z1021,Z5942,Z1021,Z1021⟩,⟨Z1907,Z6962,Z1907,Z1907⟩,Z3018,Z4971⟩⟩,⟨⟨⟨Z191,Z5370,Z191,Z191⟩,⟨(R u96 Z1236 96),(R (R Z6188 u10 10) u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2185 u74 74),(R (R (R Z7188 u10 10) u13 13) u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3397⟩,⟨⟨Z378,Z5573,Z378,Z378⟩,⟨(R u96 Z1549 96),Z6484,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2428 112),(R Z7414 u13 13),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3773⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5781,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6798,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u118 Z2780 118),(R Z7654 u116 116),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4774⟩,⟨⟨Z1070,Z5992,Z1070,Z1070⟩,⟨(R u118 Z1956 118),Z6998,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3056,Z5058⟩⟩,⟨⟨⟨Z262,Z5407,Z262,Z262⟩,⟨(R u89 Z1338 89),(R Z6296 u13 13),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2241 u75 75),(R (R (R Z7209 u10 10) u74 74) u116 116),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3501⟩,⟨⟨(R u11 Z519 11),Z5649,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1605 96),Z6592,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2472 112),(R Z7459 u13 13),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3830⟩,⟨⟨(R Z930 u81 81),Z5825,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1814,Z6848,Z1814,Z1814⟩,⟨(R u55 Z2847 55),Z7745,(R u55 Z2847 55),(R u55 Z2847 55)⟩,Z4860⟩,⟨⟨(R Z1117 u54 54),(R Z6044 u13 13),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u55 Z1994 55),(R (R Z7040 u10 10) u74 74),(R u55 Z1994 55),(R u55 Z1994 55)⟩,(R u61 Z3115 61),Z5149⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5271,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1160,(R Z6112 u13 13),Z1160,Z1160⟩,⟨(R u48 Z2050 48),(R Z7088 u41 41),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3264⟩,⟨⟨Z299,Z5508,Z299,Z299⟩,⟨(R u96 Z1446 96),Z6372,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2332,(R (R (R Z7250 u10 10) u41 41) u74 74),Z2332,Z2332⟩,Z3632⟩,⟨⟨(R Z667 u73 73),Z5727,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1656 96),Z6722,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2513 113),Z7529,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3875⟩,⟨⟨(R Z985 u81 81),Z5862,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1870 u116 116),(R (R (R Z6911 u10 10) u74 74) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2992,Z4926⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5335,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1199 u119 119),(R Z6148 u116 116),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2136,Z7134,Z2136,Z2136⟩,Z3341⟩,⟨⟨Z346,Z5548,Z346,Z346⟩,⟨(R u89 Z1509 89),Z6440,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2377 112),(R (R (R Z7280 u10 10) u74 74) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3670⟩,⟨⟨Z765,Z5760,Z765,Z765⟩,⟨Z1753,(R (R Z6755 u10 10) u74 74),Z1753,Z1753⟩,⟨Z2648,Z7610,Z2648,Z2648⟩,Z4742⟩,⟨⟨Z1036,Z5958,Z1036,Z1036⟩,⟨Z1922,Z6968,Z1922,Z1922⟩,(R Z3025 u51 51),Z4993⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5377,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1244 96),(R (R Z6202 u10 10) u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u11 Z2208 11),(R (R (R Z7193 u10 10) u13 13) u74 74),(R u11 Z2208 11),(R u11 Z2208 11)⟩,Z3452⟩,⟨⟨Z383,Z5579,Z383,Z383⟩,⟨(R u96 Z1559 96),Z6538,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2432 112),(R (R Z7427 u13 13) u41 41),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3799⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5786,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6812 u116 116),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 Z2784 118),(R Z7661 u116 116),(R u118 Z2784 118),(R u118 Z2784 118)⟩,Z4780⟩,⟨⟨Z1078,Z6000,Z1078,Z1078⟩,⟨(R u118 Z1960 118),Z7006,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3077,Z5072⟩⟩,⟨⟨⟨Z276,Z5412,Z276,Z276⟩,⟨(R Z1359 u74 74),(R Z6312 u13 13),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2261 48),(R (R Z7217 u10 10) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3510⟩,⟨⟨(R u11 (R u9 Z528 9) 11),Z5669,(R u11 (R u9 Z528 9) 11),(R u11 (R u9 Z528 9) 11)⟩,⟨(R u32 Z1629 32),(R Z6608 u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2476 112),(R (R Z7476 u13 13) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3849⟩,⟨⟨(R Z934 u81 81),Z5830,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1821,Z6861,Z1821,Z1821⟩,⟨(R u61 (R u49 Z2898 49) 61),(R Z7757 u116 116),(R u61 (R u49 Z2898 49) 61),(R u61 (R u49 Z2898 49) 61)⟩,Z4877⟩,⟨⟨(R u118 Z1125 118),Z6052,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2010,(R (R Z7045 u10 10) u74 74),Z2010,Z2010⟩,(R u61 Z3124 61),Z5171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5276,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u55 Z1167 55),Z6120,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2065 112),Z7098,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z310,Z5526,Z310,Z310⟩,⟨(R u96 Z1456 96),Z6392,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2342 u125 125),(R (R Z7257 u10 10) u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3641⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5738,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6729,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7570,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z4392⟩,⟨⟨Z992,Z5866,Z992,Z992⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6936 u13 13),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z2996 u121 121),Z4930⟩⟩,⟨⟨⟨Z179,Z5339,Z179,Z179⟩,⟨(R u32 Z1215 32),Z6164,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2165,Z7142,Z2165,Z2165⟩,Z3372⟩,⟨⟨Z350,Z5557,Z350,Z350⟩,⟨(R u32 Z1531 32),Z6458,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2387 112),(R Z7399 u13 13),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3759⟩,⟨⟨(R Z775 u75 75),Z5767,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1757,(R (R Z6761 u10 10) u74 74),Z1757,Z1757⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7643,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z4751⟩,⟨⟨(R Z1040 u116 116),(R Z5972 u13 13),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1929,(R Z6975 u41 41),Z1929,Z1929⟩,(R Z3046 u121 121),Z5014⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5381,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 Z1281 89),(R (R (R Z6207 u10 10) u41 41) u74 74),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2226,(R (R (R Z7199 u10 10) u13 13) u74 74),Z2226,Z2226⟩,Z3460⟩,⟨⟨Z391,Z5583,Z391,Z391⟩,⟨(R u32 Z1575 32),(R Z6548 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R Z7444 u13 13),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3821⟩,⟨⟨Z920,Z5795,Z920,Z920⟩,⟨Z1799,(R Z6822 u41 41),Z1799,Z1799⟩,⟨(R u55 Z2796 55),(R Z7670 u41 41),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4805⟩,⟨⟨(R Z1090 u81 81),(R Z6008 u116 116),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u118 Z1969 118),Z7014,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3101,Z5100⟩⟩,⟨⟨⟨Z286,Z5416,Z286,Z286⟩,⟨(R u89 Z1390 89),(R (R Z6326 u13 13) u116 116),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2275 112),(R (R (R Z7221 u10 10) u74 74) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3524⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5686,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1644 96),(R (R Z6630 u41 41) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2480 112),Z7491,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3856⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5834,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1844,Z6881,Z1844,Z1844⟩,⟨Z2949,Z7774,Z2949,Z2949⟩,Z4900⟩,⟨⟨(R u118 Z1130 118),Z6066,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2021,(R (R Z7051 u10 10) u74 74),Z2021,Z2021⟩,Z3158,Z5192⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31332 ok31332)
