import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s21234 : Store4 := (node (node (node (node (node (node (lf 1335431) (lf 945866981549621256) (lf 1335431) (lf 1335431)) (node (lf 16711622839) (lf 16778215466) (lf 16711622839) (lf 16711622839)) (lf 132506789159081) (lf 3277173)) (node (node (lf 7600770206283894702214) (lf 1125976880844161036) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1663171) (lf 1098987171065266246) (lf 1663171) (lf 1663171)) (lf 136905641074869) (lf 954852741669879836)) (node (node (lf 99517413531813) (lf 115458250686478) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886822541) (lf 134154512400422) (lf 130305886822541) (lf 130305886822541)) (lf 1139548161054703804) (lf 981883685752750132)) (node (node (lf 1450033) (lf 909834886801080388) (lf 1450033) (lf 1450033)) (node (lf 16846119115) (lf 1126034061355073652) (lf 16846119115) (lf 16846119115)) (lf 3457325) (lf 9297996768450533867548))) (node (node (node (lf 92918464454791) (lf 8559928838321111941132) (lf 92918464454791) (lf 92918464454791)) (node (lf 137451705688218) (lf 15839412332) (lf 137451705688218) (lf 137451705688218)) (lf 7181262891) (lf 3441021)) (node (node (lf 117110136316053) (lf 945866981818056716) (lf 117110136316053) (lf 117110136316053)) (node (lf 118211393167559) (lf 1108015261040951404) (lf 118211393167559) (lf 118211393167559)) (lf 140204444672215) (lf 963877533244899358)) (node (node (lf 31338833174537) (lf 9076897040647423164430) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465225) (lf 1062960569982205994) (lf 5436465225) (lf 5436465225)) (lf 3350935) (lf 954865386523361338)) (node (node (lf 16174686381) (lf 129756466151532) (lf 16174686381) (lf 16174686381)) (lf 1679517) (lf 3227975) (lf 945832896688652296))) (node (node (node (lf 13624270987) (lf 111060070252556) (lf 13624270987) (lf 13624270987)) (node (lf 12685058205) (lf 1062939682348564516) (lf 12685058205) (lf 12685058205)) (lf 132507057627309) (lf 954870333050617872)) (node (node (lf 981886983952621706) (lf 909808498119360526) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 128106595147913) (lf 1098968476816850980) (lf 128106595147913) (lf 128106595147913)) (lf 136905574121656) (lf 1134999476013858856)) (node (node (lf 1342130966965370923) (lf 10335977510) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16443416787) (lf 1108000970208362564) (lf 16443416787) (lf 16443416787)) (lf 3457297) (lf 927853684363739212)) (node (node (lf 7852171301) (lf 1720474) (lf 7852171301) (lf 7852171301)) (lf 1925351) (lf 3359067) (lf 1125981279830884360))) (node (node (node (lf 774704907479523466) (lf 1098962980869931020) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819292319) (lf 127553684439082) (lf 12819292319) (lf 12819292319)) (lf 16175169712) (lf 1134996726496591896)) (node (node (lf 10551960982613844549646) (lf 134149948997646) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1679437) (lf 9224416962136467374116) (lf 1679437) (lf 1679437)) (lf 1144052860663447738) (lf 900827139535339566)) (node (node (lf 846773498580074636) (lf 1125990076729212964) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5973401685) (lf 1098993771356258378) (lf 5973401685) (lf 5973401685)) (lf 3178789) (lf 1135024764781297750)) (node (node (lf 7986405415) (lf 13288128550) (lf 7986405415) (lf 7986405415)) (lf 6912794663) (lf 3211625) (lf 1044919785072951304)))) (node (node (node (node (lf 106663500660870) (lf 1062964969908043784) (lf 106663500660870) (lf 106663500660870)) (node (lf 12416524441) (lf 135253084520516) (lf 12416524441) (lf 12416524441)) (lf 1080992019110232232) (lf 3277175)) (node (node (lf 9346855575561) (lf 115458116501516) (lf 9346855575561) (lf 9346855575561)) (node (lf 178125984563269) (lf 1098989370088521802) (lf 178125984563269) (lf 178125984563269)) (lf 136355885252788) (lf 1080953531236483100)) (node (node (lf 98967590576290) (lf 909805195020812302) (lf 98967590576290) (lf 98967590576290)) (node (lf 44535523139655) (lf 1044942872669356074) (lf 44535523139655) (lf 44535523139655)) (lf 17114808566) (lf 1144013272338382900)) (node (node (lf 3288703017) (lf 1126007668915257412) (lf 3288703017) (lf 3288703017)) (node (lf 120410684874907) (lf 9224480056511715786868) (lf 120410684874907) (lf 120410684874907)) (lf 3473729) (lf 311329))) (node (node (node (lf 110511187435657) (lf 738671712144752652) (lf 110511187435657) (lf 110511187435657)) (node (lf 8389107771) (lf 134155988795496) (lf 8389107771) (lf 8389107771)) (lf 1941613) (lf 3383707)) (node (node (lf 116560313417877) (lf 1044950571666964492) (lf 116560313417877) (lf 116560313417877)) (node (lf 8486466157489704943750) (lf 1126035157108605046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1144050661371723990) (lf 774711505823563816)) (node (node (lf 97318121808009) (lf 1212454) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965257) (lf 129756465823786) (lf 7583965257) (lf 7583965257)) (lf 3547567) (lf 1135009371618508858)) (node (node (lf 3959873589) (lf 1099005862360285288) (lf 3959873589) (lf 3959873589)) (lf 6376087631) (lf 3162443) (lf 639585916695986184))) (node (node (node (lf 42333143965709) (lf 134149814779916) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564735) (lf 10335109158) (lf 1564735) (lf 1564735)) (lf 1135037413930401964) (lf 1134996725959720976)) (node (node (lf 1279055281669775372) (lf 1107966881724022798) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 127556839325832) (lf 945863684893736996) (lf 127556839325832) (lf 127556839325832)) (lf 68727731871803) (lf 837764099630121004)) (node (node (lf 59926403964965) (lf 111061010382922) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470319253) (lf 9224434994127162933316) (lf 134704470319253) (lf 134704470319253)) (lf 3408153) (lf 981896879892283468)) (node (node (lf 103915996881045) (lf 16778477690) (lf 103915996881045) (lf 103915996881045)) (lf 1925283) (lf 3375457) (lf 9127149576))) (node (node (node (lf 918828892453732493) (lf 7231862344203410636812) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 17114325151) (lf 137449289236522) (lf 17114325151) (lf 17114325151)) (lf 8255348851) (lf 774708756574732316)) (node (node (lf 12751986830) (lf 84671925108750) (lf 12751986830) (lf 12751986830)) (node (lf 59928551710733) (lf 108856349114406) (lf 59928551710733) (lf 59928551710733)) (lf 2072701) (lf 963877534318641198)) (node (node (lf 1062952877763625100) (lf 129752305074214) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120901717) (lf 9003074068540780544074) (lf 8120901717) (lf 8120901717)) (lf 3326245) (lf 1117012565295038554)) (node (node (lf 16510337207) (lf 15838576678) (lf 16510337207) (lf 16510337207)) (lf 135255501365446) (lf 3178861) (lf 945846090828382216)))) (node (node (node (node (lf 108861181722759) (lf 9224416946743304585224) (lf 108861181722759) (lf 108861181722759)) (node (lf 4228341803) (lf 134153707094086) (lf 4228341803) (lf 4228341803)) (lf 8255283307) (lf 3506553)) (node (node (lf 82209907429036952849055752) (lf 7305793435686459179020) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 112163609419970) (lf 134154512711796) (lf 112163609419970) (lf 112163609419970)) (lf 69826975260759) (lf 1144003926019784732)) (node (node (lf 1324114368627277863) (lf 7453376396575170412558) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 5302214671) (lf 1126007667169984554) (lf 5302214671) (lf 5302214671)) (lf 1056895) (lf 963877534855512118)) (node (node (lf 7583703081) (lf 1062958373643583558) (lf 7583703081) (lf 7583703081)) (lf 1794261) (lf 3178821) (lf 1720449))) (node (node (node (lf 900803498022609030) (lf 909808497985142796) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4094009373) (lf 137455329034356) (lf 4094009373) (lf 4094009373)) (lf 68727060930637) (lf 878294295977984016)) (node (node (lf 10330573028833030774792) (lf 1126015364959780876) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 57729259986953) (lf 1044925280483065892) (lf 57729259986953) (lf 57729259986953)) (lf 2039929) (lf 837761900606865448)) (node (node (lf 128104447385737) (lf 13557203018) (lf 128104447385737) (lf 128104447385737)) (node (lf 117661972979906) (lf 1126027458379579434) (lf 117661972979906) (lf 117661972979906)) (lf 3178765) (lf 918844288233209928)) (node (node (lf 942133) (lf 1126029659147812972) (lf 942133) (lf 942133)) (lf 8523604047) (lf 3342667) (lf 84672328564744))) (node (node (node (lf 1207006484530167821) (lf 84671790891020) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4228309039) (lf 127553684439078) (lf 4228309039) (lf 4228309039)) (lf 7583948847) (lf 810737553325326360)) (node (node (lf 103914386186381) (lf 9529769998) (lf 103914386186381) (lf 103914386186381)) (node (lf 1486246156383649867) (lf 9224263839749136498724) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 67627683373115) (lf 927836092177694764)) (node (node (lf 90673421238059478307651596) (lf 134150754566260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704470204565) (lf 1044950575559278662) (lf 134704470204565) (lf 134704470204565)) (lf 3375389) (lf 1135019269370642508)) (node (node (lf 1098981675520925860) (lf 108862657576996) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 7986815079) (lf 3539297) (lf 127552476479496))) (node (node (node (lf 43433863553039) (lf 9224110704167666089996) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564857) (lf 1044942876025094212) (lf 1564857) (lf 1564857)) (lf 1007731) (lf 837759151358033948)) (node (node (lf 270353) (lf 1044919785475604494) (lf 270353) (lf 270353)) (node (lf 13758980293) (lf 891820483057057830) (lf 13758980293) (lf 13758980293)) (lf 14020102025499227553852) (lf 1135014320159031342)) (node (node (lf 25841409253391) (lf 111060607123498) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120901657) (lf 1062977069502005352) (lf 8120901657) (lf 8120901657)) (lf 3309863) (lf 1144052854756982908)) (node (node (lf 3825639449) (lf 13153894442) (lf 3825639449) (lf 3825639449)) (lf 13282160193960348811304) (lf 3244399) (lf 882780298319052808)))) (node (node (node (node (lf 40134926082057) (lf 78074720927756) (lf 40134926082057) (lf 40134926082057)) (node (lf 138001528610971) (lf 134153975529546) (lf 138001528610971) (lf 138001528610971)) (lf 876619) (lf 3277179)) (node (node (lf 96766755192972) (lf 9002893890470824935436) (lf 96766755192972) (lf 96766755192972)) (node (lf 12027736550504854519879) (lf 1099005862762938472) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 113039213253971786519593014) (lf 918823944785068062)) (node (node (lf 26940786663461) (lf 1062964970310696974) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893189774) (lf 1098987168514752554) (lf 13893189774) (lf 13893189774)) (lf 3187075) (lf 900827140340645946)) (node (node (lf 11879702673) (lf 1062960572666839114) (lf 11879702673) (lf 11879702673)) (lf 1745101) (lf 3293509) (lf 135254024134774))) (node (node (node (lf 9597722763) (lf 10335911948) (lf 9597722763) (lf 9597722763)) (node (lf 12685107373) (lf 882795697253416996) (lf 12685107373) (lf 12685107373)) (lf 13429788193594314408012) (lf 837759150552727568)) (node (node (lf 120409073901723) (lf 9933275150) (lf 120409073901723) (lf 120409073901723)) (node (lf 57729259970569) (lf 882795691481841700) (lf 57729259970569) (lf 57729259970569)) (lf 136905775554793) (lf 954855490918711336)) (node (node (lf 1044936279962452104) (lf 16375775348) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 64327403610181) (lf 9002920942854914785348) (lf 64327403610181) (lf 64327403610181)) (lf 3244303) (lf 1117002669690388552)) (node (node (lf 942139) (lf 1261610) (lf 942139) (lf 942139)) (lf 12987084340326780502048) (lf 3391829) (lf 891794099207192584))) (node (node (node (lf 112711552835723) (lf 909811796520026124) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819325111) (lf 137449289236518) (lf 12819325111) (lf 12819325111)) (lf 1974385) (lf 900827138058944536)) (node (node (lf 12684861589) (lf 111060204470286) (lf 12684861589) (lf 12684861589)) (node (lf 8043708269824413548682) (lf 1062964971787092004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 139105067163867) (lf 1116987276527599660)) (node (node (lf 103915460010125) (lf 909817294615035940) (lf 103915460010125) (lf 103915460010125)) (node (lf 135254360342726) (lf 1126015368852095046) (lf 135254360342726) (lf 135254360342726)) (lf 3490077) (lf 963886881576763476)) (node (node (lf 1499191) (lf 135250937036836) (lf 1499191) (lf 1499191)) (lf 843847) (lf 3260771) (lf 84671522488328))) (node (node (node (lf 113809185431687) (lf 115458116468748) (lf 113809185431687) (lf 113809185431687)) (node (lf 1515697) (lf 1126007669317910596) (lf 1515697) (lf 1515697)) (lf 68727597867061) (lf 918823944650850332)) (node (node (lf 160531650773029) (lf 945846091231035406) (lf 160531650773029) (lf 160531650773029)) (node (lf 13758980237) (lf 1098986069003108390) (lf 13758980237) (lf 13758980237)) (lf 16980599021) (lf 918833290969448500)) (node (node (lf 104465417232526) (lf 134150351650858) (lf 104465417232526) (lf 104465417232526)) (node (lf 1558312547588464714) (lf 1099008065544290412) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 3195179) (lf 7600743184681767469072)) (node (node (lf 8120639513) (lf 15570108458) (lf 8120639513) (lf 8120639513)) (lf 132506789404841) (lf 3408241) (lf 1125974681820938248))))) (node (node (node (node (node (lf 1597575) (lf 8560199052099731406856) (lf 1597575) (lf 1597575)) (node (lf 12416622761) (lf 108864805060676) (lf 12416622761) (lf 12416622761)) (lf 136904835670185) (lf 3342709)) (node (node (lf 7600842263877932630150) (lf 882782497342308364) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1728707) (lf 1107994370320023622) (lf 1728707) (lf 1728707)) (lf 138555110105300) (lf 963859940924637212)) (node (node (lf 810742502202319010) (lf 1125977980355788814) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15906480269) (lf 891820483057057834) (lf 15906480269) (lf 15906480269)) (lf 2089087) (lf 1080962877555081268)) (node (node (lf 3288719405) (lf 115461875466308) (lf 3288719405) (lf 3288719405)) (node (lf 14698504347) (lf 1126035160866701430) (lf 14698504347) (lf 14698504347)) (lf 3326259) (lf 9371783759039157452854))) (node (node (node (lf 92919001325703) (lf 8707502790911056789516) (lf 92919001325703) (lf 92919001325703)) (node (lf 1548349) (lf 16376283252) (lf 1548349) (lf 1548349)) (lf 16846266603) (lf 3473789)) (node (node (lf 98966516727957) (lf 8707773006888699510796) (lf 98966516727957) (lf 98966516727957)) (node (lf 7896134315035445444742) (lf 1126029659550466156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140204444672183) (lf 981874339568369694)) (node (node (lf 57727112241161) (lf 9224470993237368012814) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448841) (lf 1098989367538040874) (lf 5436448841) (lf 5436448841)) (lf 3449251) (lf 981886984287633466)) (node (node (lf 11879653521) (lf 134154512662644) (lf 11879653521) (lf 11879653521)) (lf 2072733) (lf 3293511) (lf 8559919828922833928200))) (node (node (node (lf 13624369291) (lf 14094008332) (lf 13624369291) (lf 13624369291)) (node (lf 16980091061) (lf 1098968479367594020) (lf 16980091061) (lf 16980091061)) (lf 1135039063399416012) (lf 963877532305375248)) (node (node (lf 1286173) (lf 115458654191630) (lf 1286173) (lf 1286173)) (node (lf 128106595131529) (lf 1125990074983727140) (lf 128106595131529) (lf 128106595131529)) (lf 2056315) (lf 1135014319756378152)) (node (node (lf 1417261) (lf 10335977514) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 1126015368717877316) (lf 14295916693) (lf 14295916693)) (lf 3490065) (lf 954875282128011340)) (node (node (lf 101716973625493) (lf 15570518120) (lf 101716973625493) (lf 101716973625493)) (lf 1892547) (lf 3391835) (lf 10335879176))) (node (node (node (lf 918820095555379338) (lf 1107970180124688396) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 17114325175) (lf 129752707727402) (lf 17114325175) (lf 17114325175)) (lf 16175136944) (lf 1135014318682636312)) (node (node (lf 105014032031887) (lf 135249460641806) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535388921925) (lf 9224434976534976888868) (lf 44535388921925) (lf 44535388921925)) (lf 1144052860663316666) (lf 918829992434565166)) (node (node (lf 1062952877965025444) (lf 107762072191014) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5973401673) (lf 1108000970611015754) (lf 5973401673) (lf 5973401673)) (lf 3195173) (lf 1135024766928781398)) (node (node (lf 11437512784544570728486) (lf 13556596774) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 16577798375) (lf 3228009) (lf 1062934183582466056)))) (node (node (node (node (lf 9597689991) (lf 1098993766927073288) (lf 9597689991) (lf 9597689991)) (node (lf 16711622825) (lf 111063962566726) (lf 16711622825) (lf 16711622825)) (lf 1117020816129196200) (lf 3408249)) (node (node (lf 82208726765350394861289480) (lf 1062926485121482764) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 178126521434181) (lf 1126010967852793930) (lf 178126521434181) (lf 178126521434181)) (lf 138554908508340) (lf 1116982328255512604)) (node (node (lf 30239724216359) (lf 115458250719246) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139599) (lf 1062957271447273514) (lf 44535523139599) (lf 44535523139599)) (lf 140204511772862) (lf 900827140072210486)) (node (node (lf 3288702993) (lf 909835986312708166) (lf 3288702993) (lf 3288702993)) (lf 138003407855771) (lf 3506497) (lf 1056806))) (node (node (node (lf 110512261177481) (lf 81373256007692) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094074925) (lf 135255500439656) (lf 4094074925) (lf 4094074925)) (lf 68726792478797) (lf 878285499884830736)) (node (node (lf 1253401) (lf 1062964970176479244) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 882795691481808932) (lf 1646665) (lf 1646665)) (lf 1144050661371723958) (lf 783718705078321192)) (node (node (lf 128104984289445) (lf 1212458) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436416017) (lf 134154512400426) (lf 5436416017) (lf 5436416017)) (lf 3178761) (lf 1135014320964337722)) (node (node (lf 450613) (lf 1108013061615042664) (lf 450613) (lf 450613)) (lf 6376087583) (lf 3195211) (lf 7305550239107557474312))) (node (node (node (lf 42334217805837) (lf 135249326424076) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341815) (lf 107762474844198) (lf 4228341815) (lf 4228341815)) (lf 1135039063399170220) (lf 1135014318145765392)) (node (node (lf 1279055281669775372) (lf 1125981280233537550) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 127556839309448) (lf 8707745998485074772004) (lf 127556839309448) (lf 127556839309448)) (lf 69827243696219) (lf 900814494413422636)) (node (node (lf 59926403964941) (lf 14094123156) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443416773) (lf 9224471022924181962820) (lf 16443416773) (lf 16443416773)) (lf 3424537) (lf 1080976071694614604)) (node (node (lf 134702859460773) (lf 11006165028) (lf 134702859460773) (lf 134702859460773)) (lf 128658297077922) (lf 3408225) (lf 107761266884616))) (node (node (node (lf 1171471) (lf 7453223273088327909388) (lf 1171471) (lf 1171471)) (node (lf 1056817) (lf 891820488694218820) (lf 1056817) (lf 1056817)) (lf 958579) (lf 783715955829489692)) (node (node (lf 270367) (lf 84671925141518) (lf 270367) (lf 270367)) (node (lf 59928551661581) (lf 14093205542) (lf 59928551661581) (lf 59928551661581)) (lf 68727732084845) (lf 981880387217866798)) (node (node (lf 1433647) (lf 134150351650854) (lf 1433647) (lf 1433647)) (node (lf 5973385241) (lf 9076861044835752968266) (lf 5973385241) (lf 5973385241)) (lf 3162407) (lf 1135026963804553306)) (node (node (lf 1515577) (lf 16375513126) (lf 1515577) (lf 1515577)) (lf 1908841) (lf 3195245) (lf 882780298319020040)))) (node (node (node (node (lf 1122313) (lf 9003074032256896827400) (lf 1122313) (lf 1122313)) (node (lf 8254906427) (lf 137452242026566) (lf 8254906427) (lf 8254906427)) (lf 7315742795) (lf 3187075)) (node (node (lf 79724190736521) (lf 7453367388276404027404) (lf 79724190736521) (lf 79724190736521)) (node (lf 116561655931074) (lf 135254024339574) (lf 116561655931074) (lf 116561655931074)) (lf 69826975260727) (lf 878294296917508126)) (node (node (lf 1324114369164148775) (lf 8560181040999756775438) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 5302181903) (lf 909835981346619434) (lf 5302181903) (lf 5302181903)) (lf 1056893) (lf 981884785264377910)) (node (node (lf 7583703057) (lf 1107994369917370438) (lf 7583703057) (lf 7583703057)) (lf 1794253) (lf 3195205) (lf 108861986488353))) (node (node (node (lf 900812294115631238) (lf 115458654175244) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8389107757) (lf 137455463252086) (lf 8389107757) (lf 8389107757)) (lf 68727060930605) (lf 774708755769425936)) (node (node (lf 12349284500) (lf 8707908114877520871436) (lf 12349284500) (lf 12349284500)) (node (lf 57729796874309) (lf 1062939679260983332) (lf 57729796874309) (lf 57729796874309)) (lf 66528440393833) (lf 900827139132686376)) (node (node (lf 828759099802157192) (lf 1720468) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119860996235458) (lf 1099008059235991594) (lf 119860996235458) (lf 119860996235458)) (lf 3293453) (lf 954873083104755784)) (node (node (lf 483383) (lf 1126034057194324084) (lf 483383) (lf 483383)) (lf 6375989279) (lf 3391821) (lf 738671711876317192))) (node (node (node (lf 95117487743115) (lf 84671790923788) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228243487) (lf 129752707727398) (lf 4228243487) (lf 4228243487)) (lf 13503584177088205996078) (lf 837759151089598488)) (node (node (lf 10537361549) (lf 9529802766) (lf 10537361549) (lf 10537361549)) (node (lf 1486246157188956235) (lf 945866983428669476) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 114248139091603013227069498) (lf 954857689941966892)) (node (node (lf 97318390243469) (lf 135250266194038) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 1062964974068793414) (lf 1761367) (lf 1761367)) (lf 3391773) (lf 1144026466477916236)) (node (node (lf 1098981675520925844) (lf 111061680865316) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 7047274567) (lf 3162467) (lf 135249057988616))) (node (node (node (lf 43433863667727) (lf 76968632827916) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564849) (lf 1062957274534608964) (lf 1564849) (lf 1564849)) (lf 2007157) (lf 878304192388087836)) (node (node (lf 1351843) (lf 1062934183985119246) (lf 1351843) (lf 1351843)) (node (lf 130305886871749) (lf 115461874810918) (lf 130305886871749) (lf 130305886871749)) (lf 14020102025498824900668) (lf 819754099167117364)) (node (node (lf 3154468903) (lf 14094073898) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 1099005866521034856) (lf 1794139) (lf 1794139)) (lf 3326247) (lf 1144052856904466556)) (node (node (lf 8120639541) (lf 13288128554) (lf 8120639541) (lf 8120639541)) (lf 13282196222757367775272) (lf 3285391) (lf 891787497708011528)))) (node (node (node (node (lf 1188989886728896521) (lf 639588115719241740) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 104466222637210) (lf 135253487173706) (lf 104466222637210) (lf 104466222637210)) (lf 876587) (lf 3375485)) (node (node (lf 96766755192968) (lf 9076680866765797359628) (lf 96766755192968) (lf 96766755192968)) (node (lf 1468229558850879559) (lf 1108013062017695848) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 113038991888536552793096246) (lf 918841536971112478)) (node (node (lf 31338833174565) (lf 1098993767329726478) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893157006) (lf 1126008766681628714) (lf 13893157006) (lf 13893157006)) (lf 3219847) (lf 918836589504331834)) (node (node (lf 16174686383) (lf 1098989369685868618) (lf 16174686383) (lf 16174686383)) (lf 2072789) (lf 3342661) (lf 5239505895649074839560))) (node (node (node (lf 10403029131) (lf 9395552268) (lf 10403029131) (lf 10403029131)) (node (lf 12685107357) (lf 891802896508174372) (lf 12685107357) (lf 12685107357)) (lf 13429734148749316948012) (lf 900809545336029200)) (node (node (lf 837756402579759242) (lf 84672328613902) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 99135754527527676485861384) (lf 909817289648717860) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905775456441) (lf 963877533915988008)) (node (node (lf 1044936280432255112) (lf 16509993078) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 186924762071125) (lf 9224281871739832057924) (lf 186924762071125) (lf 186924762071125)) (lf 3293455) (lf 1135017068199903304)) (node (node (lf 1378164162030911540) (lf 13154598980) (lf 1378164162030911540) (lf 1378164162030911540)) (lf 942183) (lf 3424597) (lf 909808497716707336))) (node (node (node (lf 95118293082253) (lf 115459056828428) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819325103) (lf 107762474844202) (lf 12819325103) (lf 12819325103)) (lf 7584194665) (lf 918823944382414872)) (node (node (lf 846763051944411276) (lf 14094024718) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8634004080183119200394) (lf 1098993768806121508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140204578791643) (lf 1135001675037114412)) (node (node (lf 130304812884133) (lf 115459727982628) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430126278) (lf 9224471024023693590598) (lf 14430126278) (lf 14430126278)) (lf 3522845) (lf 1117009266760155220)) (node (node (lf 3825655847) (lf 137449960325156) (lf 3825655847) (lf 3825655847)) (lf 843815) (lf 3309923) (lf 882790198487318536))) (node (node (node (lf 113810124972175) (lf 1062926485121449996) (lf 113810124972175) (lf 113810124972175)) (node (lf 104466222612656) (lf 115462009733190) (lf 104466222612656) (lf 104466222612656)) (lf 68727329169461) (lf 918841536836894748)) (node (node (lf 160532187643941) (lf 9002749776382260445198) (lf 160532187643941) (lf 160532187643941)) (node (lf 130305886871693) (lf 115462009045030) (lf 130305886871693) (lf 130305886871693)) (lf 16980549869) (lf 927840490224205876)) (node (node (lf 12752126127) (lf 135249863295018) (lf 12752126127) (lf 12752126127)) (node (lf 14698569931) (lf 1108015264799047788) (lf 14698569931) (lf 14698569931)) (lf 3244331) (lf 6420178589958019465240)) (node (node (lf 12416639157) (lf 15838576682) (lf 12416639157) (lf 12416639157)) (lf 136904835915945) (lf 3457393) (lf 9002893888271801679880))))) (node (node (node (node (node (lf 1335435) (lf 9224281838754483224584) (lf 1335435) (lf 1335435)) (node (lf 12416622745) (lf 14094467140) (lf 12416622745) (lf 12416622745)) (lf 1117024664621465800) (lf 3211639)) (node (node (lf 7600842271574514024582) (lf 891789696731267084) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1613893) (lf 1126008768829538374) (lf 1613893) (lf 1613893)) (lf 138555110105268) (lf 963877533110681628)) (node (node (lf 94569275629730) (lf 882783596853936142) (lf 94569275629730) (lf 94569275629730)) (node (lf 1062962225558880396) (lf 909834881834975274) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523833463) (lf 1116991674574110772)) (node (node (lf 3288719377) (lf 1062957274131955780) (lf 3288719377) (lf 3288719377)) (node (lf 16846119067) (lf 9224480049914646020200) (lf 16846119067) (lf 16846119067)) (lf 3359031) (lf 134150351650849))) (node (node (node (lf 110511187370119) (lf 9002650696090946486284) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094124077) (lf 16510500982) (lf 4094124077) (lf 4094124077)) (lf 15906726091) (lf 3506557)) (node (node (lf 116558702772373) (lf 9002920912068589207564) (lf 116558702772373) (lf 116558702772373)) (node (lf 8486430125394151096454) (lf 1108019659087462516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905775308983) (lf 1134996726899245086)) (node (node (lf 57727112224777) (lf 1261716) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965261) (lf 1126010965704917034) (lf 7583965261) (lf 7583965261)) (lf 3482023) (lf 1080966176089964602)) (node (node (lf 16174686377) (lf 135254024290422) (lf 16174686377) (lf 16174686377)) (lf 1135026967093543068) (lf 3342663) (lf 78074452492296))) (node (node (node (lf 1155085) (lf 127552744914956) (lf 1155085) (lf 1155085)) (node (lf 12684992669) (lf 1107975678622351396) (lf 12684992669) (lf 12684992669)) (lf 1135039063399415980) (lf 981874338628845584)) (node (node (lf 1279055281669775372) (lf 1044916486940721166) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 127556839325892) (lf 7305793448880598712356) (lf 127556839325892) (lf 127556839325892)) (lf 69827377979483) (lf 783720904101576748)) (node (node (lf 26941055131661) (lf 107762475499588) (lf 26941055131661) (lf 26941055131661)) (node (lf 134704470319301) (lf 9224416979728653418564) (lf 134704470319301) (lf 134704470319301)) (lf 3522833) (lf 963882481382768716)) (node (node (lf 134702591025317) (lf 15838953580) (lf 134702591025317) (lf 134702591025317)) (lf 1892515) (lf 3539291) (lf 90169080578056))) (node (node (node (lf 918828891648401546) (lf 1125984578634203148) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226783) (lf 134150754304042) (lf 12819226783) (lf 12819226783)) (lf 132506990739632) (lf 878288799225069596)) (node (node (lf 12751986842) (lf 137448483930126) (lf 12751986842) (lf 12751986842)) (node (lf 59928551710789) (lf 9224480012531250675748) (lf 59928551710789) (lf 59928551710789)) (lf 1135045110511911098) (lf 918841538044854318)) (node (node (lf 1062946280693858444) (lf 108861583835174) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973401625) (lf 1126015369120530506) (lf 5973401625) (lf 5973401625)) (lf 3227941) (lf 1144031966183538774)) (node (node (lf 12752191671) (lf 1720358) (lf 12752191671) (lf 12752191671)) (lf 15638257863) (lf 3309929) (lf 1107970179856252936)))) (node (node (node (node (lf 13355786375) (lf 1108000966181830664) (lf 13355786375) (lf 13355786375)) (node (lf 16711622809) (lf 14094483526) (lf 16711622809) (lf 16711622809)) (lf 1925227) (lf 3424633)) (node (node (lf 82209907429036952849072140) (lf 1098955282677317644) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 178126521466949) (lf 127557442945128) (lf 178126521466949) (lf 178126521466949)) (lf 2023543) (lf 1134996726765027356)) (node (node (lf 56628003282983) (lf 1125977980355821582) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302214727) (lf 1098986069003108394) (lf 5302214727) (lf 5302214727)) (lf 17114808510) (lf 918834390481076278)) (node (node (lf 7583703085) (lf 115462009684038) (lf 7583703085) (lf 7583703085)) (lf 138003407790235) (lf 3522881) (lf 344097))) (node (node (node (lf 110512261243017) (lf 81373256040460) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094074909) (lf 135255768875116) (lf 4094074909) (lf 4094074909)) (lf 68726792478765) (lf 734172510832263184)) (node (node (lf 1261056277933719577) (lf 1098993767195508748) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 57729259987013) (lf 891802890870767652) (lf 57729259987013) (lf 57729259987013)) (lf 1117028512710705334) (lf 878297596123529256)) (node (node (lf 101716168319113) (lf 13154549828) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965201) (lf 135254024044586) (lf 7583965201) (lf 7583965201)) (lf 3211529) (lf 1144016570873266234)) (node (node (lf 7717969973) (lf 1126027460124557416) (lf 7717969973) (lf 7717969973)) (lf 6376054863) (lf 3244363) (lf 8559928836122088685576))) (node (node (node (lf 1207006483456327693) (lf 137448349712396) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 4228341791) (lf 108861986488358) (lf 4228341791) (lf 4228341791)) (lf 8523751503) (lf 734172511369134104)) (node (node (lf 86322065875085) (lf 10335928334) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 945864784405381156) (lf 1663051) (lf 1663051)) (lf 69827243696187) (lf 918828892922937388)) (node (node (lf 59926672416805) (lf 127553684799592) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295802005) (lf 945866985710370886) (lf 14295802005) (lf 14295802005)) (lf 3473689) (lf 1117004868713644108)) (node (node (lf 134702322458773) (lf 11006197796) (lf 134702322458773) (lf 134702322458773)) (lf 1892455) (lf 3440993) (lf 111059801817096))) (node (node (node (lf 25840603766799) (lf 945846091096817676) (lf 25840603766799) (lf 25840603766799)) (node (lf 96718788214909369626001440) (lf 909834887203733572) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8255365235) (lf 810737553593761820)) (node (node (lf 270365) (lf 882790198889971726) (lf 270365) (lf 270365)) (node (lf 12249124497688531386380) (lf 129749620178982) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 14020102025499227619436) (lf 1080959579020197934)) (node (node (lf 26941189349415) (lf 107762072191018) (lf 26941189349415) (lf 26941189349415)) (node (lf 8120901705) (lf 9224434997425697816650) (lf 8120901705) (lf 8120901705)) (lf 3211559) (lf 1135039058432458864)) (node (node (lf 3825655849) (lf 16509747238) (lf 3825655849) (lf 3825655849)) (lf 66528037642281) (lf 3244397) (lf 115457848033288)))) (node (node (node (node (lf 22541666230281) (lf 9224470989938833129480) (lf 22541666230281) (lf 22541666230281)) (node (lf 8254873643) (lf 14094516298) (lf 8254873643) (lf 8254873643)) (lf 7315742763) (lf 3219847)) (node (node (lf 97316511015053) (lf 945863683283124236) (lf 97316511015053) (lf 97316511015053)) (node (lf 116561924366530) (lf 137453047595130) (lf 116561924366530) (lf 116561924366530)) (lf 65428660084791) (lf 774708756708950046)) (node (node (lf 1324114369164197927) (lf 9224281842053018107918) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 113813078204559) (lf 115462009045034) (lf 113813078204559) (lf 113813078204559)) (lf 1056889) (lf 1135007172595253302)) (node (node (lf 11879702701) (lf 1126008768426885190) (lf 11879702701) (lf 11879702701)) (lf 2072795) (lf 3227973) (lf 108861986971718))) (node (node (node (lf 900812294652502150) (lf 1062930885316018188) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8389107741) (lf 90170288554020) (lf 8389107741) (lf 8389107741)) (lf 62129722466349) (lf 810737552788455440)) (node (node (lf 12349284488) (lf 9003074034455920082956) (lf 12349284488) (lf 12349284488)) (node (lf 57730333745221) (lf 1098968476816818212) (lf 57730333745221) (lf 57730333745221)) (lf 113643749955258445950812216) (lf 918826693899681832)) (node (node (lf 1044936280432255140) (lf 15570468968) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 119861130453186) (lf 1126029657402867754) (lf 119861130453186) (lf 119861130453186)) (lf 3326221) (lf 954873085252239432)) (node (node (lf 7718002743) (lf 11007115300) (lf 7718002743) (lf 7718002743)) (lf 8523603999) (lf 3440973) (lf 81372987572232))) (node (node (node (lf 112709673787531) (lf 882790198755753996) (lf 112709673787531) (lf 112709673787531)) (node (lf 8523341871) (lf 134150754304038) (lf 8523341871) (lf 8523341871)) (lf 13503521123394619293742) (lf 878304192119652376)) (node (node (lf 12684861595) (lf 107761669537806) (lf 12684861595) (lf 12684861595)) (node (lf 1486246157188972619) (lf 8707773020082839044132) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 114248065300118170422165562) (lf 981879287706239020)) (node (node (lf 130304007577765) (lf 137449289449594) (lf 130304007577765) (lf 130304007577765)) (node (lf 1540295950055702615) (lf 1098993771087822918) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 3440925) (lf 963883583041880142)) (node (node (lf 1098979476296204436) (lf 14094204964) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 7047274535) (lf 3195235) (lf 137448081276936))) (node (node (node (lf 1216014783430770703) (lf 882782497342275596) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1548473) (lf 1098986071553638468) (lf 1548473) (lf 1548473)) (lf 68727329415221) (lf 900809546141335580)) (node (node (lf 1351717) (lf 1107970180258906126) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 1044942872669356070) (lf 112713566560397) (lf 112713566560397)) (lf 139105067245805) (lf 837768497676632116)) (node (node (lf 3154468879) (lf 127553281785898) (lf 3154468879) (lf 3154468879)) (node (lf 67626341195851) (lf 1108013065775792232) (lf 67626341195851) (lf 67626341195851)) (lf 3457321) (lf 5829855753602429288464)) (node (node (lf 3825541145) (lf 13556596778) (lf 3825541145) (lf 3825541145)) (lf 136905372803303) (lf 3309935) (lf 909801896485928968)))) (node (node (node (node (lf 1188989886728962057) (lf 7305550241306580729868) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 137451705696443) (lf 137452510462026) (lf 137451705696443) (lf 137451705696443)) (lf 8255266891) (lf 3391869)) (node (node (lf 96766755176584) (lf 945864782794768396) (lf 96766755176584) (lf 96766755176584)) (node (lf 1468229559387750471) (lf 1126027460527210600) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 113039213249465437307715638) (lf 927848736225869854)) (node (node (lf 22542605918217) (lf 1108000966584483854) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813011087502) (lf 115462277513258) (lf 113813011087502) (lf 113813011087502)) (lf 3252619) (lf 918841538850160698)) (node (node (lf 11879686313) (lf 1126010967450140746) (lf 11879686313) (lf 11879686313)) (lf 1745053) (lf 3162439) (lf 630578717172793352))) (node (node (node (lf 13624254603) (lf 9395585036) (lf 13624254603) (lf 13624254603)) (node (lf 16980091067) (lf 115459728031780) (lf 16980091067) (lf 16980091067)) (lf 13429788191944845393964) (lf 900827137522073616)) (node (node (lf 981871590655615114) (lf 81373390258190) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 128106595147973) (lf 115459727114276) (lf 128106595147973) (lf 128106595147973)) (lf 136905708437688) (lf 981877088682983464)) (node (node (lf 1342130966160048171) (lf 16778428538) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1531287650886656068) (lf 1044950575425060932) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3408145) (lf 1135017070347386952)) (node (node (lf 1482805) (lf 13288816710) (lf 1482805) (lf 1482805)) (lf 942187) (lf 3539285) (lf 115458654142472))) (node (node (node (lf 112711552868493) (lf 1044919785341386764) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819325087) (lf 108861986488362) (lf 12819325087) (lf 12819325087)) (lf 111225898279994892218925104) (lf 981874339165716504)) (node (node (lf 1302559) (lf 127552879132686) (lf 1302559) (lf 1302559)) (node (lf 8634058123378647646346) (lf 1126015366570393636) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140204578660539) (lf 1144008874291871788)) (node (node (lf 130303739076749) (lf 1062939681945911332) (lf 130303739076749) (lf 130303739076749)) (node (lf 16510542034) (lf 1044950575827714122) (lf 16510542034) (lf 16510542034)) (lf 3359007) (lf 1135023665269669972)) (node (node (lf 4228309031) (lf 344102) (lf 4228309031) (lf 4228309031)) (lf 7986798663) (lf 3342691) (lf 891797397742075912))) (node (node (node (lf 113811198713999) (lf 1098955282677284876) (lf 113811198713999) (lf 113811198713999)) (node (lf 1614019) (lf 1044943975536721990) (lf 1614019) (lf 1614019)) (lf 13724936101522781667380) (lf 927831143905607708)) (node (node (lf 160532187676709) (lf 9076536752677232869390) (lf 160532187676709) (lf 160532187676709)) (node (lf 15906480325) (lf 127557442535462) (lf 15906480325) (lf 15906480325)) (lf 16980549821) (lf 954862087988478004)) (node (node (lf 11812593806) (lf 137448886583338) (lf 11812593806) (lf 11812593806)) (node (lf 16846119123) (lf 1126029663308562540) (lf 16846119123) (lf 16846119123)) (lf 3309867) (lf 7600770210677578252312)) (node (node (lf 12416639145) (lf 16375513130) (lf 12416639145) (lf 12416639145)) (lf 136905372803273) (lf 3482023) (lf 9002902895471056437256))))) (node (node (node (node (node (lf 1597579) (lf 1044950571398529032) (lf 1597579) (lf 1597579)) (node (lf 16711622837) (lf 127556503011396) (lf 16711622837) (lf 16711622837)) (lf 1117024664621465768) (lf 3252619)) (node (node (lf 1187857) (lf 909804095509184524) (lf 1187857) (lf 1187857)) (node (lf 46734412161093) (lf 1062960573069492298) (lf 46734412161093) (lf 46734412161093)) (lf 1135043461982617780) (lf 981874339434151964)) (node (node (lf 98967322140834) (lf 891790796242894862) (lf 98967322140834) (lf 98967322140834)) (node (lf 1695823) (lf 115461874810922) (lf 1695823) (lf 1695823)) (lf 140204578889919) (lf 1135006073083625524)) (node (node (lf 7583703087) (lf 1098986071150985284) (lf 7583703087) (lf 7583703087)) (node (lf 138003407855819) (lf 9224471044914414518380) (lf 138003407855819) (lf 138003407855819)) (lf 3350935) (lf 134150351757428))) (node (node (node (lf 92919001391241) (lf 9933258764) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094124061) (lf 16778936442) (lf 4094124061) (lf 4094124061)) (lf 16846250187) (lf 3539325)) (node (node (lf 116560313385109) (lf 9224281840953506480140) (lf 116560313385109) (lf 116560313385109)) (node (lf 8486466154191170060422) (lf 1126034057596977268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140204310323415) (lf 1135014319085289502)) (node (node (lf 89464347826477860678565896) (lf 11007066148) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436448785) (lf 127557442535466) (lf 5436448785) (lf 5436448785)) (lf 3514795) (lf 1116994973108994106)) (node (node (lf 16174686353) (lf 137453047545978) (lf 16174686353) (lf 16174686353)) (lf 6376087639) (lf 3424585) (lf 693632417067548680))) (node (node (node (lf 24740957921293) (lf 129751768203276) (lf 24740957921293) (lf 24740957921293)) (node (lf 16980091053) (lf 1125990077131866148) (lf 16980091053) (lf 16980091053)) (lf 1080994218401956012) (lf 1116982327450206224)) (node (node (lf 156134677938205) (lf 1062930885450235918) (lf 156134677938205) (lf 156134677938205)) (node (lf 110514207752328) (lf 7453367401470543560740) (lf 110514207752328) (lf 110514207752328)) (lf 69827377979451) (lf 810742501865848876)) (node (node (lf 24741897609229) (lf 108861987127366) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 9003074065242245660740) (lf 117112149942421) (lf 117112149942421)) (lf 3375385) (lf 963882483530252364)) (node (node (lf 134702591025301) (lf 16510042230) (lf 134702591025301) (lf 134702591025301)) (lf 1925315) (lf 3318163) (lf 9127116808))) (node (node (node (lf 918828892453707914) (lf 738667307521572876) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 17114325167) (lf 135250265948202) (lf 17114325167) (lf 17114325167)) (lf 7986913395) (lf 756694358065217564)) (node (node (lf 104464276209806) (lf 738675010813853710) (lf 104464276209806) (lf 104464276209806)) (node (lf 42336231399437) (lf 107756703268902) (lf 42336231399437) (lf 42336231399437)) (lf 1144052309766652090) (lf 927848737299611694)) (node (node (lf 1062952877965025420) (lf 14094073894) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5973385289) (lf 9224416983027188301898) (lf 5973385289) (lf 5973385289)) (lf 3309861) (lf 1080983768276009050)) (node (node (lf 16510288055) (lf 15570108454) (lf 16510288055) (lf 16510288055)) (lf 16577781959) (lf 3342697) (lf 1125984578365767688)))) (node (node (node (node (lf 13355835527) (lf 1126015364691345416) (lf 13355835527) (lf 13355835527)) (node (lf 1531963) (lf 127556637229126) (lf 1531963) (lf 1531963)) (lf 893035) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 1125976880844193804) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 954875284611965122) (lf 129756466200684) (lf 954875284611965122) (lf 954875284611965122)) (lf 66528440148023) (lf 1135014318951071772)) (node (node (lf 10847144912193109426215) (lf 8707745986390446866446) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 43435743043599) (lf 1107993268392067114) (lf 43435743043599) (lf 43435743043599)) (lf 17114775742) (lf 918841538581725238)) (node (node (lf 3288670225) (lf 1044943975134068806) (lf 3288670225) (lf 3288670225)) (lf 1126020317460381850) (lf 3547567) (lf 1720353))) (node (node (node (lf 756688309946753158) (lf 882786900220870668) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8389107765) (lf 135256305746036) (lf 8389107765) (lf 8389107765)) (lf 59930564993069) (lf 878287698908119056)) (node (node (lf 10330573028833030774792) (lf 1108000966450266124) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 40136939708425) (lf 115459727081508) (lf 40136939708425) (lf 40136939708425)) (lf 1144050110474928310) (lf 810740302842593320)) (node (node (lf 128105521160357) (lf 13288767558) (lf 128105521160357) (lf 128105521160357)) (node (lf 981902380739748034) (lf 137453047332906) (lf 981902380739748034) (lf 981902380739748034)) (lf 3326217) (lf 918844286085726280)) (node (node (lf 483381) (lf 1099008061383540844) (lf 483381) (lf 483381)) (lf 6376054815) (lf 3293515) (lf 9933225992))) (node (node (node (lf 1207006484530069517) (lf 738675010679635980) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8523341883) (lf 14094123046) (lf 8523341883) (lf 8523341883)) (lf 8523751471) (lf 774708756306296856)) (node (node (lf 10537361557) (lf 90169483231246) (lf 10537361557) (lf 10537361557)) (node (lf 50033081294923) (lf 8560181053094384680996) (lf 50033081294923) (lf 50033081294923)) (lf 69827243499579) (lf 918841537910636588)) (node (node (lf 59926403915789) (lf 129752708055148) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416725) (lf 9224281872839343685702) (lf 16443416725) (lf 16443416725)) (lf 3490073) (lf 1135019267223158860)) (node (node (lf 846777897163456660) (lf 107763145932836) (lf 846777897163456660) (lf 846777897163456660)) (lf 860263) (lf 3514795) (lf 14093975560))) (node (node (node (lf 43432789811215) (lf 8707601870102859120652) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564861) (lf 115461875515460) (lf 1564861) (lf 1564861)) (lf 974963) (lf 819744752848519196)) (node (node (lf 270361) (lf 891797398144729102) (lf 270361) (lf 270361)) (node (lf 12249124497688531337228) (lf 135247849406502) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 14020102025499227619388) (lf 1135002774548742190)) (node (node (lf 34637770743847) (lf 108861583835178) (lf 34637770743847) (lf 34637770743847)) (node (lf 5973286937) (lf 9224471026222716846154) (lf 5973286937) (lf 5973286937)) (lf 3227943) (lf 1135043456478969976)) (node (node (lf 3825655833) (lf 16778215462) (lf 3825655833) (lf 3825655833)) (lf 62129453998121) (lf 3211631) (lf 1044909887320277000)))) (node (node (node (node (lf 40134926016521) (lf 666610819571761164) (lf 40134926016521) (lf 40134926016521)) (node (lf 138001394393243) (lf 127556905664586) (lf 138001394393243) (lf 138001394393243)) (lf 1007723) (lf 3244411)) (node (node (lf 97316510998665) (lf 8707745985290935238668) (lf 97316510998665) (lf 97316510998665)) (node (lf 1630279) (lf 1062977065743908968) (lf 1630279) (lf 1630279)) (lf 69826975031351) (lf 900827138461597726)) (node (node (lf 1384489) (lf 1044950571801182222) (lf 1384489) (lf 1384489)) (node (lf 13893189830) (lf 1062958370958917674) (lf 13893189830) (lf 13893189830)) (lf 1056881) (lf 1135014320695902262)) (node (node (lf 11879702697) (lf 115462278119498) (lf 11879702697) (lf 11879702697)) (lf 1794205) (lf 3260741) (lf 108860308766762))) (node (node (node (lf 900812294652559497) (lf 1098959682335047692) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12685107381) (lf 90170288586788) (lf 12685107381) (lf 12685107381)) (lf 68726792233005) (lf 878301992559493136)) (node (node (lf 120409073885339) (lf 9224434963340837355532) (lf 120409073885339) (lf 120409073885339)) (node (lf 48933166948361) (lf 1125990074983694372) (lf 48933166948361) (lf 48933166948361)) (lf 113643749955257345633878072) (lf 918841537642201128)) (node (node (lf 1044931881915941000) (lf 15838904428) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1744981) (lf 1126034055449444394) (lf 1744981) (lf 1744981)) (lf 3211535) (lf 963880284506996808)) (node (node (lf 942135) (lf 1261606) (lf 942135) (lf 942135)) (lf 1056857) (lf 3457357) (lf 81372987605000))) (node (node (node (lf 95118293049483) (lf 891797398010511372) (lf 95118293049483) (lf 95118293049483)) (node (lf 8523341855) (lf 135250265948198) (lf 8523341855) (lf 8523341855)) (lf 13503584173789402480686) (lf 900809545872900120)) (node (node (lf 10537312397) (lf 108861181181966) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478226456770) (lf 1044950573277577252) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 140204713140459) (lf 1080958479508570156)) (node (node (lf 130304007577741) (lf 90169885933604) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804116164807) (lf 1108000970342580294) (lf 135804116164807) (lf 135804116164807)) (lf 3473693) (lf 1135020366734786638)) (node (node (lf 1098981675319459988) (lf 127554355527716) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 974951) (lf 3228003) (lf 84671522455560))) (node (node (node (lf 113809185431691) (lf 891789696731234316) (lf 113809185431691) (lf 113809185431691)) (node (lf 1548465) (lf 1107993270808395844) (lf 1548465) (lf 1548465)) (lf 68727597867093) (lf 900827138327379996)) (node (node (lf 29140078370853) (lf 738668406764765198) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906480331) (lf 1062957271447273510) (lf 15906480331) (lf 15906480331)) (lf 16980599029) (lf 900818892459933748)) (node (node (lf 3154436111) (lf 129752305074218) (lf 3154436111) (lf 3154436111)) (node (lf 190223699656795) (lf 1126027464285306984) (lf 190223699656795) (lf 190223699656795)) (lf 3162411) (lf 6420151563962208682000)) (node (node (lf 8120639529) (lf 1720362) (lf 8120639529) (lf 8120639529)) (lf 132506789404873) (lf 3342703) (lf 115457848066056)))) (node (node (node (node (lf 84122371432583) (lf 945833996468731916) (lf 84122371432583) (lf 84122371432583)) (node (lf 137451571470490) (lf 15570976872) (lf 137451571470490) (lf 137451571470490)) (lf 8255266859) (lf 3416479)) (node (node (lf 99516339658901) (lf 9224263826554996965388) (lf 99516339658901) (lf 99516339658901)) (node (lf 1468229559387799623) (lf 1099008061786194028) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 140204444672231) (lf 954870333990141982)) (node (node (lf 57727112241189) (lf 1126015365093998606) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465229) (lf 1044946171204288554) (lf 5436465229) (lf 5436465229)) (lf 3318163) (lf 927848738104918074)) (node (node (lf 11879686289) (lf 127557442895976) (lf 11879686289) (lf 11879686289)) (lf 2072781) (lf 3211591) (lf 630578717441228808))) (node (node (node (lf 10403045515) (lf 108861046964236) (lf 10403045515) (lf 10403045515)) (node (lf 12685058221) (lf 1044925283839049764) (lf 12685058221) (lf 12685058221)) (lf 139104396091565) (lf 918823943845543952)) (node (node (lf 981886983818403978) (lf 891794099609845774) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 110514274869385) (lf 1062939679261016100) (lf 110514274869385) (lf 110514274869385)) (lf 136905708339384) (lf 1080956280485314600)) (node (node (lf 1342130966965354539) (lf 90170289455140) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14295916741) (lf 1098993770953605188) (lf 14295916741) (lf 14295916741)) (lf 3440913) (lf 1144024269602144328)) (node (node (lf 4094074917) (lf 13557252170) (lf 4094074917) (lf 4094074917)) (lf 194621209395302) (lf 3424599) (lf 1098959682066612232))) (node (node (node (lf 112711552966797) (lf 1062934183850901516) (lf 112711552966797) (lf 112711552966797)) (node (lf 17114325179) (lf 14094123050) (lf 17114325179) (lf 17114325179)) (lf 132507057856689) (lf 1116982327987077144)) (node (node (lf 1288081174635479071) (lf 129751902421006) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 8634058124478159274122) (lf 9076843009546522525732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1144052860663447770) (lf 810743601377476654)) (node (node (lf 130304812884109) (lf 1098968478964940836) (lf 130304812884109) (lf 130304812884109)) (node (lf 16510542022) (lf 1062964974337228874) (lf 16510542022) (lf 16510542022)) (lf 3522847) (lf 1135023667417153620)) (node (node (lf 7986470967) (lf 13153894438) (lf 7986470967) (lf 7986470967)) (lf 7986798631) (lf 3178857) (lf 115459056795656))) (node (node (node (lf 6420178585566483398790) (lf 1107962482066243596) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1630403) (lf 1062958374046236742) (lf 1630403) (lf 1630403)) (lf 139104933028021) (lf 927848736091652124)) (node (node (lf 1315079681447624741) (lf 9224110705267177717774) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13758931085) (lf 129756465823782) (lf 13758931085) (lf 13758931085)) (lf 16980484285) (lf 963869287243235380)) (node (node (lf 12752117902) (lf 891820488291565636) (lf 12752117902) (lf 12752117902)) (node (lf 14698569883) (lf 1108019662845558900) (lf 14698569883) (lf 14698569883)) (lf 3326251) (lf 7600842268271616311320)) (node (node (lf 12416639129) (lf 16509747242) (lf 12416639129) (lf 12416639129)) (lf 136905372803241) (lf 3506545) (lf 9224263824355973709832))))))
set_option maxRecDepth 524288 in
private def p21234 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b607780ac815f03bc05744ef8a2613ba279c51309e513b628984ec89e3144c278455b8b1e156a2c1c5870b0514d62c385348a5f161c29745338b8e14ca2dbc5fd0b6d16062fe85808b7f183c2df45bb8c1e16ea2d3c60f0b4d170e30f85c28b67187c2d945c18c5217022efc5f30c01176e30385ec8ba318542f0452d8c2a14b22e6c6130bbd0efe2ed83be877317441dc45cb8b9a0ee22e4c5cb0771162e2e483b884db162c13645898b1209b264ec505082e0f5c22b4b9b84fa2eba06fc0eb01bd023e078808e81c303ac0704329882e2e6a0c8c3290321326e1f081148bff08bc2ff419381e2064a61ac5171869303e1018c0e852309f414842db85020b6a198c28306610cbe141832e99331084169428f84fa0a3a153c27f054d0a8e13f82a2854b09fc152433385060cca16bc28105ad0b7e14082de85b30a0416c42dd85020b72082c0f302092f4e1ed8bd2820703cc081410981e60422620c27d1881325e0a485608b1b09b42c7858c8553003c1544c95883a107c2088b209737106c2078b348be311bc2388b8282ff0efc5cd85f082fb05f4139817e99270b941444c9188320b42646cc8d06692eae2cf85628ac3158407c45d38ba60efa28fc51f05aa0dcc5d5833585060cd2647c419178932361b98bc498df0f646374bab86a62eaa5dfcbbf05a916462ce86130b21322e1568c8998720a6a643cc3705112ffe5ff81148a77171c29d4be987c22fa2642c1230225320e1c482de8c1317cc30446198be61862640c00d001131fe5cf8bf298fb0a7c63dc59f0af130760a4813e97c703f42b0c3bf183a158230bc40f0bb1175e63a85a089ab11a420b84eb17c6135430b85d698f3116c22a45a38b46045263bcc6d0b4131d630385f098e72e542c94c71983e0a32637c417175503fe08f80fe98db181c2f8845698d715ec14f45d98bb20efa634cbd70225319e2d584570bdf18542f74be997d204522eec5dd077d17562ea83be98cb05d409e4c6382ea0502630c2ad05112ea610a813e88bb0efc5d4829a816303b40fa80b08323145c0c883ef08b9317e20c845505a217d62d785f498bb008c05a4c5b833e059a2afc23509e10bbe143832305dd031e0768227018d14a606f83770a52157a62cc0f10092032a62bc0ed0462011c06545ff8a2611ec27945cf85060d24199457387c215cc08945438bfe173c2a1419383260cb40464c5587c60f2a629c27f057e0a42293c2350a4d314631285598b9e1562627c0ed0162152406345918b220a32626c0410011312e07680c6988b07cc0768371015915362a685758bfa15d2308c0ef1889152e307854a8a7f152c307853e8b0b18a42c2454f8c22173c2a74187830e1172624c0f3001130ce11a80ca8a8311e461945258a4a1502294c5290b89149e27986250a4e1564063455d8c521572612cc250b750a5613e8294988f1884291c5230b760cea622c0b10a92032a302c6150c09014e0298008988700f4004410781e6041a620c2c30521309e61380fa8a8b14a42a24bcb97520efa2a9c3bf17960b422a4c5530c3e1522064c0ed046a13cc31285270ab203222fdc5250bf500860108008987f010c004405980b2002261ec3e118770a7461cc28b186f2edc2ce4c3583260cb422e4c33845e13ca618c60b0c3b187c30e4c2f973e04fa616c28d0b3630ae2b480fc985315ac0894c278ace16662e38598984b183c3104c2397fa182a610c289183f0efc2c88c1d8c26174a5f3c03b001114ae309852a8ae715cc5f3829c983700fc00444c187fe1302154c27f05511dee60380ca8b730ee42dc833c80df01c4037877a8eff09f41c8839305291df63be806d0efd306622d83cf08a90a4e13e8292982f03cc0994c1580760182306c5230c19301e1dc85530c3e172a062cc07018916e62e5861f0b71304e21184489823067411f810102c1303e0808c0d847e0742605c23f033a09ea604c4230795301e2ac826d0a4e162a602c2590435300e05a80a297f709f45fd4bc3978604fa2b6c3bf0ada0442600cb950b552ffe03a856f0a73181c29c4bfd8c3e154a5fdc3470665185e303861697f30ee42e086290b912fde2bb85e98c2617a228cc5190bd210e25fac1cd0211168e5f2829a8af7171c2d1451d8a3a15ea5f9c171028115fe07d856b979e15aa290c5210afd2fc621082d517df2f0c0a04bed822a2fae290857297d315cc14f8be78a42169229bc6150a6d2f962d185c70ae12f165e283be8b5b181c2d64be3881e0efa2b4c5210ad12f8614082f505292f7e0a48bdd81fa2f6e5e7857697b305cc09e4bd7877e15b62b686150ba92f5608f80fa97a705dc08a4bd1855a0a6a5e7c6130ac114c63098530979b147c1694bcb973616b25e4c09300162f1e01c8082978b176c2d782d4978715f42d7c5c70b5d147e2d783bf0a3e176a5c9c3db02e6146c5c94bc18072003c0044bbf8b3e16aa5dec2e517770b4c1468bb98b522ede3098590976b045c088451b8af2146c2b6811097670f241e38bb18072002c0044baf807200225d6c2e505192eae1df829f175317542cfc6150b3d15ee2bd813e973b0efc5ce8140974f181c2bd4ba582822e8e1f08b989743175c1df4b8f971e2e7e1df8b9d8af62e6e30385d6973304545cbc579172b18542b64b9382e62e4620d8140971f05cc0a04b8d82e604525c5c2a10589) (ReplayFast.packedGroup 6 0x54c0ac827a8bcb16642f2452b8a56006a6c7c2fb02ba019203ec19900fa02626c6c4dd0a15362e173828897730b9c5dc828c9b13042410181049b0f04b40834d8585720a226c1c08900353606082823f020d35fe15782889afb31d464e44e78a06139a6bdc387066935e618882d49aef09840744d7584ba03a26b9c19d047209ea6b8c29b1adf15ec2f24d6d8782118c2224d6b870e0b726b4c2e505a1359e12e80b901c9080625282009acb012c21b8d63819631442784d61882a04f26afc1a7013915262a480ac9abb0e1c1994d5b86020a426acc39307320cca6abc06700c6067c04d42218686087e05480a5040a02d20ebc21f04de08820eac1d704ea075263dcc7b05350b6e170830705b505fe1eb817e99ef115c63a8d3a985733dc07e460388fa30ac3014c27984e0a2a6aac3070535354e17a8c409aa30e2c05e4d4f8196064c29285569a9b048c0884d4b85ca14a22b9c35303b215ca6a4c3db0221351e1f081109a8b08545ce4d4388da0efa6a0c2e70aa505fe64e846d02fd34fe01d80cd00cd34f61e9829a88bb0ab422e4d3b87b62e8269ccbd717a534de0058cae9a6b010c1c482dc89c705042718074889b104c2264d33846a1dee024877a81bf15442ae80de9a6308540a04bef97de0b42697c11f022114a621085288bcf2fac2f345298a520b42696c3d1174134ae0a38d29883604f2693c57b053534960bb81109907320c09f4c358c3a17222a1cc350a86064a691cc1f0515126624c86090bb1348621085529a3f30a407c4d1d8a9602ba68dc4231815346621186069a2f109401e82fb05b515860a38560999f333c0884d15855a321a61bcc370535321e643829a88bb0f4c22e4d13801600ca688c24502cd343e2ed8ba0889b0c440ba844c9a1b0aac204444d97422e9c2d68c750899324e0b98c929a170c341684d0982e615b2683cc750b5a2e9c1888175089b113409e4d0582e2324a678c35319bb0cdc1984cd9852a0cdc23e4cd387160cd2658c143196133461728cf0996b0a0c5f34caf8506306a654c23f032a09ea087c1e1021d324e5d085d5174e2e545dac13d02862ed40824bf9834211825cfcbf906ed2e6e18782d0959b0abc3f04ac58572324a555c143195123de101813a8107069c041412f825e18560e281068c1f030c028460582620b0420444398872334c1eb8ba1077e2e9c2d68c750af627546828605027a11341888cd113a118160b98175155a003c47b452999ba16c221cc61507ae0efc2cc8ba10b5a10e43078cd3159a0b4464c830d06e614a4562444d85a210d422a44398c1e334c1eb8ba1077e17545d385ad0bb631d42cc86050c2a2b341688c99060e0dcc5cf81410872083c66c844d15560cd41a981e109392aae5558b9b15612e7e1eb8ba10b5a32641b983bf0b3205cc2948aaa959b185466982e5139d1856307833f03d1183e669860f0c2a2b322fbc5210bed18561eb830d19922b245d083bf0b5a15ec30a460f99a62abc0b98cd307ae0efc2cc860f15920b946648439060e2b5c5cdc3e51969183e669817307ae2e7c09e814b10da17545ca8d0111f22e6c0b98b9f027a17542e88ba10b5a0f143078ad7087232bc170812318a61fa2680c1e117a5334e68083d7174216b40a485db174e04f466982e502e6277a682c30d05aa0dcc19a835319a934066808d03867e33a2680c3d7174205245d3813d02e6279267fc337175933f627082630a1d080610084bc99f70b541b9833299f30d04199460f857a183c1524cf78a3a15920f4c29507260cca0f3c1e904e2079a30ac615053514a6172852899eb0b94679cba1077e16b42cc8cf185a633be1b9852986660cdc14643ab875614a2676c38b066533ae1a1833299d30df4199461f8556187a650c57d174e16642d78ba105120b441e68ca099c70d4c671460f860e183a673c33f0665339616a8ce386e60cd2670c09500c1337e15582a498d70efc1878c6a980f0c342a9453b88b60fc215bc2b7180d138e29d857c88a70b0c149443988b617541df8ba10bde16bc5d385db08a60b4c0a084390a060dcc10784e909c53376290813c99b70afc1494cd98872114c274850309c5335e08e80f899ab0c3414f4299861a0a62669c2d108a210ea668c00f119d333e5cb813c999b05c408a4ccb97960a72664c2e50aa5331e60f8c92998b0a4c1cc829099871024202820b0979183e30782d09983070407e4bb997720b4265fcba102e232f65d3813c997704742b64cb982e204f265bc2b1053932d615282ab192532ce0a18caf1963045c0824caf85c210d414882ab07e132b615c87dc9957085c10c827a9953083c09f4ca78c16187427742ff85fe0a52652c089009d328e0a48ca28c3f187c1524ca3824a03e2650c2ab060e0a9264fc13d19072f6c07c4c5d89ee1392619c5950bb610f2605c27d0795126e25985d50c0a126a3bec4e908b210e2314c14b05d210f230fc30705a1185616886138556183e17082908c0f03cc1e546018076033405f45fd861e0a7a2f9c0cd015117b61a882948a5303ac29440c581da0312293c0ed0a4d01be037877c8bc3010c64145a387c2168a058c36b0161171e1048c5c8abf144c2af45418a2a15020c3c517030d163e0768c328b0f080c60544b78a2a12da065c0ed0195022e078808a896b145425a409181e20242046c0f10119)) (q (ReplayFast.packedGroup 6 0x10cc3774bed82e62fb46fa4e8d839a041a68fc3d51a3d3a2e1f38ade9c8b00ec7224d1587a6345260cc3df1831399620c8e649cbf0b3472f4e3d850238f2064c513019132161ea8c849cc310547304e33808638ca16fc04305bd0a9e1f282a69a27024c6894e89816a029a743c281001e3132742c0cd01752f0613f8bc09d07067412381669d0308e410d4e7f89ea137a6fac3cf1be9347e08f8d1e815706f405580a6990309fc6404e6d8262041a727c3e30582393a6eac3531ba90aa618a82a89a1b39b46864c1389ea304a60cc1e11999175e60c85d7053539f627a84449a1b0f842cf8b95053634346a34e33884e38ca16fc42705bd134e288851309a539ee25c84829cf339e45a78421163539e620f841d162539de4f9841f142539d65e988ea8137068c04d4d6d89ea13846b682730a1d39ce210841d1401343608b8d0c9ce30f5c6fa4e6f84d2143a24ec3d7082e1272736c45908a939ae27a8e431b4d39a627a848a9ccf34044754e6588362c82731c419082e2db2730c41f08422db272fc419082e2a2a72ec2e7028e095a70ac1bd1c2a122272dc4170832287272cc46f13d9395e0cf89149bf737ec07c4aef87b60f5c5774e5587b60f5c52b4e5386ae289a728c1c11839386e0de8e1a9c9f12e46da860988160694230449d8bb2182424e4e4d879e2ac2725c4b90911333e0e68ccf17e939261a7848a999f041c0a18117199d2ed60b98bb4895312e42544e4788e22cba722c2f907060b62721c4df1c83097c2874e3f8916120c10384be85470aac1514e3d884e0f2a4bdc46f12f52ef62098bbc97ef2fdc21d4e3b881e306271cc149027938161e78e049b4b369429d45bd8ab616f230fc5670b3216bc30f828885f70e3417d4e3788320c441e78bc49c6b10641e783be9c670e3416e417f882e05fa718c31118bd38be049806298a313bc628858e9c5b09740724e2b861e2efc2fe4e1f87a6387a6aacd55179138a65ca8c9a9c4f052c7104e25823e36b22b5c11f0ad634ba711ce2309e1387e70f85d295db0bac6304979838225e2439caed029e21ca711c61b0b820de2710c415027d040e09d81029c3f2edc6304e1d88d611c45c042df871a0b7a61bc2af186d386e2748dfc9c3329a42088a629c2f11c45bb45398a7201d270ac4b107e52bd61f083d315e9384e049802e9c23047c6d84e0f823e14ea61bcc371afd2b96237847115c93836157829a9bf737ec21d4e0b88e2247a65bc3d3196d3826059802e9c0f11542ba8d2e80cb01841d080649c0b10642ee47ad823e04743d64e03819a029248ac23f02c524364868915083e24226f3c2ad1bcd322e1e98c8a9c0307540e88205014937fe06b80a49bfb03f421e8dfb8bb615926fcc353095937de18180d700cd37d620d85dc9be7096413d4cc788260abc6634df1881e0b946034def861a32226f6c40f077d37ae06b80a89bd30cc41c8833482af057c0ab827a9bcf0abc3d64de582e634ba646c3531919378e1c8839905b9378621082d49bbf356416e4ddd855a372a61ec2af187935ae6ac8d6a99a30f54301c11f0b2f17742b481ab97d603ec0d58112854f003416082a688fb047c217c1c101f510b62098cd08857070423e842b051a166c2cb85690bbe10b407e442b885e10ac301447d8bb2177463885df0ad211f421b80fc9bb7104c67a490d883a10844864dd987a60ab46914dd785ca237a60ec21517bb05245ee8c1c9bab07642564dd38286019a6e8c4211a0931e62078c78831f03c40c74ccb87a6332a664c4131991078e0f681e287730c841dc4d078826341a29dc3cf0a7510e620984388c53104c3144d9f81e6367a6b2c2331ac935a62098d689a5f0f54697410f87be043a14cc3d9053133561ec8cd48a4f144c2934db587c636d2203c3e3080d36ae2128daa82730d441494137827209e409b4253875a094a0adc37102b5367601e8d9c9b1f00f46c74dcf83fe02ca6b5c4271ad535860a58d609a4b0f6c6924dcd88420b426e5c3e1053918161f286048bc30a0c2f044c1841613020b4c3e502d13726134850a9b8f09a40744dc5841a02ca6c6c25f1b192fd60798bf49b870c4c0bb8be88b0b09cc13c81e4893b11b424e457598ea15ba0bcc19502f1151e0ae810484ab09e413b81ce83c709541b28497021602bc0f185850a8d063e0c7801503ea16242ba81269b8300f416e4cbd883605cc65e8d3a9b7f0d5c19a4dbd8bee115a6ddcc51019512761eb850509390bee212803d05f60b726dcc345066534b62378d2c9b6f04c40824db589721012203c4b9080d343e2088d0e994f0c440ba85288b7f329c25b43558b9616fc1aa4db397d6326a6d8c3e1022536be1c98c5c9b5b051c07c4ccb855a332a1dcc363075a0ee26d5c2f305b9307620a8c1c98570ef4615442d885a11f26d4c23f039d369e21184f509c936962e885629b470a0c3034da1866e02a26cfc1650d99367617a82d89b370f3c20785d298f30f3c5d08c7518f1366620b856c8ad715ac07c4d9789721212687c4eb08d22f0e687843c84af32642108bc281bf037c62540e1876a095c0704d95846a13ba6c9c4b9081536460ae810882d30b0400682a482cb059413b816897a30f3c1898bd09a17106468543b184fe0a0418b425387660ec435082690ec907e6036825301c1056e0fc84b482ab056c0aa827a82a7) (q (ReplayFast.packedGroup 6 0xd9c14382ef067a16ec2da419380520ff4165415b879203cc0ad816481cf030c0c8823f000a03cc064858f0852155c2ac8165122a1494312890f04e6067c0ca81a11b2a0e4c32286eb0ece130c0c9821d00d601b405f80e70d45064611f83c901e6011460881651a2205842148273030209e40ca81a103a211cc27d844307420e4c17e82f701420644293876a832308fc0228c1101e634440b2842902c209cc0c08195034209e40e8847309f60f2422183a107260bf417b80a101da01f46ac8483000a149c360875d0c921bbc3b6832d0a2e161438a810b032202fc10e84df03be3a4c3b041df874e0d8429185ca8323356452740a18d0e1a34333862d0cd61a2457b832d09da188c29285fb0322061c228867507d619f41658319002601ac047407d879203cc1cc839b03be0284022807d02ca08fc0adc44303420582050c61107221b441ce839b07320f240028de301e6229c0508449088611cc1a784811b5208fc0d0827103d6080c10281fb02c2018c1bc86870d1a1934345866f15ee13b4310860d02b61234247835d0d050de623986530cba0de43b7465d88e60322329c0c90cc118461ce839901e610a442c80ef921e0592050c0f303aa02841c886d1073a0e6c1cc83c9000a378c00088a70892110c11f8c0d181e068413881eb040e058403180ef0a2a0de432e86610b1e1564312855f0986132410e86528a2b1da43b7858f0ab218942af84c309920874393437981da00141e4851506e22f743a7876b0d82184426184e5043602f41bc8c1d0ead184600280f3043a02fc3948a3d149e089c08e861097bb15242c746b181e6132451e8a4f023a1ac2077c0050d0e1a3433c864d0d16144c077837115ee2f7431084f1045219c410d80bd06f219f460ec07b06310de61d4831f06f12f761b8854b01592bde26184c9043a19c2453c39d0732229c487c00501e6018c72b8066914f0e4445586d181e633ac67c81d483bf03cc1a5834d03a901f60ef839d0cd20e6436680490c6621641c886d507920e6c224800500ce229c17382cf15ee2c2c368807d0d8a05c4487807b017a29ca453c0f3079200146f1839b0732112442c88a703aa0d0c5af48a787920e6c1cc8449000a378c42c834f133121660ef839b0db60e6436683c9089210c436b88591dba1182450c3c9110e30745ee88a7041e139242cc39d03be0e6c36d839107321b3400280670792378c0de834f069a0d0c42c88a105ca225242cc3c901e60bac1748ac716722c145ee84eb041e139459d41df800a0e741cc8067073603cc0ef81d506862164770814b029e2732770c0f31dbf21b476cc149111131764558acb81e62b2c0a38ad596420b9c5854acb95960b9c56a485981e60f24224800500ce0fb64558ad9028e2ca20efc3c907360e642248005073a019c1c8834f068221640ef823718ba02fc1f68ed90e9e012c42f4ed981e622ac02587490e36308e51e84c9166b051c59a43ed8d0e1a3433884c91361077e42c8481069e11cc1cd839d01e6073c0f58203040a07ec1f6868d0d16199c326866f0a2608cc279818901de1884313858d0c1a077c0ad43ed81e60d3c0e7820310b23b741a0848108e60f241cd8399089200141ce8067072208c461188ab00961d243a68edf0d6a0fac1f684650e95308e3a7804b106921661a78edd09023b6423983c907360e642248005073a019c0798edb04623b843a7876f009610d43b6846507d6216411b81cf03d6081433083710196308c25b485987220e6c1cc874f06820e741e480051bc602fc53782e510b13b861cc839b073a3b6c118834f1dba0d042408473079211240028067072203cc21b84330e921d343a5846507d63b7c11b8c5d017e1c6c51e84c9029e219276fc0f3039e09c40f582050cb60dc42df84c30992087438d4edd81e6095276dc68d086e19e276cc34b052a0e7c2414ed784ee09e40e94ed5868e07a2769c14719813ad60a380fc847702f411d821c9cc70f4c75a4b6996d2070456a47b38f6607043df4e6189f6122a6f6c2831811014e006827f01e636dc0988053192b0b040068032964b398464a8e6308262c92398c2151529138e0b884e28a9b1cbc39883ca824f0f646f6401583da0054056854d024d0f461e88c7097730ef45dc4ed186ae334a732c40f1cc93b3e2d78d0a97df10845f74ecd85ce32625ddc3371775175e20785d69d970f7c0894ec9828e347a763c14917853af675e8bf29d8b051c6154ec385e60a4224dc3d109353b060ba817e827b108409e4ebf99723af65cb8ccc98cb106c632456b82e215aa643c2af07c2321a75dc41b027d3ae61fd8484989b0a04626452982e60c342944eb78416067409d4c4d8016313275ac2ad18751406280839519f13ace14a82c49d63068c04e4c3f884611822e1c281187d0de616785c90b860de21e3c3c707421122329c6530caa0022757c24502c134460cf8160986330c425b4581833a34420d5c1ff0169063608f83d5055a0a6c2ce85a5179e06aa0a8c18d0b0205cc0a84df383f637ca6a4c1731a913ab61c88da697ef2fdc09e4eab87ca0f2a754c0a101653a9e52084eb14853a960d380989d47018c03c8d569d430e6c2214e9f8782377a74ec2e705a53a6e12e821c9d33035c1d24e9783ae3a5610e825d01793a4e250835c9d230f4c14e4e8f85ea0a42376c6ed0d8a) (ReplayFast.packedGroup 6 0xcb20c4c3330792112414a81890db60de411241898792112400282dd06660a540798189044a0ee45658c230e91062611486d50c9e1b4c264836b188e13ba000c0c7014201f40de83c901e60754000824107420e5c06780d7013e0744224833304e207ac10382030436062436d86d50c9e1b4c36486d90d52293c51e84c906d608a423b811f0b7d06261e484e5000a0b74199829501e607dc112837903120ee43108acb0a961d0c32d86b5149e28f41b5811d015d0de61e4800505ba03cc3a78379159508961e4800505ba03cc204847f044a1d3c51e8a6f05ca2282112c437078907de14a871b0a2e07dc56588b483130f2400282dd044a06241dc8acb09e20f162648748877303cc1bcc14f14790626112840908a213ac23f400181e6075406380a100fa00141e480a5040a074413b8237000213941c980670892062436d874f06f210d417bc4610ed90626079807d03aa029410281d107de088c0c4824b878a18920c4c3c90142031c079807d03aa029410281d1046e000427283930892130c1f782770abe06241dc86cc831310dc21984610e9500061f782f701e601f40ea80a5040a074411b822304ee09bc06380a100021dfc17f829505fa1dac36a87230a260624322804718ae10242ac847f0c4a1202000c2f701e601f40ea80a5040a074411b8005000235641c980bf05961c8a0c4c0ed013a009c0f286bd0e26062412581ed094b09b41e2c559189500061f780f300fa0754052820503a208dc11180c7014200141d2806700020f1428b84a50096053c0a5874f158213ac56144a5819611fc2ac86250949145e39484370e351296240874f042a123e44182e5110e0e0c429448189d6114223fc0f310e20524447445189de085444643c580020f2405080c7089203cc03e81d5014a08140e882770d9a1b6c1dcc4310053118436b4001879202840638449000a019c1f780f300fa0754052820503a208dc13b80010d9a1b4c3648409009218cc04e80290d960a1c152cb49042a2c2a000c3c90142031c224800500ce01f41d283ef01e60754052820503a208dc111827700021c6c025884680031024023804b0c7e1d3c04c809d0052144c1e283c90a9a03b4000800518960cb42ad80bb06fe01ec152874106b60ee43a24409916e085444543ef85ee031c0508005079219a434383930efe019c22486791db60cb41bf838318b90de63bf835d86fa0e0462e432d81e6064c52042f781e601f40ea80a5040a074411b800506e602fc17b807d06e60ccc1e480f3040a074411b80c709ca001451e80a103aa37dc16586c914be051c42d42f7800a03cc03e81d5014a08140e8823706e602fc10283c901e6074411b80c706e6139403e833305ee0c66165872885ef08141e480f303a208dc063837309ca01f419980a105ee1b2407982a11d4e06442758a8e85ef0dcc19982cb8e62297a150c0f31546291c0a48a6883ef1ca439384770e41064654f814914c9031e03e80f304860e8c7008395000a0e7c03e8333074602840de847308fe13ec27b8191018e02f412e80be818f0014033829501e6075c51e8a4f14de064c06341df8cce19bc085866a818f1b3433486d30db21b2414380c6832301f40508243072a0e7c1d184f709f603cc0028067052a0ccc10e80bf147a29bc0c881930d9a0a1c36941ab8d020a1c33c419180fa0e54199839f052a13dc0508243074611cc23f84fb01e6001410e80bf14de293c51e8067037a06440c986688323064c36986d90d92031e1b480c7032215520c9c193029e051c531419390be052442941918b7618340c8833b184d06460fb811f096d06060168c1681df0b9441740e7808e012436640a181e6039c050839f074613ec07740e7847e01f407981d5181a09e41028dff02c1028611f807d01e6120c10381cf01ce0dcc0508e9902b5028611f80f30142245418181608143028403e80f3047e120c10381cf07420294073847303220004139819f033a064c0c080330169064e324858f0ab218946ca84c30992087431c418180fa064411f80e7032602840ca819d0356060413980ed07420dcc1998473000a077c2c785570ab214943128d950986132410e8725017e0cb4358809083bf01f417f8373066611cc3ae876d0a2e0cb40ef876105962e2c150840706b106ae0ce8195033e03b41b9833308e6000407983c502ca10a417e80c90eba1db432486ef0d82145c19681df0ec20b2c0d5873b0066102400b83ef0f4506ae0d58b8a85971bbc3b684510ead06ae3b683eb080e150c1ac807105421d5a050c1930742039c1b98473047e03cc0d5842906060bf417b8c111a2205841398181032a02820d5c3a103261a24346851300fa1a04079823f0906081c0e780a501ce0dcc199847302ca245417f805d04e606540ce862d15ee19ac33380f1065a077c34181ab0cea0b2c203835c859719ac3168001079212fc5c584a5094219f45e3866f09be01c408589028357199c316868900020f14155801707de00cc20487ef0356042c337419381e60684220891481cf039c0c983a107261a1a0c9c0f3047e01f42418207039e11cc0c8800507920a540ad80d7121e018c05286810cf210a42218193059619d2073c0f3047e01f42418207039e11cc0c880050792030c05280e70ed61d741c9877f0e9e056c48780630852110c0c9873b0597)))) (q (q (ReplayFast.packedGroup 6 0x5e605880010152122c01481c10e0e19b4357823508ee046c08e870502f21bcc10086ff06c200046278dcf0ca105e608d811901da08d428981dd094902c600080a9091600a400280f30f0a26bc3c381a30232046c08e87bf016219b4346868101ee06fc2ff86690c4e1634124816f042219ac3388179032a08e40b083031c5d02c6000848b023a046c08c8787135e1e1407985270e0e1d7407b81bf0db6312c2aa85590a9609b4058824903ba05bc10886610e2a1bbc39481ff032a08e40ab816081c31abc063c1c1034502860a3887a813b000437c8707046a130c10b8d650abe1b1c312815b0ab20114065407d818e0e92014c001000a0f24014807d013a02840ad823901c20e4427280bf14b208540e086f481c3000405483a51282031e1bf8966814300041cc8d590152259a04ec001013a051c0e086c6813b00041e4887b105611241cc80a880fb00040028045013a294c4b485f300fa0e646e9409d808a00141818067028601f600081c10e0e19b411a80cb0ab218942af8215083e018609f80478aee2f3c6604029800200a44b5848b0682259a014c00101520d3c1a18b0080030f2403e80a1018e00042398483040e06240148d59072602740708daf09be08dc12f827b008e060c0c9814900c21114181845f034a068c43c811f115101860c1809d03260524023818900520e4c1e4800101c236bc11b80c709be097c03e8483040e09ec6ac80a100c1068e36085270ccd01860028aff1156018404a81990346025c48c880902e2047435541938306011c01483c9000203846d78237018e01f424182070726137c12f827b013a35640c480a1000a2774444830300c22ca40d381a3012e064c08e87f683271b0421986be830703cc4e6804700520f2400080e11b5e08dc063807d0906081c1c984df04be09ec6ac818901420014079818310da0c0c030809515b2069c0cc88f902e21bb20c1c0291ab203cc557404780fa062407980c70002120c1038029079203846d782370726137c12f827b013a356405081830296051c55780f3008e2b620c1c48301e627344ee814f1652011e1e484df08e611140d3819b034a39ac25181df008e149c32440e1831200a41c9809d01c2060c00280bf1ab203cc51e814714bd060e002818900520e4c07080bf1ab2031c18c8183031200a41c980e10ce21a1c2648005031200a41c980e1017e0274150830310c9060e002818900520e4c07080bf013a3564000847301e6032451e814914bd027601483931ab2062406380a10db6060c04e40e1800a03820c1c0a1018e1b6c0c48669046a000423984c30496365204ec005013a1b24070c2371d2d027636a8005041e132405f8a948053062406380a100fa0f2414a83a5089200a404e86cd0db619a436480e1009218cc0c184310dae069c230418383060a94173819316420e0c5314193842a2a8c1c18b6c83070e041c2818314e60b9c543418385d60ba453640e18142031c04e86db031219a411a80290d9201f436683c90892001403383a5052a000423980e109863142070c2350812123c06585590c4a085427740b9842a219204ec029079202840638449000a0624033807d074a0a5404e868d0e9e1ca402580b9029a0e0c070414d81e605340a4888305ca221a0a6c86905ca21aa070c0f30326213a05cc409070a0cb204ec189000211cc05c86790a4e038401480b9031219e403e80c7000211cc00280a100ce0f24224809d0466144c24180f308661d2c0a680e7029e052c31f81a71d4a119451b84b90176038c285414d8e3611fc10a871b08fe084c33c80ed000a03cc4ee8867029a064c06580bb0ab2372413684a303b61c32070c0b9031219e403e80c7000211cc00280a100ce0f2422483a50466130c1be83851b2a18942ac832d03ee032a05cc3c90142031c22480050312019c03e83a5052a10dc1ae800108e608cc21b84f30c4a156403e80c7031200140508067079211241d28029052a03842048acb07060cb204ec2330792138405c843709e618942ac809d03061a44396804b0811060e11984c701c319c402580ca813b027445b804b0ce102e6079871b0ea6131c04e847f029e052c561409d81e6102459a8ae280530f2405080c7089200140c4806700fa0e9414a802903ae0dfc1c1809d017219e476d8c5c8173027411b8029043a096c12f8273018e01f40c483a503ae02e400080050142019c2398231189615442ae818303aa1dc435286ef01c201ac03680990c91075621b852683071d4c34c86e301c201ac03680990c7d027611b8029043a097c12480c700fa06241d281d70172028436d86690dba1a5411a83b501bd00a611b83c90142031c224807d03120e9426e8385043609cc12d809d0dba1b142278028813b08dc063807d03120e941c2821b04b609cc1248c0507020df426180f30002120c10381cf014a0f240508449000a019c14a81d503ee2b2c33c874f0e1a1b8c07682310abe039c28981830c4e18fc2c6809d03da009c35a41f781e6053c0a58abc83ab08dc063807d03120e941c2821b04e60df4261800107920284224800500ce11cc4558edb0462032c2ac862503aa36543a741d5886a10dc17b4189818e01f40008483040e11cc05081bd079203cc12083a1072e073c06780d7013e062410d81d704be137a0c4c3c9089213940c486c90a2e) (ReplayFast.packedGroup 6 0xe74199800101e6035c0b286c7028e22aa013c001000a03cc014807b004e02c404380a90dfa031c0ce816502c60bfc13a8239182e02e41c986f900c600ac37b82871309031e0008027010e02a405886c7028e031c6ac89a0818f00140338834810f02c4043807b0002009c383823507320e4438080b9013a1b1c0a380cb0ab218942af84c3098a05e4384826f0a1902e63808707000a0f2437a84e5017e132455140b1804e021c03d83c901620e641c88449017202761e4823902f2137c12f809c81730004013808700f602c41c887010e0e08d437a84c9049613c2058c08700f60004013870700520f24079848b03061bf4063819d01720584058826f04ea04d406e84430df2130420087050dee05ec23b82870dbe05cc57c40dd800235641c980488173000437e848b0e0e0f2402283030886130405c40c78002009c37e808700f6122c38380290792111436384c1028e02e63828477019102c6079819d04720582024c00507921bd427280bf0595009e03d802900020f24024802708860e6424580b0804f000401380a300f600a400283c901e6064c0638de307320e441a580b900ce06740b1823901c1009e024807b0052000400283c901ba122c1a7834b1bc60e642218027017326144cc80b910690376024807b0052000400283c901e602c40c980c71bc60e641a6802703822da45a388b50173051c1738d9e804f0824002806700c606740138c168163000400283c901e6110c22283991ab20e4c181819d02c202a411c84e5017e022c10a87290e4211ec5484049810e01ec01480f3034a012405882090302305c09a873b004e0fac1ff876f06da07cc324822d01e6070425b860b17fa032c62c8c57008a1d3c36d844102c902c6043807b009200a40d2822d01e619840f880b1182e04d400983ff0ede0dc462740b1810e012403d866103e20004051802903fa082c38a876f090a0dc40e0896b03c231142a784b4809300a40d2808700f60f24079804907d604d4232827104ea082c293847908f61d6c1cc839108921454022815a809300a40d2807b000203cc02481350416082424280a3038226a2024c029034a021c116807b00020ffc20080b10e7202e406e86210c4a152c2ac80490e9a0e640c984410db2051c06540498ab208b406580450092191c7588013004e197c0f880ae81bb08b40d140b9810e08b4014836706de1d6c32f839904121d3460b80270c8e068c0248dba816308b42a0811b0c4a0db41b883690ab2195c39982090732305c397802718b218ea043c029000219b404380b10d1a02e41f583ff08021a2c33a836d023502e60148087016202e41c88687000219b4346822f030e06940798135026e09c40f5820b0412004c57b868b0c9a13c41b88d1d0c4102e634681a5000219b4079848b0d0213042ff868b0c4207cc1b4854b02360fac09a81370412004c057864c816300a40438187000219b4002839507360e7c05880a900ce19a406e814702f202fc05c8670830f0694000866d01e609d409a83eb07fe1004345867506da046c346839b09fe13f40c4411b83e6150423c8c30810f00043368029000a0f2407980870d1a046c2218445073235641c98303033a122c340816108f608e405f8a908237000433680870d1a08bc344802901e6064c1cc867902360c94137827704ea04d41f581870bf218740d1c1c109e5061e0c3817b0cd5064e24581898152031a08dc0010cda021c346822f0d1200a408d80a301520d3c10483910d0e06240bc8671099207045c341898d1a00141e484c309ca137c278825f0312188a08dc689000219b4043868d045e00a400283c9018e11cc245848509e60e4410586230236139426f825f031335cc13d80670cd2065c0a3866b02a221ea08dc391000a046a043c0010cda00a40028395073602a406e8087018e13f408dc17901c302fc4a7408787360e7c14a800101520e541e48005066619b408b80f309fe13ec22381790286067405f816114de018c0d580f9010e19d42b1802b0a5a006c3d9402980f600a2058c24701e610fc0d0816280f70e6c00080a9072a0ccc058807b04ee038427c89a081c30e54000839b000a0ccc0bc80bf0e621bd2058c001073602a41ca80dd016208f40bc40b180020e6c0548395000a02fc05840dd89ee13e4063c1c1135d02c61cd83950666252a045c1c1136501ee1cd8001015200141ca833300f602fc37a873109f2253a03dc001073602a41ca839f000a03cc11e817909f2058c03386c7028e20d2014c001000a0f2401480b11bc60e641c880e1041e031c383866d0d5e1be4380823501da046408d811d0312064c0eb8179017a08e406e844900ce1b1c59281471146032c167855709c61bec292808b104601ec31a419380021c1c28983c90986137c278825f0c4e16340b7817b0dbd0626000866d04e609dc0bc809d813a086a063c0e101620e441cc8029018e03dc0c4866903261b6a0c4c005079208e40ad8179008a018c26184df033e097c0c4817b02e619aa0c4c22d01961564312855f02f605cc3774179800a3a5a070c0b100520004070811b023200040c487070cda1bd411a821102f106260c487290ce2064e0e08526831300141c880bf079213940e08215154e0d3c4aa41798a2603b425240b18052000405881790eba1ae437e80f708ea32f20c1c2fd0529)) (q (ReplayFast.packedGroup 6 0x1a3433c82cf075208bc711407d80f600041cd8399009608b406585570ab216dc312855f0e9e1d5c167831f05d901ee000839d07360e44025876b0d0e08bc6b1402980020e741c880270051000603d80f3004e00041d180a9072a02c203dc0f3000201f4054848b004e257c045807b0096009c199837f06fa075c048872908f61c82045c00100fa02a401380f312b501f601380f307420e5c14a833315920e5c199802701e601f44ad4087804e03cc414407d80fa0e5c19983c90742009c07980ef01b2056c2248ad880fb0e5c19983c9000a0e8416e802701e62b4c1cb833307420004245804b004e03cc172874f0e8611ec56d407b8002009c07989570152033c51b404b804e000400283c901e6022c03e808700960e841cb839d0df20a5416e8ab905ca2aea025c08b00fa000401380f3009602a44ab404b811601f40008391009601ea045c027000203cc1ca839b07460ccc054895a80fb009c079807d01160e5c199895b019e28f2045c00100fa009c07980a90116027405c837d12b502e603e80010152009c07980b0813b0004054802701e6075c04e80b18666256a04ec02701e60dfc4ad408b800201f4054802701e61bd4045895b06fa0dfc048c21501e6291a045c0010dea1c1c0138005079203cc38080bf09ca1324523407d804e000400283c901e60e441ce804b0dea02fc2728215148d012e000839d0cda0e641c887070792012c214809d0891012e000839d0cda0e6437c8027000a03cc02486c700ce10dc025886e809300140798165047202e2014c00501e602fc51e4027800200141e480f3004e10a4045809100520524363816500920e441cc839d1bc61be4031819f02c608e437a80bf09ca085454582e514f20d344aa404981e6009c214808b0002024401481490d8e0594022870701de01f437c83931ab20e8402e89670cda18d411a80490472058c0ca81a10dbe1c0c0b88d4e80fb03cc013842901160004048802902921b1c0b282ff01de1bf424580450e0e0b842188703034211940b183eb0446091411c866d0dea085406585550ab2169c3128d9508ee1c1426083fd0d5e1bdc143836706460aec08e807d1495024604580270852000400283c901e60e7c1ca839b01221be416e829502ca1b1c0a7814c8053022c00080290df235641d08399015225ca014c00101161c1c013842901e610c421b87030d8e0684232816502c6091411c807b07221dfc24586fd01de02c414386f707fa1c1423b8029165502c658684eb12e60df4588408b804e00040e0808b01ce046c06e80b1018e122c07781191119031e058808b018d02c608d808b000225e4058848a8237039c0458027085200041cf839b0746024405481191059039e0458001000a0f24073839f072a0e6c1d182dd015225c2073c08b0382000400283c901ba039c6f182dd09160e5c054897881cf00044b88e4916450376045800107420e64054848b12f1022e0e08001011635641cf83a1073202a424589a28117009c0a481c10852000407380910236037414a848b01de261c172813506e6095c10a8951070a022a09ac027038210a40488001091603bc19989a281bb046c013842901ce02440228415037e070400280f3066e0e441ce806700c6067c0b18239026a0b9406e874f18a219e209ac005073a0e4405f813506960d3c4a24135800a0e741c880bf038229d41a689508237009c21480e7038200141e480f302360e441ce8de300ce018c0cf8163047202fc5448005073a0e4405f83c91bc60d3c4a4411b804e10a40738091038200041e4848b01de266c6e0837b134503be0008dea81cf009c0a481c10852000400283c901e605946cf80ef0db610c436b813501ce0a54245813705d62ce408d8986826f000400283c9114a20dc08dc2dd072e02a2073c4291b3e00141e48de301ce0a14175811b069e2292073c0f3085205941ce8669079200146f18d9f026e039c31981a71abe1194620811b069e2ce209bc8a511260d44418413581e6009c21481650292367c07786db037e0704000811905ca04d41c8839d0daa19a406585590c4a36542618215098a1b2436e825f0a1904d614a848b113103be0138001000a0f241ca839b07460b7414a80a902360464077411b90620bac4c041198852053c1748d9e8123001407983a300ce018c123809081c30e0416e40dd82920b945d6874f0e921654264851c8173018c048c19f02c5009e0138087012202e4063c34f0686070459540b98122009c043897901630d044b94091804e021c048897712f200047304091804e021c00083c90152035c06c83a10746056c245844903822cca043c001000a0f2404380910152035c06c83a1072e0e8c0ad86f9052a0b742248ad511150246043897306660dfc4a14087800200141e4839907360e741c886f90cda01ec04e86c70892019c025888a80f71c04383800507921bd427280bf099229a2014c37f14c9009e00083c901e6009c1ce83a1072e0e8c24583330052110c22481a11d5e035c4d18027074200041ce83970746122c1e48029089203cc22181a11d5e011406b805b01a601ec37c8635064e0ccc37e89670e0e11dc38284c10d5e046408e811f012214f42d982ef0dee0ff44cf407b83822542014c027072e0e7419980010746122c01481c116f100a60138397073a0ccc4d08027072e) (q (ReplayFast.packedGroup 6 0xf3e01983031d490f1e60984f50906039c1c980b709ea120c73482071b4e08dc0e783c7014901ce374871102161aea037c06f0ef21dd40398776867b236446888d700fa234a197c33d184a13b205bc423069a108c27a844509060fd405b84e509c2127c19740b789ea120c211844507ea304c05b8461093e056e1c98446816f056c27a8483084611141fa80b704e6118a05bce69046e13d42418423088a0fd410380b7079e111a05bc0b70435056e73484f5090608dc10381cf09ea120c211844502b604121e7c49f097d0d3600083ca816f02dc052432f884636346b642e386263b0216bc31318dd03ce73d877d1b6903be1bf8343065d01a61578dca80bb109c1c382d680b30bcc018405789ae302a02ac40f1b36116c28c4031869a0a52015c0f3096a2ec4468805513be00c44f0805713c601744f389dd00560c3c1e9805913d100ae6ad830102ba151c759802b073a01a202ecc4108a60b0c6db8e6d0262017401b82051d5101660ba8d0708b611fc2f18cb318bd015e07984b51762234402a89df0062278401e809d05ea3a3c4f48c410556279c4ee81750791015607984b51762234402b89dd01de278c01e8021001227a4006841513c20f3c18981750bba31e429089e718ca050c6db4031896a336c62982bf001a03cc004805900aa04246c48ea9006103be07784c113c103be07984b51762234402b87890f160c3c26280ef096e279a077c4211c3e0ab41e98ccb05c632245e2836101dd131607984b51762234402b8421061e0f7466483bf13d215ec0ae829b1b6e0ab44f344c181e612d40068be7136d008601e80f30a8e00846c744b7879e015c6db805302ba27846f889e8879f0f3c1ec89e700a6278202bc929096e12d423589e513d60d2402b8107014e171c62444b7839a11ac4f544b585062792054c1cd015112a60b8851b1971129e0668c14894b0e240218333073a08ba251cd49172e0b42247c1e11d9511561898d2502ee15bc63a845489130af46624481899e115a23fc17518ca17dc71d40c38a622edc028828d0186368223dc14902790cae19585c888f319dc064873c88ef005c00c862a80db1a4c318806d0d5911d6288813488cb06942314461841a12fa09ac3230269036606c845182e605dc46941b590fa21e44158881030621420d6c1ad036a30aa227c42705ad064e0c985aa88930f5408f823c826712e41e08db5081606940994447884639fa21fc3dd1a8510ee0e68bf51d1a3adc24440a3819a028a21bc279097a0f0404881a5081510d60208d6a88670d4c66a443184be129c287425584aa0e02204c3bb187510061568c391bb90fbe1868bbf19a909866b78d3c80af2fd40e6834900ae02a212cc25904c202ea1e8c2ad07930f4c18985d6878b00e467043b9825604121d3c1e11b850e965c0846d16fd0e8e20c8c67070710646bc41ef86ae37a2056c1ef01590e0611b8df2864f0c9c3bd43798a260c7c699437188a60e64629436d84fe3aaa1b5c03d1ad50da61f184a886bb0c04620435588ce10e21a5c30f05350a9615e82a486830f64632831318f50bae1758d7e865b051c09e42d182e634a2088c31108320b9c168407180e20442192c1e119090c66237846b16fd0826104813a85ef0ac40ea42ef85ce0bb61868d1485b70bcc50242cf93ee279420d817312660f3c16789d5199e288c2358b9d03662fb2167c11f0597180c69781b10afd0aee0db81b104790a961a68292854315c42bd8bd0800b158c002429d88e23512145c46f08d62a92136c26d055a2b32136ccad14f9092e1628034848f0e1c5fd4245823e078411ecc2901f508d6175814f1bf908ce237846b145d08be05e8d75017d08b601d80cd0c022f046ba80bc844b24bc1ab893a83ef07dc1df4217828e2ea2109c47108d62dba108c30f0a3d0806238846b171107de2bd8599053a07ce1a98cdd051507ae20a814b185d07a619883731775074613b827903a1077e18682e51a2907561868e35035715ec69e41a78af6166414d82db0511068e0ba8b9c833f11c42358b4a8327167c66a418994360d5c50541879276060e1a48cec80e301c400d4181819a3a8a072c26901c905e62a48c4a82b706941ff846281c3109c070414d86920cc209bc0ed186a157a08cc1a5023104d61b382870b71046e21083d08233100423140ef874e0d52073c20d0169009601280b481bf083425e40dd875e037a06cc90102ea2baa065c23704b609ea063c419029e0ba405cc45b1bf502c622d840f0a7610ec2ed85e2813b1dfc6d540918782330a045c4c9027d021e0928da5194501f6186817317e101ee08a8b970279012e1a281e8809328640e089d28053078449d4027823a1eba002c0fb03621752000c3c900020e6c1cc802900921124002839d00ce378c01380f3009601ec55d8abf05d2367c4ab834303ed01ee02583c900020e6c1cc80290092112401380f300f625741a18ad880f700a402483c9000a00046f18399004e03cc0a5807b0d9a0d34174895880f700a402483c9000a00046f18399004e03cc0a586cd05d60ba4563404b804e03cc002800107320e74014804900ce021c1a1886c805300041c88029068600141ce80bf004e03cc49f4049879200140008de3073a0e6c1cc83910096012411c81790852056c26184df008a018c12f821b017a01ec60e807d0cfa) (ReplayFast.packedGroup 6 0x371c06443a180860e2474f4379857e04e20a7c14f1db10dbe1b28b7d083e2ca21b2c411082a2cba1b1cc731b090b6e16d8a2086c3048c1ea83f086b305c405b433d82e62e8c16840f9839609ea00bc14705ce005c196404f9c96386c73d40178afa15dc2998599179e013c144801701f10cbe1ed841919ed0cae23383a4864f0f6c1eb887e8647047c634431f97ae326a180c4150292320a128c46d083a1772115c11f07aa05c42b64229883615b20d0c1a1175632da0f8c5050451062e234841f0ba505461ea82b9024a15b42ee85d50a5e15a45f585d10036007466b8c8507e2062c0f8822b02a209442c442c5883e1074443429d88262eb41728c3285270d4c0724291862631f40804287883e31fa135c0431ad509a6173861f1b59099e1f08e0c84c711b4738416182c22f9a12dc3df17ae333212ac03b1d09094e1408c4284930ae46c14245862205d45f8418f8296063a114c4b308ce1262053c351014d089e0918d48843711ac4d14207883e108459d41e383c20f7c0f14201841e139a079c2e5175a0a2419b82ab01e507e625c8369095a098c28641f5838206820f6c1771c61078e08e823c81db03b42c541cf868e0a4a0d0c12501f5066e1ef824483333ab400a418f882a2fda0c0c467093505e620c83ee82c300ec0c0415b86220e8a0abc41f053904de235842a826b105471c411987b63932010c2810041040620d8c6281e311bc10040eb88362ed2073c3d51c0d0396236849c81bb0c040ae80db820a0a54148839b0232112a065c1490ace3302064c35b095d02de1ea8d4c815f182420240ad88de10e2052c1491979027e75f81b7197902160d68cbc81070524172852880e70f6c22a406f823e051c251406d83c2289202fc1e1138d016e1be833480330d940564015810613d4241801903420054211846307ea0d32013c929004e249a00cc4f50846110c00c8e7b08460f3a00cc4f51cd2120c10384bf09ea108c2218e69010608fc2418207003209ec283815a803313d42118443003236ba019c4230699006627a84830846005400c8033093e0d32019c385088d00660368082802b39a4041823f09ea120c1e1827f04fa00cc00a82c500b600641a9805f00db09cc740405f840e09ec1c0825f095e12fa02dc42309ca0e4c22181a108c500660198e2d09ea39a42418207010608fc211805b00be110c0d0827b04be13d4239801880bf081c02f8c110726111c0ab825f02aa095423280730969017e11f815d039d016e00a84f51cd2120c0418033050609fc1e1823f08e6086c602825f00320e8405283c7095e118200cc28304fe0d6c036401589ea39a4241820701060a0c13f823f085211cc2618e7b00be11040d083ff07fa09ec00a81610032097c12e838104b636a402d835900d9016e02d869f0d4e1a6c34b8367050e0cba02dc05b0dc21acc39f870b092e042c4f6405b875e03ac02d875f0ee611d43a8405b86c60ebc0758045019201bc372867b0d6e1c3c04f805b08ee042c01b87c680df144c19185c90c3a13b2036c6a10e8e1d8c3ac87370eca03ac1da806c803339a4041823f00be068427a8483040e00540b0804504f609241fe84411cf60a0c13f8423085211cc26184e509c20ec41ac8e6f072e11e400c86a10e8e1d8c3ac875501d60ecc036c5130269006623c83630032199407580b68033032439586a7044e037200ace69010608fc27a8483040e017c0d0827b04920ff41ff84411cf60fac00380330506000c13f8423085211cc26180f5039a151c06d801909c233f41d8815706b239bc0428ea51b8a01b406580150caa1cac38f87190ce61c741b78513063e04da00ac0150c96190431b862b0c6218f4317822906ce07b40bc401580de144c13583b70d861c5c00a866280df03c4037861d09da1cf4347875106c6089c193406f815e01bc114873c8197094c1d7869c815f01bc359818f0cb101be0788363065501b635087470ec61d643aa86430e6e1a1407583b306ce0de200cc08300be13d4734823f039a120c1ff8547040e068413d83fd1cf610a423984c304be09741c0825b088e0dcc107828304fe0a04103831706b2032c7528dc501ca13b430d86210aba152c00c86a10dd2190c3b283b503f1006600c87350e1619641b080ac803309fc1408363067a01bc036801903ea02ba072c73d0ee61bc436187170ec6198c23b81e280bf13d421183d3088500ce7348083047e13d4241820708460394221815b0202039c019805f1cf6143a080c23f0b0e040402f415784ce32a2019c4f5090639a41038083047e108c072844302b6039c13f827d058a000c02f81570742344401940e7800e05541d0825f04d202ea02fc00704e6097c134816100be02ea019cda9014a00cc07340e5884613d40d08cab070a139205bc68f0d0a19dc33f851309da0eb41908c348107066421184f5010613846b384468107066405b8003000e108c27a8445090639a410383b101ca371c23f8cab0336020a23fcc13084636ba1e3c393088e12841ac41999cd213d42418207182602dc1e3839308fd032e0018007010a02040cc80ca88ff000c00384471b4e0ec411b825f010a02040cc827a88cb0a0c13f835a878f304c21184f5078e0f4e73d83cf872639aa1e3c3d309ea304c2118445016e09fc13e82c5000604141e783c687a7108c27a84650889))))) (q (q (q (ReplayFast.packedGroup 6 0x37e0008ded0966066406f84b305ca08f40a48529197a0a3e2358a80847b0b9452e8a6507c211ac6034199800237b411e40a5937e00d401b80a4810b05240b88085026902960008357054e37b404184b303321014052846b14e906660008a730fc6298c0b9811d002e352442f8571066a16bc5e08373070623ca041ca39000237b452082e5082628dc0b9841114760c3468580ab0b5500de01a89bf006e29bc51e808314bd03ce20985930bd603ca027c2e50826013c19b829d185a13a40de8d9681070a3c53d819901062a3a0ccc3e1002a066419b82ab1bdd0a3e000827f18122a3c7278a5f02e61f7c0a4847b010b2f6c66b4037800200d44df8ded006e021411e828f128626f40418944851f00041418c550692173c26c8e7a847b12cc53f8a6307c20c340b980ab0af217540a0c1b90281037e52d8a6b02e60c3423d80ab0af102960528a5a81570f842f78d0c810b12e451c8a4114760b9423c81d91bf2064a01bc001050631541ab836909b60cd201ac035149e00d404280371281026676a8940806b00d44e34037813202aa01ac4fb0872021401a803701bd03de20e8cd081bf26fc06f8e5f098a0f7c2ea8b9503c203dc19185dd0b062a640e081bb042a298206fc9bf03c2037c15f87c281bf13141ef823d083a11ca055c34709ad02666ac828e806f021421c84fb006a0f7c4df846f006e2a54546841d08e900de21c808509f60e5401ac9bf0a16114c4e089bf015600d416187c2806b02ac27e83df08de09442908beb039e13fc62082e103c2143c08b840b01be12f401a803704f2002c04c835d138a022c4dc450f9b62251a27ec7e70586073c4aa40ab87be004c08e84ff039e0d1c155823d04a214bc2b4801d015603ea11ec11d07be2a9c0f081c10479114e23789bf08a62a5420e84f10fbe0b0c27e445380020d1476a8c0b08a610343d8846f09e1142e1b882bd09fe073c4e044ff88de25543d8841d09e113f609c894a811710741df85af011632621cac345072913ee51e808509ef3b5449f42bf857e3312279c45b061a05cc07344f187be11da21cc08508722a4c76a8952887302144e08439137d13be1a28a5d09db0ccc273c33109c70dcc1a981788873000476a8ded0872119c674834512a110e64e28439137113460008d1a810b02144dd408b8292022c5e144cf82e634c2042c085138d13360008283097e2ec443144cb842a30ba03ec3e1083a05cc18684cf00fa133426884570bea378203ec30d02e60f8420e807d0282132c6de44cf82e610745ce8bc5099e0cba270c00105062ec425f885089bb0b9c5cd44d786be0cc223ac11f08e912de2168a4081ef2a147088a9c810b021407b443f800212da07bc0f7136d0b8e000843f0af60f74141846d05c60c344748d411c1a21445d887d6898b119c2368aa681ef26fc26289b507be397c0f0846f0baa17745ca85210b06135c52f8a7b0e6206ec6d880f7027d135e0008e5f07be11bc2ea8b950b3e0a0c1e584bf09922e3c22a83b68993297473a8853061a2ecc70687d882ff05cc186817e898b078426244c7837603dc63444c5800211bc13f83cb081a0f7c2ea8b95171a26e2260cd7d0add12fe1738cf2896f23bc3ee8bb110ad124664d8be90ade12446364479946e0c346b481731c5216aa042c9c7010a11e44db44b388261084531449f800237b224dc46f18d111fe141834c8337066c5324479800226fc23c8a6f1bda11bc23f4479937e11e4237849f093512860a48528893f10e453f849d83c2115224dc3df14ba298c2378df088f300046f689c0810b271c04289bf08f226d424d8a5308de10e4524449b937e126423784210872334454b449987be298c53081e108de104c191419b83362982241c00104fe0f2a23cc00104fe3022042c27f006626fc04289bb02d20c1c4df89b908f2291452b8aa1029205cc6a54479815a2712042c00104fe39541e5840d006611e45228a6714ae2a840a48173010a01ea23fca730872296a23cc46f137210e43f18a53148211de08e847583c231a2239c11d18d111962ee85d31a4615a42e683371c2a03ea016c1cd027200b405341339a1e13ac1708cd880ef07341a88e4b0875015e00083e304fa12e462a8133081609c40fe82030956365c02b850c80a704c40b480530c0a325403b8ea488c309d4601436d80020db222fc00118a90a461ec829088ab39c40b98db2833707040cd41c38386361a225c00119010e0666a830d18ed06661f184f5097236d40cc8d970816117c1c08237040612ac283827a879305dc1e4444386fa33e2220c3111991094e0008252885705dc6cc44118826101617281e887ff105465f42dd873e0b72004c00100110ff61878bf087eb078450d43f1842a320a1f7c30d1a8108ee11d80c0850f0854143433d828e0cf2143c471050d0fae10a89c8816f0ac405b8be51a790f4e3f68807023e1fa21e7c4251d410a3e1a3828f057e0d1c6738397043d063e22d8173031d0f1e48f84eb12350ede52e821515090cfe178833f05290dee1bd88ab028e2b621bdc14b1dbd0b66020837b1ab20b621cace3f072a36e217fc33f05fd0ed60a484a88767000475543b180020f946f643af86ae39021d6c3450029064e0c98d0a83d30d5c0f48dbe824f0f6409383131a4d09362108171199a3af45ff8571049a16bc1d58de08747) (ReplayFast.packedGroup 6 0x1ec4e1405f937e00d403d80df01ce017c1f3810b02020ef4235819b00e62514025814080e70f0c76a807302fd042e080818d051e251c0a8810b14fd017e07389bf006a01ec02f80de82ff3b545398a7502a30d2400a405f8202017c0d884488203106466840e780f626fc01a80e7020229f42358a9905c62532080c0e702fe29f2073c0df079a0f0c1f38a5102a22a6c23784190baa2e540f08d0108e623c43f082ed097e217206fc467147e032c51d82ad03aa28ec156830d1a7a16842d6859d176e11ac5218455096d032e1e683e7148a28d4233841903c211bc51f8d2d0ba617542d68bb7172a2f4c4738339109e0b9c6778e9c818f01ec01a89bf136a04040a880c70132098c0fa83c108d6032c76a8951075a10ba065c42114ea0c340b980cb01be039c0a18a7308b239f20fac421023e0f3468440c7937e00d44da807b0202054413180c70133026452540c7818e0f9c0cd40c7818e0a2c2378a77075a037c55040c7818e066e5358ed5128d054614c8a708203270c080815108420ab41e684da82a3292414b84531385040608083e7137904064e1819b02a2144421083cd174231d45d383c1024a1f5c27088e9062205d40808e36824b0f342e98bcf03ea0ae4092846514a905460a8811f087f06e45c94151823e10841e683c30456174c1df8561179e2edc2d78bd5085a031c3ca879302a210fa063c421079a047c2b0822b018d0a8e18382a31a45066e5338a490336126400a83491285098e1318a5a85333b544a64201855a0f341df8dd90af60cdc198835305310406080845706e60802233c4f71471115600a833719150cbe0bb8c9c85c7173c271814c82ff0f3420c84b280f701ec527803507c601ec54989bf006a01ec20c817f14be0f344df830d02e612440c8417f806a0f9453d807b937e00d403d817e84c73b544a1407b9daa0f8c4a98ed500f625020c8c173061a11541df832f0af6125c66a407b879a0f8c1f28ed504c6251c1718419061a05cc27683450966119c249833d0b4601ec27d82ab1ab60642171c41907ca0f8c1e684ef09e612ca131c419146a28dc51d830d02e629140f08c9b17d215c41a985af19c905fe4df803507ca12540bf849f149d05fe1f283e3093a098c5258a7714d6296c0bf8a7884c710641f283e304c6295c1718a4c84c70f941f1826309ce0f8c1f2826308de10641e685d5172a078426684551ccd098e20c8a8314ba2a140b9826289cf299c03e8aa885c729241718a58893b28d451b8a47148a05fc51d4495806a0f8c24a8a9309ce293c237849d14bd139e01a83e514f512462498490892b26fc01a83e507c60f34273841909fe10642598511061a130c2378a6711ea06dc1264493892a124c1c044ff949a2a0c52e88ef09e311bc0f0825a89cf0f941f184e7149629dc53584ff14b5139e1f283e30a160f0c03584f109ce0bb41f1850f099914462378a568a1f11bc0dc81b114ce3b1443144cd878601ac27884e705da10641f183cd09c2133425f849d10a5139e20c83e3061a139c3eb87d909fe1f92278c41907ca0f8c1e683c3149a2a0c23784f1097e10fa285ca35146e291451d84ff88de127227ec147197913ee430846710c513ce533846714c9139e1e68441855e128221bc437187d0f5e1eb844089b70c34250cc8909420a6a26cc3d91be1135e2388a4685af0c3c1ec8c8d05ad133e1868cd519c63782240c41d0bba14842ea85ef02ea040471b8311090113161be8cea84c7098c2908d30897b0f64259c30d0a3d00d601a89b6868f0d1c2738bfa8943168419b85ad19f510be4a1894f01bf106406f4261861a098429d43618a4238820b0c5ed06a20e7c73d4035806a05844e0405786e20af402b41619daa24920a0c46b12a1031e41c8339119900d601a89ba80e7047c1ea845b061a031c039885511da0bb43ed82b11ae2383a085c161050629f408f82e508b6031c0f6843f05722b142f28360806f11c42358aa6806b00dc01a89b5021605044df81611cbe10bc22984a1031a1322250cba1174e06342594453831a2972217ca9d14c201f453e414183de2702085c035006e26d422989bf093e0f6c4df8e5f02822e845d385d3179e175414184bf09420d3425e8a65021610ba0a0ce5f098a13240b9805b0af20502264c471150913162388a68894312e4141834d07b6397c25f85d51742167c5ca8ba7094212f602d84b3899e2a12250c3db14ba13246ea8cd482172e542cf83db14ba1324186810b0155127e54a8a5f00fa29ea229c45303de11e62388a9488a726fc72f89b903de1cc41ed8b8e83f30d5c0fc4439855a07520b0c3e107aa29f2000c00102c110460008d36845b0004116440b8002306a202c00118990f2e00085c2872b00045d7433980022f02191c0011d0d0c860008e3c85db00045d8429d800232d211ec001195d02e60008be6814b0524027405b82e60c340554037938226fc01a8037014a016c00082830796103421180b914e629ac53884f314b502e611e82e5053a047c176814901710bb61768a5c853b29842508a7c847b2a5c53f818d861a063202dc05b0069037e0a480cb9bca2e5c5ec405b86ae016a052ca39147e127c52082e508220bb451d4037806e2702041c2e5019616642d78bad051235a464c833906420ea45cf4037806e00d44df8083014a037a0ccc30d186d)) (q (ReplayFast.packedGroup 6 0x1d408084c300ae027c09b80a4810b11ac595405780ea040401a809f00ae021406181911da23b5449d4191859e287a061c46f014a10841158a1f1daa24d2052ca151daa24c2042c0850842029476a892e814b2d4408f843f045502165a68ed51315015e0b88101006a029468180c3010a289416f80571442288c0e08472810b0dc4681822d010a2002061c0c31429029613e80a503220f8c01981bf02920f6c21741bf96a63b544c8419196ae3b544c940a587be11bc60c8beb07fe0294061c42109e102965a68ed503b9027e03a8d0313ed01d603a88d50186027c080803500ea23641128191014a06fc6698ced01320d4c19b8401118906fe0c68916814b11ac23780a5013222e2052c297123a246c1f180a5123200cc0be831d02e60c343734191820200d4112842119a2064448b8099118906461f08421077e15ec0808035037e0f8421085d5032224741f1805a83230f842108190844b089423581b1103e20940c188168363051c0dc81b11855089621083e1077e01442bd881f037f10cc66940c380ea2354080803500ea030c45c809911b5030e04f8101006a01d446c81bf103210840a382e7044a06f40d7813f018615da112cc2d066e33b446d4051884217741df85350ad2166402841bf813e040401a807511b222fc0df846f11863b4446441bf8842230c40b8ed1097e0f7c464413589ea365a04fc8d300eb01d404f8101006a093409a892d0132281209ac42102e2040401a84c3037e13c409b8135143e334c04c898f06ae26aa09ac42109e2040401a813519a60264112413582e224cc165813508e615f40de859919fe17ca165c42109e2283413f8a251442108c22f424d9262285404cc0cd00760262116c22d16be3b445b5422d84fe108c1d8845f16c507764cc89970762262a04fc075020200d401d892b019a27dc1c5822e81330e2c6a88d750c0101d6080822d00ea027c04c842102e221140dfc11f07aa0b2a04cc17101320cb42be85770a6616645e78051140d027e4208099142d01d61168101098601d4420809f026f0f84187824d084205c40db81b31739027e0808035037e08b403a8841013e22544488cd303060d5c1d8889911360d5444b409f820200d441f884319a633b40c1835707620cdc4248847064e04da03ac22d02e2040401a84c3028e027c09e85790afa15dc29b8b950a6616642d78bcf1832014423d830f1936378403a81dd075511ee5028cd314060d5c504409f828e11ec1f0809e88f7051c080803506ce334c0c4846f19790d9e0808a14845b20f40df810113ea040401a822d13e20b9c4fb8ced03060cdc146859b0ad227e423e89fc845b27c4080803505ce08b41f089f719a633b41a983370b2217f219dc46f165908b60808035045a27dc6698ced03060d5c1d8833713fa2bbc09b89fa845b2c540c18b1908d608b20dfc827020224ac0b88931065a15f42bb85330b322f3c4968051828e0b9c07e8051051a0a240e081bf18960d9c2de833a88eb11bc4d2447397be11ea233c31119211196157830d0832128222cc1c111c1060646e88e30302238222bcbe504cd11561b98dbe88a734044ff4449823e05dc20c856c87a70dc4161813916a90ece1f18d9281570c4c0bb80aa867b07645e942fb823a0f4a16fc3e709a10a3e6008d24845b044420c85ad1a750406080822d1ad6010c4da422d93aa040611682fb020238cc17a82df1ab20b8418a8307051628145068c870f9d040617d8e331ab20a3c1d98101067a0bc61788e32867b22540378b3c851f04041d982fb05be38cc6ac822d062a109c14782f107c222540a3841b067a06cc0db8c2e851f0a0444e8147197a11bc147410187660bec16f8e331ab20b841168315060e01041408101089234546438125100d112644e806f16a1040617d838d045a010408043b388920bee1168435138108b61d9836b11b60ecc4e082fb084e0a044fb822d08a60f845108149085d08b61c6822d1265114e5a981490ad62d44217845f07be2d5a224ce331ab227da1d9c4491c6635644fb83b311b60f847198d5908a6210a1d9c4491c6635644fb88db1c66356442184270502026450683b3143d11264dc844907c2233441c8453828e027e20d809e8893233441c8099064226f41f289c2885f105404f43ff882a1772080c427050204041a643b58a5616721d7c11d03370f6c0cd43ad82e6106c1ed8b9c870f0f9c19042498246092217cce8b159d0b7615781a681c300f417c80e0853311ac48d428f88be2892145c28105d9098e20a89a084530d4c1f0831318fa0b42100c14907fd07d648b8e25103d04d60b8813483ab10541da419b82e608a20bfc415192d050601e8de317c1049600580088217106c0b98cba8203109c1f182dd01cf390c27240df870e339a065c00d04a5031e6ae8d7b070e109c1cd84e5075e137a04cc1470ad501ce1868c8e806b27040638099006a11c452c4035818e026401b803501960f9c26489bf09ae01cc0c6804b08e229e204cc0c7137e00d40658e5f07ce01cc06f8a4d0402026206fc9bf00e604044da40cb937e00d406380730196037c0738e5f14b2026409287d7079a138447484811491039e23784711551037e4e3846f138e032c03980c7137e00d472f83cd08e9032e03980c700f600d44df8a47148a107423680cb1476119c186845c80e7) (q (ReplayFast.packedGroup 6 0x27d408c81a188e20f6c05641898342015c14b83b11cca061c4fa84f1031106860f781a100ae286a0c4c18919a626fa0d0c18700ae06840f0846f07be33345f58df5142d068602b89f4830f015c4f141818712010c6ef415b838213ac11a411980ae2872056c417042a068a04cc41f013102964e9800513c5017e1a4843a80af02b40ad83e70832017c13f80a511aa015c68c811880af02b4472847100ae234c0b2c2150759056e0ad8057015a0f6c471846f02ca237c0c0815111710606056805707b6238c0f0846f02ca237c1d888dd083206041a985dd17d622e4192833506623b543d28373066e235400681dc82cb02b420c83bf0b3216bc45c842d1daa23520adc15b015a0682085cb990215056e056805707b6017c078815a814b02b4052415b859a243447188e511a6078412882150b0606ec61781bd0286042208dc5710afa033a056c419015a0f9c1ab805707b60c440bb8dbf06e6056c16a40ad8832061c02b80ad0236017c0b28151127505961198164830f015c02f846f02c9046e20c80ad0366046c0c389c68237015c0f18ed507b6046a0f1c0570366078c50441b3815a015c0f4804b08de06cc4968183137507a602b83df03c208cc69c41e3846606ca056c0ad07ce0d5c02b83db02ee36fc1b9838302b7056c2d58503172a0cf425740ad80be015c05682cd1cb605961ed85d5172a34040b241b387b6174c5d085d5176e16b45ca842d1a0228b20b2cdd113fd039608385810211017e02b80e5000a233c02b80e5059a0594768805e82cb015c072800513b2001420c81b28233375c0f440fb8842107458840f7883a2cc2072c0f701f603941ab814d117103ee07b83e701ca015c13f834d081a05941ab814d01f60464112847113b503ee07d893481ef03dc07281a180ae22e447288e3029a078414940f780ae03dc1ea80fb08322b9411040fb87aa047c15d82cd1cb6334207bc057052e03ec1f281a101ee0be20d0c4190342078a07dc0ad04fe03ec12641b389e2273207dc40d0699039607283e701e20f941e680570366237470280fb11fa23ec47f841903c207c207dcbeb0ad2015c08f80fb0382123c49041b387ce0f340d984490832088669c81e113b106ce1f283e70832078c56f80f795c20c440bb84c11a01039607b80e500ae06cc0fc805711ba3814467811f0ad2116407d41b3845a120c206824481ef039402b80f101ee03c41668e5b036503de46788e501ee23720f1ccd11456078412d89f881cb03941b6840d00ae0d5c15381e303f2233c3d283af11a5078e116824481cb0b3472d80f100ae093447188e1119e23940f081c101ca078c1a98220849b015c0d9c3db0bba148469c81e103662fcc4ff424587b608961888224845b11c42358a30844b11545e24221854e1e920fcc47108d6248a0f6c0e5140107761518bc4823724ac49d88b9126e11bc22640ad88de11c45194099842a051c617405780ae026476889b68133015c056892913da279c4db8e591daa026467689df10760cdc4ee82e70235073e76a8928836310843fc41a188de11c45c240ad84fe06c4056835708be36fc1988373066e27745de89e9084627bc4688215048902b60d8828503420ec472c80ac838f073409783491d1106c649489df057a073a0d0c9ef11a227b41888ec113b9014e13f800d00a600220c6c3d9070101ce1ec8072830b03d417d416587c607e203bc02d00ed04de1ed81ec8217107c698402d805a3a32075c48d0655001607a8004819f0f6c07540c387aa2fb202bc05713b9018610a814700c1015e0f789ef11a2015c4f640ad91a2277c4f683d713d102460678220811b0dfc67c405786223b02024c00513a9009e6a485e70a7500960e38024800b009c024800513f1009e046813700ae01240028a1f030610441ed8a29004e1f42046c049000a24d2024c091059e023402b8101126200d4669818308220d4c02481a10f990246048808d020227d2048c057020202341678a0b067207bc42083f51d910236046809112560b3c76a818d13e1024604682cf07aa047c4f981ef13fe0784237841918d102361ea811f08420072035c4110069013e01f80c2805311bc5ab401997f2101a002c005098a00146818018804f11ac0854019925604dc0028057020224c400c8027125a334c1a98ced066e30f43d7402785060bb449681b1104d00664958101026e00144988019084204dc49780271da224ec01483df093500666698019125d006e0a382e7185900661608090800b015c09b8101000a24cc4fb801907c22854210801b023a007615d8596803700fc06187ce80330a945064005809e1f3c502811d00ae01ac0808a1513ee10840568a0d07c20abc0d880050b3e14b45ca826700d2007400d8db11a8e0c2400c81850a7e0232056c11d00ae003c1f283391086020e2108268809f28141b38057026e00fc49981250202130c4fb8225036207740b28093094e050c3c787911442020c511804f015a28920b2c37b02ca22aa0eec1dd108506c61f081b100a1089602b8137007e112c506416585ca05920eec303007e0334717411587c217545ce8b95036604520dfc30d08ae35220b2c30502ca1b3a09bc101006902461ab8ce906fa33e41cd80e7086e0242061c27d024901d608f83d518d1015e02b807511b6029676a88b8813f1eb42b0879a80af) (ReplayFast.packedGroup 6 0x389a016c02d05be029a09fc2f70f9103ae075813f03170f84506413f93ee27045138e1d08522c9446d8a151446085401f84eb031613545d085e906e62e9c314813f1086050c0668601021202f411b8e9a826708540f540eb89120642053cbf51d1a029c0ce820880ef0644168807705be38745138b2b07b6185c16b85df022e041c08281bd028604ca03bc41502e201dc1ed8ccf01d6341216fc35102723a342f681cd08060e7c243407780ee387420a83db1a090b660a181170951035613a80d483d3002c0f441f3883207ca110c057044103b602b80ec83df107c0f742d787b610aa16ac00b1c25029e0e680a6826711a4099405b8832016a012c27f004a02e2018c2fd00610b4602a82cd93aa015c4e842cb80ae27ca163c41b082e2c420d8c2c7083a06c2163c805083e1fd20bbc59b0b4a05da162c47111610b0623588ac857f11ac59f42bd87ba177215dc46f1449098e1318972856b386420a841f15450ace2388b64829f053c1f642b180860272153c4711279091620a8244854710340ba4217883e085a0a0c3c102810a4e237891c852320441578b44804b0d4409c85f3004a380a144c34517c109a60b1891508c1074613c81d11805099e5088061883e018212dc38d045d06661ec819884a310641868bb903e5093e0ab893c849b106425e4247855e334c6768353066e102204acc1f1b09019604a806481ab0e1465580d4848b052421e423d881600d211ac147116508ce207841b12ed08960a4836107fd03b60768b1c844303b45b24087810e2dda0f9c3d907dd07c61c9806283db087411b846083d3024c70440eb81d60e942348b82810f203c0438b7c83cf105c20d8a00834f0ab41578802831b105c20d8a6882f311c45134177855a07cc7484145855e0512055c3e30155015602a89cc82eb0abc0fb406b9a0215d40bb405582ea01540d389d5119e01ac4da417580aa069c4ea88cf0836276c23882d680d705d4261830d0836334c1a9829102f233540c6824f0b420eac29c4055834e275402a81e7059a01aa0f3c9cf0f8a078e1ec8464834f274c0d389b483af0e241af8334834f27541c483330686249a0d1c2c7015d063e69f8aab0c0101665e58e0c80ab01544ea8347124d01564e980551daa275202ac93f00aa063c4ad40559396069c02c81a7034605cc08083d9083601540eb846b03c62b8c2ee85211ac2291c000887083c7068c0b983d902ad075e76a8ada834f068c08083d912c202b60b9815680ab249c0568ab500aa016455940559562015455b8247155d015623584eb00aa0b8401840ad8202276c49383d903463b5451e89d7008611c413e819b015a048c3e28125119d068e4ab8ed51579063e1c48db8800309f417a8d53000239120bbc313065d05a61838d9c80e30ac409180711a7905160d383be816f0c4c0bb80b6821f11c440740ed80a207a2047c60f017501460f18051084206ec08e83db00390146166805100ae1f3a041c05100ae2852028c2bf00a101be02b819080a709fc1f38d1880a3078c02b81a30376003413f805100a60024037808301da287c13f8057001a002421083d5011e11c423c810d007e247a047c165011d03b642d88a9116200fc1ea8287103d020e13f8057001a00240298421010603b4546803f122e043c1dd810c821f05c4173842100ae09fc2788ca116ea35841f38d1916e103b617384c304fe015c006800908420f54047846f01da00fc086891d07ce34640c78918821b06e40db8ebc81db015c13f8a9307ce34640c78a8e811f0f541738421001a004c02b8ca10bba174c5e681d71a4214d45f58bb707520f9c1448dd105660ad41bb85c50b8215140b982d102860514082808f022e0134087879901d9020e13f8057001a0024029842110b622a401f881f09e222bc1f38d19026e22aa037c057001a09fc05c89c080a3078c02b81a30376079c0f681f105ce01bc0288add15ae08540b4830702e62fba028c00d00ae01442f88e171c3a0f9c16083b3022e020a028c2e708423284028832d079a0434041406f80ae01bc56e847102c907c602b884283df11c466841ed800a07a602b89d483cf003413f80b90069078e02b89f683bb015c4e041d785ce10841df8d210b320c1c66f8d8a8377015c4f241b3828e04fa0d1c057140906862358e1d1602001456d413785ca116c09b418988de2d020c3c2e508cd015e0f78056823311a40cd40d581aa02fa085ce7313e903be162888e818f0d8c64240c385720b9c61040578186046406383db13fe05cc02b81571465015e02b800f04fe0ec451683950886212c119814b1979031e08c80c3030e015c007846f03c20f7c0638189034200fc20d827f02e6042c05c8c4917422e9c07741a18186046406381890a12079c0eb81e11392085428287828313015c007823d030e26fc68189bb0762106c02b846f001e09fc0b989c505ca0e546508d611071031e08c83df03c211bc061818713ea10640c489b903da031c4954189830e27d41d88d0313f633d44f8418780ae0c5416c40f781ee2c7a08cc057001e08f44db40c380ae003c11e80c281cf0e2c21184f901cd030e4e389b703c211bc4dc80c3138503be50e89db065a2132063c35301dd015e06380571199031e0638057139226e40d089b680af129402b40c7818e015e08c805711b1046602b81870312)))) (q (q (ReplayFast.packedGroup 6 0x30606083970175033e0d382ad083a0a42045c029011638741dd83bd03d6391a04fc27704ea07240ac8102811727dc0b28029144d0216066803b1d2a180203cc1c902b2042202ec30f1a8100a6262802880a716642d78220805b11ac02b8a10805300b402e83bb077a014c04281cd00f200a419d810706460a4a042c319070e03fa029c02d084e0a041a6829700a62fd474681cd00f20fa40d4816080f300b4140809e80a7017401684270502022c18c403582fe094c68b80791b1d00b602e80cf010a00b40e68e8d17ea00d41dd83bd03d6045c58a833b0106014c08d833912160a3c0c3411b833a059c74182751b2e04ea067c14f00590216016805d07760ef40f58b1c805b00d402e80ff010a0eec1de846b021a0a640168a90806b046c01a8e8d022e033c5fa815d00ba053c09a818e818f06dc06341359d1a045c1dd83bd03d62ca409a8b26831f2c745af8b5d055a009a0a7c05d07760ef400081eb160d046e01a80cf17ea057414b805d0002053c15d4035806a000402e82bf010a11ac5b08b73055a046c18681aa806b017418c80cf010a0ef42358b61006a062418685790b560b846f08a9106e6063a09ac2ad04c1033e09a80cf00ba06940ea83bb077a07ae0b98cce83ab2c9c58e82ef1111069609a8e8d022e2fd40a1800109462c1a09ac0cf00ba11ac1678b72819f000414b8135019e0aec02e413580ba021402e8001052e04d423582c116c20b9c0c4cecf023504d60c482bf019f073409a814e80bb06940ea83db00ba09ac067841b00ae2972067c3db00ba106c10080cf034a07546bd8d5d066e0d4c0f54201834a07541ed805d04d6106c10040cf834a07541ed805d04d6015c067841b14b9033e1ed805d083606940ea84351af60d4c213828308be09ac47583a714cd01760d281d504d610d402b80cf00ba06940ea8d7b06a609ac21a82251996298468288f0844b06940ea826b086a00041008d0511d901760d281d504d610d402b805d019f016c52e405d834a07546ae8283084e117c6bd8353066e10d400085d5077e167c2cc829f060e0174170828d0bba14842ea8b95019e24141d38b0e83ab0f6c0ea400f8246003a054c349015108861738cef1d99082615083588403000452d41ef80ae26f20eac1d5083607ba0fac11b0af616bc26741ef992607560d2805703aa27ca0f5ce6313f107560d2824d13e900b613f802c83533a340e684f51d7200ca083c10705b204220c3cb29030e242a0d2c3db034a106c4fb41a58bba14845f580cf13ed068e22988d28317054c0824185963e1fd4124890882ff0c6c68b4179907a27e457689fa82c30a04213834d07f612140708e82829f3a34098814187c612e40d1413987b6047e20d8c928233106c0b9811480033b5400040ff88d62d52000c1910912000450640f587b6324a076c219195605541dc40b18a422fac0674001800200144ea800113820bc40c589f6813f109c045c45f0321021e1f08dd080f700441e54077834a04ea03ac1410641018614d857b0235016e68288ee80033b54000405188e211ac59b402587aa0f84507400f81120ed41a540018002003c03b81ea801f27dc0c882d100020144012800e806b0f8c02d402580a20d741d787ce801f059427e88b08003003c07a80011441003e4fb83db05a2009401a8025001e0b440a4806100ea387470b813900f617b203ac20100ea101448b407587fe15a420a814900e901ee15582e1023e02c2030c149030a05fc70e8e17027217b415582e10161009603d82c30272003c6a9802505a22df45bc8061115501ee012805105a20ebc404402580a2003c16884150ba617a403d82c3188204e41708405004901ee0a4805107fe15a466b84150996203a028ce1d02c217c2007c9f707b60b44592800f006a01ec1a881390bda0aac17081790292174c2ee8ec7179e173429084e900a22ddc0458b5c80f7052470e85d3179e01ec03ac07501fe06a4112407b96ee39445b94051823e03fc1f981bd0962121a01acb7103de2df2007c9f7001e0b4401a805107c22d4c5ac8e5107a501465108035058604e470e8c4105c22c94168827d0ba617a4012800b081601ea01ac00f05a200d41ef83e116a601440b08b5680a3014408e8301042a2d62028c7fd1ca21ffa01ac2d1164a00d40b085ed05c217c40288b7b08ee2022028c5f10bba14842e98bcf0292335c407808b100100d659282d1144238742e98bcf0292335c4058e51101d009610083c70489003e4fb800f06520c8c15282d1004a0f6c01a813906f20aac0438471013d00d616882a5001e0ca40128323029e07d2012c2f50bda0c8c06583db030a07545be811916f1003e0768083164a0a94168800f0442053c0c283f0801f0a941688209001e0f540288b5c801f003c0128034801f020c007420980a22d7a007c27d001e07520fac1f50456047c254820884572dcc2348b7683eb174c65f8bcf03e9027e04f822b0f5a1584411422b997e08ac11a409f8ba62f3c0a4820119ae027a0eac18503aa05fc104c91b08d2247a0f5c19104fa07ac21282f31d860a541e783f70c0d07ae4fb8a0d03172854075c3e102360c342bd85af1b9a184c14d40a786de341203bc2a50321003e007823c805b003c205400180ee27540c8802d01d60a9470e8365144e062c4fb85dd138214840008843042a) (ReplayFast.packedGroup 6 0x341445d4087808203ac4df407d80820094007804f00fa0cfc499407d8082003c03e892f001e021c498407d801e22fc07588c080830094020800d810600341e581dc8083003c496807d001e00a402089330836003c0fa89311af609ac1a98ccb12990106012807d005236dc0a18041001e07d449884051af609ac11488ba80fb003c0b2893c8083003c08c898c804b01f4012846b001e24cc0258938804b017c0208025001e01ec048809f01be029c4b982631a0a230a053c2f30efe0c6c227409f812201040078435126502766e888be80830244007892b001e00944968041013a027c19f80a6813f205c4658133118d02761798ec30562036c15588bb128e050c1a040418082027449e8827026624da048c037004a003c496808b801e24bc07589308113076c0908db080fb009403dc00f125901e61c389a480bf015c0084025804a003c0148057126500a6007892e804b00a4012801100be091c038c00f1249017e012805d801e0a9a012c029004a004401b800f02ea1084498805b84d62492012c00f004a016c3db87c100fa1eea02dc025001e00dc02d841f0842267202dc175002100de007892a804b0094014c00f0f5d009601280110052107c01b800f12a900a60128011001e00a202cc173174900a602c8115060e013415181710bc2010445d4025801e20b400787b70022003c0128037128500960148977004a250a026c04d077d00a660f82ea804b010c2128144802324cc007c3db0052022c03d80010022067c0008011004a003c045805b00e210444dd405b800200a402e8d0513e100960088025000200a41634025801e10140088001004a341446a4025804a0046045802900f608b402d8010805f04146c08c5b005d004603c8011011600a403d8e5b00520144007808b0506017c176801113ea0844469405f80be01e6165808a80bf003c045805f082226e202fc029011601ec008810b002200a402883bf13ea16bc46984dd1079004602f800f0116101402b802900f6004403c8e770116015c68288d680f3022c02b89f300bf022c02b8029011201e401a805f0a0202a404f82b5012102a61a481cd0915027e014808b00f2017c4dc4089801e022c202802900f6027c04483bd0151022604f80ab0111016e02d8c928157022c212818100520fac1d6409f811210940458181137102260078405011200a404580e50652027c054c10d03f1027e6828cbd11be052c40c40898116039400784050052014401483290bba17541df8beb0b32234c0d180ab02f1003e1ed800e80d30b946bf85930b2a167c2d6806919c60b4a02fc3890109017607d82071609003e007805b8052079a01bc40d0bc234d418382e1190d003e000808b00b6017c014800f033e17745f58a0713e2089c3e5400f8116016c02f8029045a177404f8beb001e270c11387c2801f022c02d805f005208b404f80a9077e003c01b803900ba1f2404482dc813f022c014805b006e027c042838902720176045805b00be015c014805113ea27e409f89f2806f022c02d805f0052017405480370116015c13681f680bb016c007803f00ba022c02f8029012308b4649405d8116016c02f80570052014441e83bf0b3227e44f987c9057202240a28d8b13e9016e000805b0052022c0e3819f0bba02c44f8405b81160a0c0e3802900ba02a4048802d01e205d402d4091815200a401b8090815307bc045409181160a8c3e14089811600a402882a30f9101ee2e7839701510176048808a80b700a43ea87c90fa60854044400f8116015c000800f00b60f84501405b801e00a400082c7001e01c400080290116003c02d805f0186015c4828b09160602dc3f8405b801e022c014800100b60174103841f00f629e2061c19f1a0902260f08c69196230ba02ec00f00ba01c600088d480bb000400780290116071c0cf8d0500b7003c012c00113e1003e1ed800f0116015c014802500be01c401b808900ba016a044c071004a003c20d80290116017c01b8d0502ea1e9a038c08b001e015c52e8029001e0634045802500be00a4028800f0bba17542978beb0b3e298447580710fb1009604581c7001e00a40128037023d017620f8a84809b0a8c16e402580520144007808b00ae2974045802500520632016c28308bd00960ba87d8802311ac2388b5a801f003c04582830172022c02b8010801f022c016805f001e015c012400f8052022c03d802d00ae0004044800f0842013407f81f912261eac061881c809b108401480ff03f217741df8beb0b32379c6c58821044e1e6a007c057009a39e448681b1019e03bc00780f6809b014402b804d01ea0172044c08b00ae00a410981030112041c48681b1083e08245b34107834e07dc0454089910e061458f852f02ed00b60458057050600b400880b8809b1e340288907110a1e5c58d87f305ce02245e685530bba0efc1ba830b0a6a1664652804d1b1608c415b8c4a82072c4c5a78287122103fe0868d0480bb01443d4805d0f3d03d61578441077e0c3c2cc8d8b103500b6045807b0116071c1ed80291cb6022c07f8103005a022c02b83bf01ea16bc48381111109040e186808b00521104081846b08e22052081c24d011503c622f80f081ff022c02b80291cb6084c08180ff19262c4a081cc930fe903fe649805906262422072c1cd01ca02a203dc05700f5)) (q (ReplayFast.packedGroup 6 0x82c10682d4801f014c1ef828313aa00142378a27005e27da005c03700b60a0c005804d0be209fc506806d001d016e005804d00a60a0c13f8a0d11b601ac513405385062892026c2830091002e168804d00160a0c001827f000e0f0c0028053012601fc07181e50a1a0322029c04d000e016c0f28259019a014a02dc005009a0a0c13f800707860e8c02d805d04f6025c11d800701a607c202ec00701a202ec05e82390726019a02dc28304fe0f0c1d1804d000e030412f80c880a70a0c499404d85062702005c27f001605f2022c03707c20c7a020c1ff03fa0b5201ec00d000a0b4201bc419006e00340f38101000a106c55d403982aa36da01bc41b13b900ce4d38001168500be20f85dd03c208542908583098e2ea2014c1bb13c1009e6328ae880170a2c0178029004e002a017c0290016065406b83c48017024c005803902f6099418b808080530c5c5e4402784f2065c0f44025828e327a010c053077d006601e80cd071208ba008c03f0249003e1f085d518d2167c5ca81171936344c0b582ab1aa9003602f8011001a006400781d712490036032800d003200840128027050a01040a040278022003400c8065051201ea012c01900ca00940658025001e009c4ba8973001e00640328021001a25dc4b7828906d600a44b6897d117a0ab42388126804f003c013899f004e003c00c806500420094022828b134226344c180d907a2230a013c00f003201941ed836b004e02b44d64027803201941b583db004a02b400c8065001a0a240268021001e26c44ca8989055a0f2401388cb022e07a2014c01905160192012c06f00320194070801900ca003c012897502e6263c0108233135a11c408a4025801e24ac0078933001e003400c8065004a1ebc091808d001e00640328021128a253c1368026804b0b24747401980e200640328025005e09fc1f280330a8e045c014800f00ae016c4d3402f80de0096006801900ca057401280150732304a012c00f00320094032815d1b6e151c08b80dd005e00dc4b7805b842a2e4a01bc471001e0464495402f932a26244be81bf0f810096007800d00ca006403a8025005e037472d8087131a003c09c830d08ba25d2012c00f004a01740068065003201d406e803708e2016c04e896e80b7003c03d8439023225d2012c00d00ca00642a38d91038a072c03088f704e6009201bc00f00f225f2017c471134d0066038803700be0062014c057001e25ca00cc05b008a01a400c802900d2016c022800f00ee25cc1f0800d025e003c0438cc71ba21ef401788c280ef01141f08ddb00f50066007892f08e2003403b800f00fa11d400c89a680fb11c4006807703ea003c4be807d12f5016e037800f126e003c022805d0106260c4c6899f00b625ca041c04500d2003c041896d12de077c4ba4083801e020c03081f512fe263c09b88be8107104c007805d03ea1ee44bf898f05ca020a03cc00f00ba26244ca805b135900660068079022e0062034c05f006e01140078069131a02241748191001a003c04381990f7a010423a84d88113003c4194087801e260a034c04500d200a2041c0c7012901a6041800f00d224b2041c00f104d0116022801080d30b94186819300d2136203cc00d09720f8c03c82ab015d01e625c83e30a0e01e42b984aa80fb0f6c00683e30972141c03c84ab06a6076400c8117022615c45ca857b19aa2c0c0798b168033006408240798a0e0da203bc12f02a6062c084812b01f101d621184f51b22151c0ae8075088a071403b4075884613d42a3815d088a04a4231402f9b6e0574017406999e22ee2026c12d0c290116025800c806f003c49b400d806e0f6c022804d00420032026c3db001e00340268233001e01a410d8d0511720ce44974069801e015c497404d808a003400780690466004401e800f00ea341402687af080a22e203ac36b00f101a60068045001e08cc00780750baa167c034892c80eb11ac03c8075130d01a674782ab0efe05a414d4045806e0f6c038801100d201140078dd1117101a602b846b03ea2842022c065008a018614182ec80b70ab41868060808b0194007804500b636442a3815d084600d476b820311ee074c1fc82430889016e02b800f00fa24bc007842100b61ebc0ba892c80b7003c210846b00b626bc034898680b711ac409805b0ff501f602b808a808b0194022800f0a8e045c03c819a808b015c032800f00f20bfc3d78045136226546638988808b108400780790bba2fac02b85d90c321ebc022821502ae30bc269816d02de050c49781091b1202240e98223048208dc12180c50f0224dc66384eb130d01e62358471136501961ed800c806b108c6d14021804200d2017c13103d2002c0174035806a363c2a38339013501761ea83e1131d016620d805880b70b940c4404f85da236a012c03902a6019413d400d804a003402780570106016c19d83871c8d016e041805708de003c03c805708e211bc1de8b8307ce043472982a9123d013e01b800d009e0044007805b00b9013e0128011001a0ef4007810d125e07d44df8411118100be0988e6d005e08140594041826200646db400d806e0094006807d0082003c0278415010e037c4a5828505b638ca043c04f084201c60078930809f01c40128041009e341400788b880fb0094007807d12aa251c20f8087080a) (q (ReplayFast.packedGroup 6 0x4001800d00b60074004811d0032008c406800f115d00360018001002e00440058005002a0a1c0328b82800f000c00082ba8007004c0058005005e005c002801100260004001810f101e1f7c02d87bd0a42001c10b87a08007002c0008005002200340018019050e013a00cc0170002289a006c00d000a0044009800b0002005c00d859b00b6068423882c5028e06b400e80190066347c08b8e0b1c2e0ecc20282ab1b160aca00dc013002200040048842802f00f400540158002236a009c2d1001b000400689e4802300044fb400587b606ec002400b80022792002c3d9141a0006000800d005200040068929000a00ac005801f05c60d1c4f589df08d607ca005c01100160002008c00504d60e24021828306660e7405f822f017a004407181ec800b000400689b68003015c00089bd000226dc00089b9000a06e40db8058800b000408c89b88003015c000892f00020b3476a80050002001c02b883f140600242d8859b0442282c1d083890642173c1338a12800b0b2c000c005139a004c1f0801d023a001400082830f920044228401393ba001600289cb125200ac00485b10b36004c76a89df02ee08844f389e307c60c844f783d90035004e72c807113d900262b485211d6a06bc035400582e6000600480150002004c3e4400180120f840008004802b019c0dc81b717462e42002c927125600141274001801200f40008015045a019a00ac0570b9e0e24171802080030a0c008800907c200042e7814d06e60e241a988d300be27d2000c0090506004401e82d10002001c1f0805100c201140f08a0111a627c441e89fd13f227fc03a802d13f601b421289f48013004c16889dd0012009c3da8d2b0aee2f3c76989eb0096173c0c187eb06e60e240128e5d13c500264948007002a09ac004818313c601044f580470279005600389ef042a2e442bb8bcf002e278c1c4883b0b9e005200bc9ef042a2e442bb8bcf0506004446883fd06e6173c4f58ed30055004e01889dd0062004c00b826b13c6073c0f189de80630f840178054802f272c0128b910aee2f3c494802b1da627ac02585cf13be0e2400b89e2804b08544f781b9042a003402b80670ffe0edc4ca8ad1000e0474012889e8043278c4e98021141624c450e83e1000e006c420402f823a0072013c0270f3900ae49480071075009e00387b4804711b40174021803e0292001c00d0005007e00689e2803711c404c4019877601a200aced313d5002601e800904d62792004c9e30012006c00c8015003d006600c89eb08d6093400fc00712cd006e003838b12cd00560118cd2801324a400a89e3001223444f2801919a600d40c18353079a27ac235806e8013006c00a89e30012277c00c82e7003e342c2d48531176e318457e802103321fb2010c03f038636dc01c80ed0286038c047401f99da00d40c18337079a01344f5401b802a278c00c8009098621d443c8cd3006a0d4c1e681b508d601bc01588d108221e7200ac83b13c600644e5801b0012007c5798015034207ca00dc009003627ac00a896303062bca00dc019001211ac0e081f30035007e211802d01cd005600a833704a2006200dcaf500a6051c573401983762bec00c8aad00122bc4135838b19a600d44f18ae9079a006c43b8021003e27aa010c46b0041006e669838b00e600ec0ae8d910046362476b80d503a500660048af115f609ac67689e3066e2ba400c801b10ee001c4b24023884611fc00fcda70862111a00cc1c112ca05444f54009803200240008005124d006668189e48013002476a800b801a24a2004c031001a259a003c00b000e34fc1c980090c0208dc042400b800e34fc1cc85f2801301ec02e4007801209bc003860104320212003c0cd00760e441c98e0300c601dc003801f01710026066803b0032002c11c821d04b6033401d80190012050c005820f0472087401e802705c2278c0118373045d009e00c80cd0076018c6ab80070172007c0248e028047095c5754019819a0064007825503da083c01181bd028601e400280fd004e159200cc009004608fc0668019006d01ee0028079801201cc4ea40238be60d3c0078073019a008c0af85f300120066039839100320212039c00d00bb00244f24049872208ba00cc04913c90026066803b001209ac1c480190c0202f4208825d03d900261a18008809b11ac02e402383a209a2004c5f31c0608140118008804f2e9c75d89dc804701dc67685f3047e02141b981431c060a7402b80cd0076003c00f802300c60c0c03c827302c6003474689e300c60b84468804d0b6214840138ca700a201ca03cc21d0015002600480b480ef033410f403781d2003c10f40098076129c00f8008804b00dc0124021806e008203ac03702b501c601b82bc80df00dc635406d806e0842035c037036501a601b810c80cf00dc08a4065806e13c200ec0370039018601b8cd080bf00dc715405d806e31c202dc0370bb9014e01b8be2809b00dc169404190e60524050402b806e05d2007c00705d900260038008801703a405d4007800e00340154007896a000e0058271001e010401e800303f607fc6bb800705060a041c780a31265001e01e8283000e0132001c27f00060a0c1e18052809b08ec4e04003800609f413f820b041a12ec1254041850609fc1e1804d0082014e1ad84ac809b) (ReplayFast.packedGroup 0 0xe004c002800b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21234 : (runProg 6 (evenMask 217) (s21234,get4 s21234 0) p21234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h75 h83 h85 h89 h110 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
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
  have good : Claims4 f s21234 := ⟨⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z6856 u41 41),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1446 96),(R (R (R Z7342 u11 11) u75 75) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2673,Z3847⟩,⟨⟨Z348,(R Z6970 u83 83),Z348,Z348⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7458 u13 13),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2988,Z4162⟩,⟨⟨Z920,(R (R Z7100 u41 41) u83 83),Z920,Z920⟩,⟨Z1969,(R (R Z7615 u41 41) u83 83),Z1969,Z1969⟩,(R Z3206 u128 128),Z4450⟩,⟨⟨Z1201,(R Z7249 u10 10),Z1201,Z1201⟩,⟨(R u110 Z2329 110),(R Z7831 u41 41),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3531,Z5146⟩⟩,⟨⟨⟨Z173,Z6895,Z173,Z173⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z7378 u11 11) u41 41) u75 75),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u49 Z2700 49),Z3876⟩,⟨⟨Z501,(R Z7009 u41 41),Z501,Z501⟩,⟨Z1796,(R Z7481 u13 13),Z1796,Z1796⟩,Z3031,Z4232⟩,⟨⟨Z997,Z7170,Z997,Z997⟩,⟨(R u48 Z2035 48),(R Z7662 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3328,Z4526⟩,⟨⟨(R u96 Z1242 96),(R (R Z7273 u10 10) u41 41),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 (R u110 Z2389 110) 112),Z3645,(R Z6724 u41 41)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6924 u11 11) u75 75),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1557 96),(R Z7406 u13 13),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2776,Z4024⟩,⟨⟨(R Z670 u73 73),(R Z7045 u10 10),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1854,(R Z7509 u85 85),Z1854,Z1854⟩,(R (R Z3104 u108 108) u128 128),Z4306⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R (R Z7189 u10 10) u13 13) u83 83),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u110 Z2168 110),(R Z7752 u41 41),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3395,Z4590⟩,⟨⟨(R u25 Z1316 25),(R (R (R (R Z7300 u11 11) u13 13) u41 41) u75 75),(R u25 Z1316 25),(R u25 Z1316 25)⟩,(R u113 Z2511 113),Z3733,(R Z6763 u10 10)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6943 u13 13),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1604 96),(R (R Z7428 u13 13) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z4114⟩,⟨⟨(R Z749 u11 11),(R (R Z7065 u11 11) u75 75),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1924,Z7556,Z1924,Z1924⟩,(R Z3153 u121 121),Z4384⟩,⟨⟨(R Z1142 u85 85),(R Z7214 u10 10),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2243 48),(R Z7800 u41 41),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3488,Z4686⟩,⟨⟨(R u25 Z1375 25),(R (R (R Z7323 u11 11) u75 75) u83 83),(R u25 Z1375 25),(R u25 Z1375 25)⟩,(R u49 Z2591 49),Z3794,(R Z6787 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z6864 u41 41),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u96 Z1456 96),(R (R Z7360 u11 11) u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R Z2677 u114 114),Z3855⟩,⟨⟨Z354,(R (R Z6975 u41 41) u85 85),Z354,Z354⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7465 u13 13),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R (R Z2996 u114 114) u121 121),Z4174⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z7110 u85 85),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1978,(R Z7646 u85 85),Z1978,Z1978⟩,(R (R (R Z3258 u111 111) u119 119) u128 128),Z4466⟩,⟨⟨(R u32 Z1212 32),(R Z7256 u10 10),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2339,Z7852,Z2339,Z2339⟩,Z3617,(R (R (R Z6241 u11 11) u75 75) u83 83)⟩⟩,⟨⟨⟨Z185,(R Z6903 u10 10),Z185,Z185⟩,⟨(R u32 Z1523 32),(R (R Z7385 u11 11) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2734,Z3881⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z7016 u41 41),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1817,(R Z7488 u13 13),Z1817,Z1817⟩,(R Z3046 u121 121),Z4254⟩,⟨⟨Z1027,(R (R (R (R Z7175 u10 10) u11 11) u75 75) u83 83),Z1027,Z1027⟩,⟨(R u48 Z2047 48),(R (R Z7668 u41 41) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3339,Z4546⟩,⟨⟨(R u25 Z1255 25),(R Z7280 u10 10),(R u25 Z1255 25),(R u25 Z1255 25)⟩,(R u48 Z2403 48),Z3661,(R Z6736 u85 85)⟩⟩,⟨⟨⟨Z262,(R (R Z6929 u11 11) u75 75),Z262,Z262⟩,⟨Z1572,(R (R (R Z7411 u13 13) u83 83) u85 85),Z1572,Z1572⟩,(R Z2785 u114 114),Z4042⟩,⟨⟨(R (R Z695 u13 13) u46 46),(R Z7051 u10 10),(R (R Z695 u13 13) u46 46),(R (R Z695 u13 13) u46 46)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7524 u41 41),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3115,Z4326⟩,⟨⟨Z1102,(R (R Z7194 u10 10) u13 13),Z1102,Z1102⟩,⟨Z2172,Z7762,Z2172,Z2172⟩,Z3433,Z4602⟩,⟨⟨Z1350,(R (R (R Z7306 u11 11) u13 13) u75 75),Z1350,Z1350⟩,(R u113 Z2517 113),Z3758,(R (R (R Z6767 u11 11) u75 75) u85 85)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6949,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1608 96),(R (R Z7433 u13 13) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u49 Z2898 49),Z4130⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R (R Z7069 u13 13) u83 83),(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,⟨Z1934,(R (R Z7569 u83 83) u85 85),Z1934,Z1934⟩,Z3158,Z4400⟩,⟨⟨(R Z1146 u85 85),(R (R Z7222 u10 10) u83 83),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2254 48),Z7809,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3496,Z4698⟩,⟨⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z7327 u11 11) u75 75) u83 83),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,(R (R Z2626 u83 83) u119 119),Z3810,(R Z6799 u41 41)⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u75 75) u83 83),Z6873,(R (R Z139 u75 75) u83 83),(R (R Z139 u75 75) u83 83)⟩,⟨(R u25 Z1477 25),(R (R Z7367 u11 11) u75 75),(R u25 Z1477 25),(R u25 Z1477 25)⟩,(R u49 Z2686 49),Z3863⟩,⟨⟨Z379,Z6992,Z379,Z379⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z7471 u13 13) u41 41),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z3011,Z4186⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z7137,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨(R u55 Z1993 55),(R Z7651 u85 85),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u48 (R u32 Z3274 32) 48),Z4492⟩,⟨⟨(R u32 Z1219 32),(R Z7260 u10 10),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 (R u110 Z2375 110) 112),Z3632,(R (R (R Z6267 u11 11) u41 41) u75 75)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z6909 u10 10),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1533 32),(R (R Z7396 u11 11) u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2748,Z3988⟩,⟨⟨(R Z591 u10 10),(R Z7021 u41 41),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1828,(R Z7495 u83 83),Z1828,Z1828⟩,Z3052,Z4270⟩,⟨⟨Z1031,(R (R (R Z7180 u10 10) u11 11) u75 75),Z1031,Z1031⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7677 u85 85),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3372,Z4556⟩,⟨⟨(R u25 (R u9 Z1264 9) 25),(R Z7286 u10 10),(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,(R u48 Z2409 48),Z3670,(R (R Z6749 u10 10) u13 13)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z6933 u13 13) u83 83),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1577 32),(R (R Z7417 u13 13) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u55 Z2797 55),Z4070⟩,⟨⟨Z705,(R (R (R Z7055 u11 11) u75 75) u83 83),Z705,Z705⟩,⟨(R (R Z1894 u5 5) u33 33),Z7538,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z3124,Z4338⟩,⟨⟨Z1119,(R (R Z7199 u10 10) u13 13),Z1119,Z1119⟩,⟨Z2182,(R Z7776 u41 41),Z2182,Z2182⟩,Z3451,Z4616⟩,⟨⟨(R Z1355 u89 89),(R (R Z7311 u11 11) u75 75),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u49 Z2577 49),Z3764,(R (R Z6773 u11 11) u75 75)⟩⟩,⟨⟨⟨Z310,Z6958,Z310,Z310⟩,⟨(R u96 Z1644 96),(R Z7447 u13 13),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u49 (R u25 Z2911 25) 49),Z4146⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7076 u13 13),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u110 Z1955 110),(R Z7588 u83 83),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R Z3182 u46 46),Z4416⟩,⟨⟨Z1160,(R (R Z7230 u10 10) u85 85),Z1160,Z1160⟩,⟨(R u48 Z2261 48),(R Z7818 u41 41),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3505,Z4730⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z7333 u11 11) u75 75) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R Z2651 u50 50),Z3821,(R Z6819 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6885 u11 11) u75 75),Z161,Z161⟩,⟨Z1508,(R (R Z7374 u11 11) u75 75),Z1508,Z1508⟩,(R u55 (R u49 Z2693 49) 55),Z3870⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z6998,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R Z1786 u33 33),(R Z7476 u13 13),(R Z1786 u33 33),(R Z1786 u33 33)⟩,Z3021,Z4218⟩,⟨⟨Z990,(R Z7153 u41 41),Z990,Z990⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R Z7657 u85 85),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,Z3318,Z4516⟩,⟨⟨(R u96 Z1235 96),(R Z7267 u10 10),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 (R u110 Z2385 110) 112),Z3639,(R Z6647 u41 41)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z6917 u11 11) u13 13) u75 75),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1547 96),(R Z7401 u13 13),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2755 u50 50),Z4006⟩,⟨⟨Z660,(R (R (R Z7037 u10 10) u11 11) u75 75),Z660,Z660⟩,⟨Z1834,(R Z7502 u85 85),Z1834,Z1834⟩,Z3080,Z4286⟩,⟨⟨(R Z1039 u83 83),(R (R (R Z7185 u10 10) u11 11) u75 75),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z2150,Z7745,Z2150,Z2150⟩,Z3385,Z4578⟩,⟨⟨(R u25 (R u9 Z1273 9) 25),(R (R (R (R Z7295 u11 11) u13 13) u75 75) u85 85),(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,(R u48 (R Z2471 u46 46) 48),Z3708,(R Z6755 u10 10)⟩⟩,⟨⟨⟨Z283,(R Z6938 u13 13),Z283,Z283⟩,⟨(R u96 Z1599 96),(R (R Z7422 u13 13) u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2840,Z4084⟩,⟨⟨(R u110 Z716 110),(R (R Z7060 u11 11) u75 75),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1919,(R Z7547 u41 41),Z1919,Z1919⟩,Z3139,Z4358⟩,⟨⟨Z1138,(R Z7207 u10 10),Z1138,Z1138⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7781 u41 41),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3456,Z4652⟩,⟨⟨Z1360,(R (R Z7318 u11 11) u75 75),Z1360,Z1360⟩,(R u55 (R u49 Z2587 49) 55),Z3771,(R (R Z6781 u13 13) u85 85)⟩⟩,⟨⟨⟨Z333,(R (R Z6964 u41 41) u83 83),Z333,Z333⟩,⟨(R u96 Z1652 96),(R Z7452 u13 13),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2959,Z4154⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7088 u41 41),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u110 Z1959 110),(R Z7594 u83 83),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u110 Z3192 110),Z4434⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7235 u10 10) u85 85),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2319 u13 13) u46 46),(R Z7824 u41 41),(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,Z3519,Z4743⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7337 u11 11) u75 75) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2661,Z3827,(R Z6828 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z6857,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1450 96),(R (R Z7353 u11 11) u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2674,Z3849⟩,⟨⟨Z349,(R Z6972 u85 85),Z349,Z349⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7459 u13 13),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2993 u114 114) u121 121),Z4166⟩,⟨⟨(R Z931 u114 114),(R Z7106 u83 83),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u110 Z1970 110),(R Z7643 u85 85),(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3211,Z4454⟩,⟨⟨(R u32 Z1203 32),(R (R Z7250 u10 10) u41 41),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u110 Z2330 110),(R Z7832 u41 41),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3561,Z5662⟩⟩,⟨⟨⟨Z175,Z6896,Z175,Z175⟩,⟨Z1519,(R (R (R Z7380 u11 11) u41 41) u75 75),Z1519,Z1519⟩,(R u113 Z2712 113),Z3877⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z7011,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1813,(R Z7482 u13 13),Z1813,Z1813⟩,Z3032,Z4234⟩,⟨⟨Z999,Z7171,Z999,Z999⟩,⟨(R u48 Z2041 48),(R Z7664 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3333,Z4534⟩,⟨⟨(R u96 Z1244 96),(R (R Z7275 u10 10) u41 41),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 (R u110 Z2390 110) 112),Z3649,Z6725⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z6925 u11 11) u41 41) u75 75),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1558 96),(R Z7408 u13 13),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2781 u114 114),Z4028⟩,⟨⟨Z671,(R (R Z7046 u10 10) u41 41),Z671,Z671⟩,⟨Z1860,(R Z7511 u85 85),Z1860,Z1860⟩,Z3105,Z4308⟩,⟨⟨Z1095,(R (R (R Z7190 u10 10) u13 13) u85 85),Z1095,Z1095⟩,⟨(R u110 Z2169 110),(R Z7753 u41 41),(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3397,Z4594⟩,⟨⟨Z1347,(R (R (R Z7301 u11 11) u13 13) u75 75),Z1347,Z1347⟩,(R u113 Z2513 113),Z3735,(R (R (R Z6764 u11 11) u13 13) u75 75)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6944 u13 13),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1605 96),(R (R Z7429 u13 13) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R (R Z2891 u104 104) u119 119) u128 128),Z4116⟩,⟨⟨Z764,(R (R Z7066 u11 11) u75 75),Z764,Z764⟩,⟨Z1925,Z7560,Z1925,Z1925⟩,(R Z3154 u121 121),Z4386⟩,⟨⟨(R Z1143 u85 85),(R (R Z7217 u10 10) u83 83),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2247 48),(R Z7801 u41 41),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3489,Z4688⟩,⟨⟨(R Z1385 u11 11),(R (R (R Z7324 u11 11) u75 75) u83 83),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u113 Z2603 113),Z3795,(R Z6788 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z6866 u41 41),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1457 96),(R (R Z7362 u11 11) u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2678 u114 114),Z3859⟩,⟨⟨Z374,(R Z6977 u85 85),Z374,Z374⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7467 u13 13),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R Z2997 u114 114) u121 121),Z4178⟩,⟨⟨Z941,(R (R Z7111 u41 41) u85 85),Z941,Z941⟩,⟨Z1981,(R Z7647 u85 85),Z1981,Z1981⟩,(R (R Z3260 u111 111) u128 128),Z4476⟩,⟨⟨(R u32 Z1215 32),(R Z7257 u10 10),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2340,Z3618,(R (R (R Z6243 u11 11) u75 75) u83 83)⟩⟩,⟨⟨⟨Z186,(R (R Z6904 u10 10) u83 83),Z186,Z186⟩,⟨(R u32 Z1530 32),(R (R Z7386 u11 11) u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2742,Z3976⟩,⟨⟨Z565,(R Z7017 u41 41),Z565,Z565⟩,⟨Z1818,(R Z7491 u83 83),Z1818,Z1818⟩,(R Z3047 u121 121),Z4258⟩,⟨⟨Z1028,(R (R (R (R Z7176 u10 10) u11 11) u75 75) u85 85),Z1028,Z1028⟩,⟨(R u48 Z2048 48),(R (R Z7670 u41 41) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3351,Z4548⟩,⟨⟨(R u25 (R u9 Z1257 9) 25),(R Z7281 u10 10),(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,(R u48 Z2405 48),Z3663,Z6739⟩⟩,⟨⟨⟨Z267,(R (R Z6930 u11 11) u75 75),Z267,Z267⟩,⟨(R u32 Z1573 32),(R (R Z7413 u13 13) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2786 u114 114),Z4044⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R Z7052 u10 10),(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨(R (R Z1870 u104 104) u108 108),Z7526,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3117,Z4330⟩,⟨⟨Z1105,(R (R (R Z7195 u10 10) u13 13) u41 41),Z1105,Z1105⟩,⟨(R u110 Z2179 110),Z7767,(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3434,Z4606⟩,⟨⟨Z1351,(R (R (R Z7307 u11 11) u75 75) u83 83),Z1351,Z1351⟩,(R (R (R u113 Z2521 113) u114 114) u121 121),Z3759,(R (R Z6769 u11 11) u75 75)⟩⟩,⟨⟨⟨Z300,Z6951,Z300,Z300⟩,⟨(R u32 Z1640 32),(R Z7444 u13 13),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u49 (R u25 Z2902 25) 49),Z4134⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7070 u13 13) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1943,(R (R (R Z7571 u41 41) u83 83) u85 85),Z1943,Z1943⟩,Z3163,Z4402⟩,⟨⟨Z1148,(R (R Z7224 u10 10) u83 83),Z1148,Z1148⟩,⟨(R u48 Z2255 48),Z7810,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3498,Z4702⟩,⟨⟨Z1413,(R (R (R Z7329 u11 11) u75 75) u83 83),Z1413,Z1413⟩,Z2628,Z3811,(R Z6808 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6875,Z141,Z141⟩,⟨(R u25 Z1479 25),(R (R Z7369 u11 11) u75 75),(R u25 Z1479 25),(R u25 Z1479 25)⟩,(R u49 Z2687 49),Z3866⟩,⟨⟨Z380,Z6993,Z380,Z380⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7472 u13 13) u41 41),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z3012,Z4192⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z7139,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨(R u55 Z1996 55),(R Z7652 u85 85),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u48 (R u32 Z3280 32) 48),Z4494⟩,⟨⟨(R u32 Z1221 32),(R Z7263 u10 10),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 (R u110 Z2376 110) 112),Z3633,(R Z6313 u13 13)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z6910 u10 10) u41 41),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1534 32),(R (R Z7397 u11 11) u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2749,Z3990⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z7022,(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨Z1830,(R Z7496 u83 83),Z1830,Z1830⟩,Z3054,Z4276⟩,⟨⟨(R Z1036 u83 83),(R (R (R (R Z7181 u10 10) u11 11) u41 41) u75 75),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7679 u85 85),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3378,Z4562⟩,⟨⟨(R u25 (R u9 Z1266 9) 25),(R Z7291 u10 10),(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,(R u48 Z2410 48),Z3672,(R Z6750 u10 10)⟩⟩,⟨⟨⟨Z276,(R (R Z6934 u13 13) u85 85),Z276,Z276⟩,⟨(R u32 Z1580 32),(R (R Z7418 u13 13) u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u55 Z2809 55),Z4078⟩,⟨⟨(R u110 Z706 110),(R (R (R Z7056 u11 11) u75 75) u85 85),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7539 u41 41),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z3127,Z4342⟩,⟨⟨Z1133,(R (R Z7200 u10 10) u13 13),Z1133,Z1133⟩,⟨Z2189,(R Z7777 u41 41),Z2189,Z2189⟩,Z3452,Z4618⟩,⟨⟨(R Z1356 u89 89),(R (R Z7312 u11 11) u75 75),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u49 Z2578 49),Z3765,(R (R Z6777 u11 11) u75 75)⟩⟩,⟨⟨⟨Z320,(R (R Z6959 u83 83) u85 85),Z320,Z320⟩,⟨(R u96 Z1645 96),(R Z7448 u13 13),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2946,Z4148⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7077 u13 13),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1956,(R (R Z7590 u41 41) u83 83),Z1956,Z1956⟩,(R Z3184 u46 46),Z4422⟩,⟨⟨(R u55 Z1161 55),(R (R (R Z7231 u10 10) u41 41) u85 85),(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z2295,(R Z7820 u41 41),Z2295,Z2295⟩,Z3506,Z4732⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z7334 u11 11) u75 75) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2652 u50 50),Z3823,(R Z6820 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6889 u85 85),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7375 u11 11) u75 75),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u55 (R u49 Z2694 49) 55),Z3873⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6999,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z7477 u13 13),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,Z3023,Z4220⟩,⟨⟨Z991,(R Z7155 u41 41),Z991,Z991⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R Z7659 u85 85),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,Z3320,Z4518⟩,⟨⟨(R u96 Z1236 96),(R Z7269 u10 10),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 (R u110 Z2386 110) 112),Z3641,Z6713⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z6919 u11 11) u75 75) u83 83),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1548 96),(R Z7402 u13 13),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2757 u50 50),Z4010⟩,⟨⟨(R Z665 u73 73),(R (R Z7038 u10 10) u13 13),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1844,(R Z7504 u85 85),Z1844,Z1844⟩,Z3087,Z4292⟩,⟨⟨(R Z1040 u83 83),(R (R (R Z7186 u10 10) u11 11) u75 75),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R (R (R Z2159 u10 10) u41 41) u46 46),Z7747,(R (R (R Z2159 u10 10) u41 41) u46 46),(R (R (R Z2159 u10 10) u41 41) u46 46)⟩,Z3388,Z4582⟩,⟨⟨(R u25 (R Z1276 u17 17) 25),(R (R (R Z7297 u11 11) u13 13) u75 75),(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,(R u49 Z2496 49),Z3710,(R Z6756 u10 10)⟩⟩,⟨⟨⟨Z287,(R (R Z6939 u13 13) u41 41),Z287,Z287⟩,⟨(R u96 Z1600 96),(R (R Z7424 u13 13) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u55 Z2841 55),Z4086⟩,⟨⟨(R Z718 u80 80),(R (R (R Z7061 u11 11) u41 41) u75 75),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1920,(R Z7549 u41 41),Z1920,Z1920⟩,Z3145,Z4362⟩,⟨⟨Z1139,(R (R Z7208 u10 10) u41 41),Z1139,Z1139⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),Z7795,(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,Z3458,Z4662⟩,⟨⟨(R u25 Z1362 25),(R (R Z7319 u11 11) u75 75),(R u25 Z1362 25),(R u25 Z1362 25)⟩,(R u55 (R u49 Z2588 49) 55),Z3773,(R Z6783 u13 13)⟩⟩,⟨⟨⟨Z335,(R Z6966 u83 83),Z335,Z335⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7454 u13 13) u41 41),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2965,Z4156⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7092,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1960,(R (R Z7598 u41 41) u83 83),Z1960,Z1960⟩,(R u110 Z3201 110),Z4438⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z7236 u10 10) u85 85),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u110 Z2326 110),(R Z7825 u41 41),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3521,Z4923⟩,⟨⟨(R u96 Z1440 96),(R (R (R Z7338 u11 11) u75 75) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2663,Z3829,Z6845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z6862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1451 96),(R (R (R Z7355 u11 11) u41 41) u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R Z2675 u114 114),Z3852⟩,⟨⟨Z352,(R Z6973 u85 85),Z352,Z352⟩,⟨Z1712,(R Z7460 u13 13),Z1712,Z1712⟩,(R (R Z2994 u114 114) u121 121),Z4168⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z7108 u85 85),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1973 u104 104),(R Z7644 u85 85),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u55 Z3222 55),Z4458⟩,⟨⟨(R u32 Z1209 32),(R Z7252 u10 10),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u110 Z2331 110),Z7842,(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3572,(R Z6221 u10 10)⟩⟩,⟨⟨⟨Z176,Z6898,Z176,Z176⟩,⟨(R u32 Z1521 32),(R (R (R Z7381 u11 11) u41 41) u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2713 113),Z3878⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z7013,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1814,(R Z7486 u13 13),Z1814,Z1814⟩,Z3035,Z4246⟩,⟨⟨Z1005,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),Z1005,Z1005⟩,⟨(R u48 Z2044 48),(R Z7666 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3335,Z4538⟩,⟨⟨(R u96 Z1245 96),(R (R Z7276 u10 10) u41 41),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u110 Z2399 110),Z3651,(R (R Z6732 u11 11) u75 75)⟩⟩,⟨⟨⟨Z247,(R (R Z6926 u11 11) u75 75),Z247,Z247⟩,⟨(R u96 Z1559 96),(R Z7409 u13 13),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2782 u114 114),Z4030⟩,⟨⟨(R (R Z692 u10 10) u13 13),(R Z7047 u10 10),(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7522,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3108,Z4314⟩,⟨⟨Z1098,(R (R Z7192 u10 10) u13 13),Z1098,Z1098⟩,⟨Z2170,Z7758,Z2170,Z2170⟩,Z3399,Z4598⟩,⟨⟨Z1348,(R (R (R Z7302 u11 11) u13 13) u75 75),Z1348,Z1348⟩,(R u113 Z2514 113),Z3741,(R (R Z6765 u11 11) u75 75)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6945 u13 13),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1606 96),(R (R Z7431 u13 13) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2892 u104 104) u128 128),Z4124⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R (R Z7067 u11 11) u75 75),(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,⟨Z1930,Z7566,Z1930,Z1930⟩,(R Z3156 u121 121),Z4388⟩,⟨⟨(R Z1144 u85 85),(R (R Z7218 u10 10) u83 83),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2249 48),(R Z7802 u41 41),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3491,Z4692⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R (R Z7325 u11 11) u41 41) u75 75) u83 83),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R u113 Z2604 113),Z3799,(R Z6791 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z6867 u41 41),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1458 96),(R (R (R Z7363 u11 11) u41 41) u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2681,Z3860⟩,⟨⟨Z377,(R Z6979 u85 85),Z377,Z377⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7468 u13 13) u41 41),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2999,Z4182⟩,⟨⟨Z943,(R Z7117 u85 85),Z943,Z943⟩,⟨(R u55 Z1989 55),(R Z7649 u85 85),(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),Z4478⟩,⟨⟨(R u32 Z1216 32),(R (R Z7258 u10 10) u41 41),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2341,Z3619,(R (R (R Z6245 u11 11) u75 75) u85 85)⟩⟩,⟨⟨⟨Z187,(R (R Z6905 u10 10) u85 85),Z187,Z187⟩,⟨(R u32 Z1531 32),(R (R Z7390 u11 11) u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2743,Z3978⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R Z7019 u41 41),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1821,(R Z7492 u83 83),Z1821,Z1821⟩,(R Z3049 u121 121),Z4260⟩,⟨⟨Z1029,(R (R (R Z7178 u10 10) u11 11) u75 75),Z1029,Z1029⟩,⟨(R u48 Z2050 48),(R (R Z7671 u41 41) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3352,Z4550⟩,⟨⟨(R u25 Z1258 25),(R Z7282 u10 10),(R u25 Z1258 25),(R u25 Z1258 25)⟩,(R u48 Z2406 48),Z3665,Z6742⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z6931 u11 11) u75 75),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1575 32),(R (R Z7414 u13 13) u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u55 Z2795 55),Z4050⟩,⟨⟨Z702,(R (R (R Z7053 u11 11) u13 13) u75 75),Z702,Z702⟩,⟨Z1871,(R Z7532 u41 41),Z1871,Z1871⟩,Z3118,Z4334⟩,⟨⟨Z1108,(R (R Z7196 u10 10) u13 13),Z1108,Z1108⟩,⟨(R u110 Z2180 110),(R Z7769 u41 41),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3436,Z4610⟩,⟨⟨Z1353,(R (R (R Z7308 u11 11) u75 75) u85 85),Z1353,Z1353⟩,Z2575,Z3760,(R (R Z6771 u11 11) u75 75)⟩⟩,⟨⟨⟨Z308,(R Z6952 u41 41),Z308,Z308⟩,⟨(R u32 Z1642 32),(R Z7445 u13 13),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u49 Z2904 49),Z4138⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7072 u13 13),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1948 u46 46),(R (R Z7573 u83 83) u85 85),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z3179 u46 46),Z4406⟩,⟨⟨Z1149,(R (R Z7228 u10 10) u85 85),Z1149,Z1149⟩,⟨(R u48 Z2259 48),Z7811,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3500,Z4714⟩,⟨⟨(R u32 Z1418 32),(R (R (R Z7330 u11 11) u75 75) u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2646,Z3813,(R (R Z6811 u41 41) u83 83)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6882,Z158,Z158⟩,⟨(R u25 Z1484 25),(R (R (R Z7370 u11 11) u41 41) u75 75),(R u25 Z1484 25),(R u25 Z1484 25)⟩,(R u49 Z2688 49),Z3868⟩,⟨⟨Z382,(R Z6994 u41 41),Z382,Z382⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7473 u13 13) u41 41),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z3015,Z4194⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z7151,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z2016,(R (R Z7653 u41 41) u85 85),Z2016,Z2016⟩,(R u48 (R u32 Z3283 32) 48),Z4506⟩,⟨⟨(R u96 Z1229 96),(R Z7264 u10 10),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 (R u110 Z2377 110) 112),Z3635,(R Z6315 u13 13)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z6912 u10 10),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1535 32),(R (R Z7398 u13 13) u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2750,Z3998⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z7028,(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨Z1832,(R Z7498 u83 83),Z1832,Z1832⟩,Z3075,Z4278⟩,⟨⟨(R Z1037 u83 83),(R (R (R Z7182 u10 10) u11 11) u75 75),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7681 u85 85),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3380,Z4564⟩,⟨⟨(R u25 Z1267 25),(R (R (R Z7293 u11 11) u13 13) u75 75),(R u25 Z1267 25),(R u25 Z1267 25)⟩,(R u48 Z2411 48),Z3674,(R (R Z6751 u10 10) u83 83)⟩⟩,⟨⟨⟨Z277,(R Z6936 u13 13),Z277,Z277⟩,⟨(R u32 Z1581 32),(R (R Z7420 u13 13) u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u55 Z2810 55),Z4080⟩,⟨⟨(R u110 Z707 110),(R (R Z7058 u11 11) u75 75),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7541,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3130,Z4350⟩,⟨⟨Z1134,(R (R Z7201 u10 10) u13 13),Z1134,Z1134⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z7779 u41 41),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,Z3454,Z4628⟩,⟨⟨(R Z1357 u89 89),(R (R (R Z7313 u11 11) u41 41) u75 75),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u49 Z2579 49),Z3767,(R (R Z6778 u11 11) u75 75)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6961 u83 83),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1648 96),(R Z7450 u13 13),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2953,Z4150⟩,⟨⟨Z883,(R Z7080 u13 13),Z883,Z883⟩,⟨Z1957,(R Z7591 u83 83),Z1957,Z1957⟩,Z3189,Z4426⟩,⟨⟨(R u55 Z1164 55),(R (R Z7232 u10 10) u85 85),(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z2309,(R Z7821 u41 41),Z2309,Z2309⟩,Z3512,Z4734⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z7335 u11 11) u75 75) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2659,Z3824,(R Z6821 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6892,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7376 u11 11) u75 75),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u49 Z2698 49),Z3874⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z7002 u41 41),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R (R Z1789 u3 3) u33 33),(R Z7478 u13 13),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,Z3025,Z4224⟩,⟨⟨Z992,(R Z7156 u41 41),Z992,Z992⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R Z7660 u41 41) u85 85),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3322,Z4520⟩,⟨⟨(R u96 Z1238 96),(R Z7271 u10 10),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 (R u110 Z2387 110) 112),Z3642,(R Z6718 u83 83)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z6920 u11 11) u75 75) u85 85),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1549 96),(R (R Z7404 u13 13) u41 41),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R Z2759 u50 50),Z4012⟩,⟨⟨(R Z666 u73 73),(R (R Z7041 u10 10) u85 85),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1847,(R (R Z7505 u41 41) u85 85),Z1847,Z1847⟩,(R (R Z3101 u108 108) u128 128),Z4294⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R (R Z7187 u10 10) u11 11) u75 75),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z7748 u41 41),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,Z3393,Z4584⟩,⟨⟨Z1307,(R (R (R Z7298 u11 11) u13 13) u75 75),Z1307,Z1307⟩,(R u49 Z2499 49),Z3715,(R (R Z6757 u10 10) u41 41)⟩⟩,⟨⟨⟨Z289,(R Z6940 u13 13),Z289,Z289⟩,⟨(R u96 Z1601 96),(R (R Z7425 u13 13) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2866,Z4102⟩,⟨⟨Z724,(R (R Z7062 u11 11) u75 75),Z724,Z724⟩,⟨Z1922,(R Z7551 u41 41),Z1922,Z1922⟩,Z3147,Z4366⟩,⟨⟨Z1140,(R Z7210 u10 10),Z1140,Z1140⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),(R Z7797 u41 41),(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,Z3460,Z4666⟩,⟨⟨(R u25 Z1371 25),(R (R (R (R Z7320 u11 11) u75 75) u83 83) u85 85),(R u25 Z1371 25),(R u25 Z1371 25)⟩,(R u49 Z2589 49),Z3774,(R Z6784 u13 13)⟩⟩,⟨⟨⟨Z336,(R Z6968 u83 83),Z336,Z336⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7455 u13 13),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2971 u50 50),Z4158⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7093,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u110 Z1967 110),(R (R Z7612 u41 41) u83 83),(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u110 Z3203 110),Z4442⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R Z7237 u10 10) u85 85),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u110 Z2327 110),(R Z7826 u41 41),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3524,Z4929⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z7340 u11 11) u75 75) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2671,Z3830,Z6853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z6863 u41 41),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1452 96),(R (R Z7356 u11 11) u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2676 u114 114),Z3854⟩,⟨⟨Z353,(R Z6974 u85 85),Z353,Z353⟩,⟨Z1723,(R Z7463 u13 13),Z1723,Z1723⟩,(R Z2995 u121 121),Z4170⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z7109 u85 85),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1977,(R (R Z7645 u41 41) u85 85),Z1977,Z1977⟩,Z3250,Z4462⟩,⟨⟨(R u32 Z1210 32),(R Z7254 u10 10),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2338,Z7847,Z2338,Z2338⟩,Z3613,(R Z6223 u10 10)⟩⟩,⟨⟨⟨Z184,(R (R (R Z6901 u10 10) u11 11) u75 75),Z184,Z184⟩,⟨(R u32 Z1522 32),(R (R (R Z7382 u11 11) u41 41) u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2724 113),Z3879⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z7015,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1815,(R Z7487 u13 13),Z1815,Z1815⟩,Z3042,Z4248⟩,⟨⟨Z1015,(R (R (R Z7174 u10 10) u11 11) u75 75),Z1015,Z1015⟩,⟨(R u48 Z2045 48),(R (R Z7667 u41 41) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3337,Z4542⟩,⟨⟨(R u96 Z1247 96),(R (R Z7277 u10 10) u41 41),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2402 48),Z3654,(R Z6733 u13 13)⟩⟩,⟨⟨⟨Z261,(R (R Z6927 u11 11) u75 75),Z261,Z261⟩,⟨(R u96 Z1560 96),(R Z7410 u13 13),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2783 u114 114),Z4038⟩,⟨⟨(R (R (R Z694 u10 10) u13 13) u46 46),(R Z7048 u10 10),(R (R (R Z694 u10 10) u13 13) u46 46),(R (R (R Z694 u10 10) u13 13) u46 46)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7523,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3109,Z4318⟩,⟨⟨Z1101,(R (R Z7193 u10 10) u13 13),Z1101,Z1101⟩,⟨Z2171,Z7760,Z2171,Z2171⟩,Z3432,Z4600⟩,⟨⟨Z1349,(R (R (R Z7305 u11 11) u13 13) u75 75),Z1349,Z1349⟩,(R u113 Z2516 113),Z3756,(R (R (R Z6766 u11 11) u75 75) u83 83)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6947 u85 85),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1607 96),(R (R Z7432 u13 13) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u49 Z2895 49),Z4126⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7068 u13 13),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1931,(R (R Z7568 u83 83) u85 85),Z1931,Z1931⟩,(R Z3157 u121 121),Z4392⟩,⟨⟨(R Z1145 u85 85),(R (R (R Z7220 u10 10) u41 41) u83 83),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2253 48),Z7807,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3495,Z4694⟩,⟨⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z7326 u11 11) u75 75) u83 83),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,(R u113 Z2615 113),Z3800,(R Z6792 u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z6868 u41 41),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1466,(R (R Z7364 u11 11) u75 75),Z1466,Z1466⟩,(R u55 (R u49 Z2682 49) 55),Z3861⟩,⟨⟨Z378,(R Z6981 u85 85),Z378,Z378⟩,⟨(R Z1759 u114 114),(R (R Z7469 u13 13) u41 41),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3009,Z4184⟩,⟨⟨(R Z958 u17 17),Z7132,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1990,(R Z7650 u85 85),Z1990,Z1990⟩,(R (R (R Z3262 u111 111) u119 119) u128 128),Z4480⟩,⟨⟨(R u32 Z1218 32),(R Z7259 u10 10),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R Z2347 u111 111),Z3620,(R (R (R Z6265 u11 11) u41 41) u75 75)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z6907 u10 10),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1532 32),(R (R Z7395 u11 11) u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2744,Z3980⟩,⟨⟨(R Z590 u11 11),(R Z7020 u41 41),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1822,(R (R Z7494 u41 41) u83 83),Z1822,Z1822⟩,(R Z3051 u121 121),Z4262⟩,⟨⟨Z1030,(R (R (R Z7179 u10 10) u11 11) u75 75),Z1030,Z1030⟩,⟨(R Z2130 u121 121),(R (R Z7672 u41 41) u85 85),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3359,Z4554⟩,⟨⟨(R u25 (R u9 Z1260 9) 25),(R Z7284 u10 10),(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,(R u48 Z2408 48),Z3668,(R (R (R Z6748 u10 10) u11 11) u75 75)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6932 u13 13),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1576 32),(R (R (R Z7416 u13 13) u41 41) u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u55 Z2796 55),Z4062⟩,⟨⟨(R u110 Z704 110),(R (R Z7054 u11 11) u75 75),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1873,Z7533,Z1873,Z1873⟩,Z3121,Z4336⟩,⟨⟨Z1114,(R (R Z7197 u10 10) u13 13),Z1114,Z1114⟩,⟨(R u110 Z2181 110),Z7775,(R u110 Z2181 110),(R u110 Z2181 110)⟩,Z3437,Z4614⟩,⟨⟨(R Z1354 u89 89),(R (R Z7310 u11 11) u75 75),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u55 (R u49 Z2576 49) 55),Z3763,(R (R (R Z6772 u11 11) u41 41) u75 75)⟩⟩,⟨⟨⟨Z309,Z6954,Z309,Z309⟩,⟨(R u96 Z1643 96),(R (R Z7446 u13 13) u41 41),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u49 (R u25 Z2908 25) 49),Z4142⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7073 u13 13),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1950 u46 46),(R (R Z7576 u83 83) u85 85),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z3181 u46 46),Z4414⟩,⟨⟨Z1159,(R (R Z7229 u10 10) u85 85),Z1159,Z1159⟩,⟨(R u48 Z2260 48),Z7816,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3501,Z4722⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z7331 u11 11) u75 75) u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2647,Z3820,(R Z6812 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6884 u10 10),Z160,Z160⟩,⟨Z1502,(R (R Z7371 u11 11) u75 75),Z1502,Z1502⟩,(R u55 (R u49 Z2692 49) 55),Z3869⟩,⟨⟨Z391,Z6996,Z391,Z391⟩,⟨Z1765,(R Z7474 u13 13),Z1765,Z1765⟩,Z3018,Z4216⟩,⟨⟨Z989,(R Z7152 u41 41),Z989,Z989⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z7655 u85 85),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,(R u48 (R u32 Z3284 32) 48),Z4508⟩,⟨⟨(R u96 Z1232 96),(R (R Z7265 u10 10) u41 41),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 (R u110 Z2378 110) 112),Z3637,(R Z6459 u85 85)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6914 u10 10),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1546 96),(R (R Z7399 u13 13) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2754,Z4004⟩,⟨⟨Z654,Z7030,Z654,Z654⟩,⟨Z1833,(R Z7500 u83 83),Z1833,Z1833⟩,Z3078,Z4280⟩,⟨⟨(R Z1038 u83 83),(R (R (R Z7183 u10 10) u11 11) u75 75),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z2136,(R Z7686 u85 85),Z2136,Z2136⟩,Z3384,Z4568⟩,⟨⟨(R u25 (R u9 Z1270 9) 25),(R (R (R (R Z7294 u11 11) u13 13) u75 75) u83 83),(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,(R u48 Z2466 48),Z3675,(R (R Z6752 u10 10) u85 85)⟩⟩,⟨⟨⟨Z281,(R Z6937 u13 13),Z281,Z281⟩,⟨(R u32 Z1582 32),(R (R Z7421 u13 13) u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u55 Z2813 55),Z4082⟩,⟨⟨(R u110 Z715 110),(R (R Z7059 u11 11) u75 75),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1918,(R Z7546 u41 41),Z1918,Z1918⟩,Z3133,Z4354⟩,⟨⟨Z1137,(R (R Z7203 u10 10) u85 85),Z1137,Z1137⟩,⟨Z2229,(R Z7780 u41 41),Z2229,Z2229⟩,Z3455,Z4642⟩,⟨⟨(R Z1358 u89 89),(R (R Z7314 u11 11) u75 75),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u55 (R u49 Z2586 49) 55),Z3769,(R (R Z6780 u13 13) u83 83)⟩⟩,⟨⟨⟨Z330,(R Z6962 u83 83),Z330,Z330⟩,⟨(R u96 Z1649 96),(R Z7451 u13 13),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2958,Z4152⟩,⟨⟨Z894,(R Z7082 u83 83),Z894,Z894⟩,⟨(R u110 Z1958 110),(R Z7592 u83 83),(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u110 Z3190 110),Z4430⟩,⟨⟨(R u55 Z1167 55),(R (R Z7233 u10 10) u85 85),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R (R Z2318 u13 13) u41 41) u46 46),(R Z7822 u41 41),(R (R (R Z2318 u13 13) u41 41) u46 46),(R (R (R Z2318 u13 13) u41 41) u46 46)⟩,Z3517,Z4737⟩,⟨⟨(R u32 Z1431 32),(R (R (R (R Z7336 u11 11) u41 41) u75 75) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2660,Z3825,(R (R Z6822 u41 41) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z172,(R Z6894 u41 41),Z172,Z172⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R (R Z7377 u11 11) u41 41) u75 75),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u49 Z2699 49),Z3875⟩,⟨⟨Z497,Z7008,Z497,Z497⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z7480 u13 13),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,Z3030,Z4228⟩,⟨⟨Z993,(R Z7157 u41 41),Z993,Z993⟩,⟨(R u48 Z2032 48),(R Z7661 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3326,Z4524⟩,⟨⟨(R u96 Z1241 96),(R (R Z7272 u10 10) u41 41),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 (R u110 Z2388 110) 112),Z3644,(R Z6719 u85 85)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6923 u11 11) u75 75),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1556 96),(R Z7405 u13 13),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2775,Z4014⟩,⟨⟨(R Z669 u73 73),(R Z7044 u10 10),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1848,(R Z7507 u85 85),Z1848,Z1848⟩,(R (R Z3103 u108 108) u128 128),Z4298⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z7188 u10 10) u13 13),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u110 Z2167 110),(R Z7751 u41 41),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3394,Z4588⟩,⟨⟨(R u25 Z1312 25),(R (R (R Z7299 u11 11) u13 13) u75 75),(R u25 Z1312 25),(R u25 Z1312 25)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3719,(R Z6761 u10 10)⟩⟩,⟨⟨⟨Z293,(R Z6941 u13 13),Z293,Z293⟩,⟨(R u96 Z1602 96),(R (R (R Z7427 u13 13) u41 41) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2879,Z4110⟩,⟨⟨(R (R Z747 u11 11) u13 13),(R (R Z7063 u11 11) u75 75),(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1923,Z7555,Z1923,Z1923⟩,(R Z3152 u121 121),Z4370⟩,⟨⟨Z1141,(R Z7212 u10 10),Z1141,Z1141⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),(R Z7798 u41 41),(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,Z3467,Z4668⟩,⟨⟨(R u25 Z1373 25),(R (R (R Z7322 u11 11) u75 75) u83 83),(R u25 Z1373 25),(R u25 Z1373 25)⟩,(R u49 Z2590 49),Z3793,(R (R Z6786 u13 13) u41 41)⟩⟩,⟨⟨⟨Z347,(R Z6969 u83 83),Z347,Z347⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7456 u13 13),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2985,Z4160⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z7094,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u110 Z1968 110),(R (R Z7613 u41 41) u83 83),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u110 Z3204 110),Z4446⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z7248 u10 10),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u110 Z2328 110),(R Z7830 u41 41),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3525,Z4971⟩,⟨⟨(R u96 Z1445 96),(R (R (R Z7341 u11 11) u75 75) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2672,Z3831,Z6855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21234 ok21234)
